/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue -- proof-setup: allow-public-import FB3AParams, FB3AGeom, SafeFrom, SixCaps, DetNonQuery, FB3ASysInv appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink -- proof-setup: allow-public-import KindLoopWithin, KindObsLoop, ramMPrimCountAt, decodeExecBool appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Bank-2 `R₂` Phase Execution & Observational Simulation (`FlatBank3AbortExecR2`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides:
1. Local `ShortAnsAt`-typed `simMPrimAdv` (`fb3aSimMPrimShort`), `runPhaseCapMP`
   (`fb3aRunPhaseCapMP`), `DEqS` absorbing/bind helpers, and the Bank-2 observational state
   machine (`FB3AObsLive`, `FB3AObsState`, `fb3aObsInitComp`, `fb3aObsHandleImpl`, `fb3aObsFinComp`).
2. Single-step classification (`fb3aR2_step`), `SafeFrom` phase lifting (`fb3aR2Phase_safe`),
   and `DEqS` phase simulation (`fb3aR2Phase_deq`) for Bank-2 `relocR2Unit` (`R₂.initP`,
   `R₂.handleP`, `R₂.finishP`) with hybrid inline `MPrimGA` fast path + shared `kiCapHubSeg`.
3. `r1HaltSeg → r2FinSeg → finalHaltSeg` safe and observational exit bridges
   (`fb3aR2Fin_roundtrip_safe`, `fb3aR2Fin_roundtrip_obs`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg
  RAMCond RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt ansBudgetSum
  decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere ramInstrPreCost ramLoad
  ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse Primitives SessionId
  Setup keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CBC (Plain)
open CryptoVerification.E2E (BHDRCtlQuery bhQueryKind)
open CryptoVerification.E2E.RAM (bhGame)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_list
  lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum
  lawfulBitCodec_uint8 lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery lawful_sessionId)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ProgAt.split_append binTreeAux
  ramExec ramExec_det_halt ramExec_step)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits fA fR fR_injective
  fR_ne_fA linkRegs packBits_length packBits_mem_lt queryAddrPre queryAddrPre_length
  ramDataFits_ramLoad ramDataFits_ramStepWithin regALen regAOut regAPtr regBank regBankSz
  regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2
  regTmp3 regW regZero relocHaltCode supportAnsAt_subset_support sysReg sysReg_ne
  sysReg_ne_fA sysReg_ne_fR unpackWords_bank_eq unpackWords_length wordsFor_zero
  writeWords_bank_eq writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advQuerySitesAux le_two_pow_advDispFuel mapCond)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz embStage embStage_injective
  hrChain rChain regAdvSaveOut regAdvSaveQLen regAdvSaveRet sBit sFuel1 sSaveOut sSavePh
  sSaveQLen sSaveRet)
open Computational.Proofs.WordRAM.Link.BankedChainStages (sBank)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (KindLoopWithin
  RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom FB3AParams
  advQuerySitesAux_getElem_of_query fb3aJ0 fb3aJ1 fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp fbCapRecv
  fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbMaxKiLen kiCapHubCore mprimGuardQueryCode
  relocR2Body relocR2Body_length relocR2Body_progAt_instr relocR2Disp relocR2DispLeaves
  relocR2DispLeaves_length relocR2DispPC relocR2Instr relocR2InstrLen relocR2Off
  relocR2Off_succ_of_lt relocR2Off_zero relocR2QueryCode relocR2Target relocR2Unit)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery dnq_bin
  dnq_branch_eq_false dnq_branch_eq_true dnq_branch_lt_false dnq_branch_lt_true dnq_const dnq_copy
  dnq_jump dnq_load dnq_store instrNoMemOp instrNoStore instrStraightTag instrWrittenRegs
  isDetRAMInstr relocDetCode relocDetCode_length_le relocDetStep_dnq straightCfgRun
  straightCfgRun_dnq_jump straightCfgRun_mem straightCfgRun_pc straightCfgRun_queries
  straightCfgRun_reg_frame straightCfgRun_time straightCfgRun_touched straightCfgStep straightRunOK
  straightStepOK writtenRegs)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (FB3ASysInv
  SafeFrom SixCaps abortSeg_safe_and_exec bhDfltWF binTreeAux_detNonQuery decodeExecBool
  finalHaltSeg_safe_and_exec idxTableCode_detNonQuery kiCapHubCore_det mprimGuard_det
  queryAddrPre_det r1HaltSeg_det relocHaltCode_det runRestrictedSixCaps runRestrictedSixCaps_map
  runRestrictedSixCaps_pure runRestrictedSixCaps_query_inl runRestrictedSixCaps_query_inr
  simulateQ_ramExec_eq_of_halts_le simulateQ_ramExec_query' simulateQ_ramExec_rand' stepBhCounts
  stepSixCaps)

/-! ## §1. Local `simMPrimShort`, `runPhaseCapMP`, `DEqS` & `BhGA` Codec Helpers -/

section SimHelpers

theorem fb3aLawfulBitCodec_bhGADomain (S : Setup) (ℓ : ℕ) :
    LawfulBitCodec (BhGA S ℓ).Domain := by
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun x rest => by
    rcases x with ⟨sid⟩
    change (BitCodec.decode (α := SessionId S) (BitCodec.encode sid ++ rest)).map
      (fun (a, r) => (BHDRCtlQuery.startDR a, r)) = some (BHDRCtlQuery.startDR sid, rest)
    rw [lawful_sessionId S sid rest]; rfl
  have hParty : LawfulBitCodec CryptoGames.Party := fun p rest => by cases p <;> rfl
  have hPlain : LawfulBitCodec (Plain ℓ) :=
    lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)
  have hE2EBytes : LawfulBitCodec CryptoVerification.E2E.Bytes :=
    lawfulBitCodec_list (lawfulBitCodec_bitVec 8)
  have hTransmit : LawfulBitCodec (CryptoGames.Party × Plain ℓ × Option (BitVec 512)) :=
    lawfulBitCodec_prod hParty
      (lawfulBitCodec_prod hPlain (lawfulBitCodec_option (lawfulBitCodec_bitVec 512)))
  have hChall : LawfulBitCodec (CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) :=
    lawfulBitCodec_prod hParty
      (lawfulBitCodec_prod hPlain
        (lawfulBitCodec_prod hPlain (lawfulBitCodec_option (lawfulBitCodec_bitVec 512))))
  have hSm :=
    lawfulBitCodec_sum
      (lawfulBitCodec_sum
        (lawfulBitCodec_sum
          (lawfulBitCodec_sum hTransmit hChall)
          (lawfulBitCodec_prod hParty hE2EBytes))
        (lawfulBitCodec_prod hParty hE2EBytes))
      hParty
  have hSmDom : LawfulBitCodec (CryptoVerification.E2E.Abstract.SessGA ℓ).Domain :=
    fun x rest => hSm x rest
  exact lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
    (lawfulBitCodec_prod lawfulBitCodec_nat hSmDom)

theorem fb3aDecode_inr_bhGA {α : Type} [BitCodec α] {S : Setup} {ℓ : ℕ}
    (gq : (BhGA S ℓ).Domain) :
    BitCodec.decode (α := α ⊕ (BhGA S ℓ).Domain) (true :: BitCodec.encode gq) =
      some (.inr gq, []) := by
  change (BitCodec.decode (α := (BhGA S ℓ).Domain) (BitCodec.encode gq)).map
    (fun (b, tail) => (Sum.inr b, tail)) = some (.inr gq, [])
  have h := fb3aLawfulBitCodec_bhGADomain S ℓ gq []
  rw [List.append_nil] at h; rw [h]; rfl

theorem fb3aDecode_inr_keyIndQuery {α : Type} [BitCodec α] {S : Setup} (kq : KeyIndQuery S) :
    BitCodec.decode (α := α ⊕ KeyIndQuery S) (true :: BitCodec.encode kq) =
      some (.inr kq, []) := by
  change (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq)).map
    (fun (b, tail) => (Sum.inr b, tail)) = some (.inr kq, [])
  have h := lawful_keyIndQuery S kq []
  rw [List.append_nil] at h; rw [h]; rfl

/-- Transfer `false :: _` sum decoding across any two right summands `B`, `C`. -/
theorem decode_sum_inl_transfer {A B C : Type} [BitCodec A] [BitCodec B] [BitCodec C]
    {bs : List Bool} {a : A} {rem : List Bool}
    (h : BitCodec.decode (α := A ⊕ B) (false :: bs) = some (.inl a, rem)) :
    BitCodec.decode (α := A ⊕ C) (false :: bs) = some (.inl a, rem) := by
  change (BitCodec.decode (α := A) bs).map (fun (x, r) => (Sum.inl x, r)) = some (.inl a, rem) at h
  change (BitCodec.decode (α := A) bs).map (fun (x, r) => (Sum.inl x, r)) = some (.inl a, rem)
  cases hd : BitCodec.decode (α := A) bs with
  | none => rw [hd] at h; simp at h
  | some p =>
      rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl

theorem encode_sum_inl_sigma_transfer {ι₁ ι₂ ι₃ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {W₃ : OracleSpec ι₃}
    [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [BitCodec W₃.Domain] [BitCodec (Σ q : W₃.Domain, W₃.Range q)]
    (q : W₁.Domain) (a : W₁.Range q) :
    BitCodec.encode (⟨Sum.inl q, a⟩ : Σ t : (W₁ + W₂).Domain, (W₁ + W₂).Range t) =
      BitCodec.encode (⟨Sum.inl q, a⟩ : Σ t : (W₁ + W₃).Domain, (W₁ + W₃).Range t) := rfl

theorem fb3aSupportAnsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) b₁ oa) :
    x ∈ supportAnsAt (spec := spec) b₂ oa := by
  induction oa using OracleComp.inductionOn generalizing x with
  | pure a => simpa [supportAnsAt] using hx
  | query_bind q k ih =>
      rcases q with u | gq
      · simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          mem_support_bind_iff] at hx ⊢
        obtain ⟨v, hv, hkv⟩ := hx
        exact ⟨v, hv, ih v hkv⟩
      · simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          bind_map_left, mem_support_bind_iff] at hx ⊢
        obtain ⟨a, _, ha⟩ := hx
        exact ⟨⟨a.1, le_trans a.2 (Nat.add_le_add_left (hle gq) _)⟩, by simp, ih a.1 ha⟩

theorem fb3aRamRunHaltsAt_mono_ans_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q)
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hmem : ∀ s, memOK₁ s → memOK₂ s)
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S b₂ memOK₁ post fuel c →
      ramRunHaltsAt spec w p maxTime Q S b₁ memOK₂ post fuel c
  | 0, _, h => False.elim h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨h1, h2, h3, hmem _ h4, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at h5 ⊢
        cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => simp only [hp] at h5 ⊢; exact ⟨h5.1, h5.2.1, hmem _ h5.2.2⟩
            | _ => trivial
      · have hst2 := fb3aSupportAnsAt_mono hle _ hst
        cases st with
        | fault => exact h6 .fault hst2
        | next c' => exact fb3aRamRunHaltsAt_mono_ans_mem hle hmem (h6 (.next c') hst2)
        | halt out c' =>
            obtain ⟨a, b, d, e, f⟩ := h6 (.halt out c') hst2
            exact ⟨a, b, d, hmem _ e, f⟩

theorem fb3aRamCanonQueriesWhere_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w qBufOK p maxTime b₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p maxTime b₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ =>
      ⟨hHere, fun st hst => by
        have hst2 := fb3aSupportAnsAt_mono hle _ hst
        cases st with
        | next c' => exact fb3aRamCanonQueriesWhere_mono_ans hle (hNext (.next c') hst2)
        | _ => trivial⟩

theorem fb3aRamMPrimCountAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramMPrimCountAt spec w p maxTime b₂ fuel c_rem c →
      ramMPrimCountAt spec w p maxTime b₁ fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, h => fun st hst => by
      have hst2 := fb3aSupportAnsAt_mono hle _ hst
      have h2 := h st hst2
      cases st with
      | next c' =>
          dsimp only at h2 ⊢
          cases hp : p[c.pc]? with
          | none => rw [hp] at h2; exact fb3aRamMPrimCountAt_mono_ans hle h2
          | some ins =>
              rw [hp] at h2
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at h2 ⊢
                  split_ifs at h2 ⊢
                  · exact ⟨h2.1, fb3aRamMPrimCountAt_mono_ans hle h2.2⟩
                  · exact fb3aRamMPrimCountAt_mono_ans hle h2
              | _ => exact fb3aRamMPrimCountAt_mono_ans hle h2
      | _ => trivial

theorem fb3aRamMPrimWordsAt_mono_ans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    {b₁ b₂ : spec.Domain → ℕ} (hle : ∀ q, b₁ q ≤ b₂ q) :
    ∀ {fuel w_rem : ℕ} {c : RAMCfg r},
      ramMPrimWordsAt spec w p maxTime b₂ fuel w_rem c →
      ramMPrimWordsAt spec w p maxTime b₁ fuel w_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, w_rem, c, h => fun st hst => by
      have hst2 := fb3aSupportAnsAt_mono hle _ hst
      have h2 := h st hst2
      cases st with
      | next c' =>
          dsimp only at h2 ⊢
          cases hp : p[c.pc]? with
          | none => rw [hp] at h2; exact fb3aRamMPrimWordsAt_mono_ans hle h2
          | some ins =>
              rw [hp] at h2
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at h2 ⊢
                  split_ifs at h2 ⊢
                  · exact ⟨h2.1, fb3aRamMPrimWordsAt_mono_ans hle h2.2⟩
                  · exact fb3aRamMPrimWordsAt_mono_ans hle h2
              | _ => exact fb3aRamMPrimWordsAt_mono_ans hle h2
      | _ => trivial

private theorem simulateQ_restrictAnsAt_liftM {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type} (p : ProbComp α) :
    simulateQ (restrictAnsAt (spec := W) ansW)
      (liftM p : OracleComp (unifSpec + W) α) =
      (liftM p : OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n mx ih =>
      change simulateQ (restrictAnsAt (spec := W) ansW)
        ((liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W) α)) =
        ((liftM ((unifSpec + MainSecurity.specAnsAt W ansW).query (.inl n)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) α))
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        restrictAnsAt]
      exact congrArg _ (funext ih)

private theorem map_liftM_probComp {ι : Type} {W : OracleSpec ι}
    {α β : Type} (f : α → β) (p : ProbComp α) :
    f <$> (liftM p : OracleComp (unifSpec + W) α) =
      (liftM (f <$> p) : OracleComp (unifSpec + W) β) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n mx ih =>
      change (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) _) >>=
          (fun v => f <$> (liftM (mx v) : OracleComp (unifSpec + W) α)) =
        (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) _) >>=
          (fun v => (liftM (f <$> mx v) : OracleComp (unifSpec + W) β))
      exact congrArg _ (funext ih)

private theorem val_map_liftM_attach {ι : Type} {W : OracleSpec ι} {β : Type} {P : β → Prop}
    (X : ProbComp β) (f : Subtype (MonadAttach.CanReturn X) → Subtype P)
    (hf : ∀ x, (f x).1 = x.1) :
    Subtype.val <$> (liftM (f <$> MonadAttach.attach X) : OracleComp (unifSpec + W) (Subtype P)) =
      (liftM X : OracleComp (unifSpec + W) β) := by
  rw [map_liftM_probComp, Functor.map_map]
  congr 1
  calc (fun a => (f a).1) <$> MonadAttach.attach X = Subtype.val <$> MonadAttach.attach X := by
        congr 1; exact funext hf
    _ = X := by rw [WeaklyLawfulMonadAttach.map_attach]

private theorem liftM_attach_bind {ι : Type} {W : OracleSpec ι} {β γ : Type} {P : β → Prop}
    (X : ProbComp β) (f : Subtype (MonadAttach.CanReturn X) → Subtype P)
    (hf : ∀ x, (f x).1 = x.1) (g : β → OracleComp (unifSpec + W) γ) :
    ((liftM (f <$> MonadAttach.attach X) : OracleComp (unifSpec + W) (Subtype P)) >>=
      fun a => g a.1) = (liftM X : OracleComp (unifSpec + W) β) >>= g := by
  rw [← val_map_liftM_attach X f hf, bind_map_left]

/-- `ShortAnsAt`-typed `simMPrimAdv`: answers `MPrimGA ℓ Pt` queries inside `ProbComp` attached with
`mprim_shortAnsAt`. -/
def fb3aSimMPrimShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) :
    QueryImpl (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + W)
      (ansBudgetSum (mprimAnsBudget ℓ) ansW))
      (OracleComp (unifSpec + MainSecurity.specAnsAt W ansW))
  | .inl u =>
      (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansW) (.inl u) :
        OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) (unifSpec.Range u))
  | .inr (.inl mp) =>
      let impl : (q : (MPrimGA ℓ Pt).Domain) → ProbComp ((MPrimGA ℓ Pt).Range q) :=
        primImpl MP.P +
          SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
            MP.sP.decT MP.sP.lam
      (liftM
        ((fun x : { a : (MPrimGA ℓ Pt).Range mp // a ∈ support (impl mp) } =>
          (⟨x.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW mp x.1).2
            (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr mp x.1 x.2)⟩ :
            (MainSecurity.specAnsAt (MPrimGA ℓ Pt + W)
              (ansBudgetSum (mprimAnsBudget ℓ) ansW)).Range (.inl mp))) <$>
          MonadAttach.attach (impl mp)) :
        OracleComp (unifSpec + MainSecurity.specAnsAt W ansW) _)
  | .inr (.inr wq) =>
      (fun a : { x : W.Range wq // ShortAnsAt W ansW wq x } =>
        (⟨a.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansW wq a.1).2 a.2⟩ :
          (MainSecurity.specAnsAt (MPrimGA ℓ Pt + W)
            (ansBudgetSum (mprimAnsBudget ℓ) ansW)).Range (.inr wq))) <$>
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansW) (.inr wq) :
          OracleComp (unifSpec + MainSecurity.specAnsAt W ansW)
            { x : W.Range wq // ShortAnsAt W ansW wq x })

theorem fb3aSimulateQ_simMPrimShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansW : W.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    simulateQ (restrictAnsAt (spec := W) ansW) (simulateQ (simMPrimAdv ℓ Pt MP W) oa) =
      simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr W ansW)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W)
          (ansBudgetSum (mprimAnsBudget ℓ) ansW)) oa) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  have hImplEq :
      (restrictAnsAt (spec := W) ansW ∘ₛ simMPrimAdv ℓ Pt MP W) =
        (fb3aSimMPrimShort hPt MP hP hSpqr W ansW ∘ₛ
          restrictAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansW)) := by
    funext q
    rcases q with u | (mp | wq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, fb3aSimMPrimShort]
    · change simulateQ (restrictAnsAt (spec := W) ansW) (simMPrimAdv ℓ Pt MP W (.inr (.inl mp))) =
        simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr W ansW)
          (Subtype.val <$>
            (OracleSpec.query
                (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + W)
                  (ansBudgetSum (mprimAnsBudget ℓ) ansW)) (.inr (.inl mp)) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + W)
                (ansBudgetSum (mprimAnsBudget ℓ) ansW)) _))
      rw [simulateQ_map, simulateQ_query]
      dsimp only [fb3aSimMPrimShort, OracleQuery.input_query, OracleQuery.cont_query]
      refine Eq.trans ?_ ((congrArg (Subtype.val <$> ·) (id_map _)).trans
        (val_map_liftM_attach _ _ ?hf)).symm
      case hf => intro _; rfl
      rcases mp with p | p <;> exact simulateQ_restrictAnsAt_liftM ansW _
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, fb3aSimMPrimShort, Functor.map_map]
  rw [hImplEq]

/-- Support-aware congruence for `DEqS` bind. -/
theorem fb3aDeqS_bind_of_mem_support {ι α β : Type} {W' : OracleSpec ι}
    (X : OracleComp (unifSpec + W') α) {f g : α → OracleComp (unifSpec + W') β}
    (h : ∀ a ∈ support X, DEqS (advCoin W') (f a) (g a)) :
    DEqS (advCoin W') (X >>= f) (X >>= g) := by
  conv_lhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := X), bind_map_left]
  conv_rhs => rw [← WeaklyLawfulMonadAttach.map_attach (x := X), bind_map_left]
  exact DEqS.bind (DEqS.refl _) fun x => h x.1 x.2

/-- Single discarded coin draw is `DEqS`-equivalent to `pure v₀`. -/
theorem fb3aDeqS_coin_const {ι : Type} (W' : OracleSpec ι) {α : Type} (n : ℕ) (v₀ : α) :
    DEqS (advCoin W')
      ((OracleSpec.query (spec := unifSpec + W') (.inl n) :
        OracleComp (unifSpec + W') (Fin (n + 1))) >>= fun _ => pure v₀)
      (pure v₀) := by
  intro σ impl hc s
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_pure]
  have hc_n : (impl (.inl n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n]) := by
    have hcu := hc n s
    rw [advCoin, simulateQ_HasQuery_query] at hcu
    exact hcu
  have hConst : (((fun u => (u, s)) <$> ($[0..n] : ProbComp (Fin (n + 1)))) >>=
      fun p => (pure (v₀, p.2) : ProbComp (α × σ))) =ᵈ (pure (v₀, s) : ProbComp (α × σ)) := by
    simp only [bind_map_left]
    exact OracleComp.EvalDistEq.bind_const _ _
  exact (EvalDistEq.bind hc_n fun p => EvalDistEq.refl (pure (v₀, p.2) : ProbComp _)).trans hConst

/-- Generic absorbing-state `StateT` lemma at the `DEqS` level. -/
theorem fb3aDeqS_stateT_absorbing_const {ι₁ ι₂ τ α β : Type}
    {G' : OracleSpec ι₁} {W' : OracleSpec ι₂}
    (H_abs : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (s_abs : τ) (dflt : (gq : G'.Domain) → G'.Range gq)
    (hAbsH : ∀ gq, (H_abs gq).run s_abs = pure (dflt gq, s_abs))
    {K_abs : α × τ → OracleComp (unifSpec + W') β}
    (v₀ : β) (hAbsK : ∀ a, K_abs (a, s_abs) = pure v₀)
    (X_rem : OracleComp (unifSpec + G') α) :
    DEqS (advCoin W') (pure v₀)
      (((simulateQ
          ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W'))).liftTarget
            (StateT τ (OracleComp (unifSpec + W'))) + H_abs)
          X_rem).run s_abs) >>= K_abs) := by
  induction X_rem using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, hAbsK]
      exact DEqS.refl _
  | query_bind q mx ih =>
      rcases q with n | gq
      · simp [StateT.run_monadLift, bind_assoc]
        exact (fb3aDeqS_coin_const W' n v₀).symm.trans
          (DEqS.bind (DEqS.refl _) fun u => ih u)
      · simp [hAbsH]
        exact ih (dflt gq)

/-- Un-clamped `keyIndSpec S` counterpart of `runRestrictedSixCaps`. -/
@[expose] def fb3aRunPhaseCapMP {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) :
    SixCaps → OracleComp (unifSpec + keyIndSpec S) (Option (α × SixCaps)) :=
  OracleComp.construct
    (C := fun _ => SixCaps → OracleComp (unifSpec + keyIndSpec S) (Option (α × SixCaps)))
    (fun x caps => pure (some (x, caps)))
    (fun t _ r caps =>
      match t with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
              OracleComp (unifSpec + keyIndSpec S) (Fin (u + 1))) >>= fun v =>
            r v caps
      | .inr q =>
          match stepSixCaps n_ki caps q with
          | none => pure none
          | some caps' =>
              (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr q)) >>= fun a =>
                r a caps')
    oa

theorem fb3aSimulateQ_restrictAnsAt_runPhaseCapMP {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) (caps : SixCaps) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (fb3aRunPhaseCapMP n_ki MP oa caps) =
      simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
        (runRestrictedSixCaps n_ki
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) ansK)) oa)
          caps) := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure x => simp [fb3aRunPhaseCapMP, runRestrictedSixCaps]
  | query_bind t mx ih =>
      let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
        ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
      rcases t with u | (mp | kq)
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) :
                OracleComp (unifSpec + keyIndSpec S) (Fin (u + 1))) >>=
              fun v => fb3aRunPhaseCapMP n_ki MP (mx v) caps) = _
        have hR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inl u)) >>= mx) =
            ((OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (.inl u) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (Fin (u + 1))) >>= fun v =>
              simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (mx v)) := by
          simp [restrictAnsAt]
        rw [hR, runRestrictedSixCaps_query_inl]
        simp only [simulateQ_bind, simulateQ_query, restrictAnsAt, fb3aSimMPrimShort]
        exact congrArg _ (funext fun v => ih v caps)
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (match stepSixCaps n_ki caps (.inl mp) with
             | none => pure none
             | some caps' =>
                 simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp)) >>=
                   fun a => fb3aRunPhaseCapMP n_ki MP (mx a) caps') = _
        have hR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inr (.inl mp))) >>= mx) =
            ((OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (.inr (.inl mp)) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _) >>= fun ans =>
              simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (mx ans.1)) := by
          simp [restrictAnsAt]; rfl
        rw [hR, runRestrictedSixCaps_query_inr]
        cases stepSixCaps n_ki caps (.inl mp) with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, fb3aSimMPrimShort, OracleQuery.input_query,
              OracleQuery.cont_query, id_map]
            let impl : (q' : (MPrimGA ℓ Pt).Domain) → ProbComp ((MPrimGA ℓ Pt).Range q') :=
              primImpl MP.P +
                SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
                  MP.sP.decT MP.sP.lam
            refine Eq.trans ?_ (liftM_attach_bind (impl mp) _ ?hf
              (fun v => simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
                (runRestrictedSixCaps n_ki
                  (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (mx v))
                  caps'))).symm
            case hf => intro _; rfl
            have hA : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mp))) =
                (liftM (impl mp) :
                  OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) _) := by
              rcases mp with p | p <;> exact simulateQ_restrictAnsAt_liftM ansK _
            rw [hA]
            exact bind_congr fun v => ih v caps'
      · change simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (match stepSixCaps n_ki caps (.inr kq) with
             | none => pure none
             | some caps' =>
                 simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inr kq)) >>=
                   fun a => fb3aRunPhaseCapMP n_ki MP (mx a) caps') = _
        have hR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inr (.inr kq))) >>= mx) =
            ((OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (.inr (.inr kq)) :
              OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _) >>= fun ans =>
              simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB) (mx ans.1)) := by
          simp [restrictAnsAt]; rfl
        rw [hR, runRestrictedSixCaps_query_inr]
        cases stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) n_ki caps (.inr kq) with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, simulateQ_HasQuery_query,
              simMPrimAdv, fb3aSimMPrimShort, restrictAnsAt,
              OracleQuery.input_query, OracleQuery.cont_query, id_map, bind_map_left]
            exact bind_congr fun ans => ih ans.1 caps'

theorem fb3aSupport_runPhaseCapMP_subset {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (MP : ModelPrimBundle ℓ Pt) (ansK : KeyIndQuery S → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) (caps : SixCaps)
    {x : α} {caps' : SixCaps}
    (h : some (x, caps') ∈
      support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aRunPhaseCapMP n_ki MP oa caps))) :
    x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa)) := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure a =>
      simp only [fb3aRunPhaseCapMP, OracleComp.construct_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact h.1
  | query_bind t mx ih =>
      rcases t with u | q
      · change some (x, caps') ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            ((OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u) : _) >>=
              fun v => fb3aRunPhaseCapMP n_ki MP (mx v) caps)) at h
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
          simulateQ_bind, simulateQ_query, restrictAnsAt, simMPrimAdv,
          mem_support_bind_iff] at h ⊢
        obtain ⟨v, hv, hrest⟩ := h
        exact ⟨v, hv, ih v caps hrest⟩
      · change some (x, caps') ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (match stepSixCaps n_ki caps q with
             | none => pure none
             | some c1 => simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr q) >>=
                 fun a => fb3aRunPhaseCapMP n_ki MP (mx a) c1)) at h
        cases hSt : stepSixCaps n_ki caps q with
        | none => rw [hSt] at h; simp at h
        | some c1 =>
            rw [hSt] at h
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
              simulateQ_bind, simulateQ_query, mem_support_bind_iff] at h ⊢
            obtain ⟨a, ha, hrest⟩ := h
            exact ⟨a, ha, ih a c1 hrest⟩

theorem fb3aSupport_runRestrictedSixCaps_fst {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (n_ki : ℕ) {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ} {α : Type}
    (X : OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α)
    (caps : SixCaps) {x : α} {caps' : SixCaps}
    (h : some (x, caps') ∈ support (runRestrictedSixCaps n_ki X caps)) :
    x ∈ support X := by
  induction X using OracleComp.inductionOn generalizing caps with
  | pure a =>
      simp only [runRestrictedSixCaps_pure, support_pure, Set.mem_singleton_iff,
        Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact h.1
  | query_bind t mx ih =>
      rcases t with u | q
      · rw [runRestrictedSixCaps_query_inl, mem_support_bind_iff] at h
        obtain ⟨v, hv, hr⟩ := h
        rw [mem_support_bind_iff]
        exact ⟨v, hv, ih v caps hr⟩
      · rw [runRestrictedSixCaps_query_inr] at h
        cases hSt : stepSixCaps n_ki caps q with
        | none => rw [hSt] at h; simp at h
        | some c1 =>
            rw [hSt, mem_support_bind_iff] at h
            obtain ⟨ans, hans, hr⟩ := h
            rw [mem_support_bind_iff]
            exact ⟨ans, hans, ih ans c1 hr⟩

theorem fb3aNone_not_mem_support_ramExec_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansB memOK post fuel c →
      none ∉ support (simulateQ (restrictAnsAt (spec := spec) ansB)
        (ramExec (spec := spec) w p maxTime c))
  | 0, _, h => False.elim h
  | fuel + 1, c, hH => by
      have hNoFault := hH.2.2.2.2.2 .fault
      have hLt : c.time < maxTime := by
        by_contra hGe
        have hF := Computational.Proofs.WordRAM.Link.NativeRelocCap.ramStepWithin_eq_fault_of_le
          (spec := spec) (w := w) (M := RAMMacros.none) (p := p) (Nat.le_of_not_lt hGe)
        exact hNoFault (by rw [hF]; simp [supportAnsAt])
      rw [ramExec_step w p maxTime c hLt, simulateQ_bind, mem_support_bind_iff]
      rintro ⟨st, hst, hRest⟩
      cases st with
      | fault => exact hNoFault hst
      | halt _ _ => simp at hRest
      | next c' => exact fb3aNone_not_mem_support_ramExec_of_halts (hH.2.2.2.2.2 (.next c') hst) hRest

theorem fb3aSimulateQ_evalRAMPhase_eq_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t_act t_decl Q S : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀)
    (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt spec w p t_act Q S ansB memOK post fuel c₀) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
      (evalRAMPhase (spec := spec) w RAMMacros.none p t_decl snap bs) =
    (fun o : Option (List Bool × RAMCfg r) =>
      match o with
      | some (out, c) => (out, ⟨c.data, c.touched⟩)
      | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p t_act c₀) := by
  have hc0t : c₀.time = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; rfl
  unfold evalRAMPhase ramRunPhase
  rw [hLoad]
  dsimp only
  have hEx : ramRunWithin (spec := spec) w RAMMacros.none p t_decl t_decl c₀ =
      ramExec (spec := spec) w p t_decl c₀ := by
    unfold ramExec; rw [hc0t, Nat.sub_zero]
  rw [hEx, simulateQ_bind, ← simulateQ_ramExec_eq_of_halts_le hLe hH, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o _ => ?_
  cases o <;> simp

theorem fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n_ki : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {r w t_act t_decl Q S_mem : ℕ} {p_R : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r} {fuel : ℕ}
    (hLoad : ramLoad w snap bs = some c₀)
    (hLe : t_act ≤ t_decl)
    (hH : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_R t_act Q S_mem
      (ansBudgetSum (mprimAnsBudget ℓ) ansK) memOK post fuel c₀)
    (caps : SixCaps)
    {G : (List Bool × RAMSnapshot r) × SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool} :
    (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (fb3aRunPhaseCapMP n_ki MP
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p_R t_decl snap bs)
        caps) >>= fun o =>
      match o with
      | none => pure false
      | some p => G p) =
    (simulateQ (fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK)
      (runRestrictedSixCaps n_ki
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) ansK))
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p_R t_act c₀))
        caps) >>= fun o =>
      match o with
      | none => pure false
      | some (some (out_R, c_end), caps_ex) => G ((out_R, ⟨c_end.data, c_end.touched⟩), caps_ex)
      | some (none, _) => pure false) := by
  rw [fb3aSimulateQ_restrictAnsAt_runPhaseCapMP n_ki hPt MP hP hSpqr ansK _ caps,
    fb3aSimulateQ_evalRAMPhase_eq_ramExec hLoad hLe hH, runRestrictedSixCaps_map,
    simulateQ_map, bind_map_left]
  have hNoNone := fb3aNone_not_mem_support_ramExec_of_halts hH
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  cases o with
  | none => rfl
  | some p =>
      rcases p with ⟨o_exec, caps_ex⟩
      cases o_exec with
      | some oc => rfl
      | none =>
          exfalso
          have hSub := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset
            _ _ ho
          exact hNoNone (fb3aSupport_runRestrictedSixCaps_fst n_ki _ caps hSub)

theorem kindLoopWithin_finish_spec {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO S_R fuel c0 c1 T_rem c_rem W_rem : ℕ} {R : OracleRAMTransducer}
    {snap : RAMSnapshot R.r}
    (h : KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap)
    (b_out : Bool) :
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    ∃ tF cF wF : ℕ,
      tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
      MainSecurity.RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal
        (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True)
        snap (BitCodec.encode b_out) ∧
      MainSecurity.RAMPhaseCanonQueriesWhere W_chal w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out) := by
  cases fuel with
  | zero => exact h b_out
  | succ _ => exact h.1 b_out

/-- Live Bank-2 observational state between `R₁`'s `BhGA` queries:
`(snap2, caps, fuel_bh, c0, c1)`. -/
abbrev FB3AObsLive (P : FB3AParams) : Type :=
  RAMSnapshot P.R₂.r × SixCaps × ℕ × ℕ × ℕ

/-- `Option (FB3AObsLive P)` (`none` = absorbing abort state returning `bhDfltWF` and `false`). -/
abbrev FB3AObsState (P : FB3AParams) : Type := Option (FB3AObsLive P)

/-- Observational Bank-2 `R₂.initP` step matching `P.prog` after `bootSeg`. -/
@[expose] def fb3aObsInitComp {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    OracleComp (unifSpec + keyIndSpec S) (FB3AObsState P) :=
  fb3aRunPhaseCapMP P.n_ki MP
    (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
      P.R₂.initP P.R₂.tInit (RAMSnapshot.empty P.R₂.r) (BitCodec.encode ()))
    (P.c_R2_cap, P.q_ro_cap, P.q_send_cap, P.q_recv_cap, P.q_on_cap, P.q_tot_cap) >>= fun o =>
  match o with
  | none => pure none
  | some ((_, snap₀), caps₁) =>
      pure (some (snap₀, caps₁, P.qTot_bh_cap, P.cnt0_cap, P.cnt1_cap))

/-- Observational Bank-2 `R₂.handleP` handler matching `r1GameQSeg → r2HandleSeg → r1GameRetSeg`
(including Catch-C early-abort on `out_R = []` or `min P.nAns1 (2 ^ P.w - 1) < out_R.length`). -/
@[expose] def fb3aObsHandleImpl {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    QueryImpl (BhGA S ℓ) (StateT (FB3AObsState P) (OracleComp (unifSpec + keyIndSpec S))) :=
  fun gq => StateT.mk fun st =>
    match st with
    | none => pure (bhDfltWF S ℓ gq, none)
    | some (snap, caps, fuel_bh, c0, c1) =>
        if (BitCodec.encode gq).length ≤ P.nIO then
          match stepBhCounts fuel_bh c0 c1 gq with
          | none => pure (bhDfltWF S ℓ gq, none)
          | some (fuel', c0', c1') =>
              fb3aRunPhaseCapMP P.n_ki MP
                (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
                  P.R₂.handleP
                  (stepFuel P.w P.R₂.tStep P.R₂.tStepK (bhGame S ℓ) gq)
                  snap (BitCodec.encode gq))
                caps >>= fun o =>
              match o with
              | none => pure (bhDfltWF S ℓ gq, none)
              | some ((out_R, snap'), caps') =>
                  if out_R = [] ∨ min P.nAns1 (2 ^ P.w - 1) < out_R.length then
                    pure (bhDfltWF S ℓ gq, none)
                  else
                    pure ((bhGame S ℓ).decR gq out_R, some (snap', caps', fuel', c0', c1'))
        else
          pure (bhDfltWF S ℓ gq, none)

/-- Observational Bank-2 `R₂.finishP` step matching `r1HaltSeg → r2FinSeg → finalHaltSeg`. -/
@[expose] def fb3aObsFinComp {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (S : Setup) (MP : ModelPrimBundle ℓ Pt) :
    Bool × FB3AObsState P → OracleComp (unifSpec + keyIndSpec S) Bool
  | (_, none) => pure false
  | (b_out, some (snap, caps, _, _, _)) =>
      fb3aRunPhaseCapMP P.n_ki MP
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none
          P.R₂.finishP P.R₂.tFin snap (BitCodec.encode b_out))
        caps >>= fun o =>
      match o with
      | none => pure false
      | some ((out_R, _), _) => pure (decodeOrDefault false out_R)

end SimHelpers

/-! ## §2. Bank-2 `R₂` Phase Simulation (`FB3AR2Rel`, `fb3aR2_step`, `fb3aR2Phase_safe`, `fb3aR2Phase_deq`) -/

local macro "fb3aR2_reg_val" : tactic =>
  `(tactic| (
    simp only [FB3AParams.regs, sysReg, fR, fA, regZero, regOne, regW, regBank, regBankSz,
      regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
      regCur, regSrcB, regStage, regPaused, regHubCaller, regAdvSaveOut, regAdvSaveRet,
      regAdvSaveQLen, sBank, sFuel1, sSaveOut, sSaveRet, sSaveQLen, sSavePh, sBit,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, fb3aJ0, fb3aJ1, embStage, rChain, hrChain, linkRegs,
      writtenRegs, instrWrittenRegs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true, Fin.val_mk, List.append_nil,
      List.cons_append, List.nil_append]
    try omega))

section R2PhaseSim

/-- Lockstep state relation for Bank-2 `R₂` (`relocR2Unit`) inside `FB3AParams.prog`. -/
@[expose] def FB3AR2Rel (P : FB3AParams) (caps : SixCaps)
    (c_R : RAMCfg P.R₂.r) (c_L : RAMCfg P.regs) : Prop :=
  FB3ASysInv P c_L.data ∧
  RAMDataFits P.w c_L.data ∧
  c_L.data.regs regBank = 2 * bankSz P.w ∧
  c_L.data.regs fbCapR2Mp = caps.1 ∧
  c_L.data.regs fbCapRo = caps.2.1 ∧
  c_L.data.regs fbCapSend = caps.2.2.1 ∧
  c_L.data.regs fbCapRecv = caps.2.2.2.1 ∧
  c_L.data.regs fbCapOn = caps.2.2.2.2.1 ∧
  c_L.data.regs fbCapTot = caps.2.2.2.2.2 ∧
  (∀ i : Fin P.R₂.r, c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = c_R.data.regs i) ∧
  (∀ addr < bankSz P.w, c_L.data.mem (2 * bankSz P.w + addr) = c_R.data.mem addr)

/-- Registers completely untouched by Bank-2 `relocR2Unit` + `kiCapHubSeg` (all `A` regs,
all `R₁` regs, `A`/`R₁` save slots, `R₁` MPrim cap, and `BhGA` kind counters). -/
@[expose] def IsR2PreservedReg (P : FB3AParams) (rg : Fin P.regs) : Prop :=
  rg = regAdvSaveOut ∨ rg = regAdvSaveRet ∨ rg = regAdvSaveQLen ∨
  rg = sFuel1 fb3aJ0 ∨ rg = sSaveOut fb3aJ0 ∨ rg = sSaveRet fb3aJ0 ∨
  rg = sSaveQLen fb3aJ0 ∨ rg = sSavePh fb3aJ0 ∨ rg = sBit fb3aJ0 ∨
  rg = fbCapR1Mp ∨ rg = fbBhTot ∨ rg = fbKindCnt0 ∨ rg = fbKindCnt1 ∨
  (∃ j : Fin P.R₁.r, rg = fR (embStage fb3aJ0 P.hr₁ j)) ∨
  (∃ j : Fin P.r_A, rg = fA j)

private theorem r2_ne_of_val {r : ℕ} {a b : Fin r} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem r2_not_mem_of_val {r : ℕ} {a : Fin r} {l : List (Fin r)}
    (h : a.val ∉ l.map Fin.val) : a ∉ l :=
  fun hm => h (List.mem_map.mpr ⟨a, hm, rfl⟩)

private theorem isR2PreservedReg_ne_of_val (P : FB3AParams) {rg x : Fin P.regs}
    (hP : IsR2PreservedReg P rg)
    (hx : x.val < 23 ∨ (64 ≤ x.val ∧ x.val ≤ 69) ∨ (406 ≤ x.val ∧ x.val < 406 + P.R₂.r)) :
    rg ≠ x := by
  intro heq; subst heq
  have hhr2 := P.hr₂; have hhr1 := P.hr₁
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨j, rfl⟩ | ⟨j, rfl⟩
  all_goals
    (try (have := j.isLt))
    simp only [regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen, sFuel1, sSaveOut, sSaveRet,
      sSaveQLen, sSavePh, sBit, fbCapR1Mp, fbBhTot, fbKindCnt0, fbKindCnt1, embStage,
      fb3aJ0, rChain, fR, fA, Fin.val_mk] at hx
    omega

private theorem isR2PreservedReg_ne_low (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR2PreservedReg P rg) (x : Fin P.regs) (hx : x.val < 23) : rg ≠ x :=
  isR2PreservedReg_ne_of_val P hP (Or.inl hx)

private theorem isR2PreservedReg_ne_embR2 (P : FB3AParams) {rg : Fin P.regs}
    (hP : IsR2PreservedReg P rg) (d : Fin P.R₂.r) : rg ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  isR2PreservedReg_ne_of_val P hP (Or.inr (Or.inr ⟨by fb3aR2_reg_val, by have := d.isLt; fb3aR2_reg_val⟩))

theorem isR2PreservedReg_disj (P : FB3AParams) {rg : Fin P.regs}
    (h : IsR2PreservedReg P rg) :
    rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ rg ≠ regTmp3 ∧ rg ≠ regCur ∧ rg ≠ regSrcB ∧
    rg ≠ regAPtr ∧ rg ≠ regALen ∧ rg ≠ regAOut ∧ rg ≠ regRetIdx ∧
    rg ≠ regOutPtr ∧ rg ≠ regOutLen ∧ rg ≠ regHubCaller hrChain ∧
    rg ≠ fbCapR2Mp ∧ rg ≠ fbCapRo ∧ rg ≠ fbCapSend ∧ rg ≠ fbCapRecv ∧
    rg ≠ fbCapOn ∧ rg ≠ fbCapTot ∧
    (∀ i : Fin P.R₂.r, rg ≠ fR (embStage fb3aJ1 P.hr₂ i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i => isR2PreservedReg_ne_embR2 P h i⟩
  all_goals
    exact isR2PreservedReg_ne_of_val P h (by fb3aR2_reg_val)

private theorem embR2_ne_of_val (P : FB3AParams) {x : Fin P.regs} (hx : x.val < 406) (d : Fin P.R₂.r) :
    x ≠ fR (embStage fb3aJ1 P.hr₂ d) :=
  r2_ne_of_val (by fb3aR2_reg_val)

/-- Rebuild `FB3AR2Rel` from a register frame outside a low-index scratch list `W` (all `< 406`). -/
private theorem FB3AR2Rel.of_frame {P : FB3AParams} {caps : SixCaps}
    {c_R c_R' : RAMCfg P.R₂.r} {c_L c_L' : RAMCfg P.regs}
    (hRel : FB3AR2Rel P caps c_R c_L)
    (W : List (Fin P.regs))
    (hFr : ∀ rg : Fin P.regs, rg ∉ W → c_L'.data.regs rg = c_L.data.regs rg)
    (hDisj : ∀ r ∈ W, r.val ∉ ([0, 1, 2, 3, 4, 46, 62, 64, 65, 66, 67, 68, 69] : List ℕ) ∧ r.val < 406)
    (hFits' : RAMDataFits P.w c_L'.data)
    (hR' : ∀ i : Fin P.R₂.r, c_R'.data.regs i = c_R.data.regs i)
    (hMem' : ∀ u < bankSz P.w, c_L'.data.mem (2 * bankSz P.w + u) = c_R'.data.mem u) :
    FB3AR2Rel P caps c_R' c_L' := by
  have hKeep : ∀ rg : Fin P.regs,
      (rg.val ∈ ([0, 1, 2, 3, 4, 46, 62, 64, 65, 66, 67, 68, 69] : List ℕ) ∨ 406 ≤ rg.val) →
      c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg =>
    hFr rg fun hmem => by
      have ⟨h1, h2⟩ := hDisj rg hmem
      rcases hrg with h | h; exact h1 h; omega
  exact ⟨hRel.1.of_eq
      (hKeep regZero (Or.inl (by fb3aR2_reg_val))) (hKeep regOne (Or.inl (by fb3aR2_reg_val)))
      (hKeep regW (Or.inl (by fb3aR2_reg_val))) (hKeep regBankSz (Or.inl (by fb3aR2_reg_val)))
      (hKeep (sBank fb3aJ0) (Or.inl (by fb3aR2_reg_val))) (hKeep fbMaxKiLen (Or.inl (by fb3aR2_reg_val))),
    hFits', (hKeep regBank (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.1,
    (hKeep fbCapR2Mp (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.1,
    (hKeep fbCapRo (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.2.1,
    (hKeep fbCapSend (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.1,
    (hKeep fbCapRecv (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.1,
    (hKeep fbCapOn (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep fbCapTot (Or.inl (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1,
    fun i => (hKeep _ (Or.inr (by fb3aR2_reg_val))).trans ((hRel.2.2.2.2.2.2.2.2.2.1 i).trans (hR' i).symm),
    hMem'⟩

private theorem fb3aR2_ramDataFits_query_after {r w : ℕ} {d : RAMData r}
    (hFits : RAMDataFits w d) (outLen : Fin r) (outAddr : ℕ) (bits : List Bool)
    (hF1 : Fits w bits.length) :
    RAMDataFits w ⟨Function.update d.regs outLen bits.length, writeWords d.mem outAddr (packBits w bits)⟩ :=
  ⟨fun rg => by
    dsimp only; by_cases h : rg = outLen
    · subst h; rw [Function.update_self]; exact hF1
    · rw [Function.update_of_ne h]; exact hFits.1 rg,
   fun addr => by
    dsimp only
    by_cases hIn : outAddr ≤ addr ∧ addr < outAddr + (packBits w bits).length
    · have hGet := Computational.Proofs.WordRAM.Link.NativePhaseReloc.writeWords_in
        d.mem outAddr (packBits w bits) (addr - outAddr) (by omega)
      rw [show outAddr + (addr - outAddr) = addr by omega] at hGet
      rw [hGet]; exact packBits_mem_lt bits (List.getElem_mem _)
    · rw [writeWords_out _ _ _ _ (by omega)]; exact hFits.2 addr⟩

theorem FB3AR2Rel.set_embR2 {P : FB3AParams} {caps : SixCaps}
    {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs}
    (hRel : FB3AR2Rel P caps c_R c_L)
    (d : Fin P.R₂.r) {v : ℕ} (hv : Fits P.w v)
    (c_R' : RAMCfg P.R₂.r) (c_L' : RAMCfg P.regs)
    (hdR : c_R'.data = c_R.data.set d v)
    (hdL : c_L'.data = c_L.data.set (fR (embStage fb3aJ1 P.hr₂ d)) v) :
    FB3AR2Rel P caps c_R' c_L' := by
  have hKeep : ∀ rg : Fin P.regs, rg.val < 406 → c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    rw [hdL]; simp [RAMData.set, Function.update_of_ne (embR2_ne_of_val P hrg d)]
  refine ⟨hRel.1.of_eq (hKeep _ (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val))
      (hKeep _ (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val))
      (hKeep _ (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val)),
    ⟨fun rg => by
      rw [hdL]; dsimp only [RAMData.set]
      by_cases h : rg = fR (embStage fb3aJ1 P.hr₂ d)
      · subst h; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne h]; exact hRel.2.1.1 rg,
     by rw [hdL]; exact hRel.2.1.2⟩,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
    (hKeep _ (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1,
    fun i => by
      rw [hdL, hdR]; dsimp only [RAMData.set]
      by_cases hEq : i = d
      · subst hEq; simp
      · rw [Function.update_of_ne (fun h => hEq (embStage_injective fb3aJ1 P.hr₂ (fR_injective h))),
            Function.update_of_ne hEq]; exact hRel.2.2.2.2.2.2.2.2.2.1 i,
    fun addr haddr => by rw [hdL, hdR]; exact hRel.2.2.2.2.2.2.2.2.2.2 addr haddr⟩

theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc₀ : ℕ) (rem : RAMProgram r), (advQuerySitesAux pc₀ rem).length ≤ rem.length
  | _, [] => le_rfl
  | pc₀, x :: xs => by
      have ih := advQuerySitesAux_length_le (pc₀ + 1) xs
      cases x <;> simp [advQuerySitesAux] <;> omega

/-- 5-way single-instruction lockstep outcome for Bank-2 `relocR2Unit`. -/
inductive FB3AR2StepOutcome {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (p_R : RAMProgram P.R₂.r) (basePC exitPC : ℕ)
    (maxTime_R Q_R S_R maxTime_L : ℕ)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (post_R : List Bool → RAMSnapshot P.R₂.r → Prop)
    (fuel c_mp w_mp : ℕ) (caps : SixCaps)
    (c_R : RAMCfg P.R₂.r) (c_L : RAMCfg P.regs) : Prop where
  | detNext (c_R' : RAMCfg P.R₂.r) (c_L' : RAMCfg P.regs)
      (hHalts' : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R')
      (hCanon' : ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        p_R maxTime_R ansB fuel c_R')
      (hCnt' : ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp c_R')
      (hWds' : ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp c_R')
      (hFitsR' : RAMDataFits P.w c_R'.data)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R =
        ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_L')
      (hRel' : FB3AR2Rel P caps c_R' c_L')
      (hpcL' : c_L'.pc = basePC + relocR2Off p_R c_R'.pc)
      (hTimeStep : c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time))
      (hTimeR : c_R.time < c_R'.time ∧ c_R'.time ≤ maxTime_R)
      (hTouched : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w))
      (hMemOut : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
        c_L'.data.mem addr = c_L.data.mem addr)
      (hPres : ∀ rg, IsR2PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg)
  | randNext (d s : Fin P.R₂.r)
      (nextR : Fin (c_R.data.regs s + 1) → RAMCfg P.R₂.r)
      (nextL : Fin (c_R.data.regs s + 1) → RAMCfg P.regs)
      (hpL : P.prog[c_L.pc]? =
        some (.rand (fR (embStage fb3aJ1 P.hr₂ d)) (fR (embStage fb3aJ1 P.hr₂ s))))
      (hsEq : c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ s)) = c_R.data.regs s)
      (hFitS : c_R.data.regs s < 2 ^ P.w)
      (hTL1 : c_L.time + 1 ≤ maxTime_L)
      (hNextLDef : ∀ v, nextL v =
        ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ1 P.hr₂ d)) v.val,
         c_L.time + 1, c_L.queries, c_L.touched⟩)
      (hSimR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R) =
        (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl (c_R.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (Fin (c_R.data.regs s + 1))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R (nextR v)))
      (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl (c_R.data.regs s)) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (Fin (c_R.data.regs s + 1))) >>= fun v =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL v)))
      (hBr : ∀ v,
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel (nextR v) ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
          (fun _ qbs =>
            match qbs with
            | false :: _ => True
            | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
          p_R maxTime_R ansB fuel (nextR v) ∧
        ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp (nextR v) ∧
        ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp (nextR v) ∧
        RAMDataFits P.w (nextR v).data ∧
        FB3AR2Rel P caps (nextR v) (nextL v) ∧
        (nextL v).pc = basePC + relocR2Off p_R (nextR v).pc ∧
        (nextL v).time ≤ c_L.time + 2 * ((nextR v).time - c_R.time) ∧
        (c_R.time < (nextR v).time ∧ (nextR v).time ≤ maxTime_R) ∧
        (nextL v).touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) ∧
        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
          (nextL v).data.mem addr = c_L.data.mem addr) ∧
        (∀ rg, IsR2PreservedReg P rg → (nextL v).data.regs rg = c_L.data.regs rg))
  | haltExit (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
      (hExecR : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R =
        pure (some (out_R, c_R_end)))
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_exit)
      (hPost : post_R out_R ⟨c_R_end.data, c_R_end.touched⟩)
      (hFitsEnd : RAMDataFits P.w c_R_end.data)
      (hRelEnd : FB3AR2Rel P caps c_R_end c_exit)
      (hpcEx : c_exit.pc = exitPC)
      (hOutEq : unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
        (c_exit.data.regs regOutLen) = out_R)
      (hOutBounds : 2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
        c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w)
      (hTimeEx : c_exit.time ≤ c_L.time + 2 * (c_R_end.time - c_R.time) + 3)
      (hTimeR : c_R.time < c_R_end.time ∧ c_R_end.time ≤ maxTime_R)
      (hTouched : c_exit.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w))
      (hMemOut : ∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
        c_exit.data.mem addr = c_L.data.mem addr)
      (hPres : ∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg)
  | queryAbort (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (nextR : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a } → RAMCfg P.R₂.r)
      (c_ab : RAMCfg P.regs)
      (hStepNone : stepSixCaps P.n_ki caps q = none)
      (hSimR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R) =
        (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr q) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
              ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R (nextR ans)))
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_ab)
      (hpcAb : c_ab.pc = P.abortPC)
      (hSysAb : FB3ASysInv P c_ab.data)
      (hTcAb : c_ab.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w))
      (hTimeAb : c_ab.time ≤ c_L.time + 46)
  | queryStep (rPtr rLen rOut rOutLen : Fin P.regs)
      (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) (rem : List Bool) (caps' : SixCaps)
      (c_q : RAMCfg P.regs)
      (nextR : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a } → RAMCfg P.R₂.r)
      (c_after : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a } → RAMCfg P.regs)
      (nextL : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
        ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a } → RAMCfg P.regs)
      (hStepSome : stepSixCaps P.n_ki caps q = some caps')
      (hDNQ : DetNonQuery P.w P.prog maxTime_L c_L c_q)
      (hpQ : P.prog[c_q.pc]? = some (.query rPtr rLen rOut rOutLen))
      (hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs rLen)) ≤ maxTime_L)
      (hFitsInQ : Fits P.w (c_q.data.regs rPtr + wordsFor P.w (c_q.data.regs rLen)))
      (hDecQ : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
        (unpackWords P.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen)) =
          some (q, rem))
      (hqBufQ : match unpackWords P.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) with
        | false :: _ => True
        | _ => c_q.data.regs rLen ≤ P.n_ki + 1 ∧
            ∃ kq : KeyIndQuery S,
              unpackWords P.w c_q.data.mem (c_q.data.regs rPtr) (c_q.data.regs rLen) =
                true :: BitCodec.encode kq)
      (hHeadIff : ((unpackWords P.w c_q.data.mem (c_q.data.regs rPtr)
          (c_q.data.regs rLen)).head? = some false) ↔
        (q.isLeft = true))
      (hSimR : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R) =
        (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr q) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
              ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R (nextR ans)))
      (hSimL : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L) =
        (OracleSpec.query
          (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr q) :
          OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
            { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q //
              ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L (nextL ans)))
      (hBr : ∀ ans,
        let bits := BitCodec.encode (⟨q, ans.1⟩ :
          Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, (MPrimGA ℓ Pt + keyIndSpec S).Range q')
        let ws := packBits P.w bits
        let nw := wordsFor P.w (c_q.data.regs rLen)
        let c_mp' := if q.isLeft then c_mp - 1 else c_mp
        let w_mp' := if q.isLeft then w_mp - (nw + ws.length) else w_mp
        c_after ans =
          { pc := c_q.pc + 1
            data := ⟨Function.update c_q.data.regs rOutLen bits.length,
              writeWords c_q.data.mem (c_q.data.regs rOut) ws⟩
            time := c_q.time + 1 + nw + ws.length
            queries := c_q.queries + 1
            touched := c_q.touched ∪
              Finset.Ico (c_q.data.regs rPtr) (c_q.data.regs rPtr + nw) ∪
              Finset.Ico (c_q.data.regs rOut) (c_q.data.regs rOut + ws.length) } ∧
        Fits P.w bits.length ∧ Fits P.w (c_q.data.regs rOut + ws.length) ∧
        (c_after ans).time ≤ maxTime_L ∧
        DetNonQuery P.w P.prog maxTime_L (c_after ans) (nextL ans) ∧
        (if q.isLeft then
           1 ≤ c_mp ∧ nw + ws.length ≤ w_mp ∧ caps'.2.2.2.2.2 = caps.2.2.2.2.2 ∧
           (nextL ans).time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 12
         else
           1 ≤ caps.2.2.2.2.2 ∧ caps'.2.2.2.2.2 = caps.2.2.2.2.2 - 1 ∧
           (nextL ans).time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 140) ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
          (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel (nextR ans) ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
          (fun _ qbs =>
            match qbs with
            | false :: _ => True
            | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
          p_R maxTime_R ansB fuel (nextR ans) ∧
        ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp' (nextR ans) ∧
        ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp' (nextR ans) ∧
        RAMDataFits P.w (nextR ans).data ∧
        FB3AR2Rel P caps' (nextR ans) (nextL ans) ∧
        (nextL ans).pc = basePC + relocR2Off p_R (nextR ans).pc ∧
        (c_R.time < (nextR ans).time ∧ (nextR ans).time ≤ maxTime_R) ∧
        (nextL ans).touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) ∧
        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
          (nextL ans).data.mem addr = c_L.data.mem addr) ∧
        (∀ rg, IsR2PreservedReg P rg → (nextL ans).data.regs rg = c_L.data.regs rg))

set_option maxHeartbeats 1600000 in
/-- Single-instruction lockstep simulation for Bank-2 `relocR2Unit` (`r2InitSeg`, `r2HandleSeg`,
`r2FinSeg`), handling BOTH inline `MPrimGA` fast-path queries (`+12`) and shared `kiCapHubSeg`
`KeyIndQuery` queries (`+140`). -/
theorem fb3aR2_step {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC
      (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L : ℕ}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {fuel c_mp w_mp : ℕ} {caps : SixCaps}
    {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs}
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
      (fun s => ∀ a ∈ s, a < bankSz P.w) post_R (fuel + 1) c_R)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
      (fun _ qbs =>
        match qbs with
        | false :: _ => True
        | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
      p_R maxTime_R ansB (fuel + 1) c_R)
    (hCnt : ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB (fuel + 1) c_mp c_R)
    (hWds : ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB (fuel + 1) w_mp c_R)
    (hFitsR : RAMDataFits P.w c_R.data)
    (hRel : FB3AR2Rel P caps c_R c_L)
    (hpcL : c_L.pc = basePC + relocR2Off p_R c_R.pc)
    (hTimeL : c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤
      maxTime_L) :
    FB3AR2StepOutcome P p_R basePC exitPC maxTime_R Q_R S_R maxTime_L ansB post_R
      fuel c_mp w_mp caps c_R c_L := by
  let W := MPrimGA ℓ Pt + keyIndSpec S
  have hwLo := G.hw_lo
  have hPow := G.pow_eq
  have hBkGe := G.bank_ge_32
  have h2pow40 : 2 ^ 40 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by decide) (by omega)
  have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansB
      (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) :=
    hHalts.2.2.2.2.2 .fault
  have hpc_lt : c_R.pc < p_R.length := by
    by_contra hGe
    have hNone : p_R[c_R.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
    exact hNoFault (by simp [ramStepWithin, hNone, supportAnsAt])
  have hp_R : p_R[c_R.pc]? = some (p_R[c_R.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
  obtain ⟨hBodyP, hDispP0⟩ := ProgAt.split_append hProg
  have hDispP : ProgAt P.prog (relocR2DispPC basePC p_R) (relocR2Disp P.hr₂ basePC P.abortPC p_R) := by
    simpa only [relocR2Body_length, relocR2DispPC] using hDispP0
  have hSegL := relocR2Body_progAt_instr P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R
    hBodyP c_R.pc hpc_lt
  have hpc_next_lt : ∀ (c_R' : RAMCfg P.R₂.r),
      ramRunHaltsAt W P.w p_R maxTime_R Q_R S_R ansB (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R' →
      c_R'.pc < p_R.length := fun c_R' hH' => by
    cases fuel with
    | zero => exact False.elim hH'
    | succ _ =>
        by_contra hGe
        have hN : p_R[c_R'.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
        exact hH'.2.2.2.2.2 .fault (by simp [ramStepWithin, hN, supportAnsAt])
  have hDetStep1 : ∀ (ins : RAMInstr P.R₂.r),
      p_R[c_R.pc]'hpc_lt = ins →
      (∀ ptr len outR outLen, ins ≠ .query ptr len outR outLen) →
      ∀ (c_R' : RAMCfg P.R₂.r) (c_L' : RAMCfg P.regs),
      RAMStep.next c_R' ∈ supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) →
      ramExec (spec := W) P.w p_R maxTime_R c_R = ramExec (spec := W) P.w p_R maxTime_R c_R' →
      DetNonQuery P.w P.prog maxTime_L c_L c_L' →
      FB3AR2Rel P caps c_R' c_L' →
      c_L'.pc = basePC + relocR2Off p_R c_R'.pc →
      c_L'.time ≤ c_L.time + 2 * (c_R'.time - c_R.time) →
      c_R.time < c_R'.time ∧ c_R'.time ≤ maxTime_R →
      c_L'.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) →
      (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) →
      (∀ rg, IsR2PreservedReg P rg → c_L'.data.regs rg = c_L.data.regs rg) →
      FB3AR2StepOutcome P p_R basePC exitPC maxTime_R Q_R S_R maxTime_L ansB post_R fuel c_mp w_mp caps c_R c_L := by
    intro ins hEqI hNQ c_R' c_L' hMemR hExR dL hRel' hpc' ht' htR htc' hm' hpr'
    have hCnt' := hCnt (.next c_R') hMemR
    have hWds' := hWds (.next c_R') hMemR
    rw [hp_R, hEqI] at hCnt' hWds'
    cases ins with
    | query ptr len outR outLen => exact False.elim (hNQ ptr len outR outLen rfl)
    | _ =>
        exact .detNext c_R' c_L' (hHalts.2.2.2.2.2 (.next c_R') hMemR) (hCanon.2 (.next c_R') hMemR)
          hCnt' hWds' ((ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemR)).1 c_R' rfl)
          hExR dL hRel' hpc' ht' htR htc' hm' hpr'
  have hStepT1 : (∀ ptr len outR outLen, p_R[c_R.pc]'hpc_lt ≠ .query ptr len outR outLen) →
      (∀ ptr len, p_R[c_R.pc]'hpc_lt ≠ .halt ptr len) →
      (∀ id ptr len outR outLen, p_R[c_R.pc]'hpc_lt ≠ .«macro» id ptr len outR outLen) →
      c_R.time + 1 ≤ maxTime_R := fun h1 h2 h3 => by
    by_contra hnt
    have hPre : ramInstrPreCost P.w RAMMacros.none (p_R[c_R.pc]'hpc_lt) c_R.data.regs = 1 := by
      cases hJ : p_R[c_R.pc]'hpc_lt with
      | query a b c d => exact False.elim (h1 a b c d hJ)
      | halt a b => exact False.elim (h2 a b hJ)
      | «macro» a b c d e => exact False.elim (h3 a b c d e hJ)
      | _ => rfl
    exact hNoFault (by simp [ramStepWithin, hp_R, hPre, hnt, supportAnsAt])
  by_cases hDet : isDetRAMInstr (p_R[c_R.pc]'hpc_lt) = true
  · let regOf : Fin P.R₂.r → Fin P.regs := fun i => fR (embStage fb3aJ1 P.hr₂ i)
    have hCode : ProgAt P.prog c_L.pc (relocDetCode regOf (some (regTmp1, regBank)) p_R.length basePC
        P.abortPC (relocR2Off p_R) (p_R[c_R.pc]'hpc_lt)) := by
      rw [hpcL]
      cases hI : p_R[c_R.pc]'hpc_lt with
      | branch cnd _ => cases cnd <;> simpa [hI, relocDetCode, relocR2Instr, relocR2Target, mapCond, regOf] using hSegL
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
          simpa [hI, relocDetCode, relocR2Instr, relocR2Target, regOf] using hSegL
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hOffSucc : relocR2Off p_R (c_R.pc + 1) = relocR2Off p_R c_R.pc +
        (relocDetCode regOf (some (regTmp1, regBank)) p_R.length basePC P.abortPC (relocR2Off p_R) (p_R[c_R.pc]'hpc_lt)).length := by
      rw [relocR2Off_succ_of_lt p_R hpc_lt]
      cases hI : p_R[c_R.pc]'hpc_lt with
      | branch cnd _ => cases cnd <;> rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ => rfl
      | rand _ _ | query _ _ _ _ | halt _ _ | «macro» _ _ _ _ _ => simp [hI, isDetRAMInstr] at hDet
    have hLenLe : (relocDetCode regOf (some (regTmp1, regBank)) p_R.length basePC P.abortPC (relocR2Off p_R) (p_R[c_R.pc]'hpc_lt)).length ≤ 2 :=
      relocDetCode_length_le regOf (some (regTmp1, regBank)) p_R.length basePC P.abortPC (relocR2Off p_R) _ hDet
    have hNotQ : ∀ a b c d, p_R[c_R.pc]'hpc_lt ≠ .query a b c d := fun a b c d h => by rw [h] at hDet; cases hDet
    obtain ⟨c_R', c_L', hSW, dR, dL, hpc', htL', htR', htRLe, _, hRegs', hFr', hMem', hMemOut', hTc'⟩ :=
      relocDetStep_dnq (G := W) (w := P.w) (maxTime_L := maxTime_L) (bankBase := 2 * bankSz P.w) (bankSize := bankSz P.w)
        regOf (fun _ _ h => embStage_injective fb3aJ1 P.hr₂ (fR_injective h))
        (some (regTmp1, regBank)) (relocR2Off p_R) hp_R hDet hCode hpcL hOffSucc
        hRel.2.2.2.2.2.2.2.2.2.1 hRel.2.2.2.2.2.2.2.2.2.2
        (fun _ h => by cases h; exact hRel.2.2.1)
        (fun _ i h => by cases h; exact (embR2_ne_of_val P (x := regTmp1) (by fb3aR2_reg_val) i).symm)
        (by simp) (by omega) (by omega)
        (fun h => hNoFault (by rw [h]; simp [supportAnsAt]))
        (fun c' hSt => by
          have hH' := hHalts.2.2.2.2.2 (.next c') (by rw [hSt]; simp [supportAnsAt])
          cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1)
        (fun c' hSt => hpc_next_lt c' (hHalts.2.2.2.2.2 (.next c') (by rw [hSt]; simp [supportAnsAt])))
    have hKeep : ∀ rg : Fin P.regs, rg.val < 406 → rg.val ≠ 16 → c_L'.data.regs rg = c_L.data.regs rg :=
      fun rg hLo hNe16 => hFr' rg (fun i => embR2_ne_of_val P hLo i) (fun _ h => by cases h; exact r2_ne_of_val (by fb3aR2_reg_val))
    have hRel' : FB3AR2Rel P caps c_R' c_L' :=
      ⟨hRel.1.of_eq (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val))
        (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val))
        (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)),
       dL.preserves_ramDataFits hRel.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.1,
       (hKeep _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1,
       hRegs', hMem'⟩
    exact hDetStep1 _ rfl hNotQ c_R' c_L' (by rw [hSW]; simp [supportAnsAt]) dR.ramExec_eq dL hRel' hpc'
      (by omega) ⟨by omega, htRLe⟩ (by simpa [show 2 * bankSz P.w + bankSz P.w = 3 * bankSz P.w by omega] using hTc')
      (fun a ha => hMemOut' a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      (fun rg hP => hFr' rg (fun i => isR2PreservedReg_ne_embR2 P hP i)
        (fun _ h => by cases h; exact isR2PreservedReg_ne_low P hP regTmp1 (by fb3aR2_reg_val)))
  cases hI : p_R[c_R.pc]'hpc_lt with
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp [hI, isDetRAMInstr] at hDet
  | rand d s =>
      have htR := hStepT1 (by simp [hI]) (by simp [hI]) (by simp [hI]); rw [hI] at hp_R hSegL
      have hpL0 : P.prog[c_L.pc]? = some (.rand (fR (embStage fb3aJ1 P.hr₂ d)) (fR (embStage fb3aJ1 P.hr₂ s))) := by
        rw [hpcL]; simpa [relocR2Instr] using hSegL 0 (by simp [relocR2InstrLen])
      let nextR : Fin (c_R.data.regs s + 1) → RAMCfg P.R₂.r := fun v => ⟨c_R.pc + 1, c_R.data.set d v.val, c_R.time + 1, c_R.queries, c_R.touched⟩
      let nextL : Fin (c_R.data.regs s + 1) → RAMCfg P.regs := fun v => ⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ1 P.hr₂ d)) v.val, c_L.time + 1, c_L.queries, c_L.touched⟩
      refine .randNext d s nextR nextL hpL0 (hRel.2.2.2.2.2.2.2.2.2.1 s) (hFitsR.1 s) (by omega) (fun _ => rfl)
        (simulateQ_ramExec_rand' P.w maxTime_R c_R hp_R rfl htR (hFitsR.1 s))
        (simulateQ_ramExec_rand' P.w maxTime_L c_L hpL0 (hRel.2.2.2.2.2.2.2.2.2.1 s) (by omega) (hFitsR.1 s)) fun v => ?_
      have hFv : Fits P.w v.val := by unfold Fits; have := v.isLt; have := hFitsR.1 s; omega
      have hMemV : RAMStep.next (nextR v) ∈ supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) := by
        unfold ramStepWithin ramStep; simp only [hp_R, ramInstrPreCost, htR, ↓reduceIte, bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff]
        exact ⟨v, by simp [restrictAnsAt], by simp [hFv, htR, nextR]⟩
      have hCnt' := hCnt (.next (nextR v)) hMemV; simp only [hp_R] at hCnt'
      have hWds' := hWds (.next (nextR v)) hMemV; simp only [hp_R] at hWds'
      exact ⟨hHalts.2.2.2.2.2 (.next (nextR v)) hMemV, hCanon.2 (.next (nextR v)) hMemV, hCnt', hWds',
        (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemV)).1 (nextR v) rfl,
        hRel.set_embR2 d hFv (nextR v) (nextL v) rfl rfl,
        by dsimp [nextL, nextR]; rw [hpcL, relocR2Off_succ_of_lt p_R hpc_lt, hI]; rfl,
        by dsimp [nextL, nextR]; omega, ⟨by dsimp [nextR]; omega, htR⟩, Finset.subset_union_left, fun _ _ => rfl,
        fun rg hP => by simp [nextL, RAMData.set, Function.update_of_ne (isR2PreservedReg_ne_embR2 P hP d)]⟩
  | «macro» _ _ _ _ _ =>
      rw [hI] at hp_R; exact False.elim (hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, RAMMacros.none, supportAnsAt]))
  | halt ptr len =>
      rw [hI] at hp_R hSegL
      let nw := wordsFor P.w (c_R.data.regs len)
      have htR : c_R.time + (1 + nw) ≤ maxTime_R := by by_contra hnt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hnt, supportAnsAt, nw])
      have hFitsH : Fits P.w (c_R.data.regs ptr + nw) := by by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, hnf, supportAnsAt, nw])
      let out_R := unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)
      let c_R_end : RAMCfg P.R₂.r := { c_R with time := c_R.time + 1 + nw, touched := c_R.touched ∪ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw) }
      have hMemH : RAMStep.halt out_R c_R_end ∈ supportAnsAt (spec := W) ansB (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) := by
        have htR' : c_R.time + 1 + nw ≤ maxTime_R := by omega
        simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, htR, htR', hFitsH, supportAnsAt, out_R, c_R_end, nw]
      have hEndR := hHalts.2.2.2.2.2 (.halt out_R c_R_end) hMemH
      have hRangeH : ∀ x ∈ Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + nw), x < bankSz P.w := fun x hx => hEndR.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSz P.w := fun hpos =>
        hRangeH (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by
          have : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          omega⟩)
      obtain ⟨c_exit, dEx, hpcEx, hmemEx, _, htcEx, htEx, hOPEx, hOLEx, hFrEx⟩ :=
        relocHaltCode_det P G (maxTime := maxTime_L) (by simpa [relocR2Instr] using hSegL)
          c_L hpcL (by omega) hRel.1 hRel.2.2.1 (by rw [hRel.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.1 ptr]; exact hPtrLt)
      rw [hRel.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.1 ptr] at hOPEx
      rw [hRel.2.2.2.2.2.2.2.2.2.1 len] at hOLEx
      have hOutBounds : 2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧ c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w := by
        rw [hOPEx, hOLEx]
        by_cases hl0 : c_R.data.regs len = 0
        · simp [hl0, wordsFor_zero]; omega
        · have hposNw : 1 ≤ nw := by dsimp [nw]; simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          have hEndLt := hRangeH (c_R.data.regs ptr + nw - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          simp only [hl0, ↓reduceIte]; dsimp [nw] at hEndLt; omega
      exact .haltExit out_R c_R_end c_exit
        (ramExec_det_halt hp_R htR (by unfold ramStep; simp [hp_R, hFitsH, out_R, c_R_end, nw]) (by dsimp [c_R_end]; omega))
        dEx hEndR.2.2.2.2 hFitsR
        (hRel.of_frame [regOutPtr, regOutLen] (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrEx rg h.1 h.2)
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (constructor <;> fb3aR2_reg_val))
          (dEx.preserves_ramDataFits hRel.2.1) (fun _ => rfl) (by rw [hmemEx]; exact hRel.2.2.2.2.2.2.2.2.2.2))
        hpcEx (by rw [hmemEx, hOPEx, hOLEx]; exact unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2 hRangeH)
        hOutBounds (by dsimp [c_R_end]; omega) ⟨by dsimp [c_R_end]; omega, by dsimp [c_R_end]; omega⟩
        (by rw [htcEx]; exact Finset.subset_union_left) (fun _ _ => by rw [hmemEx])
        (fun rg hP => hFrEx rg (isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val)) (isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val)))
  | query ptr len outR outLen =>
      rw [hI] at hp_R hSegL
      let curPC := basePC + relocR2Off p_R c_R.pc
      let dPC := curPC + 7
      let qIdx := (advQuerySitesAux 0 (p_R.take c_R.pc)).length
      have hSegQ : ProgAt P.prog curPC
          (queryAddrPre (fR (embStage fb3aJ1 P.hr₂ ptr)) (fR (embStage fb3aJ1 P.hr₂ len))
            (fR (embStage fb3aJ1 P.hr₂ outR)) curPC ++
           (mprimGuardQueryCode regTmp1 (fR (embStage fb3aJ1 P.hr₂ len)) regTmp2
              (fR (embStage fb3aJ1 P.hr₂ outLen)) fbCapR2Mp P.abortPC (dPC + 8) ++
            [ .jump (dPC + 14),
              .copy regAPtr regTmp1,
              .copy regALen (fR (embStage fb3aJ1 P.hr₂ len)),
              .copy regAOut regTmp2,
              .const regRetIdx qIdx,
              .const (regHubCaller hrChain) phIdx,
              .jump P.kiCapHubPC ])) := by
        simpa only [relocR2Instr, relocR2QueryCode, List.append_assoc] using hSegL
      obtain ⟨hAddrP, h23⟩ := ProgAt.split_append hSegQ
      obtain ⟨hMpP0, hTail6⟩ := ProgAt.split_append h23
      have hMpP : ProgAt P.prog dPC
          (mprimGuardQueryCode regTmp1 (fR (embStage fb3aJ1 P.hr₂ len)) regTmp2
            (fR (embStage fb3aJ1 P.hr₂ outLen)) fbCapR2Mp P.abortPC (dPC + 8)) := by
        simpa only [queryAddrPre_length, dPC, curPC] using hMpP0
      have hTailP : ProgAt P.prog (dPC + 7)
          [ .jump (dPC + 14),
            .copy regAPtr regTmp1,
            .copy regALen (fR (embStage fb3aJ1 P.hr₂ len)),
            .copy regAOut regTmp2,
            .const regRetIdx qIdx,
            .const (regHubCaller hrChain) phIdx,
            .jump P.kiCapHubPC ] := by
        simpa only [queryAddrPre_length, FlatBank3AbortCore.mprimGuardQueryCode_length, dPC, curPC] using hTail6
      have hPreOK := hHalts.2.2.2.2.1; unfold ramQueryPreOK at hPreOK; rw [hp_R] at hPreOK
      have hRangeIn : ∀ x ∈ Finset.Ico (c_R.data.regs ptr)
          (c_R.data.regs ptr + wordsFor P.w (c_R.data.regs len)), x < bankSz P.w :=
        fun x hx => hPreOK.2.2 x (Finset.mem_union_right _ hx)
      have hpre_R : c_R.time + (1 + wordsFor P.w (c_R.data.regs len)) ≤ maxTime_R := by
        by_contra hlt; exact hNoFault (by simp [ramStepWithin, hp_R, ramInstrPreCost, hlt, supportAnsAt])
      have hFitsIn_R : Fits P.w (c_R.data.regs ptr + wordsFor P.w (c_R.data.regs len)) := by
        by_contra hnf; exact hNoFault (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hnf, supportAnsAt])
      have hDecEx : ∃ q rem, BitCodec.decode (α := W.Domain)
          (unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) = some (q, rem) := by
        cases hD : BitCodec.decode (α := W.Domain)
            (unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)) with
        | none =>
            exfalso; exact hNoFault
              (by simp [ramStepWithin, ramStep, hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hD, supportAnsAt])
        | some qr => exact ⟨qr.1, qr.2, rfl⟩
      obtain ⟨q, rem, hDec_R⟩ := hDecEx
      have hPtrLt : 0 < c_R.data.regs len → c_R.data.regs ptr < bankSz P.w := by
        intro hpos
        have hposNw : 1 ≤ wordsFor P.w (c_R.data.regs len) := by
          simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        exact hRangeIn (c_R.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      obtain ⟨c_d, dPre, hpcD, hmemD, hqD, htcD, htD, hT1D, hT2D, hFrD⟩ :=
        queryAddrPre_det P G (maxTime := maxTime_L) hAddrP c_L hpcL (by omega) hRel.1 hRel.2.2.1
          (by rw [hRel.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.1 ptr]; exact hPtrLt)
      rw [hRel.2.2.2.2.2.2.2.2.2.1 len, hRel.2.2.2.2.2.2.2.2.2.1 ptr] at hT1D
      rw [hRel.2.2.2.2.2.2.2.2.2.1 outR] at hT2D
      have hLenD : c_d.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = c_R.data.regs len :=
        (hFrD _ (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm).trans
          (hRel.2.2.2.2.2.2.2.2.2.1 len)
      have hUnpEq : unpackWords P.w c_d.data.mem (c_d.data.regs regTmp1)
          (c_d.data.regs (fR (embStage fb3aJ1 P.hr₂ len))) =
          unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len) := by
        rw [hmemD, hT1D, hLenD]; exact unpackWords_bank_eq hRel.2.2.2.2.2.2.2.2.2.2 hRangeIn
      have hCanonHere := hCanon.1; simp only [hp_R] at hCanonHere
      have hSysD : FB3ASysInv P c_d.data :=
        hRel.1.of_eq
          (hFrD _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          (hFrD _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          (hFrD _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          (hFrD _ (sysReg_ne (by decide)) (sysReg_ne (by decide)))
          (hFrD _ (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm)
          (hFrD _ (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm)
      have hFitsD : RAMDataFits P.w c_d.data := dPre.preserves_ramDataFits hRel.2.1
      let nextR : { a : W.Range q // ShortAnsAt W ansB q a } → RAMCfg P.R₂.r := fun ans =>
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits P.w bits
        { pc := c_R.pc + 1
          data := ⟨Function.update c_R.data.regs outLen bits.length,
            writeWords c_R.data.mem (c_R.data.regs outR) ws⟩
          time := c_R.time + 1 + wordsFor P.w (c_R.data.regs len) + ws.length
          queries := c_R.queries + 1
          touched := c_R.touched ∪
            Finset.Ico (c_R.data.regs ptr) (c_R.data.regs ptr + wordsFor P.w (c_R.data.regs len)) ∪
            Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length) }
      have hAnsR : ∀ ans : { a : W.Range q // ShortAnsAt W ansB q a },
          let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q')
          let ws := packBits P.w bits
          Fits P.w bits.length ∧ Fits P.w (c_R.data.regs outR + ws.length) ∧
          (nextR ans).time ≤ maxTime_R ∧
          ramRunHaltsAt W P.w p_R maxTime_R Q_R S_R ansB
            (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel (nextR ans) ∧
          ramCanonQueriesWhere W P.w
            (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
            p_R maxTime_R ansB fuel (nextR ans) ∧
          RAMDataFits P.w (nextR ans).data ∧
          (∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length), x < bankSz P.w) ∧
          c_R.pc + 1 < p_R.length ∧
          (if (unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)).head? = some false then
             1 ≤ c_mp ∧ wordsFor P.w (c_R.data.regs len) + ws.length ≤ w_mp ∧
             ramMPrimCountAt W P.w p_R maxTime_R ansB fuel (c_mp - 1) (nextR ans) ∧
             ramMPrimWordsAt W P.w p_R maxTime_R ansB fuel
               (w_mp - (wordsFor P.w (c_R.data.regs len) + ws.length)) (nextR ans)
           else
             ramMPrimCountAt W P.w p_R maxTime_R ansB fuel c_mp (nextR ans) ∧
             ramMPrimWordsAt W P.w p_R maxTime_R ansB fuel w_mp (nextR ans)) := by
        intro ans
        dsimp only
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits P.w bits
        have hF12T : Fits P.w bits.length ∧ Fits P.w (c_R.data.regs outR + ws.length) ∧
            (nextR ans).time ≤ maxTime_R := by
          by_contra hNot
          have hFlt : RAMStep.fault ∈ supportAnsAt (spec := W) ansB
              (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) := by
            unfold ramStepWithin ramStep
            simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc,
              supportAnsAt, simulateQ_bind, mem_support_bind_iff]
            refine ⟨ans.1, ?_, ?_⟩
            · simp [restrictAnsAt]
            · dsimp [bits, ws, nextR] at hNot ⊢
              by_cases h1 : Fits P.w bits.length ∧ Fits P.w (c_R.data.regs outR + ws.length)
              · have h2 : ¬ (c_R.time + 1 + wordsFor P.w (c_R.data.regs len) + ws.length ≤ maxTime_R) :=
                  fun ht => hNot ⟨h1.1, h1.2, ht⟩
                simp [bits, ws, h1.1, h1.2, h2]
              · simp [bits, ws, h1]
          exact hNoFault hFlt
        have hMemAns : RAMStep.next (nextR ans) ∈ supportAnsAt (spec := W) ansB
            (ramStepWithin (spec := W) P.w RAMMacros.none maxTime_R p_R c_R) := by
          unfold ramStepWithin ramStep
          simp only [hp_R, ramInstrPreCost, hpre_R, hFitsIn_R, hDec_R, ↓reduceIte, bind_assoc,
            supportAnsAt, simulateQ_bind, mem_support_bind_iff]
          exact ⟨ans.1, by simp [restrictAnsAt],
            by simp [bits, ws, nextR, hF12T.1, hF12T.2.1, hF12T.2.2]⟩
        have hHAns := hHalts.2.2.2.2.2 (.next (nextR ans)) hMemAns
        have hMemOutAns : ∀ x ∈ Finset.Ico (c_R.data.regs outR) (c_R.data.regs outR + ws.length), x < bankSz P.w := by
          intro x hx
          cases fuel with
          | zero => exact False.elim hHAns
          | succ _ => exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)
        have hPcNextLt : c_R.pc + 1 < p_R.length := by
          cases fuel with
          | zero => exact False.elim hHAns
          | succ _ =>
              by_contra hGe
              have hN : p_R[(nextR ans).pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
              exact hHAns.2.2.2.2.2 .fault (by simp [ramStepWithin, hN, supportAnsAt])
        have hCntAns := hCnt (.next (nextR ans)) hMemAns; simp only [hp_R] at hCntAns
        have hWdsAns := hWds (.next (nextR ans)) hMemAns; simp only [hp_R] at hWdsAns
        refine ⟨hF12T.1, hF12T.2.1, hF12T.2.2, hHAns, hCanon.2 (.next (nextR ans)) hMemAns,
          (ramDataFits_ramStepWithin hFitsR (supportAnsAt_subset_support ansB _ hMemAns)).1 (nextR ans) rfl,
          hMemOutAns, hPcNextLt, ?_⟩
        by_cases hHd : (unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len)).head? = some false
        · simp only [hHd, ↓reduceIte] at hCntAns hWdsAns ⊢
          have hDtEq : (nextR ans).time - c_R.time - 1 = wordsFor P.w (c_R.data.regs len) + ws.length := by
            dsimp [nextR, ws, bits]; omega
          rw [hDtEq] at hWdsAns
          exact ⟨hCntAns.1, hWdsAns.1, hCntAns.2, hWdsAns.2⟩
        · simp only [hHd, ↓reduceIte] at hCntAns hWdsAns ⊢
          exact ⟨hCntAns, hWdsAns⟩
      have hSimR : simulateQ (restrictAnsAt (spec := W) ansB)
          (ramExec (spec := W) P.w p_R maxTime_R c_R) =
        (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansB) (.inr q) :
          OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := W) ansB)
            (ramExec (spec := W) P.w p_R maxTime_R (nextR ans)) :=
        simulateQ_ramExec_query' P.w maxTime_R c_R hp_R hpre_R hFitsIn_R hDec_R
          fun ans => ⟨(hAnsR ans).1, (hAnsR ans).2.1, (hAnsR ans).2.2.1⟩
      -- Run `mprimGuard_det` from `c_d` at `dPC`
      have hMpRes := mprimGuard_det P (maxTime := maxTime_L)
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne_fR 0 (by decide) _⟩
        ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne_fR 1 (by decide) _⟩
        ⟨(sysReg_ne_fR 19 (by decide) _).symm, (sysReg_ne_fR 18 (by decide) _).symm⟩
        hMpP c_d (by omega) hpcD hSysD.1 hSysD.2.1 hFitsD (by omega)
      have hMpCapD : c_d.data.regs fbCapR2Mp = caps.1 :=
        (hFrD _ (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm).trans
          hRel.2.2.2.1
      have hT1InBank : c_d.data.regs regTmp1 < 3 * bankSz P.w ∧ 2 * bankSz P.w ≤ c_d.data.regs regTmp1 := by
        rw [hT1D]; split_ifs with hl0
        · omega
        · have := hPtrLt (by omega); omega
      have hFitsInD : Fits P.w (c_d.data.regs regTmp1 + wordsFor P.w (c_R.data.regs len)) := by
        rw [hT1D]; by_cases hl0 : c_R.data.regs len = 0
        · simp [hl0, wordsFor_zero]; unfold Fits; omega
        · simp only [hl0, ↓reduceIte]
          have hposNw : 1 ≤ wordsFor P.w (c_R.data.regs len) := by
            simp only [wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) (by omega)
          have hEndLt := hRangeIn (c_R.data.regs ptr + wordsFor P.w (c_R.data.regs len) - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          unfold Fits; omega
      have hOutInfo : ∀ (ans : { a : W.Range q // ShortAnsAt W ansB q a }) (b0 : Bool) (rest : List Bool),
          BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q') = b0 :: rest →
          let ws := packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))
          1 ≤ ws.length ∧ c_R.data.regs outR < bankSz P.w ∧ c_R.data.regs outR + ws.length ≤ bankSz P.w ∧
          c_d.data.regs regTmp2 = c_R.data.regs outR + 2 * bankSz P.w ∧ Fits P.w (c_d.data.regs regTmp2 + ws.length) := by
        intro ans b0 rest hB0
        obtain ⟨_, _, _, _, _, _, hMemOutR, _, _⟩ := hAnsR ans
        let ws := packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))
        have hWsPos : 1 ≤ ws.length := by
          dsimp [ws]; rw [packBits_length (by omega), hB0]
          simp only [List.length_cons, wordsFor, show ¬ P.w = 0 by omega, ↓reduceIte]
          exact Nat.div_pos (by omega) (by omega)
        dsimp only [ws] at hWsPos ⊢
        have hOutRLt : c_R.data.regs outR < bankSz P.w := hMemOutR (c_R.data.regs outR) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        have hOutEndLt : c_R.data.regs outR + (packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))).length ≤ bankSz P.w := by
          have := hMemOutR (c_R.data.regs outR + (packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))).length - 1)
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
        have hT2Eq : c_d.data.regs regTmp2 = c_R.data.regs outR + 2 * bankSz P.w := by rw [hT2D]; simp [hOutRLt]
        exact ⟨hWsPos, hOutRLt, hOutEndLt, hT2Eq, by rw [hT2Eq]; unfold Fits; omega⟩
      have hTcQuerySub : ∀ (wsLen : ℕ), (wsLen = 0 ∨ c_R.data.regs outR + wsLen ≤ bankSz P.w) →
          ∀ x, (x = c_d.data.regs regTmp1 ∨ x ∈ c_L.touched) ∨
               (c_d.data.regs regTmp1 ≤ x ∧ x < c_d.data.regs regTmp1 + wordsFor P.w (c_R.data.regs len)) ∨
               (c_R.data.regs outR + 2 * bankSz P.w ≤ x ∧ x < c_R.data.regs outR + 2 * bankSz P.w + wsLen) →
          x ∈ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) := fun wsLen hEnd x hx => by
        rcases hx with (rfl | hx0) | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨hT1InBank.2, hT1InBank.1⟩)
        · exact Finset.mem_union_left _ hx0
        · rw [hT1D] at hx1 hx2
          by_cases hl0 : c_R.data.regs len = 0
          · simp [hl0, wordsFor_zero] at hx1 hx2; omega
          · simp only [hl0, ↓reduceIte] at hx1 hx2
            have hIn := hRangeIn (x - 2 * bankSz P.w) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · rcases hEnd with rfl | hEnd; omega
          exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hMkQRel : ∀ (ans : { a : W.Range q // ShortAnsAt W ansB q a }) (caps' : SixCaps) (c_n : RAMCfg P.regs),
          FB3ASysInv P c_n.data → RAMDataFits P.w c_n.data →
          c_n.data.regs regBank = c_L.data.regs regBank →
          c_n.data.regs fbCapR2Mp = caps'.1 → c_n.data.regs fbCapRo = caps'.2.1 →
          c_n.data.regs fbCapSend = caps'.2.2.1 → c_n.data.regs fbCapRecv = caps'.2.2.2.1 →
          c_n.data.regs fbCapOn = caps'.2.2.2.2.1 → c_n.data.regs fbCapTot = caps'.2.2.2.2.2 →
          c_n.data.regs (fR (embStage fb3aJ1 P.hr₂ outLen)) = (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q')).length →
          (∀ i : Fin P.R₂.r, i ≠ outLen → c_n.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = c_L.data.regs (fR (embStage fb3aJ1 P.hr₂ i))) →
          c_n.data.mem = writeWords c_L.data.mem (c_R.data.regs outR + 2 * bankSz P.w)
            (packBits P.w (BitCodec.encode (⟨q, ans.1⟩ : Σ q' : W.Domain, W.Range q'))) →
          c_R.data.regs outR < bankSz P.w →
          FB3AR2Rel P caps' (nextR ans) c_n := fun ans caps' c_n hSysN hFitsN hBkN hC1 hC2 hC3 hC4 hC5 hC6 hOutN hOtherN hMemN hOutRLt =>
        ⟨hSysN, hFitsN, hBkN.trans hRel.2.2.1, hC1, hC2, hC3, hC4, hC5, hC6,
         fun i => by
           dsimp only [nextR]; by_cases hEq : i = outLen
           · subst hEq; rw [Function.update_self]; exact hOutN
           · rw [Function.update_of_ne hEq, hOtherN i hEq]; exact hRel.2.2.2.2.2.2.2.2.2.1 i,
         fun u hu => by
           rw [hMemN]; dsimp only [nextR]
           have hWB := (writeWords_bank_eq (outR := c_R.data.regs outR) hRel.2.2.2.2.2.2.2.2.2.2 (hAnsR ans).2.2.2.2.2.2.1).1 u hu
           simpa [hOutRLt] using hWB⟩
      cases hBs : unpackWords P.w c_R.data.mem (c_R.data.regs ptr) (c_R.data.regs len) with
      | nil => exfalso; rw [hBs] at hDec_R; simp [BitCodec.decode] at hDec_R
      | cons b tl =>
          rw [hUnpEq, hBs] at hMpRes
          cases b with
          | false =>
              -- `MPrimGA` inline fast path (`q = .inl mp`)!
              have hqIsL : ∃ mp : (MPrimGA ℓ Pt).Domain, q = .inl mp := by
                rw [hBs] at hDec_R
                change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl).map (fun (x, r) => (Sum.inl x, r)) = some (q, rem) at hDec_R
                cases hd0 : BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) tl with
                | none => rw [hd0] at hDec_R; simp at hDec_R
                | some xr => rw [hd0] at hDec_R; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hDec_R; exact ⟨xr.1, hDec_R.1.symm⟩
              obtain ⟨mp, rfl⟩ := hqIsL
              dsimp only [fbCapR2Mp] at hMpCapD hMpRes; rw [hMpCapD] at hMpRes
              by_cases hc1 : caps.1 = 0
              · simp only [hc1, ↓reduceIte] at hMpRes
                obtain ⟨c_ab, dMp, hpcAb, _, _, htcAb, htAb, hFrAb⟩ := hMpRes
                have hSysAb : FB3ASysInv P c_ab.data :=
                  hSysD.of_eq (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                    (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                    (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                    (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                    (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                    (hFrAb _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)))
                exact .queryAbort (.inl mp) nextR c_ab (by simp [stepSixCaps, hc1]) hSimR (dPre.trans dMp) hpcAb hSysAb
                  (fun x hx => by rw [htcAb, htcD] at hx; exact hTcQuerySub 0 (Or.inl rfl) x (Or.inl (Finset.mem_insert.1 hx))) (by omega)
              · simp only [hc1, ↓reduceIte] at hMpRes
                obtain ⟨c_q, dMp, hpcQ, hmemQ, hqQ, htcQ, htQ, hCapQ, hFrQ⟩ := hMpRes
                let caps' : SixCaps := (caps.1 - 1, caps.2)
                have hStepSome : stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) P.n_ki caps (.inl mp) = some caps' := by simp [stepSixCaps, hc1, caps']
                have hLenQ : c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = c_R.data.regs len :=
                  (hFrQ _ (embR2_ne_of_val P (by fb3aR2_reg_val) len).symm (embR2_ne_of_val P (by fb3aR2_reg_val) len).symm
                    (embR2_ne_of_val P (by fb3aR2_reg_val) len).symm).trans hLenD
                have hT1Q : c_q.data.regs regTmp1 = c_d.data.regs regTmp1 :=
                  hFrQ _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
                have hT2Q : c_q.data.regs regTmp2 = c_d.data.regs regTmp2 :=
                  hFrQ _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
                have hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regTmp1) (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len))) = false :: tl := by
                  rw [hmemQ, hT1Q, hLenQ, ← hLenD, hUnpEq, hBs]
                have hDecQ : BitCodec.decode (α := W.Domain) (unpackWords P.w c_q.data.mem (c_q.data.regs regTmp1)
                    (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)))) = some (.inl mp, rem) := by rw [hUnpQ, ← hBs]; exact hDec_R
                have hpQ : P.prog[c_q.pc]? = some (.query regTmp1 (fR (embStage fb3aJ1 P.hr₂ len)) regTmp2 (fR (embStage fb3aJ1 P.hr₂ outLen))) := by
                  rw [hpcQ]; simpa [mprimGuardQueryCode] using hMpP 6 (by simp)
                have hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)))) ≤ maxTime_L := by rw [hLenQ]; omega
                have hFitsInQ : Fits P.w (c_q.data.regs regTmp1 + wordsFor P.w (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)))) := by
                  rw [hT1Q, hLenQ]; exact hFitsInD
                let c_after : { a : W.Range (.inl mp) // ShortAnsAt W ansB (.inl mp) a } → RAMCfg P.regs := fun ans =>
                  let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W.Domain, W.Range q')
                  let ws := packBits P.w bits; let nw := wordsFor P.w (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)))
                  { pc := c_q.pc + 1
                    data := ⟨Function.update c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ outLen)) bits.length, writeWords c_q.data.mem (c_q.data.regs regTmp2) ws⟩
                    time := c_q.time + 1 + nw + ws.length, queries := c_q.queries + 1
                    touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regTmp1) (c_q.data.regs regTmp1 + nw) ∪
                      Finset.Ico (c_q.data.regs regTmp2) (c_q.data.regs regTmp2 + ws.length) }
                let nextL : { a : W.Range (.inl mp) // ShortAnsAt W ansB (.inl mp) a } → RAMCfg P.regs := fun ans =>
                  ⟨dPC + 14, (c_after ans).data, (c_after ans).time + 1, (c_after ans).queries, (c_after ans).touched⟩
                have hFitsQ : RAMDataFits P.w c_q.data := dMp.preserves_ramDataFits hFitsD
                have hBrAux : ∀ ans : { a : W.Range (.inl mp) // ShortAnsAt W ansB (.inl mp) a },
                    let bits := BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W.Domain, W.Range q')
                    let ws := packBits P.w bits; let nw := wordsFor P.w (c_q.data.regs (fR (embStage fb3aJ1 P.hr₂ len)))
                    Fits P.w bits.length ∧ Fits P.w (c_q.data.regs regTmp2 + ws.length) ∧ (c_after ans).time ≤ maxTime_L ∧
                    DetNonQuery P.w P.prog maxTime_L (c_after ans) (nextL ans) ∧ 1 ≤ c_mp ∧ nw + ws.length ≤ w_mp ∧
                    (nextL ans).time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 12 ∧
                    FB3AR2Rel P caps' (nextR ans) (nextL ans) ∧ (nextL ans).pc = basePC + relocR2Off p_R (nextR ans).pc ∧
                    (nextL ans).touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) ∧
                    (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → (nextL ans).data.mem addr = c_L.data.mem addr) ∧
                    (∀ rg, IsR2PreservedReg P rg → (nextL ans).data.regs rg = c_L.data.regs rg) := by
                  intro ans
                  obtain ⟨hF1, _, htNR, _, _, _, _, _, hMpW⟩ := hAnsR ans
                  rw [hBs] at hMpW; simp only [List.head?_cons, ↓reduceIte] at hMpW
                  obtain ⟨_, hOutRLt, hOutEndLt, hT2EqD, hF2D⟩ := hOutInfo ans false
                    (BitCodec.encode (⟨mp, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')) rfl
                  have hT2Eq : c_q.data.regs regTmp2 = c_R.data.regs outR + 2 * bankSz P.w := hT2Q.trans hT2EqD
                  have hAfterT : (c_after ans).time ≤ maxTime_L := by dsimp [c_after, nextR] at htNR ⊢; rw [hLenQ]; omega
                  have hNextLT : (nextL ans).time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 12 := by
                    dsimp [nextL, c_after, nextR]; rw [hLenQ]; omega
                  have dPost : DetNonQuery P.w P.prog maxTime_L (c_after ans) (nextL ans) :=
                    dnq_jump (c_after ans) (by change P.prog[c_q.pc + 1]? = _; rw [hpcQ]; simpa [Nat.add_assoc] using hTailP 0 (by simp))
                      (by dsimp [nextL] at hNextLT ⊢; omega)
                  have hRegQ : ∀ rg : Fin P.regs,
                      rg ∉ ([regTmp1, regTmp2, regCur, regTmp3, fbCapR2Mp, fR (embStage fb3aJ1 P.hr₂ outLen)] : List _) →
                      (nextL ans).data.regs rg = c_L.data.regs rg := fun rg hrg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                    dsimp only [nextL, c_after]
                    rw [Function.update_of_ne hrg.2.2.2.2.2, hFrQ rg hrg.2.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1, hFrD rg hrg.1 hrg.2.1]
                  have hRegLow : ∀ rg : Fin P.regs, rg.val ∉ ([16, 17, 18, 19, 64] : List ℕ) → rg.val < 406 →
                      (nextL ans).data.regs rg = c_L.data.regs rg := fun rg h1 h2 =>
                    hRegQ rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 ⊢
                                 exact ⟨r2_ne_of_val (by fb3aR2_reg_val), r2_ne_of_val (by fb3aR2_reg_val),
                                   r2_ne_of_val (by fb3aR2_reg_val), r2_ne_of_val (by fb3aR2_reg_val),
                                   r2_ne_of_val (by fb3aR2_reg_val), embR2_ne_of_val P h2 outLen⟩)
                  have hMemEqN : (nextL ans).data.mem = writeWords c_L.data.mem (c_R.data.regs outR + 2 * bankSz P.w)
                      (packBits P.w (BitCodec.encode (⟨.inl mp, ans.1⟩ : Σ q' : W.Domain, W.Range q'))) := by
                    dsimp only [nextL, c_after]; rw [hmemQ, hmemD, hT2Eq]
                  have hRelNext : FB3AR2Rel P caps' (nextR ans) (nextL ans) :=
                    hMkQRel ans caps' (nextL ans)
                      (hRel.1.of_eq (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                        (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                        (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)) (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)))
                      (fb3aR2_ramDataFits_query_after hFitsQ _ _ _ hF1)
                      (hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                      (by dsimp only [nextL, c_after, caps', fbCapR2Mp]; rw [Function.update_of_ne (embR2_ne_of_val P (by fb3aR2_reg_val) outLen), hCapQ])
                      ((hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.1)
                      ((hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.1)
                      ((hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.1)
                      ((hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.1)
                      ((hRegLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hRel.2.2.2.2.2.2.2.2.1)
                      (by dsimp only [nextL, c_after]; rw [Function.update_self])
                      (fun i hne => hRegQ _ (by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                        exact ⟨(embR2_ne_of_val P (by fb3aR2_reg_val) i).symm, (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm,
                          (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm, (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm,
                          (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm, fun h => hne (embStage_injective fb3aJ1 P.hr₂ (fR_injective h))⟩))
                      hMemEqN hOutRLt
                  refine ⟨hF1, hT2Q.symm ▸ hF2D, hAfterT, dPost, hMpW.1, by rw [hLenQ]; exact hMpW.2.1, hNextLT, hRelNext,
                    by dsimp [nextL, nextR, dPC, curPC]; rw [relocR2Off_succ_of_lt p_R hpc_lt, hI]; simp [relocR2InstrLen]; omega,
                    fun x hx => by
                      dsimp only [nextL, c_after] at hx; rw [htcQ, htcD, hT1Q, hT2Eq, hLenQ] at hx
                      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
                      exact hTcQuerySub _ (Or.inr hOutEndLt) x (by rcases hx with ((h | h) | h) | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]),
                    fun addr hOut => by rw [hMemEqN]; exact writeWords_out _ _ _ _ (by rcases hOut with h | h <;> omega),
                    fun rg hP => hRegQ rg (by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                      exact ⟨isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val), isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val),
                        isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val), isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val),
                        isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val), isR2PreservedReg_ne_of_val P hP (by have := outLen.isLt; fb3aR2_reg_val)⟩)⟩
                have hSimL : simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) P.w P.prog maxTime_L c_L) =
                  (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansB) (.inr (.inl mp)) :
                    OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>= fun ans =>
                    simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) P.w P.prog maxTime_L (nextL ans)) := by
                  rw [(dPre.trans dMp).ramExec_eq, simulateQ_ramExec_query' P.w maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
                    fun ans => ⟨(hBrAux ans).1, (hBrAux ans).2.1, (hBrAux ans).2.2.1⟩]
                  exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ =>
                    congrArg (simulateQ (restrictAnsAt ansB)) (hBrAux ans).2.2.2.1.ramExec_eq
                refine .queryStep regTmp1 (fR (embStage fb3aJ1 P.hr₂ len)) regTmp2 (fR (embStage fb3aJ1 P.hr₂ outLen))
                  (.inl mp) rem caps' c_q nextR c_after nextL hStepSome (dPre.trans dMp) hpQ hPreQ hFitsInQ hDecQ
                  (by rw [hUnpQ]; trivial) (by rw [hUnpQ]; simp) hSimR hSimL fun ans => ?_
                obtain ⟨hF1, hF2L, hAT, dPost, hc1', hw1', hNLT, hRelN, hpcN, hTcN, hMOutN, hPrN⟩ := hBrAux ans
                obtain ⟨_, _, htNR, hHA, hCanA, hFR, _, _, hMpW⟩ := hAnsR ans
                rw [hBs] at hMpW; simp only [List.head?_cons, ↓reduceIte] at hMpW
                refine ⟨rfl, hF1, hF2L, hAT, dPost, ?_, hHA, hCanA, ?_, ?_, hFR, hRelN, hpcN,
                  ⟨by dsimp [nextR]; omega, htNR⟩, hTcN, hMOutN, hPrN⟩
                · simp only [Sum.isLeft, ↓reduceIte]; exact ⟨hc1', hw1', rfl, hNLT⟩
                · simp only [Sum.isLeft, ↓reduceIte]; exact hMpW.2.2.1
                · simp only [Sum.isLeft, ↓reduceIte]; rw [hLenQ]; exact hMpW.2.2.2
          | true =>
              -- `KeyIndQuery` path → 6 setup instrs → `kiCapHubSeg` → `idxTableCode` → `relocR2Disp`!
              have hCH := hCanonHere (by omega); rw [hBs] at hCH; obtain ⟨kq, hkEq⟩ := hCH
              have hqEq : q = .inr kq := by
                rw [hBs, hkEq, fb3aDecode_inr_keyIndQuery kq] at hDec_R
                simp only [Option.some.injEq, Prod.mk.injEq] at hDec_R; exact hDec_R.1.symm
              subst hqEq
              obtain ⟨c_el, dMp, hpcEl, hmemEl, hqEl, htcEl, htEl, hFrEl⟩ := hMpRes
              have hSitesLen : (advQuerySitesAux 0 p_R).length ≤ p_R.length := advQuerySitesAux_length_le 0 p_R
              obtain ⟨hqIdxLt, hSiteEq⟩ := advQuerySitesAux_getElem_of_query p_R hpc_lt hI
              have hFitQIdx : Fits P.w qIdx := by unfold Fits; dsimp [qIdx] at hqIdxLt ⊢; omega
              have hFitPh : Fits P.w phIdx := by unfold Fits; omega
              -- 6 setup instructions at `dPC + 8 .. dPC + 13` via `straightCfgRun_dnq_jump`
              let setup5 : RAMProgram P.regs :=
                [.copy regAPtr regTmp1, .copy regALen (fR (embStage fb3aJ1 P.hr₂ len)),
                 .copy regAOut regTmp2, .const regRetIdx qIdx, .const (regHubCaller hrChain) phIdx]
              have hSetupP : ProgAt P.prog (dPC + 8) (setup5 ++ [.jump P.kiCapHubPC]) := by
                have hTail1 := (ProgAt.split_append (s₁ := [.jump (dPC + 14)]) (s₂ := setup5 ++ [.jump P.kiCapHubPC]) hTailP).2
                simpa [Nat.add_assoc] using hTail1
              let e5 := straightCfgRun setup5 c_el
              let e6 : RAMCfg P.regs := ⟨P.kiCapHubPC, e5.data, e5.time + 1, e5.queries, e5.touched⟩
              have dSetup : DetNonQuery P.w P.prog maxTime_L c_el e6 :=
                straightCfgRun_dnq_jump setup5 c_el hSetupP hpcEl (by simp [setup5]; omega)
                  (by simp [setup5, straightRunOK, straightStepOK, hFitQIdx, hFitPh])
              have dToHub := dPre.trans (dMp.trans dSetup)
              have htE6 : e6.time = c_el.time + 6 := by
                dsimp [e6, e5]; rw [straightCfgRun_time setup5 c_el (by simp [setup5, instrStraightTag])]; simp [setup5]
              have hmemE6 : e6.data.mem = c_el.data.mem := straightCfgRun_mem setup5 c_el (by simp [setup5, instrNoStore])
              have htcE6 : e6.touched = c_el.touched := straightCfgRun_touched setup5 c_el (by simp [setup5, instrNoMemOp])
              have hE6OfL : ∀ rg : Fin P.regs,
                  rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regHubCaller hrChain, regTmp1, regTmp2, regCur, regTmp3] : List _) →
                  e6.data.regs rg = c_L.data.regs rg := fun rg hrg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                exact (straightCfgRun_reg_frame setup5 c_el rg (by simp [setup5, writtenRegs, instrWrittenRegs, hrg])).trans
                  ((hFrEl rg hrg.2.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.2).trans (hFrD rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2.1))
              have hSysE6 : FB3ASysInv P e6.data :=
                hRel.1.of_eq (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))) (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val)))
                  (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))) (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val)))
                  (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))) (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val)))
              have hFitsE6 : RAMDataFits P.w e6.data := dToHub.preserves_ramDataFits hRel.2.1
              have hCapsE6 : e6.data.regs fbCapR2Mp = caps.1 ∧ e6.data.regs fbCapRo = caps.2.1 ∧
                  e6.data.regs fbCapSend = caps.2.2.1 ∧ e6.data.regs fbCapRecv = caps.2.2.2.1 ∧
                  e6.data.regs fbCapOn = caps.2.2.2.2.1 ∧ e6.data.regs fbCapTot = caps.2.2.2.2.2 :=
                ⟨(hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.1,
                 (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.2.1,
                 (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.1,
                 (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.1,
                 (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.2.1,
                 (hE6OfL _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hRel.2.2.2.2.2.2.2.2.1⟩
              have hT1El : c_el.data.regs regTmp1 = c_d.data.regs regTmp1 := hFrEl _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
              have hT2El : c_el.data.regs regTmp2 = c_d.data.regs regTmp2 := hFrEl _ (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
              have hLenEl : c_el.data.regs (fR (embStage fb3aJ1 P.hr₂ len)) = c_R.data.regs len :=
                (hFrEl _ (embR2_ne_of_val P (by fb3aR2_reg_val) len).symm (embR2_ne_of_val P (by fb3aR2_reg_val) len).symm).trans hLenD
              have hE6AP : e6.data.regs regAPtr = c_d.data.regs regTmp1 := by
                simp only [e6, e5, setup5, straightCfgRun, straightCfgStep, RAMData.set,
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAPtr : Fin P.regs) ≠ regHubCaller hrChain),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAPtr : Fin P.regs) ≠ regRetIdx),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAPtr : Fin P.regs) ≠ regAOut),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAPtr : Fin P.regs) ≠ regALen),
                  Function.update_self, hT1El]
              have hE6AL : e6.data.regs regALen = c_R.data.regs len := by
                simp only [e6, e5, setup5, straightCfgRun, straightCfgStep, RAMData.set,
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regALen : Fin P.regs) ≠ regHubCaller hrChain),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regALen : Fin P.regs) ≠ regRetIdx),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regALen : Fin P.regs) ≠ regAOut),
                  Function.update_of_ne (embR2_ne_of_val P (x := regAPtr) (by fb3aR2_reg_val) len).symm,
                  Function.update_self, hLenEl]
              have hE6AO : e6.data.regs regAOut = c_d.data.regs regTmp2 := by
                simp only [e6, e5, setup5, straightCfgRun, straightCfgStep, RAMData.set,
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAOut : Fin P.regs) ≠ regHubCaller hrChain),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regAOut : Fin P.regs) ≠ regRetIdx),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regTmp2 : Fin P.regs) ≠ regALen),
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regTmp2 : Fin P.regs) ≠ regAPtr),
                  Function.update_self, hT2El]
              have hE6Ret : e6.data.regs regRetIdx = qIdx := by
                simp only [e6, e5, setup5, straightCfgRun, straightCfgStep, RAMData.set,
                  Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val) : (regRetIdx : Fin P.regs) ≠ regHubCaller hrChain), Function.update_self]
              have hE6HC : e6.data.regs (regHubCaller hrChain) = phIdx := by
                simp only [e6, e5, setup5, straightCfgRun, straightCfgStep, RAMData.set, Function.update_self]
              have hUnpE6 : unpackWords P.w e6.data.mem (e6.data.regs regAPtr) (e6.data.regs regALen) = true :: BitCodec.encode kq := by
                rw [hmemE6, hmemEl, hE6AP, hE6AL, ← hLenD, hUnpEq, hBs, hkEq]
              have hDecE6 : BitCodec.decode (α := W.Domain) (unpackWords P.w e6.data.mem (e6.data.regs regAPtr) (e6.data.regs regALen)) =
                  some (.inr kq, rem) := by rw [hUnpE6, ← hkEq, ← hBs]; exact hDec_R
              have hKiRes := kiCapHubCore_det (S := S) (ℓ := ℓ) (Pt := Pt) P (maxTime := maxTime_L)
                e6 caps kq (by omega) hnKiFit rfl hSysE6 hFitsE6 hCapsE6 hDecE6 hUnpE6 (by omega)
              cases hSt : stepSixCaps (S := S) (ℓ := ℓ) (Pt := Pt) P.n_ki caps (.inr kq) with
              | none =>
                  rw [hSt] at hKiRes
                  obtain ⟨c_ab, dKi, hpcAb, hSysAb, hTcAb, htAb⟩ := hKiRes
                  exact .queryAbort (.inr kq) nextR c_ab hSt hSimR (dToHub.trans dKi) hpcAb hSysAb
                    (fun x hx => by
                      have hx1 := hTcAb hx; rw [hE6AP, htcE6, htcEl, htcD] at hx1
                      simp only [Finset.mem_insert] at hx1
                      exact hTcQuerySub 0 (Or.inl rfl) x (Or.inl (by rcases hx1 with rfl | rfl | h <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr h])))
                    (by omega)
              | some caps' =>
                  rw [hSt] at hKiRes
                  obtain ⟨c_q, dKi, hpcQ, hmemQ, hqQ, htcQ, hSysQ, hFitsQ, hCQ1, hCQ2, hCQ3, hCQ4, hCQ5, hCQ6, htQ, hLenLeKi, hFrQ⟩ := hKiRes
                  have hCap1 : 1 ≤ caps.2.2.2.2.2 ∧ caps'.2.2.2.2.2 = caps.2.2.2.2.2 - 1 := by
                    revert hSt; rcases caps with ⟨u1, u2, u3, u4, u5, u6⟩; intro hSt
                    unfold stepSixCaps at hSt; dsimp only at hSt
                    split_ifs at hSt <;> simp only [Option.some.injEq] at hSt
                    all_goals (subst hSt; dsimp only; omega)
                  obtain ⟨_, _, _, hKiSeg, _⟩ := P.prog_segments
                  obtain ⟨hCoreP, hIdxP0⟩ := ProgAt.split_append hKiSeg
                  have hIdxP : ProgAt P.prog (P.kiCapHubPC + 37)
                      (idxTableCode (regHubCaller hrChain) regTmp1 0 [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp] P.abortPC) := by simpa using hIdxP0
                  have hpQ : P.prog[c_q.pc]? = some (.query regAPtr regALen regAOut regOutLen) := by
                    rw [hpcQ]; simpa [kiCapHubCore] using hCoreP 36 (by simp)
                  have hQAP : c_q.data.regs regAPtr = c_d.data.regs regTmp1 := (hFrQ _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hE6AP
                  have hQAL : c_q.data.regs regALen = c_R.data.regs len := (hFrQ _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hE6AL
                  have hQAO : c_q.data.regs regAOut = c_d.data.regs regTmp2 := (hFrQ _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hE6AO
                  have hQRet : c_q.data.regs regRetIdx = qIdx := (hFrQ _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hE6Ret
                  have hQHC : c_q.data.regs (regHubCaller hrChain) = phIdx := (hFrQ _ (r2_not_mem_of_val (by fb3aR2_reg_val))).trans hE6HC
                  have hUnpQ : unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = true :: BitCodec.encode kq := by
                    rw [hmemQ, hQAP, hQAL, ← hE6AP, ← hE6AL]; exact hUnpE6
                  have hDecQ : BitCodec.decode (α := W.Domain) (unpackWords P.w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen)) =
                      some (.inr kq, rem) := by rw [hUnpQ, ← hkEq, ← hBs]; exact hDec_R
                  have hPreQ : c_q.time + (1 + wordsFor P.w (c_q.data.regs regALen)) ≤ maxTime_L := by rw [hQAL]; omega
                  have hFitsInQ : Fits P.w (c_q.data.regs regAPtr + wordsFor P.w (c_q.data.regs regALen)) := by rw [hQAP, hQAL]; exact hFitsInD
                  let c_after : { a : W.Range (.inr kq) // ShortAnsAt W ansB (.inr kq) a } → RAMCfg P.regs := fun ans =>
                    let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : W.Domain, W.Range q')
                    let ws := packBits P.w bits; let nw := wordsFor P.w (c_q.data.regs regALen)
                    { pc := c_q.pc + 1
                      data := ⟨Function.update c_q.data.regs regOutLen bits.length, writeWords c_q.data.mem (c_q.data.regs regAOut) ws⟩
                      time := c_q.time + 1 + nw + ws.length, queries := c_q.queries + 1
                      touched := c_q.touched ∪ Finset.Ico (c_q.data.regs regAPtr) (c_q.data.regs regAPtr + nw) ∪
                        Finset.Ico (c_q.data.regs regAOut) (c_q.data.regs regAOut + ws.length) }
                  have hPostEx : ∀ ans : { a : W.Range (.inr kq) // ShortAnsAt W ansB (.inr kq) a },
                      let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : W.Domain, W.Range q')
                      let ws := packBits P.w bits
                      ∃ c_n : RAMCfg P.regs,
                        Fits P.w bits.length ∧ Fits P.w (c_q.data.regs regAOut + ws.length) ∧ (c_after ans).time ≤ maxTime_L ∧
                        DetNonQuery P.w P.prog maxTime_L (c_after ans) c_n ∧
                        c_n.time ≤ c_L.time + 2 * ((nextR ans).time - c_R.time) + 140 ∧
                        FB3AR2Rel P caps' (nextR ans) c_n ∧ c_n.pc = basePC + relocR2Off p_R (nextR ans).pc ∧
                        c_n.touched ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) ∧
                        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) → c_n.data.mem addr = c_L.data.mem addr) ∧
                        (∀ rg, IsR2PreservedReg P rg → c_n.data.regs rg = c_L.data.regs rg) := by
                    intro ans
                    obtain ⟨hF1, _, htNR, _, _, _, _, hPcNextLt, _⟩ := hAnsR ans
                    obtain ⟨_, hOutRLt, hOutEndLt, hAOEqD, hF2D⟩ := hOutInfo ans true
                      (BitCodec.encode (⟨kq, ans.1⟩ : Σ q' : (keyIndSpec S).Domain, (keyIndSpec S).Range q')) rfl
                    have hAOEq : c_q.data.regs regAOut = c_R.data.regs outR + 2 * bankSz P.w := hQAO.trans hAOEqD
                    have hFuel40 : advDispFuel (advQuerySitesAux 0 p_R).length ≤ 40 :=
                      advDispFuel_le_of_lt_pow (by decide) (lt_of_le_of_lt hSitesLen hLen40)
                    have hAfterT : (c_after ans).time + 6 + (2 * advDispFuel (advQuerySitesAux 0 p_R).length + 2) ≤ maxTime_L := by
                      dsimp [c_after, nextR] at htNR ⊢; rw [hQAL]; omega
                    obtain ⟨c_idx, dIdx, hpcIdx, hFrIdx, hmemIdx, _, htcIdx, htIdx⟩ :=
                      idxTableCode_detNonQuery (w := P.w) (maxTime := maxTime_L) (r2_ne_of_val (by fb3aR2_reg_val)) 0 phIdx (P.kiCapHubPC + 37) P.abortPC
                        [P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp] hPh hIdxP (c_after ans) (by dsimp [c_after]; omega)
                        (by dsimp [c_after]; rw [Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val)), hQHC]; omega) (by simpa using hFitPh) (by omega)
                    rw [hDispTgt] at hpcIdx
                    let leaves := relocR2DispLeaves (r_A := P.r_A) P.hr₂ p_R basePC P.abortPC
                    have hLeavesLen : leaves.length = (advQuerySitesAux 0 p_R).length := relocR2DispLeaves_length P.hr₂ p_R basePC P.abortPC
                    have hkLeaves : qIdx < leaves.length := hLeavesLen ▸ hqIdxLt
                    have hLeafEq : leaves[qIdx]'hkLeaves = (fR (embStage fb3aJ1 P.hr₂ outLen), relocR2Target p_R basePC P.abortPC (c_R.pc + 1)) := by
                      simp only [leaves, relocR2DispLeaves, List.getElem_map, qIdx, hSiteEq]
                    obtain ⟨c_n, dBin, hpcN, hmemN, _, htcN, htN, hOutN, hFrN⟩ :=
                      binTreeAux_detNonQuery (w := P.w) (maxTime := maxTime_L) regRetIdx regTmp1 regOutLen ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩
                        (advDispFuel (advQuerySitesAux 0 p_R).length) 0 (relocR2DispPC basePC p_R) leaves qIdx hkLeaves
                        (by rw [hLeavesLen]; exact le_two_pow_advDispFuel _) (by unfold Fits; rw [Nat.zero_add, hLeavesLen]; omega)
                        hDispP c_idx hpcIdx (by rw [hFrIdx _ (r2_ne_of_val (by fb3aR2_reg_val))]; dsimp [c_after]; rw [Function.update_of_ne (r2_ne_of_val (by fb3aR2_reg_val)), hQRet]; omega) (by omega)
                    rw [hLeafEq] at hpcN hOutN hFrN
                    have hOL_idx : c_idx.data.regs regOutLen = (BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : W.Domain, W.Range q')).length := by
                      rw [hFrIdx _ (r2_ne_of_val (by fb3aR2_reg_val))]; dsimp [c_after]; rw [Function.update_self]
                    have hOutN' : c_n.data.regs (fR (embStage fb3aJ1 P.hr₂ outLen)) = (BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : W.Domain, W.Range q')).length := by
                      have hNeT1 : fR (r_A := P.r_A) (embStage fb3aJ1 P.hr₂ outLen) ≠ regTmp1 :=
                        (embR2_ne_of_val P (x := regTmp1) (by fb3aR2_reg_val) outLen).symm
                      simpa only [hNeT1, ↓reduceIte, hOL_idx] using hOutN
                    have hRegPost : ∀ rg : Fin P.regs, rg ≠ fR (embStage fb3aJ1 P.hr₂ outLen) → rg ≠ regTmp1 → rg ≠ regOutLen →
                        c_n.data.regs rg = c_q.data.regs rg := fun rg h1 h2 h3 => by
                      rw [hFrN rg h1 h2, hFrIdx rg h2]; dsimp [c_after]; rw [Function.update_of_ne h3]
                    have hRegPostLow : ∀ rg : Fin P.regs, rg.val ≠ 16 → rg.val ≠ 15 → rg.val < 406 →
                        c_n.data.regs rg = c_q.data.regs rg := fun rg h1 h2 h3 =>
                      hRegPost rg (embR2_ne_of_val P h3 outLen) (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
                    have hRegOfL : ∀ rg : Fin P.regs,
                        rg ∉ ([fR (embStage fb3aJ1 P.hr₂ outLen), regTmp1, regTmp2, regTmp3, regCur, regSrcB,
                          regAPtr, regALen, regAOut, regRetIdx, regOutLen, regHubCaller hrChain,
                          fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot] : List _) →
                        c_n.data.regs rg = c_L.data.regs rg := fun rg hrg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                      exact (hRegPost rg hrg.1 hrg.2.1 hrg.2.2.2.2.2.2.2.2.2.2.1).trans ((hFrQ rg (by simp [hrg])).trans (hE6OfL rg (by simp [hrg])))
                    have dPost := dIdx.trans dBin
                    have hMemEqN : c_n.data.mem = writeWords c_L.data.mem (c_R.data.regs outR + 2 * bankSz P.w)
                        (packBits P.w (BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : W.Domain, W.Range q'))) := by
                      rw [hmemN, hmemIdx]; dsimp only [c_after]; rw [hmemQ, hmemE6, hmemEl, hmemD, hAOEq]
                    refine ⟨c_n, hF1, hQAO.symm ▸ hF2D, by omega, dPost,
                      by dsimp [c_after, nextR] at htIdx htN ⊢; rw [hQAL] at htIdx; omega,
                      hMkQRel ans caps' c_n
                        (hSysQ.of_eq (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                          (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                          (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                          (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                          (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val))
                          (hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)))
                        (dPost.preserves_ramDataFits (fb3aR2_ramDataFits_query_after hFitsQ _ _ _ hF1))
                        (hRegOfL _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨embR2_ne_of_val P (by fb3aR2_reg_val) outLen, ?_⟩; repeat (first | constructor; exact r2_ne_of_val (by fb3aR2_reg_val) | exact r2_ne_of_val (by fb3aR2_reg_val))))
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ1)
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ2)
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ3)
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ4)
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ5)
                        ((hRegPostLow _ (by fb3aR2_reg_val) (by fb3aR2_reg_val) (by fb3aR2_reg_val)).trans hCQ6)
                        hOutN'
                        (fun i hne => hRegOfL _ (by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          refine ⟨fun h => hne (embStage_injective fb3aJ1 P.hr₂ (fR_injective h)), ?_⟩
                          repeat (first | constructor; exact (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm | exact (embR2_ne_of_val P (by fb3aR2_reg_val) i).symm)))
                        hMemEqN hOutRLt,
                      by rw [hpcN]; simp [relocR2Target, hPcNextLt, nextR],
                      fun x hx => by
                        rw [htcN, htcIdx] at hx; dsimp only [c_after] at hx
                        rw [htcQ, hE6AP, htcE6, htcEl, htcD, hQAP, hAOEq, hQAL] at hx
                        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
                        exact hTcQuerySub _ (Or.inr hOutEndLt) x (by rcases hx with ((rfl | rfl | h) | h) | h <;> [exact Or.inl (Or.inl rfl); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]),
                      fun addr hOut => by rw [hMemEqN]; exact writeWords_out _ _ _ _ (by rcases hOut with h | h <;> omega),
                      fun rg hP => hRegOfL rg (by
                        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                        refine ⟨isR2PreservedReg_ne_of_val P hP (by have := outLen.isLt; fb3aR2_reg_val), ?_⟩
                        repeat (first | constructor; exact isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val) | exact isR2PreservedReg_ne_of_val P hP (by fb3aR2_reg_val)))⟩
                  choose nextL hNextSpec using hPostEx
                  have hSimL : simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) P.w P.prog maxTime_L c_L) =
                    (OracleSpec.query (spec := unifSpec + MainSecurity.specAnsAt W ansB) (.inr (.inr kq)) :
                      OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>= fun ans =>
                      simulateQ (restrictAnsAt (spec := W) ansB) (ramExec (spec := W) P.w P.prog maxTime_L (nextL ans)) := by
                    rw [(dToHub.trans dKi).ramExec_eq, simulateQ_ramExec_query' P.w maxTime_L c_q hpQ hPreQ hFitsInQ hDecQ
                      fun ans => ⟨(hNextSpec ans).1, (hNextSpec ans).2.1, (hNextSpec ans).2.2.1⟩]
                    exact OracleComp.bind_congr_of_forall_mem_support _ fun ans _ =>
                      congrArg (simulateQ (restrictAnsAt ansB)) (hNextSpec ans).2.2.2.1.ramExec_eq
                  refine .queryStep regAPtr regALen regAOut regOutLen (.inr kq) rem caps' c_q
                    nextR c_after nextL hSt (dToHub.trans dKi) hpQ hPreQ hFitsInQ hDecQ
                    (by rw [hUnpQ]; exact ⟨by rw [hQAL, ← hE6AL]; exact hLenLeKi, kq, rfl⟩)
                    (by rw [hUnpQ]; simp) hSimR hSimL fun ans => ?_
                  obtain ⟨hF1, hF2L, hAT, dPost, hNLT, hRelN, hpcN, hTcN, hMOutN, hPrN⟩ := hNextSpec ans
                  obtain ⟨_, _, htNR, hHA, hCanA, hFR, _, _, hMpW⟩ := hAnsR ans
                  rw [hBs] at hMpW; simp only [List.head?_cons, Option.some.injEq, Bool.true_eq_false, ↓reduceIte] at hMpW
                  refine ⟨rfl, hF1, hF2L, hAT, dPost, ?_, hHA, hCanA, ?_, ?_, hFR, hRelN, hpcN,
                    ⟨by dsimp [nextR]; omega, htNR⟩, hTcN, hMOutN, hPrN⟩
                  · simp only [Sum.isLeft, Bool.false_eq_true, ↓reduceIte]; exact ⟨hCap1.1, hCap1.2, hNLT⟩
                  · simp only [Sum.isLeft, Bool.false_eq_true, ↓reduceIte]; exact hMpW.1
                  · simp only [Sum.isLeft, Bool.false_eq_true, ↓reduceIte]; exact hMpW.2

/-- `SafeFrom` phase lifting for Bank-2 `relocR2Unit` (`r2InitSeg`, `r2HandleSeg`, `r2FinSeg`). -/
theorem fb3aR2Phase_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC
      (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L W_other : ℕ}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop} :
    ∀ {fuel c_mp w_mp : ℕ} {caps : SixCaps}
      {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        p_R maxTime_R ansB fuel c_R →
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp c_R →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp c_R →
      RAMDataFits P.w c_R.data →
      FB3AR2Rel P caps c_R c_L →
      c_L.pc = basePC + relocR2Off p_R c_R.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
         (caps_ex : SixCaps) (c_mp_ex w_mp_ex : ℕ),
        c_exit.pc = exitPC →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits P.w c_R_end.data →
        FB3AR2Rel P caps_ex c_R_end c_exit →
        unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
        c_mp_ex ≤ c_mp → w_mp_ex ≤ w_mp → caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_exit.time + 12 * c_mp_ex + 140 * caps_ex.2.2.2.2.2 ≤
          c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
        (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
        SafeFrom P ansB maxTime_L (W_other + w_mp_ex) c_exit) →
      SafeFrom P ansB maxTime_L (W_other + w_mp) c_L
  | 0, _, _, _, _, _, hH, _, _, _, _, _, _, _, _, _ => False.elim hH
  | fuel + 1, c_mp, w_mp, caps, c_R, c_L, hH, hCan, hCnt, hWds, hFR, hRel, hpc, hTc, hTime, hExit => by
      have hBkGe := G.bank_ge_32
      have hTcSub : ∀ {s : Finset ℕ},
          s ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) →
          ∀ a ∈ s, a < 4 * bankSz P.w := by
        intro s hs a ha
        rcases Finset.mem_union.1 (hs ha) with ha1 | ha2
        · exact hTc a ha1
        · rw [Finset.mem_Ico] at ha2; omega
      rcases fb3aR2_step P G hPh hDispTgt hLen40 hnKiFit hProg
          hH hCan hCnt hWds hFR hRel hpc hTime with
        ⟨c_R', c_L', hH', hCan', hCnt', hWds', hFR', _, dL, hRel', hpc', hTS, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ |
        ⟨d, s, nextR, nextL, hpL, hsEq, hFitS, hTL1, hNLDef, _, _, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, _, dEx, hPost, hFEnd, hREnd, hpcEx, hOEq, hOB, hTEx, ⟨htLt, htLe⟩, hTcEx, hMEx, hPrEx⟩ |
        ⟨q, _, c_ab, _, _, dAb, hpcAb, hSysAb, hTcAb, hTAb⟩ |
        ⟨rPtr, rLen, rOut, rOutLen, q, rem, caps', c_q, nextR, c_after, nextL, _, dQ, hpQ, hPreQ, hFitsInQ, hDecQ, hqBufQ, hHeadIff, _, _, hBr⟩
      · refine SafeFrom.of_detNonQuery dL (fb3aR2Phase_safe P G hPh hDispTgt hLen40 hnKiFit hProg
          hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
            hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9
              (by omega) h11 (fun a ha => (h12 a ha).trans (hMOut a ha))
              (fun rg hP => (h13 rg hP).trans (hPr rg hP)))
      · refine SafeFrom.of_rand hpL hTL1 (hsEq ▸ hFitS) fun v => ?_
        let v' : Fin (c_R.data.regs s + 1) := Fin.cast (by rw [hsEq]) v
        have hEqCfg : (⟨c_L.pc + 1, c_L.data.set (fR (embStage fb3aJ1 P.hr₂ d)) v.val,
            c_L.time + 1, c_L.queries, c_L.touched⟩ : RAMCfg P.regs) = nextL v' := by
          rw [hNLDef v']; rfl
        rw [hEqCfg]
        obtain ⟨hH', hCan', hCnt', hWds', hFR', hRel', hpc', hTS, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBr v'
        exact fb3aR2Phase_safe P G hPh hDispTgt hLen40 hnKiFit hProg
          hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
            hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9
              (by omega) h11 (fun a ha => (h12 a ha).trans (hMOut a ha))
              (fun rg hP => (h13 rg hP).trans (hPr rg hP))
      · exact SafeFrom.of_detNonQuery dEx
          (hExit out_R c_R_end c_exit caps c_mp w_mp hpcEx hPost hFEnd hREnd hOEq hOB
            le_rfl le_rfl le_rfl (by omega) (hTcSub hTcEx) hMEx hPrEx)
      · exact SafeFrom.of_detNonQuery dAb
          (abortSeg_safe_and_exec P G ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcSub hTcAb) (by omega)).1
      · refine SafeFrom.of_detNonQuery dQ (SafeFrom.of_query hpQ hPreQ hFitsInQ hDecQ hqBufQ fun ans => ?_)
        rcases q with mp | kq
        · have hHeadTrue : (unpackWords P.w c_q.data.mem (c_q.data.regs rPtr)
              (c_q.data.regs rLen)).head? = some false := hHeadIff.2 rfl
          have hBrAns := hBr ans
          dsimp only [Sum.isLeft] at hBrAns; simp only [↓reduceIte] at hBrAns
          obtain ⟨hAfDef, hF1, hF2, hAfT, dPost, ⟨hCMp1, hWMpLe, hCapTotEq, hTS⟩,
            hH', hCan', hCnt', hWds', hFR', hRel', hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
          have hAfT' : c_q.time + 1 + wordsFor P.w (c_q.data.regs rLen) +
              (packBits P.w (BitCodec.encode (⟨Sum.inl mp, ans.1⟩ :
                Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, _))).length ≤ maxTime_L := by
            rw [hAfDef] at hAfT; exact hAfT
          refine ⟨hF1, hF2, hAfT', ?_⟩
          simp only [hHeadTrue, ↓reduceIte]
          refine ⟨by omega, ?_⟩
          have hSubEq : W_other + w_mp -
              (wordsFor P.w (c_q.data.regs rLen) +
                (packBits P.w (BitCodec.encode (⟨Sum.inl mp, ans.1⟩ :
                  Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, _))).length) =
              W_other + (w_mp - (wordsFor P.w (c_q.data.regs rLen) +
                (packBits P.w (BitCodec.encode (⟨Sum.inl mp, ans.1⟩ :
                  Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, _))).length)) := by omega
          rw [hSubEq, ← hAfDef]
          exact SafeFrom.of_detNonQuery dPost
            (fb3aR2Phase_safe P G hPh hDispTgt hLen40 hnKiFit hProg
              hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
              fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
                hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6
                  (by omega) (by omega) (by omega) (by omega) h11
                  (fun a ha => (h12 a ha).trans (hMOut a ha))
                  (fun rg hP => (h13 rg hP).trans (hPr rg hP)))
        · have hHeadFalse : (unpackWords P.w c_q.data.mem (c_q.data.regs rPtr)
              (c_q.data.regs rLen)).head? ≠ some false := fun h => by
            have := hHeadIff.1 h; simp at this
          have hBrAns := hBr ans
          dsimp only [Sum.isLeft] at hBrAns; simp only [Bool.false_eq_true, ↓reduceIte] at hBrAns
          obtain ⟨hAfDef, hF1, hF2, hAfT, dPost, ⟨hCap1, hCapDec, hTS⟩,
            hH', hCan', hCnt', hWds', hFR', hRel', hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
          have hAfT' : c_q.time + 1 + wordsFor P.w (c_q.data.regs rLen) +
              (packBits P.w (BitCodec.encode (⟨Sum.inr kq, ans.1⟩ :
                Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, _))).length ≤ maxTime_L := by
            rw [hAfDef] at hAfT; exact hAfT
          refine ⟨hF1, hF2, hAfT', ?_⟩
          simp only [hHeadFalse, ↓reduceIte, ← hAfDef]
          exact SafeFrom.of_detNonQuery dPost
            (fb3aR2Phase_safe P G hPh hDispTgt hLen40 hnKiFit hProg
              hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
              fun out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
                hExit out_R c_R_end c_ex caps_ex c_mp_ex w_mp_ex h1 h2 h3 h4 h5 h6
                  h7 h8 (by omega) (by omega) h11
                  (fun a ha => (h12 a ha).trans (hMOut a ha))
                  (fun rg hP => (h13 rg hP).trans (hPr rg hP)))

/-- `DEqS`-level observational equivalence for Bank-2 `relocR2Unit` (`r2InitSeg`, `r2HandleSeg`,
`r2FinSeg`). -/
theorem fb3aR2Phase_deq {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {p_R : RAMProgram P.R₂.r} {phIdx basePC exitPC : ℕ} (hPh : phIdx < 3)
    (hDispTgt : ([P.r2InitDisp, P.r2HandleDisp, P.r2FinDisp][phIdx]'hPh) = relocR2DispPC basePC p_R)
    (hLen40 : p_R.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    (hProg : ProgAt P.prog basePC
      (relocR2Unit P.hr₂ phIdx basePC exitPC P.kiCapHubPC P.abortPC p_R))
    {maxTime_R Q_R S_R maxTime_L : ℕ}
    {post_R : List Bool → RAMSnapshot P.R₂.r → Prop}
    {F_cont : List Bool → RAMSnapshot P.R₂.r → SixCaps →
      OracleComp (unifSpec + MainSecurity.specAnsAt (keyIndSpec S) ansK) Bool} :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    ∀ {fuel c_mp w_mp : ℕ} {caps : SixCaps}
      {c_R : RAMCfg P.R₂.r} {c_L : RAMCfg P.regs},
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R Q_R S_R ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) post_R fuel c_R →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs =>
          match qbs with
          | false :: _ => True
          | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        p_R maxTime_R ansB fuel c_R →
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel c_mp c_R →
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R ansB fuel w_mp c_R →
      RAMDataFits P.w c_R.data →
      FB3AR2Rel P caps c_R c_L →
      c_L.pc = basePC + relocR2Off p_R c_R.pc →
      (∀ a ∈ c_L.touched, a < 4 * bankSz P.w) →
      c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L →
      (∀ (out_R : List Bool) (c_R_end : RAMCfg P.R₂.r) (c_exit : RAMCfg P.regs)
         (caps_ex : SixCaps),
        some (some (out_R, c_R_end), caps_ex) ∈
          support (simulateQ simS
            (runRestrictedSixCaps P.n_ki
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R)) caps)) →
        c_exit.pc = exitPC →
        post_R out_R ⟨c_R_end.data, c_R_end.touched⟩ →
        RAMDataFits P.w c_R_end.data →
        FB3AR2Rel P caps_ex c_R_end c_exit →
        unpackWords P.w c_exit.data.mem (c_exit.data.regs regOutPtr)
          (c_exit.data.regs regOutLen) = out_R →
        2 * bankSz P.w ≤ c_exit.data.regs regOutPtr ∧
          c_exit.data.regs regOutPtr + wordsFor P.w (c_exit.data.regs regOutLen) ≤ 3 * bankSz P.w →
        caps_ex.2.2.2.2.2 ≤ caps.2.2.2.2.2 →
        c_exit.time + 140 * caps_ex.2.2.2.2.2 ≤
          c_L.time + 2 * (maxTime_R - c_R.time) + 12 * c_mp + 140 * caps.2.2.2.2.2 + 3 →
        (∀ a ∈ c_exit.touched, a < 4 * bankSz P.w) →
        (∀ addr, (addr < 2 * bankSz P.w ∨ 3 * bankSz P.w ≤ addr) →
          c_exit.data.mem addr = c_L.data.mem addr) →
        (∀ rg, IsR2PreservedReg P rg → c_exit.data.regs rg = c_L.data.regs rg) →
        DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
          (simulateQ simS
            (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_exit)))
          (F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex)) →
      DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
        (simulateQ simS
          (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_L)))
        (simulateQ simS
          (runRestrictedSixCaps P.n_ki
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
              (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w p_R maxTime_R c_R)) caps) >>= fun o =>
          match o with
          | none => pure false
          | some (some (out_R, c_R_end), caps_ex) =>
              F_cont out_R ⟨c_R_end.data, c_R_end.touched⟩ caps_ex
          | some (none, _) => pure false) := by
  intro ansB simS fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c_mp w_mp caps c_R c_L hH hCan hCnt hWds hFR hRel hpc hTc hTime hExit
      have hTcSub : ∀ {s : Finset ℕ},
          s ⊆ c_L.touched ∪ Finset.Ico (2 * bankSz P.w) (3 * bankSz P.w) →
          ∀ a ∈ s, a < 4 * bankSz P.w := by
        intro s hs a ha
        rcases Finset.mem_union.1 (hs ha) with ha1 | ha2
        · exact hTc a ha1
        · rw [Finset.mem_Ico] at ha2; omega
      rcases fb3aR2_step P G hPh hDispTgt hLen40 hnKiFit hProg
          hH hCan hCnt hWds hFR hRel hpc hTime with
        ⟨c_R', c_L', hH', hCan', hCnt', hWds', hFR', hExR, dL, hRel', hpc', _, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ |
        ⟨d, s, nextR, nextL, _, _, _, _, _, hSimR, hSimL, hBr⟩ |
        ⟨out_R, c_R_end, c_exit, hExR, dEx, hPost, hFEnd, hREnd, hpcEx, hOEq, hOB, _, ⟨htLt, htLe⟩, hTcEx, hMEx, hPrEx⟩ |
        ⟨q, nextR, c_ab, hStepNone, hSimR, dAb, hpcAb, hSysAb, hTcAb, hTAb⟩ |
        ⟨_, _, _, _, q, rem, caps', c_q, nextR, _, nextL, hStepSome, _, _, _, _, _, _, _, hSimR, hSimL, hBr⟩
      · rw [dL.ramExec_eq, hExR]
        exact ih hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
            hExit out_R c_R_end c_ex caps_ex (by rwa [hExR]) h1 h2 h3 h4 h5 h6 h7 (by omega) h9
              (fun a ha => (h10 a ha).trans (hMOut a ha))
              (fun rg hP => (h11 rg hP).trans (hPr rg hP))
      · rw [hSimL, hSimR, map_bind, runRestrictedSixCaps_query_inl]
        simp only [simulateQ_bind, bind_assoc]
        refine fb3aDeqS_bind_of_mem_support _ fun v hv => ?_
        obtain ⟨hH', hCan', hCnt', hWds', hFR', hRel', hpc', _, ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBr v
        exact ih hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
          fun out_R c_R_end c_ex caps_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
            hExit out_R c_R_end c_ex caps_ex
              (by rw [hSimR, runRestrictedSixCaps_query_inl, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨v, hv, hMem⟩)
              h1 h2 h3 h4 h5 h6 h7 (by omega) h9
              (fun a ha => (h10 a ha).trans (hMOut a ha))
              (fun rg hP => (h11 rg hP).trans (hPr rg hP))
      · rw [dEx.ramExec_eq, hExR, simulateQ_pure, runRestrictedSixCaps_pure, simulateQ_pure, pure_bind]
        exact hExit out_R c_R_end c_exit caps (by rw [hExR]; simp)
          hpcEx hPost hFEnd hREnd hOEq hOB le_rfl (by omega) (hTcSub hTcEx) hMEx hPrEx
      · obtain ⟨_, c_end, hExAb⟩ := abortSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0)
          P G ansB c_ab hpcAb hSysAb.1 hSysAb.2.1 (hTcSub hTcAb) (by omega)
        rw [dAb.ramExec_eq, hExAb, hSimR, runRestrictedSixCaps_query_inr, hStepNone]
        simp only [simulateQ_pure, map_pure, pure_bind, decodeExecBool, decodeOrDefault, BitCodec.decode]
        exact DEqS.refl _
      · rw [hSimL, hSimR, map_bind, runRestrictedSixCaps_query_inr, hStepSome]
        simp only [simulateQ_bind, bind_assoc]
        refine fb3aDeqS_bind_of_mem_support _ fun ans hans => ?_
        rcases q with mp | kq
        · have hBrAns := hBr ans
          dsimp only [Sum.isLeft] at hBrAns; simp only [↓reduceIte] at hBrAns
          obtain ⟨_, _, _, _, _, ⟨hCMp1, _, hCapEq, _⟩, hH', hCan', hCnt', hWds', hFR', hRel',
            hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
          exact ih hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R c_R_end c_ex caps_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
              hExit out_R c_R_end c_ex caps_ex
                (by rw [hSimR, runRestrictedSixCaps_query_inr, hStepSome, simulateQ_bind,
                      mem_support_bind_iff]
                    exact ⟨ans, hans, hMem⟩)
                h1 h2 h3 h4 h5 h6 (by omega) (by omega) h9
                (fun a ha => (h10 a ha).trans (hMOut a ha))
                (fun rg hP => (h11 rg hP).trans (hPr rg hP))
        · have hBrAns := hBr ans
          dsimp only [Sum.isLeft] at hBrAns; simp only [Bool.false_eq_true, ↓reduceIte] at hBrAns
          obtain ⟨_, _, _, _, _, ⟨hCap1, hCapDec, _⟩, hH', hCan', hCnt', hWds', hFR', hRel',
            hpc', ⟨htLt, htLe⟩, hTc', hMOut, hPr⟩ := hBrAns
          exact ih hH' hCan' hCnt' hWds' hFR' hRel' hpc' (hTcSub hTc') (by omega)
            fun out_R c_R_end c_ex caps_ex hMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
              hExit out_R c_R_end c_ex caps_ex
                (by rw [hSimR, runRestrictedSixCaps_query_inr, hStepSome, simulateQ_bind,
                      mem_support_bind_iff]
                    exact ⟨ans, hans, hMem⟩)
                h1 h2 h3 h4 h5 h6 (by omega) (by omega) h9
                (fun a ha => (h10 a ha).trans (hMOut a ha))
                (fun rg hP => (h11 rg hP).trans (hPr rg hP))

end R2PhaseSim

/-! ## §3. `r1HaltSeg → r2FinSeg → finalHaltSeg` Exit Bridges -/

section R2FinBridge

/-- Shared deterministic `r1HaltSeg → r2FinSeg` entry setup used by both `fb3aR2Fin_roundtrip_safe`
and `fb3aR2Fin_roundtrip_obs`. -/
private theorem fb3aR2Fin_entry_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    {maxTime_L : ℕ} {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs) (b_out : Bool)
    (hpcH : c_h.pc = P.r1HaltPC) (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data) (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hOutDec : decodeOrDefault false (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    ∃ (tF cF wF : ℕ) (c_R0 : RAMCfg P.R₂.r) (c_fin0 : RAMCfg P.regs),
      tF ≤ P.R₂.tFin ∧ tF ≤ T_R2_rem ∧ cF ≤ c_R2_rem ∧ wF ≤ W_R2_rem ∧
      ramLoad P.w snap2 (BitCodec.encode b_out) = some c_R0 ∧
      DetNonQuery P.w P.prog maxTime_L c_h c_fin0 ∧
      c_fin0.pc = P.r2FinPC + relocR2Off P.R₂.finishP c_R0.pc ∧
      c_R0.time = 0 ∧
      c_fin0.time + 2 * (tF - c_R0.time) + 12 * cF + 140 * caps.2.2.2.2.2 + 52 ≤ maxTime_L ∧
      c_fin0.time + 2 * tF + 12 * cF + 140 * caps.2.2.2.2.2 + 12 ≤ maxTime_L ∧
      (∀ a ∈ c_fin0.touched, a < 4 * bankSz P.w) ∧
      RAMDataFits P.w c_R0.data ∧
      FB3AR2Rel P caps c_R0 c_fin0 ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF tF S_R2 ansB
        (fun s => ∀ a ∈ s, a < bankSz P.w) (fun _ _ => True) tF c_R0 ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) P.w
        (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq)
        P.R₂.finishP tF ansB tF c_R0 ∧
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF ansB tF cF c_R0 ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF ansB tF wF c_R0 := by
  intro ansB
  have hBkGe := G.bank_ge_32
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20) q := by
    rintro (mp | kq); exact le_rfl; exact hAnsKLe kq
  obtain ⟨c_R0, c_fin0, hLoad0, dR1H, hpcF0, hc0pc, hc0t, _, hc0r, hMemF0, _, _, hBankF0, hFrF0, _, hTcF0, htF0⟩ :=
    r1HaltSeg_det P G (maxTime := maxTime_L) snap2 c_h hpcH hSysH hMemSnapH (by omega)
  rw [hOutDec] at hLoad0
  obtain ⟨tF, cF, wF, htFDecl, htFLe, hcFLe, hwFLe, ⟨c_R0', hLoadF, hHF⟩, hCanF, hCntF, hWdsF⟩ :=
    kindLoopWithin_finish_spec hLoop b_out
  have hEq0 : c_R0' = c_R0 := Option.some.inj (hLoadF.symm.trans hLoad0); subst c_R0'
  have hKeepF : ∀ rg : Fin P.regs, rg.val ∉ ([3, 16, 57] : List ℕ) → c_fin0.data.regs rg = c_h.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact hFrF0 rg (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val)) (r2_ne_of_val (by fb3aR2_reg_val))
  have hRelF0 : FB3AR2Rel P caps c_R0 c_fin0 :=
    ⟨hSysH.of_eq (hKeepF _ (by fb3aR2_reg_val)) (hKeepF _ (by fb3aR2_reg_val)) (hKeepF _ (by fb3aR2_reg_val))
       (hKeepF _ (by fb3aR2_reg_val)) (hKeepF _ (by fb3aR2_reg_val)) (hKeepF _ (by fb3aR2_reg_val)),
     dR1H.preserves_ramDataFits hFitsH, hBankF0,
     (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.1, (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.2.1,
     (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.2.2.1, (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.2.2.2.1,
     (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.2.2.2.2.1, (hKeepF _ (by fb3aR2_reg_val)).trans hCapsH.2.2.2.2.2,
     fun i => (hKeepF _ (by fb3aR2_reg_val)).trans ((hEmbR2H i).trans (congrFun hc0r i).symm), hMemF0⟩
  have hTcF0' : ∀ a ∈ c_fin0.touched, a < 4 * bankSz P.w := fun a ha => by
    have ha1 := hTcF0 ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha1
    rcases ha1 with (rfl | haH) | (rfl | rfl)
    · exact hAPtrLt
    · exact hTcH a haH
    · omega
    · omega
  exact ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, htFLe, hcFLe, hwFLe, hLoadF, dR1H,
    by rw [hpcF0, hc0pc, relocR2Off_zero, Nat.add_zero], hc0t, by rw [hc0t]; omega, by omega,
    hTcF0', ramDataFits_ramLoad hFitsSnap hLoad0, hRelF0,
    fb3aRamRunHaltsAt_mono_ans_mem hAnsLe (fun _ hs a ha => lt_of_lt_of_le (hs a ha) hSR2Le) hHF,
    fb3aRamCanonQueriesWhere_mono_ans hAnsLe (hCanF c_R0 hLoadF),
    fb3aRamMPrimCountAt_mono_ans hAnsLe (hCntF c_R0 hLoadF),
    fb3aRamMPrimWordsAt_mono_ans hAnsLe (hWdsF c_R0 hLoadF)⟩

/-- `SafeFrom` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`. -/
theorem fb3aR2Fin_roundtrip_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (ansK : KeyIndQuery S → ℕ) (hAnsKLe : ∀ kq, ansK kq ≤ 2 ^ 20)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L W_other : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs)
    (hpcH : c_h.pc = P.r1HaltPC)
    (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data)
    (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    SafeFrom P ansB maxTime_L (W_other + W_R2_rem) c_h := by
  intro ansB
  obtain ⟨tF, cF, wF, c_R0, c_fin0, _, _, _, hwFLe, _, dR1H, hpcF0, hc0t, hT1, hT2, hTcF0', hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    fb3aR2Fin_entry_prep P G ansK hAnsKLe S_R2 hSR2Le c_h _ hpcH hSysH hFitsH hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt rfl hTcH hLoop hTimeH
  obtain ⟨_, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  refine SafeFrom.of_detNonQuery dR1H (SafeFrom.mono_words ?_ (by omega : W_other + wF ≤ W_other + W_R2_rem))
  exact fb3aR2Phase_safe P G (phIdx := 2) (by decide) rfl hLen40 hnKiFit hFinP hHF hCanF hCntF hWdsF hFR0 hRelF0 hpcF0 hTcF0' hT1
    fun out_R _ c_ex _ _ _ hpcEx _ _ hREx hOEq hOB _ _ _ htEx hTcEx _ _ =>
      (finalHaltSeg_safe_and_exec P G ansB c_ex out_R hpcEx hREx.1.1 hREx.1.2.1 hOEq (by omega) hTcEx (by rw [hc0t] at htEx; omega)).1

/-- `DEqS` exit bridge from `r1HaltPC` through `r1HaltSeg → r2FinSeg → finalHaltSeg`
matching `fb3aObsFinComp`. -/
theorem fb3aR2Fin_roundtrip_obs {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (P : FB3AParams) (G : FB3AGeom P.w P.slotWords)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (S_R2 : ℕ) (hSR2Le : S_R2 ≤ bankSz P.w)
    (hLen40 : P.R₂.finishP.length < 2 ^ 40)
    (hnKiFit : P.n_ki + 1 < 2 ^ P.w)
    {maxTime_L : ℕ}
    {snap2 : RAMSnapshot P.R₂.r} {caps : SixCaps}
    {fuel_bh c0 c1 T_R2_rem c_R2_rem W_R2_rem : ℕ}
    (c_h : RAMCfg P.regs) (b_out : Bool)
    (hpcH : c_h.pc = P.r1HaltPC)
    (hSysH : FB3ASysInv P c_h.data)
    (hFitsH : RAMDataFits P.w c_h.data)
    (hFitsSnap : RAMDataFits P.w snap2.data)
    (hCapsH : c_h.data.regs fbCapR2Mp = caps.1 ∧ c_h.data.regs fbCapRo = caps.2.1 ∧
      c_h.data.regs fbCapSend = caps.2.2.1 ∧ c_h.data.regs fbCapRecv = caps.2.2.2.1 ∧
      c_h.data.regs fbCapOn = caps.2.2.2.2.1 ∧ c_h.data.regs fbCapTot = caps.2.2.2.2.2)
    (hEmbR2H : ∀ i : Fin P.R₂.r, c_h.data.regs (fR (embStage fb3aJ1 P.hr₂ i)) = snap2.data.regs i)
    (hMemSnapH : ∀ u < bankSz P.w, c_h.data.mem (2 * bankSz P.w + u) = snap2.data.mem u)
    (hAPtrLt : c_h.data.regs regAPtr < 4 * bankSz P.w)
    (hOutDec : decodeOrDefault false
      (unpackWords P.w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen)) = b_out)
    (hTcH : ∀ a ∈ c_h.touched, a < 4 * bankSz P.w)
    (hLoop : KindLoopWithin (Pt := Pt) S ℓ P.w P.nIO S_R2 P.R₂ fuel_bh c0 c1
      T_R2_rem c_R2_rem W_R2_rem snap2)
    (hTimeH : c_h.time + 2 * T_R2_rem + 12 * c_R2_rem + 140 * caps.2.2.2.2.2 + 70 ≤ maxTime_L) :
    let ansK := keyIndAnsBudget S
    let ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) ansK
    let simS := fb3aSimMPrimShort hPt MP hP hSpqr (keyIndSpec S) ansK
    DEqS (advCoin (MainSecurity.specAnsAt (keyIndSpec S) ansK))
      (simulateQ simS
        (decodeExecBool <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.prog maxTime_L c_h)))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aObsFinComp P S MP (b_out, some (snap2, caps, fuel_bh, c0, c1)))) := by
  intro ansK ansB simS
  obtain ⟨tF, cF, wF, c_R0, c_fin0, htFDecl, _, _, _, hLoadF, dR1H, hpcF0, hc0t, hT1, hT2, hTcF0', hFR0, hRelF0, hHF, hCanF, hCntF, hWdsF⟩ :=
    fb3aR2Fin_entry_prep P G ansK (fun _ => by unfold ansK keyIndAnsBudget; omega) S_R2 hSR2Le c_h b_out hpcH hSysH hFitsH hFitsSnap hCapsH hEmbR2H hMemSnapH hAPtrLt hOutDec hTcH hLoop hTimeH
  obtain ⟨_, _, _, _, _, _, hFinP, _⟩ := P.prog_segments
  rw [dR1H.ramExec_eq]; unfold fb3aObsFinComp; rw [simulateQ_bind]
  have hRew := fb3aRunPhaseCapMP_evalRAMPhase_eq_ramExec P.n_ki hPt MP hP hSpqr ansK hLoadF htFDecl hHF caps (G := fun p => pure (decodeOrDefault false p.1.1))
  have hRHS :
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (fb3aRunPhaseCapMP P.n_ki MP (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w RAMMacros.none P.R₂.finishP P.R₂.tFin snap2 (BitCodec.encode b_out)) caps) >>= fun o =>
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (match o with | none => pure false | some ((out_R, _), _) => pure (decodeOrDefault false out_R))) =
      (simulateQ simS (runRestrictedSixCaps P.n_ki (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) P.w P.R₂.finishP tF c_R0)) caps) >>= fun o =>
        match o with | none => pure false | some (some (out_R, _), _) => pure (decodeOrDefault false out_R) | some (none, _) => pure false) := by
    refine Eq.trans ?_ (hRew.trans ?_)
    · exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by rcases o with _ | ⟨⟨_, _⟩, _⟩ <;> simp
    · exact OracleComp.bind_congr_of_forall_mem_support _ fun o _ => by rcases o with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
  rw [hRHS]
  exact fb3aR2Phase_deq P G hPt MP hP hSpqr ansK (phIdx := 2) (by decide) rfl hLen40 hnKiFit hFinP
    (maxTime_L := maxTime_L) (F_cont := fun out_R _ _ => pure (decodeOrDefault false out_R)) hHF hCanF hCntF hWdsF hFR0 hRelF0 hpcF0 hTcF0' hT1
    fun out_R _ c_ex _ _ hpcEx _ _ hREx hOEq hOB _ htEx hTcEx _ _ => by
      obtain ⟨_, b_res, c_end, hExFin, hDecFin⟩ :=
        finalHaltSeg_safe_and_exec (maxTime := maxTime_L) (W_rem := 0) P G ansB c_ex out_R hpcEx hREx.1.1 hREx.1.2.1 hOEq (by omega) hTcEx (by rw [hc0t] at htEx; omega)
      rw [hExFin]; simp only [simulateQ_pure, map_pure, decodeExecBool, hDecFin]; exact DEqS.refl _

end R2FinBridge

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortExecR2
