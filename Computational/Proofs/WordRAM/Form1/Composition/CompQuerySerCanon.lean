/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CompCanonG`, `GenCanonCF`, `PrimCanonC`, `QueryCodeCanonOn` in statements)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`concreteCompileComp_canonOn_on` / `LoopCanonOK` in statements)
public import Computational.Proofs.WordRAM.Compile.CanonLoops
-- proof-setup: allow-public-import (`compKindQueryCode`, `prefixLiftQueryCode`, `rrGuardBlk` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`compCostAtL` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
-- proof-setup: allow-public-import (`qBufWE`, `qBufW`, `qBufWD` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec

/-!
# Canonical Query-Buffer Sidecar for `CompQuerySer` (`CompQuerySerCanon`, C11B)
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMStep
  Fits ShortAnsAt wordsFor packBits writeWords unpackWords ramStep ramStepWithin ramInstrPreCost)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface atomicSig recvResultT recvResultDec
  E2ESessionTag keyIndRdec)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs)
open _root_.SignalPqxdh (Setup keyIndSpec)
open RamLib.Instr (queryCfg queryOK)
open RamLib.Run (InR runIn runInK runIn_step runIn_out mem_support_ramStep_of_ramStepWithin
  ramInstrPreCost_le_of_next)
open RamLib.Spec (BlockAt BlockSpec)
open Compile.Touched.RunOrHalt (ramInstrPreCost_pos)
open Compile.Interface (numRegs regHp regFp wireSpec AnsPred wireEval)
open Compile.Phase (regX regC regT)
open Compile.QueryG (regD regQ qEnc envHead envHead_cons TailPre queryCfg_regs_ne
  queryCfg_regs_outLen runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords)
open Compile.QueryGN (DesFOKN)
open Compile.Spec (FramePre)
open Compile.SpecG (CompOKG)
open Compile.ExprCompile (ExtCode Gen)
open Compile.CompCompile (CompXB compileComp compLen compReq)
open Compile.ExprCompileOn (ExtOKOn)
open Compile.ExtAssembleC (asmExtCodeC QueryCode SampCode SampCodeOK CompMapCfmCode
  concreteExtCodeC concreteCompMapCfmCode)
open Compile.CodeSizeDepth (CompOps ExprOps)
open Compile.CompCompileOn (QueriesIn)
open Compile.MacroExtDet (QFree isQuery)
open Compile.MacroWord.Nav (fits_mono)
open Compile.CanonQueries (RunCanonFuel RunCanonWhere ExprGenOKF GenCanonCF PrimCanonC
  QueryCodeCanonOn LoopCanonOK WireQDom runCanonWhere_out runCanonWhere_det_seq genCanon_ret
  genCanon_bind genCanon_ite genCanon_caseOpt genCanon_caseSum asmCompileComp_canonOn_on)
open Compile.CanonLoops (concreteLoopCanonOK)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eWireBij modelRawTbl)
open Form1.RestrictSupport (supportWhere supportWhere_subset_support supportWhere_pure)
open Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Form1.Composition.Inst1 (compKindIface compKindBij)
open Form1.Composition.Inst2 (prefixLiftIface prefixWireBij instBitCodecPrefixLiftDom
  e2eActiveTag isNonHmacE2EOp)
open Form1.Composition.CompQuerySer (AGuardOKAt NSerS codeQueryNS codeQueryNS_length
  codeQueryNS_parts compKindAnsPred compKindBij_sigma_split compKindQueryCode desFOKN_drop_fits
  e2eOpCod_adm e2eOpCod_layEnc e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_rawExt e2eOpGQ
  e2eOpLQ e2eOpXQ e2eOpRawExt e2eOpSer e2eOpSer_bits e2eSessChalSer e2eSessChalSer_bits
  instBitCodecCompKindDom isDynAnsE2EOp isPow8E2EOp isPow8E2EOp_eq_iff keyIndChalSer
  keyIndChalSer_bits keyIndRespDesCode_length keyIndResp_desFOKN kindWireAnsEnc
  mem_eq_writeWords_self nwSerCodeS nwSerCodeS_length optBaseTailDesCode_length optBaseTailTD
  optBaseTailTD_mono optBaseTail_desFOKN optRecvResult_layEnc optRecvResult_valFitsW
  prefixLiftAnsPred prefixLiftQueryCode prefixWireAnsEnc prefixWireBij_sigma_split ptWidth
  qSeg1S_exec queryHeadS_det queryPrimOKN_stk queryTailN_at rrFitsW rrGuardBlk rrGuardBlk_length
  rrGuardLen rrGuardOKAt rrGuardTime sLayKDesCode sLayKDesCode_length sLayKDesLen sLayK_desFOKN
  sLayK_desFOKN_of_fits shortAnsAt_kindWire_iff shortAnsAt_prefixWire_iff wordBaseDesCode
  wordBaseDesLen wordBaseDesCode_length wordBaseTD wordBaseTD_mono wordBase_desFOKN_cap17
  zeroLenGuardBlk zeroLenGuardBlk_length zeroLenGuardOKAt)
open Form1.Composition.HaltedCompBounds (compCostAtL compCostAtL_le_cost compileExpr_okAtL)
open Form1.Composition.HaltedKindPhaseWords (qBufWD wordsFor_mono_w packBits_length_le_wordsFor
  qBufWE_imp_qBufWD)
open Form1.CompositionCodecsLawful (lawful_kindWire_domain lawful_prefixWire_domain)
open Native.SerI (SerKeepN)
open Native.DesCost (layK ndesTD ndesTD_mono)
open Native.SessLay (sLay sLay_layEnc)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13)
open Native.PqLay (aEnc)
open Native.Layout (Lay layEnc)
open DslWordCodecProofs (packBits_length packBits_length_le)

private theorem fne_of {a b : Fin numRegs} (h : Nat.beq a.val b.val = false) : a ≠ b :=
  fun e => by subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
local notation "fne" => fne_of rfl
local notation "RIs" => List (RAMInstr numRegs)
local notation "RCfg" => RAMCfg numRegs
local notation "RProg" => RAMProgram numRegs
local notation "M0" => RAMMacros.none
local notation "CKI" => Inst1.compKindIface
local notation "PLI" => Inst2.prefixLiftIface
local notation "KIJ" => Inst1.e2eKeyIndTargetIfaceR
local notation "KIB" => Inst1.e2eKeyIndWireBijR
local notation "SJ" => Inst2.e2eSessionTargetIfaceR
local notation "SB" => Inst2.e2eSessionWireBijR
local notation "RR" => CryptoGames.SM.RecvResult
local notation "bEnc" => BitCodec.encode
local notation "BufP" => ℕ → List Bool → Prop
set_option quotPrecheck false in
local notation:max "PPred " I:arg => ∀ q : (Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)), OracleSpec.Range (wireSpec I) q → Prop
set_option quotPrecheck false in
local notation:max "QPred " I:arg => ∀ g : Iface.Tag I, Ty.denote (Iface.dom I g) → Prop
set_option quotPrecheck false in
local notation:max "EncFn " S:arg => (b : Sig.Base S) → Sig.den S b → List Bool
set_option quotPrecheck false in
local notation:max "WDom " I:arg => Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)
set_option quotPrecheck false in
local notation:max "WPair " I:arg => Σ q : (Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)), OracleSpec.Range (wireSpec I) q
local notation:max "E2EOp " ℓ:arg Pt:arg MP:arg =>
  Ops.Op (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt)
    (ModelPrimArgs.P MP) (CryptoVerification.E2E.RAM.SessPrimArgs.C (ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.K (ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.decT (ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.encT (ModelPrimArgs.sp MP)))

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) : m ≤ ndesTD L w m := by
  unfold ndesTD; have := Nat.mul_le_mul_right (m + 1) (show 1 ≤ layK L + 1 by omega); omega

/-! ## §1. `QFree`-guard abort lemma & `PrimCanonC` over `codeQueryNS` -/

section AbortAndPrimCanon

private theorem ramStepWithin_mono_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t₁ t₂ : ℕ} {M : RAMMacros} (hle : t₁ ≤ t₂) (p : RAMProgram r) {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₁ p c)) :
    c'.time ≤ t₁ ∧ c.time < c'.time ∧ RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₂ p c) := by
  have hraw := mem_support_ramStep_of_ramStepWithin w M t₁ p c c' h
  unfold ramStepWithin at h ⊢; rcases hp : p[c.pc]? with _ | instr
  · simp only [hp, support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
  · simp only [hp] at h ⊢; split_ifs at h with hpre
    · have := ramInstrPreCost_pos w M instr c.data.regs
      have := ramInstrPreCost_le_of_next w M p hp hraw.1
      simp only [show c.time + ramInstrPreCost w M instr c.data.regs ≤ t₂ by omega, ↓reduceIte]
      exact ⟨hraw.2, by omega, (mem_support_bind_iff _ _ _).2
        ⟨.next c', hraw.1, by simp only [hraw.2.trans hle, ↓reduceIte, support_pure, Set.mem_singleton_iff]⟩⟩
    · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h

/-- Aborting `QFree` guard region: if `is` is `QFree` at `[a, a + is.length)` and `runIn`
with deadline `tLim ≥ maxTime` never exits with `some x`, `c` satisfies `RunCanonWhere`. -/
theorem runCanonWhere_of_qfree_abort {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (hqf : QFree is)
    {maxTime tLim : ℕ} (hle : maxTime ≤ tLim) :
    ∀ c : RAMCfg r, InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w M0 p a (a + is.length) tLim c)) →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ fuel (c : RAMCfg r), InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w M0 p a (a + is.length) tLim c)) →
      RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from fun c hc hab f => hfuel f c hc hab
  intro fuel; induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro c hc hab _
    have hk : c.pc - a < is.length := by simp only [InR] at hc; omega
    have hp : p[c.pc]? = some is[c.pc - a] := by
      have h1 := hb (c.pc - a) hk
      rwa [show a + (c.pc - a) = c.pc by simp only [InR] at hc; omega, List.getElem?_eq_getElem hk] at h1
    refine ⟨?_, fun st hst => ?_⟩
    · have hnq := hqf is[c.pc - a] (List.getElem_mem hk)
      rw [hp]; cases hins : is[c.pc - a] <;> simp only [hins, isQuery, Bool.true_eq_false] at hnq ⊢
    · cases st with
      | halt _ _ | fault => trivial
      | next c' =>
        obtain ⟨hc'le, hlt, hstep2⟩ := ramStepWithin_mono_next hle p (supportWhere_subset_support P _ hst)
        have hab' : ∀ x, some x ∉ support (runIn (spec := spec) w M0 p a (a + is.length) tLim c') :=
          fun x hx => hab x (by
            rw [runIn_step w M0 p a (a + is.length) tLim c hc (by omega)]
            exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hstep2, by simpa only [runInK, hlt, ↓reduceIte] using hx⟩)
        exact ih c' (by
          by_contra hout
          exact hab' c' (by rw [runIn_out w M0 p a (a + is.length) tLim c' hout, support_pure]; exact Set.mem_singleton _)) hab'

private theorem supportWhere_ramStepWithin_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop} {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r)
    {c c' : RAMCfg r} {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w M0 maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧ queryOK (spec := spec) w c o q a ∧ c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst; split_ifs at hst with hpre
  · have hraw : ramStep (spec := spec) w M0 p c =
        (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
          liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q)) >>= fun a =>
            if queryOK (spec := spec) w c o q a
            then pure (RAMStep.next (queryCfg (spec := spec) w c ptr len o ol q a)) else pure .fault
         else pure .fault) := by
      simp only [ramStep, hp, queryOK]; split_ifs <;> [simp only [hdec]; skip] <;> rfl
    rw [hraw] at hst; split_ifs at hst with hfit
    · simp only [bind_assoc] at hst
      obtain ⟨a, hP, ha⟩ := (Form1.Composition.HaltedKindPhaseHalt.mem_supportWhere_query_inr_bind q).1 hst
      split_ifs at ha with hok
      · rw [pure_bind] at ha; dsimp only at ha; split_ifs at ha with htm
        · rw [supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha; exact ⟨a, hP, hok, ha⟩
        · simp only [supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at ha
      · simp only [pure_bind, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at ha
    · simp only [pure_bind, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst
  · simp only [supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

section QueryCanonSec

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

/-- Time-monotonicity for **`PrimCanonC`**. -/
theorem primCanonC_mono_time {P : PPred I} {Q : QPred I} {qBufOK : BufP}
    {w : ℕ} {enc : EncFn S} {A : AnsPred I} {g : Gen} {len req : ℕ}
    {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₁) (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ => let ⟨t, htb, hok⟩ := h.2 Δ; ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

open Classical in
private theorem queryPrimCanon_stk (P : PPred I) (Q : QPred I) (qBufOK : BufP)
    {w stk ext : ℕ} {enc : EncFn S} {A : AnsPred I} (hw : 0 < w)
    (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) []) {guardC desC : ℕ → RIs}
    {lG lD : ℕ} (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG) {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    (hbits : ∀ x, S0.bits x = qEnc I g x) (hDomLaw : LawfulBitCodec (WDom I))
    (hG : ∀ p o, BlockAt p o (guardC o) → AGuardOKAt w M0 ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ p o hb, BlockAt p o (desC o) → DesFOKN (spec := wireSpec I) w M0 enc p o lD hb regC regQ regT regX (· = regFp) (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧ bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = qEnc I g x ++ bs)
    (hL : ∀ x y, A g x y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x → qBufOK (qEnc I g x).length (qEnc I g x)) :
    let lS := 5 + S0.len + 5; let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only; let lS := 5 + S0.len + 5; let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  have hdec : ∀ x, BitCodec.decode (α := WDom I) (qEnc I g x) = some (⟨g, x⟩, []) :=
    fun x => by simpa only [List.append_nil] using hDomLaw ⟨g, x⟩ []
  obtain ⟨_, hOK2⟩ := queryPrimOKN_stk (O := O) (ext := ext) (M := M0) hw g S0 hlG hlD (KeepD := (· = regFp)) rfl hbits hdec hG hD hsplitN hL hmG hmD
  refine ⟨codeQueryNS_length hlS hlG hlD, fun Δ => ?_⟩
  obtain ⟨time, htle, hcomp⟩ := hOK2 Δ
  refine ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14,
    fun _ _ => le_rfl, fun p offs dst room o hroom hblk => ⟨CompOKG.mono_time (hcomp p offs dst room o hroom hblk)
      (fun ρ => by cases ρ with | cons x ρ' => simpa only [envHead_cons] using htle x ρ'), ?_⟩⟩
  intro ρ hb maxTime c hpc hpre _ hQ; cases ρ with | cons x ρ' =>
  have hQx : Q g x := by
    change WireQDom I A Q (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))) at hQ
    rw [WireQDom, construct_query] at hQ; exact hQ.1
  obtain ⟨hB1, hBS, hIQ, hBG, hB3, hBD, hB4⟩ := codeQueryNS_parts hlS hlG hlD hblk
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14
  have hpreY : FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1) c :=
    Compile.Compose.FramePre.mono_head (by simpa only [envHead_cons] using hpre) (by dsimp only [Y1]; omega)
  obtain ⟨gHead, hHeadB⟩ := queryHeadS_det (spec := wireSpec I) (M := M0) (hb := hb) (dst := dst) (room := room)
    (Y1 := Y1) hw S0 x ρ' (by dsimp only [Y1, tS]; omega) hB1 hBS
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hHeadB c hpc hpreY fun hpc1 hpost1 => ?_
  set c₁ := gHead c; obtain ⟨-, ⟨-, -, h0, _, _, hfit0, -⟩, ⟨ws, ⟨hws, hregQ⟩, _, hW1, _, hcur, hhp, -, hKp⟩⟩ := hpost1
  obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
  have hQ_eq : c₁.data.regs regQ = (qEnc I g x).length := by rw [hregQ, hbits x]
  have hws_eq : ws = packBits w (qEnc I g x) := by rw [hws, hbits x]
  have hhp_eq : c₁.data.regs regHp = c.data.regs regHp + stk := hhp.trans hHp1
  have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) = qEnc I g x := by
    have hmem : c₁.data.mem = writeWords c₁.data.mem (c₁.data.regs regHp) ws := by rw [hhp_eq, ← hC1]; exact mem_eq_writeWords_self hW1
    conv_lhs => rw [hmem]
    obtain ⟨_, -, he⟩ := DslWordCodecProofs.packBits_spec hw (qEnc I g x)
    rw [unpackWords_writeWords_take _ _ _ (by rw [hQ_eq, hws_eq, ← packBits_length hw]), hws_eq, hQ_eq, he]; exact List.take_left
  have hqle : (qEnc I g x).length ≤ tS x := by have := S0.bits_le_time x; rw [← hbits x]; dsimp only [tS]; omega
  have hplen_le := (packBits_length_le hw _).trans hqle
  have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ Native.SerI.serKeepN_regFp_regQ, hFp1]
  have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hhp_eq, hws_eq]
  have hF_c1 : Fits w (c₁.data.regs regHp + Y1) := by rw [hhp_eq]; exact fits_mono hfit0 (by dsimp only [Y1]; omega)
  let qc := fun a => queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a
  have hne : ∀ a (i : Fin numRegs), i ≠ regT → (qc a).data.regs i = c₁.data.regs i := fun _ _ hi => queryCfg_regs_ne hi
  rintro (_ | f); · trivial
  intro _; refine ⟨by rw [hpc1, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx, fun st hst => ?_⟩
  cases st with
  | halt _ _ | fault => trivial
  | next c₂ =>
    obtain ⟨a, _, hok_a, rfl⟩ := supportWhere_ramStepWithin_query w maxTime p (by rw [hpc1]; exact hIQ) (by rw [hbuf_eq]; exact hdec x) hst
    by_cases ha : A g x a
    · obtain ⟨bs, hIn, hbsL, hsp⟩ := hsplitN x a ha
      obtain ⟨gK, hKB⟩ := queryTailN_at hw g x a ha (hG p _ hBG) hB3 (Keep := (· = regFp)) rfl (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      have hLa := hL x a ha; have hpk := (packBits_length_le hw _).trans hLa; have hdm := hmD hbsL
      have hTpre : TailPre w (bEnc (⟨⟨g, x⟩, a⟩ : WPair I)) (qEnc I g x) hb dst (tD bs.length) (qc a) ∧
          Fits w ((qc a).data.regs regC + (qEnc I g x).length + ext) :=
        ⟨⟨⟨queryCfg_regs_outLen, by rw [hne a regC fne]; exact wordsAt_writeWords _ _ _,
           by rw [hne a regC fne, hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)⟩,
          by rw [hne a regQ fne]; exact hQ_eq, by rw [hne a regC fne, hne a regHp fne]; exact hC_eq,
          h0, by rw [hne a regHp fne, hhp_eq]; omega, by rw [hne a regFp fne, hfp_eq]; omega,
          by rw [hne a regC fne, hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)⟩,
         by rw [hne a regC fne, hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)⟩
      exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hKB
        (qc a) (by simp only [qc, queryCfg, hpc1, lS]) hTpre fun _ _ => runCanonWhere_out (wireSpec I) P w qBufOK p o
          (o + (lS + lG + lD + 14)) maxTime _ (by simp only [InR]; omega)) f
    · have hbad : runIn (spec := wireSpec I) w M0 p (o + (6 + lS) + 1) (o + (6 + lS) + 1 + lG) maxTime (qc a) = pure none := by
        obtain ⟨_, hGB⟩ := hG p _ hBG x a (spec := wireSpec I)
        refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp only [ha, ↓reduceIte])) le_rfl (qc a)
          (by simp only [qc, queryCfg, hpc1, lS]) ⟨⟨queryCfg_regs_outLen, by rw [hne a regC fne]; exact wordsAt_writeWords _ _ _,
            by rw [hne a regC fne]; exact hok_a.2⟩, by rw [hne a regQ fne]; exact hQ_eq,
            by rw [hne a regC fne, hne a regQ fne, hQ_eq, hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)⟩ maxTime
      exact runCanonWhere_of_qfree_abort (wireSpec I) P w qBufOK p (guardC (o + (6 + lS) + 1)) hBG (hqfG _) le_rfl (qc a)
        (by simp only [InR, qc, queryCfg, hpc1, hlG, lS]; omega)
        (fun _ hy => by rw [hlG, hbad, support_pure, Set.mem_singleton_iff] at hy; exact nomatch hy) f

open Classical in
private theorem zeroLenPrimCanon_stk (P : PPred I) (Q : QPred I) (qBufOK : BufP)
    {w stk ext gCap : ℕ} {enc : EncFn S} {A : AnsPred I} (hw : 0 < w)
    (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) []) {desC : ℕ → RIs} {lD : ℕ}
    (hlD : ∀ o, (desC o).length = lD) (hCapLe : gCap ≤ ext) {tD : ℕ → ℕ}
    (hbits : ∀ x, S0.bits x = qEnc I g x) (hDomLaw : LawfulBitCodec (WDom I))
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ p o hb, BlockAt p o (desC o) → DesFOKN (spec := wireSpec I) w M0 enc p o lD hb regC regQ regT regX (· = regFp) (I.cod g) tD In)
    (ansEnc : (x : (I.dom g).denote) → (I.cod g).denote → List Bool)
    (hAiff : ∀ x y, A g x y ↔ (ansEnc x y).length ≤ gCap)
    (hSplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = qEnc I g x ++ ansEnc x y)
    (hIn : ∀ x y, A g x y → In (ansEnc x y) y) (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x → qBufOK (qEnc I g x).length (qEnc I g x)) :
    let lS := 5 + S0.len + 5; let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) (zeroLenGuardBlk gCap) desC lS 6)
      (lS + 6 + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + ((qEnc I g x).length + ext) + ext + 5 + tD gCap + 14) :=
  queryPrimCanon_stk (O := O) (A := A) P Q qBufOK (ext := ext) hw g S0 (zeroLenGuardBlk_length gCap) hlD
    (fun _ => by ram_qfree [zeroLenGuardBlk]) (Nat.succ_pos _)
    (L := fun x => (qEnc I g x).length + ext) (LAns := fun _ => gCap) (tG := fun _ => 5) (tD := tD)
    hbits hDomLaw (fun _ _ hblk => zeroLenGuardOKAt g (fun x y => (ansEnc x y).length) hAiff (fun x y => by rw [hSplit x y, List.length_append]) hCapLe hblk)
    hD (fun x y hA => ⟨ansEnc x y, hIn x y hA, (hAiff x y).1 hA, hSplit x y⟩)
    (fun x y hA => by rw [hSplit x y, List.length_append]; have := (hAiff x y).1 hA; omega) (fun _ _ _ => le_rfl) hmD hBuf

end QueryCanonSec

private theorem e2eOpRawExt_eq {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} (o : E2EOp ℓ Pt MP) (n : ℕ) :
    e2eOpRawExt ℓ o n = if isDynAnsE2EOp o then n + (18 * ℓ + 2 ^ 18) else e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | _)) <;> try rfl
  · cases os <;> simp only [isDynAnsE2EOp, e2eOpRawExt, Bool.false_eq_true, ↓reduceIte] <;> omega
  · cases osp <;> rfl

private theorem e2eOp_primCanonC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    [BitCodec (WDom (e2eIface ℓ Pt W MP J))] [BitCodec (WPair (e2eIface ℓ Pt W MP J))]
    (P : PPred (e2eIface ℓ Pt W MP J)) (Q : QPred (e2eIface ℓ Pt W MP J))
    (qBufOK : BufP) (A : AnsPred (e2eIface ℓ Pt W MP J)) (hw : 0 < w)
    (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hDomLaw : LawfulBitCodec (WDom (e2eIface ℓ Pt W MP J)))
    (hDomEnc : ∀ x, qEnc (e2eIface ℓ Pt W MP J) (.inl (.inl ⟨o, ho⟩)) x =
      bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x))
    (ansEnc : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote → ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))).denote → List Bool)
    (hAiff : ∀ x y, A (.inl (.inl ⟨o, ho⟩)) x y ↔ (ansEnc x y).length ≤ e2eOpGuardCap ℓ o)
    (hSplit : ∀ x y, bEnc (⟨⟨.inl (.inl ⟨o, ho⟩), x⟩, y⟩ : WPair (e2eIface ℓ Pt W MP J)) =
      qEnc (e2eIface ℓ Pt W MP J) (.inl (.inl ⟨o, ho⟩)) x ++ ansEnc x y)
    (hLay : ∀ x y, layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) (adm_noTbl _ (e2eOpCod_adm MP J o ho))) y = ansEnc x y)
    (hBuf : ∀ x, Q (.inl (.inl ⟨o, ho⟩)) x → qBufOK (qEnc (e2eIface ℓ Pt W MP J) (.inl (.inl ⟨o, ho⟩)) x).length (qEnc (e2eIface ℓ Pt W MP J) (.inl (.inl ⟨o, ho⟩)) x)) :
    PrimCanonC (O := O) (I := e2eIface ℓ Pt W MP J) P Q qBufOK w (aEnc ℓ Pt) A
      (e2eOpGQ MP J w hw o ho hnh) (e2eOpLQ MP J w hw o ho hnh) 1
      (fun _ => Comp.query (I := e2eIface ℓ Pt W MP J) (.inl (.inl ⟨o, ho⟩)) (.var .zero))
      (fun x => e2eOpXQ MP J w o ho hnh (bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)).length x) := by
  dsimp only [e2eOpGQ, e2eOpLQ, e2eOpXQ]; let I := e2eIface ℓ Pt W MP J; let Bij := e2eWireBij ℓ Pt W MP J BJ
  let g0 : I.Tag := .inl (.inl ⟨o, ho⟩); let S0 := e2eOpSer MP J w o ho hnh; let gCap := e2eOpGuardCap ℓ o
  have hbits : ∀ x, S0.2.bits x = qEnc I g0 x := fun x => (e2eOpSer_bits MP J BJ w o ho hnh x).trans (hDomEnc x).symm
  by_cases hpow : isPow8E2EOp o = true
  · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
    simp only [isPow8E2EOp, e2eOpRawExt, e2eOpGuardCap, ↓reduceIte]
    exact primCanonC_mono_time (zeroLenPrimCanon_stk (O := O) (A := A) P Q qBufOK (ext := 2 ^ 17) (gCap := 2 ^ 17)
      hw g0 S0.2 (wordBaseDesCode_length w) le_rfl hbits hDomLaw
      (fun p off hb hblk => wordBase_desFOKN_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M0 p off hb hblk)
      ansEnc hAiff hSplit (fun x y hA => ⟨(hLay x y).symm.trans (sLay_layEnc _ _ y), (hAiff x y).1 hA⟩)
      (wordBaseTD_mono w) hBuf) (fun x => by rw [hDomEnc x])
  · simp only [Bool.eq_false_iff.2 hpow, Bool.false_eq_true, ↓reduceIte]
    let extC := if isDynAnsE2EOp o then 18 * ℓ + 2 ^ 18 else e2eOpRawExt ℓ o 0
    have hCapLe : gCap ≤ extC := by
      have h0 := e2eOpGuardCap_le_rawExt ℓ o 0; have h1 := e2eOpRawExt_eq (MP := MP) o 0; dsimp only [extC, gCap]; split_ifs at h1 ⊢ <;> omega
    exact primCanonC_mono_time (zeroLenPrimCanon_stk (O := O) (A := A) P Q qBufOK (ext := extC) (gCap := gCap)
      hw g0 S0.2 (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _) hCapLe hbits hDomLaw
      (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
        (sLayK_desFOKN_of_fits hw hPt (I.cod g0) (e2eOpCod_adm MP J o ho) (e2eOpCod_noNatTag MP J o ho) M0 p off hb hblk))
      ansEnc hAiff hSplit (fun x y _ => (hLay x y).symm) (ndesTD_mono _ w) hBuf) (fun x => by
        rw [hDomEnc x]; have hr := e2eOpRawExt_eq (MP := MP) o (bEnc (Bij.toQ g0 x)).length
        dsimp only [extC, I, Bij, g0, gCap, S0] at hr ⊢; split_ifs at hr ⊢ <;> omega)

end AbortAndPrimCanon

/-! ## §2. `compKindQueryCode_canonOn_exact` (`COMP-ADVK-1`, D1) & weakenings -/

section CompKindCanon

@[expose] def compKindExactBuf (S : Setup) {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (Q : QPred (CKI S ℓ Pt MP w hw)) (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote),
    e2eActiveTag g ∧ Q g x ∧ rawLen = (bEnc ((compKindBij S ℓ Pt MP w hw).toQ g x)).length ∧
      bs = bEnc ((compKindBij S ℓ Pt MP w hw).toQ g x)

theorem compKindQueryCode_canonOn_exact {S : Setup} {ℓ w cap B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : PPred (CKI S ℓ Pt MP w hw)) (Q : QPred (CKI S ℓ Pt MP w hw))
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt) (hw4 : 4 ≤ w) :
    QueryCodeCanonOn (O := O) P Q (compKindExactBuf S MP hw Q) w (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag (compKindQueryCode S ℓ Pt MP w hw hw4 cap) := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (WDom (CKI S ℓ Pt MP w hw))
      (instBitCodecCompKindDom S ℓ Pt MP w hw) := lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg; refine primCanonC_mono_time ?_ (fun _ => Nat.le_add_left _ (B * (CKI S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · have hnh : isNonHmacE2EOp o = true := hg; simp only [compKindQueryCode, hnh, ↓reduceDIte]
    exact e2eOp_primCanonC (O := O) MP (KIJ S ℓ Pt w hw) (KIB S ℓ Pt w hw)
      P Q (compKindExactBuf S MP hw Q) (compKindAnsPred S ℓ Pt MP w hw cap) hw hPt o ho hnh hDomLaw (fun _ => rfl)
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x) (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun x y => by dsimp only [compKindAnsPred]; rw [shortAnsAt_kindWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩)
      (compKindBij_sigma_split S ℓ Pt MP w hw (.inl (.inl ⟨o, ho⟩)))
      (e2eOpCod_layEnc MP _ (KIB S ℓ Pt w hw) o ho) (fun x hQ => ⟨_, x, hg, hQ, rfl, rfl⟩)
  · nomatch s
  · simp only [compKindQueryCode]; let g0 : (CKI S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    exact zeroLenPrimCanon_stk (O := O) (A := compKindAnsPred S ℓ Pt MP w hw cap) P Q (compKindExactBuf S MP hw Q)
      (ext := cap) (gCap := cap) hw g0 (NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]))
      (keyIndRespDesCode_length ℓ w Pt hw4) le_rfl (keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]) hDomLaw
      (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) (keyIndResp_desFOKN hw4 M0 p off hb hblk))
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
      (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
      (compKindBij_sigma_split S ℓ Pt MP w hw g0) (fun _ _ _ => rfl) (ndesTD_mono _ w) (fun x hQ => ⟨g0, x, hg, hQ, rfl, rfl⟩)
  · exact hg.elim

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

theorem compKindExactBuf_imp_keyInd {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    {Q : QPred (CKI S ℓ Pt MP w hw)} {rawLen : ℕ} {bs : List Bool}
    (h : compKindExactBuf S MP hw Q rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => ∃ kq : (keyIndSpec S).Domain, rawLen = (bEnc kq).length + 1 ∧ bs = true :: bEnc kq := by
  match bs with
  | [] => dsimp only; obtain ⟨g, x, _, _, _, hbs⟩ := h; cases hq : (compKindBij S ℓ Pt MP w hw).toQ g x <;> (rw [hq] at hbs; cases hbs)
  | false :: _ => trivial
  | true :: tl =>
    dsimp only; obtain ⟨g, x, _, _, hraw, hbs⟩ := h
    cases hq : (compKindBij S ℓ Pt MP w hw).toQ g x with
    | inl _ => rw [hq] at hbs; cases hbs
    | inr kq => rw [hq] at hraw hbs; exact ⟨kq, by change rawLen = (true :: bEnc kq).length at hraw; simpa only [List.length_cons] using hraw, hbs⟩

theorem compKindExactBuf_imp_qBufWD (hLaw : LawfulBitCodec Pt) {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    {Q : QPred (CKI S ℓ Pt MP w hw)} {ansB wt : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ}
    (hWt : ∀ (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote) (m : (MPrimG ℓ Pt).Domain),
      e2eActiveTag g → Q g x → (compKindBij S ℓ Pt MP w hw).toQ g x = .inl m →
      wordsFor w ((bEnc (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length) +
        wordsFor w ((bEnc (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length + ansB (.inl m)) ≤ wt (.inl m))
    {rawLen : ℕ} {bs : List Bool} (h : compKindExactBuf S MP hw Q rawLen bs) :
    qBufWD (MPrimG ℓ Pt + keyIndSpec S) w ansB wt rawLen bs := by
  refine qBufWE_imp_qBufWD (lawful_kindWire_domain S ℓ Pt hLaw) w ansB wt rawLen bs fun hh => ?_
  obtain ⟨g, x, hg, hQ, rfl, rfl⟩ := h; refine ⟨(compKindBij S ℓ Pt MP w hw).toQ g x, rfl, fun a ha => ?_⟩
  generalize hq : (compKindBij S ℓ Pt MP w hw).toQ g x = q0 at hh a ha ⊢
  cases q0 with
  | inl m =>
      have := hWt g x m hg hQ hq
      have := packBits_length_le_wordsFor w (bEnc (⟨.inl m, a⟩ : Σ q', (MPrimG ℓ Pt + keyIndSpec S).Range q'))
      have := wordsFor_mono_w w (show (bEnc (⟨.inl m, a⟩ : Σ q', (MPrimG ℓ Pt + keyIndSpec S).Range q')).length ≤
        (bEnc (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length + ansB (.inl m) from ha)
      omega
  | inr _ => simp only [BitCodec.encode, List.head?_cons, Option.some.injEq, Bool.true_eq_false] at hh

end CompKindCanon

/-! ## §3. `prefixLiftQueryCode_canonOn_of_qfree` (`COMP-SESS-1`, L3) & Stage 1/2 weakenings -/

section PrefixLiftCanon

@[expose] def prefixLiftExactBuf {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (Q : QPred (PLI ℓ Pt MP w hw0)) (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote),
    e2eActiveTag g ∧ Q g x ∧ rawLen = (bEnc ((prefixWireBij ℓ Pt MP w hw0).toQ g x)).length ∧
      bs = bEnc ((prefixWireBij ℓ Pt MP w hw0).toQ g x)

theorem prefixLiftQueryCode_canonOn_of_qfree {ℓ w capM capS B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : PPred (PLI ℓ Pt MP w hw0)) (Q : QPred (PLI ℓ Pt MP w hw0))
    (qBufOK : BufP) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt) (hw4 : 4 ≤ w)
    (hBuf : ∀ g x, e2eActiveTag g → Q g x → qBufOK (qEnc (PLI ℓ Pt MP w hw0) g x).length (qEnc (PLI ℓ Pt MP w hw0) g x))
    (hQrr : ∀ o, QFree (rrGuardBlk w capS o)) :
    QueryCodeCanonOn (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  let I := PLI ℓ Pt MP w hw0; let Bij := prefixWireBij ℓ Pt MP w hw0
  let AP := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
  have hDomLaw : @LawfulBitCodec (WDom I) (instBitCodecPrefixLiftDom ℓ Pt MP w hw0) :=
    lawful_wireBij_domCodec Bij (lawful_prefixWire_domain ℓ Pt hLaw)
  have hsplitLenAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (qEnc I g' x').length ≤ (bEnc (⟨⟨g', x'⟩, y'⟩ : WPair I)).length :=
    fun g' x' y' => by unfold qEnc; rw [prefixWireBij_sigma_split, List.length_append]; omega
  intro g hg; refine primCanonC_mono_time ?_ (fun _ => Nat.le_add_left _ (B * I.qCost g))
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · have hnh : isNonHmacE2EOp o = true := hg; simp only [prefixLiftQueryCode, hnh, ↓reduceDIte]
    exact e2eOp_primCanonC (O := O) MP (SJ ℓ Pt w hw0) (SB ℓ Pt w hw0)
      P Q qBufOK AP hw0 hPt o ho hnh hDomLaw (fun _ => rfl)
      (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x) (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun x y => by dsimp only [AP, prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩)
      (prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inl ⟨o, ho⟩)))
      (e2eOpCod_layEnc MP _ (SB ℓ Pt w hw0) o ho) (fun x hQx => hBuf _ x hg hQx)
  · nomatch s
  · let rrC := sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
    let rrL := sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
    let rrT := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w
    let S0 := fun gS0 => NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS0)
    let mkZ := fun {gS0 : E2ESessionTag} {lD : ℕ} {desC : ℕ → RIs} {tD : ℕ → ℕ}
        {In : List Bool → (I.cod (.inl (.inr (.inr gS0)))).denote → Prop}
        (hlD : ∀ o, (desC o).length = lD) (hmD : Monotone tD)
        (hAiff : ∀ x y, AP (.inl (.inr (.inr gS0))) x y ↔
          (prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inr (.inr gS0))) x) (Bij.ansFwd (.inl (.inr (.inr gS0))) x y)).length ≤ capS)
        (hDes : ∀ p off hb, BlockAt p off (desC off) →
          DesFOKN (spec := wireSpec I) w M0 (aEnc ℓ Pt) p off lD hb regC regQ regT regX (· = regFp) (I.cod (.inl (.inr (.inr gS0)))) tD In)
        (hIn : ∀ x y, AP (.inl (.inr (.inr gS0))) x y →
          In (prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inr (.inr gS0))) x) (Bij.ansFwd (.inl (.inr (.inr gS0))) x y)) y) =>
      zeroLenPrimCanon_stk (O := O) (A := AP) P Q qBufOK (ext := capS) (gCap := capS) hw0 (.inl (.inr (.inr gS0))) (S0 gS0)
        hlD le_rfl (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS0) hDomLaw hDes
        (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inr (.inr gS0))) x) (Bij.ansFwd (.inl (.inr (.inr gS0))) x y)) hAiff
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 _) hIn hmD (fun x hQx => hBuf _ x trivial hQx)
    let hDesRR : ∀ p off hb, BlockAt p off (rrC off) →
        DesFOKN (spec := wireSpec I) w M0 (aEnc ℓ Pt) p off rrL hb regC regQ regT regX (· = regFp) (.opt recvResultT) rrT
          (fun bs y => bs = bEnc (Option.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) y) ∧
            rrFitsW w (Option.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) y)) :=
      fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ =>
        sLayK_desFOKN hw0 hPt (.opt recvResultT) rfl M0 p off hb hblk pre bs y
          ⟨hbs.trans (optRecvResult_layEnc ℓ Pt y).symm, optRecvResult_valFitsW y hrr (hbs ▸ hf)⟩
    let mkRR := fun {gS0 : E2ESessionTag}
        (toRR : (I.cod (.inl (.inr (.inr gS0)))).denote → Option (RR (CryptoGames.CBC.Plain ℓ)))
        (hAiff : ∀ x y, AP (.inl (.inr (.inr gS0))) x y ↔ (bEnc (toRR y)).length ≤ capS ∧ rrFitsW w (toRR y))
        (hSp : ∀ x y, bEnc (⟨⟨.inl (.inr (.inr gS0)), x⟩, y⟩ : WPair I) = qEnc I (.inl (.inr (.inr gS0))) x ++ bEnc (toRR y))
        (hDes : ∀ p off hb, BlockAt p off (rrC off) →
          DesFOKN (spec := wireSpec I) w M0 (aEnc ℓ Pt) p off rrL hb regC regQ regT regX (· = regFp) (I.cod (.inl (.inr (.inr gS0)))) rrT
            (fun bs y => bs = bEnc (toRR y) ∧ rrFitsW w (toRR y))) =>
      queryPrimCanon_stk (O := O) (A := AP) P Q qBufOK (ext := 2 * w + capS + 4) hw0 (.inl (.inr (.inr gS0))) (S0 gS0)
        (rrGuardBlk_length w capS) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
        hQrr (Nat.succ_pos _) (L := fun x => (bEnc (Bij.toQ (.inl (.inr (.inr gS0))) x)).length + capS) (LAns := fun _ => capS)
        (tG := fun _ => rrGuardTime capS) (tD := rrT) (In := fun bs y => bs = bEnc (toRR y) ∧ rrFitsW w (toRR y))
        (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS0) hDomLaw
        (fun _ _ hblk => rrGuardOKAt hw4 (.inl (.inr (.inr gS0)) : I.Tag) (fun _ y => toRR y) hAiff hSp hsplitLenAll hblk) hDes
        (fun x y hA => let ⟨h1, h2⟩ := (hAiff x y).1 hA; ⟨_, ⟨rfl, h2⟩, h1, hSp x y⟩)
        (fun x y hA => by rw [hSp x y, List.length_append]; exact Nat.add_le_add_left ((hAiff x y).1 hA).1 _)
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w) (fun x hQx => hBuf _ x trivial hQx)
    cases gS with
    | tr | ch =>
      dsimp only [prefixLiftQueryCode]
      exact mkZ (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) (ndesTD_mono _ w)
        (fun x y => by dsimp only [AP, prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff])
        (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) (sLayK_desFOKN_of_fits hw0 hPt (.opt (ReductionDsl.B 32)) rfl rfl M0 p off hb hblk))
        (fun _ y _ => by erw [sLay_layEnc]; rcases y with _ | _ <;> rfl)
    | dl | ij =>
      dsimp only [prefixLiftQueryCode]
      exact mkRR (Option.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
        (fun x y => by dsimp only [AP, prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; rfl) (prefixWireBij_sigma_split ℓ Pt MP w hw0 _) hDesRR
    | cr =>
      dsimp only [prefixLiftQueryCode]
      exact mkZ (gS0 := .cr) (optBaseTailDesCode_length w) (optBaseTailTD_mono w)
        (fun x y => by dsimp only [AP, prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff])
        (fun p off hb hblk => optBaseTail_desFOKN hw0 (aEnc ℓ Pt) .ghostSt M0 p off hb hblk)
        (fun _ y _ => by rcases y with _ | _ <;> rfl)
  · exact hg.elim

theorem prefixLiftExactBuf_imp_stage1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {Q : QPred (PLI ℓ Pt MP w hw0)}
    (hNoSess : ∀ (gS : E2ESessionTag) x, ¬ Q (.inl (.inr (.inr gS))) x)
    {rawLen : ℕ} {bs : List Bool} (h : prefixLiftExactBuf MP hw0 Q rawLen bs) : bs.head? = some false := by
  obtain ⟨g, x, hg, hQ, -, rfl⟩ := h
  rcases g with (⟨_, _⟩ | (s | gS)) | _
  · rfl
  · nomatch s
  · exact absurd hQ (hNoSess gS x)
  · exact hg.elim

theorem prefixLiftExactBuf_imp_stage2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {Q : QPred (PLI ℓ Pt MP w hw0)}
    (hLen : ∀ (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote) (sq : (SessG ℓ).Domain),
      e2eActiveTag g → Q g x → (prefixWireBij ℓ Pt MP w hw0).toQ g x = .inr sq → (bEnc sq).length ≤ nIO)
    {rawLen : ℕ} {bs : List Bool} (h : prefixLiftExactBuf MP hw0 Q rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: bEnc sq := by
  match bs with
  | [] => dsimp only; obtain ⟨g, x, _, _, _, hbs⟩ := h; cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x <;> (rw [hq] at hbs; cases hbs)
  | false :: _ => trivial
  | true :: tl =>
    dsimp only; obtain ⟨g, x, hg, hQ, hraw, hbs⟩ := h
    cases hq : (prefixWireBij ℓ Pt MP w hw0).toQ g x with
    | inl _ => rw [hq] at hbs; cases hbs
    | inr sq =>
      have := hLen g x sq hg hQ hq; rw [hq] at hraw hbs
      exact ⟨by change rawLen = (true :: bEnc sq).length at hraw; simp only [List.length_cons] at hraw; omega, sq, hbs⟩

end PrefixLiftCanon

/-! ## §4. Dynamic `compCostAtL` canon compiler (`concreteCompileComp_canonAtL_on`) -/

section CostAtLCanon

/-- `concreteExtCodeC sc qc` dynamic `compCostAtL` canon compiler (`35 ≤ B`). -/
theorem concreteCompileComp_canonAtL_on {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (WDom I)] [BitCodec (WPair I)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w M0 enc B E) (hsc : SampCodeOK (O := O) w M0 enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc) (hB : 35 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}
    {X : Env Γ → ℕ} (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hB28 : 28 ≤ B := by omega
  have hL := concreteLoopCanonOK (O := O) (P := P) (Q := Q) (qBufOK := qBufOK) (w := w) (enc := enc) (A := A) (B := B) sc qc hB
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    (compileExpr_okAtL (M := M0) (enc := enc) E hE hB28 hw e he : ExprGenOKF (w := w) (enc := enc) _ _ _ _ e)
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (concreteExtCodeC sc qc) cm' X') (ho : CompOps Uo cm') (hu : QueriesIn Uq cm') =>
    asmCompileComp_canonOn_on E sc qc concreteCompMapCfmCode hE hsc hqc hL hB28 hw hx ho hu
  revert hO hU; induction hX with
  | ret e _ h =>
    intro hO _; exact (genCanon_ret e (hExpr e hO)).mono fun ρ => by have := h ρ; simp only [compCostAtL, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc _ X _ _ h ihc ihk =>
    intro hO hU
    refine (genCanon_bind c k (fun ρ => B * (match c.pureEval? ρ with | .some x => compCostAtL k (.cons x ρ) | .none => k.cost) + (X ρ - Xc ρ))
      (ihc hO.1 hU.1) (ihk hO.2 hU.2) (fun ρ x hx => ?_)).mono (fun ρ => ?_)
    · have := (h ρ).2 x hx; rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; omega
      · have heq := eq_of_mem_gsupp_of_pureEval? A hp hx; subst heq; dsimp only; omega
    · have := (h ρ).1; rcases hp : c.pureEval? ρ with _ | _ <;> simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO hU
    refine (genCanon_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO hU
    refine (genCanon_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | _ <;> simp only [he, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO hU
    refine (genCanon_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | _ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => exact hStatic (.sample s e X h) | query g e X h => exact hStatic (.query g e X h)
  | iter n e b Xb Y X hb hY h _ => exact hStatic (.iter n e b Xb Y X hb hY h) | findM K l p Xp X hp h _ => exact hStatic (.findM K l p Xp X hp h)
  | anyM K l p Xp X hp h _ => exact hStatic (.anyM K l p Xp X hp h) | mapM K l f Xf X hf h _ => exact hStatic (.mapM K l f Xf X hf h)
  | consumeFirstM K l p mk Xp X hp h _ => exact hStatic (.consumeFirstM K l p mk Xp X hp h) | foldM K l z f Xf Y X hf hY h _ => exact hStatic (.foldM K l z f Xf Y X hf hY h)

end CostAtLCanon

end Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
