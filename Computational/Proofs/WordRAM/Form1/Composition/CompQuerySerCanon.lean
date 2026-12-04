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

/-!
# Canonical Query-Buffer Sidecar for `CompQuerySer` (`CompQuerySerCanon`, C11B)

Untrusted, proofs only. Certifies `QueryCodeCanonOn` for `compKindQueryCode` and
`prefixLiftQueryCode`, plus the dynamic `compCostAtL` canon compiler `concreteCompileComp_canonAtL_on`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMStep
  Fits ShortAnsAt wordsFor packBits writeWords unpackWords ramStep ramStepWithin ramInstrPreCost)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface atomicSig atomicPureOps recvResultT
  recvResultDec E2EKeyIndTag E2ESessionTag keyIndRdec)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs)
open _root_.SignalPqxdh (Setup keyIndSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto queryCfg queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn runInK runIn_step runIn_out
  mem_support_ramStep_of_ramStepWithin ramInstrPreCost_le_of_next)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ramInstrPreCost_pos)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots wireSpec AnsPred
  gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qEnc envHead envHead_cons
  framePre_head TailPre queryCfg_regs_ne queryCfg_regs_outLen runIn_none_of_block
  unpackWords_writeWords_take wordsAt_writeWords)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC QueryCode SampCode SampCodeOK
  CompMapCfmCode CompMapCfmOK concreteExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq QFree isQuery)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Compile.CanonQueries (RunCanonFuel RunCanonWhere ExprGenOKF
  CompCanonG GenCanonCF GenCanonC PrimCanonC QueryCodeCanonOn LoopCanonOK WireQDom
  runCanonWhere_out runCanonWhere_det_seq genCanon_ret genCanon_bind genCanon_ite
  genCanon_caseOpt genCanon_caseSum asmCompileComp_canonOn_on)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteLoopCanonOK
  concreteCompileComp_canonOn_on)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface prefixWireBij
  instBitCodecPrefixLiftDom instBitCodecPrefixLiftPair e2eActiveTag isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardOKAt NSerS SerFSPost SerFSPre
  codeQueryNS codeQueryNS_length compKindAnsPred compKindBij_sigma_split compKindQueryCode
  desFOKN_drop_fits e2eOpCod_adm e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_rawExt
  e2eOpRawExt e2eOpSer e2eOpSer_bits e2eSessChalSer e2eSessChalSer_bits
  instBitCodecCompKindDom instBitCodecCompKindPair isDynAnsE2EOp isPow8E2EOp isPow8E2EOp_eq_iff
  keyIndChalSer keyIndChalSer_bits keyIndRespDesCode_length keyIndRespLay keyIndResp_desFOKN
  kindWireAnsEnc mem_eq_writeWords_self nwSerCodeS nwSerCodeS_length nwSer_serFSOK_of
  optBaseTailDesCode_length optBaseTailTD optBaseTailTD_mono optBaseTail_desFOKN
  optRecvResult_layEnc optRecvResult_valFitsW pqxdhOp_layEnc prefixLiftAnsPred
  prefixLiftQueryCode prefixWireAnsEnc prefixWireBij_sigma_split ptWidth qSeg1S qSeg1S_exec
  qSeg1S_length qSeg1S_safe queryPrimOKN_stk queryTailN_at rrFitsW rrGuardBlk rrGuardBlk_length
  rrGuardLen rrGuardOKAt rrGuardTime sLayKDesCode sLayKDesCode_length sLayKDesLen sLayK_desFOKN
  sLayK_desFOKN_of_fits shortAnsAt_kindWire_iff shortAnsAt_prefixWire_iff wordBaseDesCode
  wordBaseDesCode_length wordBaseTD wordBaseTD_mono wordBase_desFOKN_cap17 zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost compileExpr_okAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords (qBufWD qBufW qBufWE
  wordsFor_mono_w packBits_length_le_wordsFor qBufWE_imp_qBufWD)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain
  lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le)

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) : m ≤ ndesTD L w m := by
  unfold ndesTD; have : m + 1 ≤ (layK L + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega

/-! ## §1. `QFree`-guard abort lemma & `zeroLenGuardBlk` `QFree` -/

section AbortHelpers

private theorem ramStepWithin_mono_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (p : RAMProgram r) {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₁ p c)) :
    c'.time ≤ t₁ ∧ c.time < c'.time ∧ RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₂ p c) := by
  have hraw := mem_support_ramStep_of_ramStepWithin w M t₁ p c c' h
  unfold ramStepWithin at h ⊢
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h
  · simp only [hp] at h ⊢; split_ifs at h with hpre
    · have hpre2 : c.time + ramInstrPreCost w M instr c.data.regs ≤ t₂ := by omega
      have hpos := ramInstrPreCost_pos w M instr c.data.regs
      have hle_t := ramInstrPreCost_le_of_next w M p hp hraw.1
      simp only [hpre2, ↓reduceIte]
      exact ⟨hraw.2, by omega, (mem_support_bind_iff _ _ _).2 ⟨.next c', hraw.1, by simp [hraw.2.trans hle]⟩⟩
    · simp at h

/-- **Aborting `QFree` guard region**: if `is` is a `QFree` block at `[a, a + is.length)` and
`runIn` over `[a, a + is.length)` with deadline `tLim ≥ maxTime` can NEVER exit with `some x`,
then `c` satisfies `RunCanonWhere` on any outer region `[lo, hi)` at `maxTime` for **every**
answer predicate `P` (including `fun _ _ => True`). -/
theorem runCanonWhere_of_qfree_abort {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (hqf : QFree is)
    {maxTime tLim : ℕ} (hle : maxTime ≤ tLim) :
    ∀ c : RAMCfg r, InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w RAMMacros.none p a (a + is.length) tLim c)) →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ (fuel : ℕ) (c : RAMCfg r), InR a (a + is.length) c.pc →
      (∀ x, some x ∉ support (runIn (spec := spec) w RAMMacros.none p a (a + is.length) tLim c)) →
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
    · have hnq : isQuery is[c.pc - a] = false := hqf is[c.pc - a] (List.getElem_mem hk)
      rw [hp]; cases hins : is[c.pc - a] <;> simp [hins, isQuery] at hnq ⊢
    · cases st with
      | halt _ _ | fault => trivial
      | next c' =>
        obtain ⟨hc'le, hlt, hstep2⟩ := ramStepWithin_mono_next hle p (supportWhere_subset_support P _ hst)
        have hab_step : ∀ x, some x ∉ support (runIn (spec := spec) w RAMMacros.none p a (a + is.length) tLim c') := fun x hx =>
          hab x (by rw [runIn_step w RAMMacros.none p a (a + is.length) tLim c hc (by omega)]
                    exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hstep2, by simpa only [runInK, hlt, ↓reduceIte] using hx⟩)
        have hc'in : InR a (a + is.length) c'.pc := by
          by_contra hout; exact hab_step c' (by rw [runIn_out w RAMMacros.none p a (a + is.length) tLim c' hout]; simp)
        exact ih c' hc'in hab_step

theorem qfree_zeroLenGuardBlk (cap o : ℕ) : QFree (zeroLenGuardBlk cap o) := by
  intro i hi; simp only [zeroLenGuardBlk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem supportWhere_ramStepWithin_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧ queryOK (spec := spec) w c o q a ∧
      c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
  split_ifs at hst with hpre
  · have hraw : ramStep (spec := spec) w RAMMacros.none p c =
        (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
          liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q)) >>= fun a =>
            if Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
                Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
            then pure (RAMStep.next (queryCfg (spec := spec) w c ptr len o ol q a)) else pure .fault
         else pure .fault) := by
      simp only [ramStep, hp]; split_ifs <;> [simp only [hdec]; skip] <;> rfl
    rw [hraw] at hst
    by_cases hfit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hfit, ↓reduceIte, bind_assoc] at hst
      obtain ⟨a, hP, ha⟩ := (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt.mem_supportWhere_query_inr_bind q).1 hst
      by_cases hok : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
          Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
      · simp only [hok.1, hok.2, and_self, ↓reduceIte, pure_bind] at ha
        split_ifs at ha with htm
        · rw [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha
          exact ⟨a, hP, hok, ha⟩
        · simp [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure] at ha
      · simp [hok, Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure] at ha
    · simp [hfit, Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure] at hst
  · simp [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure] at hst

private theorem wireQDom_head_query {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Δ : List (Ty S)} (g : I.Tag) (x : (I.dom g).denote) (ρ' : Env Δ)
    (hQ : WireQDom I A Q (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ'))) : Q g x := by
  simp only [wireEval, _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Env.get, WireQDom] at hQ; exact hQ.1

end AbortHelpers

/-! ## §2. Generic single-tag `PrimCanonC` over `codeQueryNS` -/

section QueryPrimCanon

open Classical in
private theorem queryPrimCanon_stk_core {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    {w stk ext : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOKAt w RAMMacros.none ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)))
    (hBad : ∀ (p : RAMProgram numRegs) (oG hi maxTime : ℕ) (x : (I.dom g).denote) (a : (I.cod g).denote) (c' : RAMCfg numRegs),
      BlockAt p oG (guardC oG) → P ⟨g, x⟩ a → ¬ A g x a → c'.pc = oG →
      (∀ Tm, runIn (spec := wireSpec I) w RAMMacros.none p oG (oG + lG) Tm c' = pure none) →
      RunCanonWhere (wireSpec I) P w qBufOK p (oG - (6 + (5 + S0.len + 5) + 1)) hi maxTime c') :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only; let lS := 5 + S0.len + 5; let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  have hOK := queryPrimOKN_stk (O := O) (ext := ext) (M := RAMMacros.none) hw g S0 hlG hlD hKD hbits hdec hG hD hsplitN hL hmG hmD
  refine ⟨codeQueryNS_length hlS hlG hlD, fun Δ => ?_⟩
  obtain ⟨time, htle, hcomp⟩ := hOK.2 Δ
  refine ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩
  intro p offs dst room o hroom hblk
  refine ⟨CompOKG.mono_time (hcomp p offs dst room o hroom hblk) (fun ρ => by cases ρ with | cons x ρ' => simpa [envHead_cons] using htle x ρ'), ?_⟩
  intro ρ hb maxTime c hpc hpre _ hQ; cases ρ with | cons x ρ' =>
  have hpre0 : FramePre w enc (.cons x ρ') offs hb dst room (stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) c := by
    simpa [envHead_cons] using hpre
  have hQx : Q g x := wireQDom_head_query g x ρ' hQ
  have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
  simp only [codeQueryNS] at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1S stk (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _ hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
  have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _ hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (6 + lS) + 1) (guardC (o + (6 + lS) + 1)) := blockAt_cast _ hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (6 + lS) + 1 + lG) qSeg3N := blockAt_cast _ hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + lG + 4)) := blockAt_cast _ hblk.left.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (6 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) := blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14; let Y := stk + Y1
  have hpreY : FramePre w enc (.cons x ρ') offs hb dst room Y c := Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre0 (by dsimp only [Y, Y1]; omega)
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hHeadDet : ∃ gHead : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w RAMMacros.none p o (6 + lS) (FramePre w enc (.cons x ρ') offs hb dst room Y)
        (fun d d' => d' = gHead d ∧ FramePre w enc (.cons x ρ') offs hb dst room Y d ∧ SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x (execs (qSeg1S stk (offs.headD 0)) d) d')
        (6 + tS x) (fun d => pure (some (gHead d))) := by
    have hH1d : DetB (spec := wireSpec I) w RAMMacros.none p o 6 (FramePre w enc (.cons x ρ') offs hb dst room Y)
        (execs (qSeg1S stk (offs.headD 0))) (fun d _ => FramePre w enc (.cons x ρ') offs hb dst room Y d) 6 :=
      DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p) (qSeg1S stk (offs.headD 0)) o hB1).mono'
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y) (Q' := fun d _ => FramePre w enc (.cons x ρ') offs hb dst room Y d)
      (fun d hd => by obtain ⟨-, hk⟩ := framePre_head hd; obtain ⟨-, -, -, _, _, hfitd, -⟩ := hd; exact qSeg1S_safe stk _ d (fits_mono hfitd (by omega)) (fits_mono hfitd (by dsimp only [Y, Y1]; omega)))
      (fun _ _ hd _ => hd) le_rfl) (qSeg1S_length _ _)
    obtain ⟨gS, hSd⟩ := det_param (spec := wireSpec I) (w := w) (M := RAMMacros.none) (p := p) (o := o + 6) (len := lS) (t := tS x)
      (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d) (fun d => d.data.regs regHp - stk)
      (fun H0 d => d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
      (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x)
      (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - stk = H0 by omega]; exact h2⟩)
      (fun H0 => by
        obtain ⟨g0, hg0⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 RAMMacros.none p (o + 6) hb H0 regX
          (Keep := SerKeepN regQ) (tS := tS) (Out := OutS) (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
        exact ⟨g0, (Computational.Proofs.WordRAM.Compile.MacroExtDet.det_of hg0).mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩)
    have hBoth := det_seq hH1d hSd fun d _ hd _ => by
      obtain ⟨hR, _⟩ := framePre_head hd; obtain ⟨_, _, _, _, _, hfitd, -⟩ := hd
      obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) d
      refine ⟨d.data.regs regHp, hHp, ?_, ?_, ?_⟩
      · rw [hX, hM]; exact hR
      · rw [hC]
      · rw [hC]; exact fits_mono hfitd (by dsimp only [Y, Y1]; omega)
    exact ⟨_, hBoth⟩
  obtain ⟨gHead, hHeadB⟩ := hHeadDet
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hHeadB c hpc hpreY fun hpc1 hpost1 => ?_
  set c₁ := gHead c; obtain ⟨-, hFP, ws, ⟨hws, hregQ⟩, _, hW1, _, hcur, hhp, -, hKp⟩ := hpost1
  obtain ⟨-, -, h0, _, _, hfit0, -⟩ := hFP; obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
  have hQ_eq : c₁.data.regs regQ = (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length := by rw [hregQ, hbits x]
  have hws_eq : ws = packBits w (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)) := by rw [hws, hbits x]
  have hhp_eq : c₁.data.regs regHp = c.data.regs regHp + stk := by rw [hhp, hHp1]
  have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) = BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) := by
    have hwf : wordsFor w (c₁.data.regs regQ) = ws.length := by rw [hQ_eq, hws_eq, ← packBits_length hw]
    have hmem : c₁.data.mem = writeWords c₁.data.mem (c₁.data.regs regHp) ws := by rw [hhp_eq, ← hC1]; exact mem_eq_writeWords_self hW1
    conv_lhs => rw [hmem]
    rw [unpackWords_writeWords_take _ _ _ hwf, hws_eq, hQ_eq]
    obtain ⟨_, -, he⟩ := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_spec hw (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
    rw [he]; exact List.take_left
  have hpc_q : c₁.pc = o + (6 + lS) := hpc1
  have hdec_buf : BitCodec.decode (α := (wireSpec I).Domain) (unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ)) = some (⟨g, x⟩, []) := by
    rw [hbuf_eq]; exact hdec x
  have hqle : (qEnc I g x).length ≤ tS x := by have := S0.bits_le_time x; unfold qEnc; rw [← hbits x]; dsimp only [tS]; omega
  have hplen_le : (packBits w (qEnc I g x)).length ≤ tS x := (packBits_length_le hw _).trans hqle
  have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKeepFp, hFp1]
  have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hhp_eq, hws_eq]
  have hF_c1 : Fits w (c₁.data.regs regHp + Y1) := by rw [hhp_eq]; exact fits_mono hfit0 (by dsimp only [Y, Y1]; omega)
  have hne : ∀ (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c₁.data.regs i := fun _ _ hi => queryCfg_regs_ne hi
  intro fuel; cases fuel with
  | zero => trivial
  | succ f =>
    intro _; refine ⟨?_, fun st hst => ?_⟩
    · rw [hpc_q, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx
    · cases st with
      | halt _ _ => trivial
      | fault => trivial
      | next c₂ =>
        obtain ⟨a, hP_a, hok_a, rfl⟩ := supportWhere_ramStepWithin_query w maxTime p (by rw [hpc_q]; exact hIQ) hdec_buf hst
        by_cases ha : A g x a
        · obtain ⟨bs, hIn, hbsL, hsp⟩ := hsplitN x a ha
          obtain ⟨gK, hKB⟩ := queryTailN_at hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
          have hLa : (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤ L x := hL x a ha
          have hpk : (packBits w (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q))).length ≤ L x := (packBits_length_le hw _).trans hLa
          have hdm := hmD hbsL
          have hTpre : TailPre w (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)) (qEnc I g x) hb dst
              (tD bs.length) (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) ∧
            Fits w ((queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs regC + (qEnc I g x).length + ext) := by
            refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
            · rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
            · rw [hne a regQ (by decide)]; exact hQ_eq
            · rw [hne a regC (by decide), hne a regHp (by decide)]; exact hC_eq
            · rw [hne a regHp (by decide), hhp_eq]; omega
            · rw [hne a regFp (by decide), hfp_eq]; omega
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
            · rw [hne a regC (by decide), hC_eq]; exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
          exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hKB
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) (by simp [queryCfg, hpc_q]) hTpre
            fun hpcE _ => runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (lS + lG + lD + 14)) maxTime _ (by simp [InR]; omega)) f
        · have hbad_run : ∀ Tm, runIn (spec := wireSpec I) w RAMMacros.none p (o + (6 + lS) + 1) (o + (6 + lS) + 1 + lG) Tm
              (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
            intro Tm
            obtain ⟨_, hGB⟩ := hG p _ hBG x a (spec := wireSpec I)
            refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha])) le_rfl _ (by simp [queryCfg, hpc_q])
              ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_⟩ Tm
            · rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _
            · rw [hne a regC (by decide)]; exact hok_a.2
            · rw [hne a regQ (by decide)]; exact hQ_eq
            · rw [hne a regC (by decide), hne a regQ (by decide), hQ_eq, hC_eq]
              have hqle' : (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length ≤ tS x := hqle
              exact fits_mono hF_c1 (by dsimp only [Y1]; omega)
          have hsub := hBad p (o + (6 + lS) + 1) (o + (lS + lG + lD + 14)) maxTime x a
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) hBG hP_a ha (by simp [queryCfg, hpc_q]) hbad_run
          have ho_eq : o + (6 + lS) + 1 - (6 + (5 + S0.len + 5) + 1) = o := by dsimp only [lS]; omega
          rw [ho_eq] at hsub
          exact hsub f

/-- Time-monotonicity for **`PrimCanonC`**. -/
theorem primCanonC_mono_time {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Gen} {len req : ℕ} {d u : Ty S}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₁) (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ => let ⟨t, htb, hok⟩ := h.2 Δ; ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

open Classical in
/-- **`PrimCanonC` for `codeQueryNS stk` with a `QFree` guard (ZERO `P → A` hypothesis!).** -/
theorem queryPrimCanon_stk_of_qfree {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    {w stk ext : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOKAt w RAMMacros.none ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) :=
  queryPrimCanon_stk_core P Q qBufOK hw g S0 hlG hlD hKD hbits hdec hG hD hsplitN hL hmG hmD hBuf
    fun p oG _ maxTime _ _ c' hBG _ _ hpc hnone =>
      runCanonWhere_of_qfree_abort (wireSpec I) P w qBufOK p (guardC oG) hBG (hqfG oG) le_rfl c'
        (by simp [InR, hpc, hlG oG, hlGpos]) (fun y hy => by rw [hlG oG, hnone maxTime] at hy; simp at hy)

open Classical in
/-- **`PrimCanonC` for `codeQueryNS stk` when `P ⟨g, x⟩ y → A g x y` (no `QFree` guard needed).** -/
theorem queryPrimCanon_stk_of_hPA {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    {w stk ext : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOKAt w RAMMacros.none ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y)
    (hBuf : ∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) :=
  queryPrimCanon_stk_core P Q qBufOK hw g S0 hlG hlD hKD hbits hdec hG hD hsplitN hL hmG hmD hBuf
    fun _ _ _ _ x a _ _ hP ha _ _ => absurd (hPA x a hP) ha

open Classical in
/-- Compact specialization of `queryPrimCanon_stk_of_qfree` for `zeroLenGuardBlk gCap` arms. -/
private theorem zeroLenPrimCanon_stk {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    {w stk ext gCap : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hw : 0 < w) (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) [])
    {desC : ℕ → List (RAMInstr numRegs)} {lD : ℕ} (hlD : ∀ o, (desC o).length = lD)
    (hCapLe : gCap ≤ ext) {tD : ℕ → ℕ}
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
    (hDomLaw : LawfulBitCodec (wireSpec I).Domain)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX (· = regFp) (I.cod g) tD In)
    (ansEnc : (x : (I.dom g).denote) → (I.cod g).denote → List Bool)
    (hAiff : ∀ x y, A g x y ↔ (ansEnc x y).length ≤ gCap)
    (hSplit : ∀ x y, BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q) =
      BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) ++ ansEnc x y)
    (hIn : ∀ x y, A g x y → In (ansEnc x y) y)
    (hmD : Monotone tD)
    (hBuf : ∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryNS stk (nwSerCodeS S0 regX) (zeroLenGuardBlk gCap) desC lS 6)
      (lS + 6 + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + ((BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length + ext) + ext + 5 + tD gCap + 14) :=
  queryPrimCanon_stk_of_qfree (O := O) (A := A) P Q qBufOK (ext := ext) (KeepD := (· = regFp))
    hw g S0 (zeroLenGuardBlk_length gCap) hlD (qfree_zeroLenGuardBlk gCap) (by decide)
    (L := fun x => (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length + ext)
    (LAns := fun _ => gCap) (tG := fun _ => 5) (tD := tD) rfl hbits (fun x => by simpa using hDomLaw ⟨g, x⟩ [])
    (fun _ _ hblk => zeroLenGuardOKAt g (fun x y => (ansEnc x y).length) hAiff
      (fun x y => by rw [hSplit x y, List.length_append]) hCapLe hblk)
    hD (fun x y hA => ⟨ansEnc x y, hIn x y hA, (hAiff x y).1 hA, hSplit x y⟩)
    (fun x y hA => by rw [hSplit x y, List.length_append]; have := (hAiff x y).1 hA; omega)
    (fun _ _ _ => le_rfl) hmD hBuf

private theorem e2eOpRawExt_dyn {ℓ : ℕ} {Pt : Type} {P : _root_.SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (hdyn : isDynAnsE2EOp o = true) (n : ℕ) :
    e2eOpRawExt ℓ o n = n + (18 * ℓ + 2 ^ 18) := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpRawExt]; omega)

private theorem e2eOpRawExt_stat {ℓ : ℕ} {Pt : Type} {P : _root_.SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (hdyn : isDynAnsE2EOp o = false) (n : ℕ) :
    e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases os <;> first | exact Bool.noConfusion hdyn | rfl
  · cases osp <;> rfl
  · cases op <;> rfl

end QueryPrimCanon

/-! ## §3. `compKindQueryCode_canonOn` (`COMP-ADVK-1`, D1) & monotone `qBufOK` weakenings -/

section CompKindCanon

/-- Exact canonical buffer predicate on `wireSpec (compKindIface S ℓ Pt MP w hw)` (equals
`encode (Bij.toQ g x)` with exact length `rawLen = |encode (Bij.toQ g x)|`). -/
@[expose] def compKindExactBuf (S : Setup) {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote),
    e2eActiveTag g ∧ Q g x ∧
      rawLen = (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)).length ∧
      bs = BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)

/-- **`QueryCodeCanonOn e2eActiveTag` for `compKindQueryCode` — UNCONDITIONAL in `P`!**
Zero `P → A` hypothesis needed because both `dynLenGuardBlk` and `zeroLenGuardBlk` are `QFree`. -/
theorem compKindQueryCode_canonOn {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q → Prop)
    (Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hBuf : ∀ g x, e2eActiveTag g → Q g x →
      qBufOK
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain))) :
    QueryCodeCanonOn (O := O) P Q qBufOK w (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B
      e2eActiveTag (compKindQueryCode S ℓ Pt MP w hw hw4 cap) := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) (instBitCodecCompKindDom S ℓ Pt MP w hw) :=
    lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg
  refine primCanonC_mono_time ?_ (fun _ => Nat.le_add_left _ (B * (compKindIface S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inl ⟨o, ho⟩)
    have hbits : ∀ x, S0.2.bits x = BitCodec.encode (⟨g0, x⟩ : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain) :=
      e2eOpSer_bits MP _ (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh
    have hlay : ∀ x y, layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((compKindIface S ℓ Pt MP w hw).cod g0)
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y = kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y) := by
      intro x y
      rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact Bool.noConfusion ho
      · exact sessCodLay_layEnc (.curve .decEncCheck) y
      · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
      · exact sessCodLay_layEnc .ptEnc y
      · exact sessCodLay_layEnc .ptDec y
      · exact sessCodLay_layEnc (.sym os) y
      · exact sessCodLay_layEnc (.spqr osp) y
      · exact pqxdhOp_layEnc ℓ Pt op x y
    let gCap := e2eOpGuardCap ℓ o
    have hAiff : ∀ x y, compKindAnsPred S ℓ Pt MP w hw cap g0 x y ↔
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ gCap := fun x y => by
      dsimp only [compKindAnsPred, g0, gCap]; rw [shortAnsAt_kindWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [compKindQueryCode, hnh, ↓reduceDIte, hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
      exact zeroLenPrimCanon_stk (O := O) (A := compKindAnsPred S ℓ Pt MP w hw cap) P Q qBufOK (ext := 2 ^ 17) (gCap := 2 ^ 17)
        hw g0 S0.2 (wordBaseDesCode_length w) le_rfl hbits hDomLaw
        (fun p off hb hblk => wordBase_desFOKN_cap17 hw (aEnc ℓ Pt) (.pbytes 32) RAMMacros.none p off hb hblk)
        (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
        (compKindBij_sigma_split S ℓ Pt MP w hw g0)
        (fun x y hA => ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), (hAiff x y).1 hA⟩)
        (wordBaseTD_mono w) (fun x hQx => hBuf g0 x hg hQx)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      by_cases hdyn : isDynAnsE2EOp o = true
      · have hRawDyn := e2eOpRawExt_dyn o hdyn
        have hCapLeDyn : gCap ≤ 18 * ℓ + 2 ^ 18 := by have := e2eOpGuardCap_le_rawExt ℓ o 0; have h0 := hRawDyn 0; dsimp only [gCap]; omega
        simp only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
        refine primCanonC_mono_time
          (zeroLenPrimCanon_stk (O := O) (A := compKindAnsPred S ℓ Pt MP w hw cap) P Q qBufOK (ext := 18 * ℓ + 2 ^ 18) (gCap := gCap)
            hw g0 S0.2 (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _) hCapLeDyn hbits hDomLaw
            (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
              (sLayK_desFOKN_of_fits hw hPt ((compKindIface S ℓ Pt MP w hw).cod g0) (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) RAMMacros.none p off hb hblk))
            (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
            (compKindBij_sigma_split S ℓ Pt MP w hw g0) (fun x y _ => (hlay x y).symm)
            (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx))
          (fun x => by
            have hr := hRawDyn (BitCodec.encode (Bij.toQ g0 x)).length
            have hdg : (BitCodec.encode (⟨g0, x⟩ : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain)).length =
                (BitCodec.encode (Bij.toQ g0 x)).length := rfl
            dsimp only [Bij, g0, gCap, S0] at hr hdg ⊢; rw [hdg, hr]; dsimp only [compKindIface]; omega)
      · have hRawStat := e2eOpRawExt_stat o (Bool.eq_false_iff.2 hdyn)
        simp only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hRawStat]
        exact zeroLenPrimCanon_stk (O := O) (A := compKindAnsPred S ℓ Pt MP w hw cap) P Q qBufOK (ext := e2eOpRawExt ℓ o 0) (gCap := gCap)
          hw g0 S0.2 (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _) (e2eOpGuardCap_le_rawExt ℓ o 0) hbits hDomLaw
          (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
            (sLayK_desFOKN_of_fits hw hPt ((compKindIface S ℓ Pt MP w hw).cod g0) (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) RAMMacros.none p off hb hblk))
          (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
          (compKindBij_sigma_split S ℓ Pt MP w hw g0) (fun x y _ => (hlay x y).symm)
          (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
  · nomatch s
  · simp only [compKindQueryCode]
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    exact zeroLenPrimCanon_stk (O := O) (A := compKindAnsPred S ℓ Pt MP w hw cap) P Q qBufOK (ext := cap) (gCap := cap)
      hw g0 S0 (keyIndRespDesCode_length ℓ w Pt hw4) le_rfl
      (fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x) hDomLaw
      (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) (keyIndResp_desFOKN hw4 RAMMacros.none p off hb hblk))
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
      (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
      (compKindBij_sigma_split S ℓ Pt MP w hw g0) (fun _ _ _ => rfl) (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
  · exact hg.elim

/-- **`compKindQueryCode_canonOn` specialized to the exact canonical buffer predicate
`compKindExactBuf`** (call sites weaken via `ramPhaseCanonQueriesWhere_mono`). -/
theorem compKindQueryCode_canonOn_exact {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q → Prop)
    (Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) :
    QueryCodeCanonOn (O := O) P Q (compKindExactBuf S MP hw Q) w (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) :=
  compKindQueryCode_canonOn P Q (compKindExactBuf S MP hw Q) hLaw hPt hw4
    fun g x hg hQ => ⟨g, x, hg, hQ, rfl, rfl⟩

/-- Weakening **`compKindExactBuf`** to the **`KeyInd` canonical query buffer**
(`false :: _` passes trivially; `true :: _` equals `true :: BitCodec.encode kq`). -/
theorem compKindExactBuf_imp_keyInd {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    {Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop}
    {rawLen : ℕ} {bs : List Bool} (h : compKindExactBuf S MP hw Q rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => ∃ kq : (keyIndSpec S).Domain, rawLen = (BitCodec.encode kq).length + 1 ∧ bs = true :: BitCodec.encode kq := by
  obtain ⟨g, x, _, _, hlen, hbs⟩ := h
  have hsum : ∀ q : (MPrimG ℓ Pt).Domain ⊕ (keyIndSpec S).Domain,
      (∃ m, q = .inl m ∧ BitCodec.encode q = false :: BitCodec.encode m) ∨
      (∃ kq, q = .inr kq ∧ BitCodec.encode q = true :: BitCodec.encode kq) := fun
    | .inl m => Or.inl ⟨m, rfl, rfl⟩ | .inr kq => Or.inr ⟨kq, rfl, rfl⟩
  rcases hsum ((compKindBij S ℓ Pt MP w hw).toQ g x) with ⟨m, _, hbe⟩ | ⟨kq, _, hbe⟩
  · have hb : bs = false :: BitCodec.encode m := hbs.trans hbe; subst hb; trivial
  · have hb : bs = true :: BitCodec.encode kq := hbs.trans hbe
    subst hb; exact ⟨kq, by rw [hlen, hbe, List.length_cons], rfl⟩

/-- Weakening **`compKindExactBuf`** to **`HaltedKindPhaseWords.qBufWE`** on
`MPrimG ℓ Pt + keyIndSpec S`. -/
theorem compKindExactBuf_imp_qBufWE {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    {Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop}
    {ansB wt : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ}
    (hWt : ∀ (g : (compKindIface S ℓ Pt MP w hw).Tag)
        (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) (m : (MPrimG ℓ Pt).Domain),
      e2eActiveTag g → Q g x → (compKindBij S ℓ Pt MP w hw).toQ g x = .inl m →
      wordsFor w ((BitCodec.encode (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length) +
        wordsFor w ((BitCodec.encode (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length +
          ansB (.inl m)) ≤ wt (.inl m))
    {rawLen : ℕ} {bs : List Bool} (h : compKindExactBuf S MP hw Q rawLen bs) :
    qBufWE (MPrimG ℓ Pt + keyIndSpec S) w ansB wt rawLen bs := by
  intro hh; obtain ⟨g, x, hg, hQ, rfl, rfl⟩ := h
  refine ⟨(compKindBij S ℓ Pt MP w hw).toQ g x, rfl, fun a ha => ?_⟩
  have aux : ∀ (q : (MPrimG ℓ Pt + keyIndSpec S).Domain), (compKindBij S ℓ Pt MP w hw).toQ g x = q →
      ∀ (a : (MPrimG ℓ Pt + keyIndSpec S).Range q), (BitCodec.encode q).head? = some false →
      ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) ansB q a →
      wordsFor w (BitCodec.encode q).length + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimG ℓ Pt + keyIndSpec S).Range q'))).length ≤ wt q := by
    rintro (m | kq) hq a' hhh ha'
    · have hb := hWt g x m hg hQ hq
      have hpk := packBits_length_le_wordsFor w (BitCodec.encode (⟨.inl m, a'⟩ : Σ q', (MPrimG ℓ Pt + keyIndSpec S).Range q'))
      have hmo := wordsFor_mono_w w (show (BitCodec.encode (⟨.inl m, a'⟩ : Σ q', (MPrimG ℓ Pt + keyIndSpec S).Range q')).length ≤
        (BitCodec.encode (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length + ansB (.inl m) from ha')
      omega
    · simp [BitCodec.encode] at hhh
  exact aux _ rfl a hh ha

/-- Weakening **`compKindExactBuf`** to **`HaltedKindPhaseWords.qBufWD`** via `LawfulBitCodec`. -/
theorem compKindExactBuf_imp_qBufWD {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    {Q : ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop}
    {ansB wt : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ}
    (hWt : ∀ (g : (compKindIface S ℓ Pt MP w hw).Tag)
        (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) (m : (MPrimG ℓ Pt).Domain),
      e2eActiveTag g → Q g x → (compKindBij S ℓ Pt MP w hw).toQ g x = .inl m →
      wordsFor w ((BitCodec.encode (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length) +
        wordsFor w ((BitCodec.encode (.inl m : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length +
          ansB (.inl m)) ≤ wt (.inl m))
    {rawLen : ℕ} {bs : List Bool} (h : compKindExactBuf S MP hw Q rawLen bs) :
    qBufWD (MPrimG ℓ Pt + keyIndSpec S) w ansB wt rawLen bs :=
  qBufWE_imp_qBufWD (lawful_kindWire_domain S ℓ Pt hLaw) w ansB wt rawLen bs (compKindExactBuf_imp_qBufWE hWt h)

end CompKindCanon

/-! ## §4. `prefixLiftQueryCode_canonOn` (`COMP-SESS-1`, L3) & Stage 1/2 weakenings -/

section PrefixLiftCanon

private theorem optRecvResult_desFOKN_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (off hb : ℕ)
    (hblk : BlockAt p off (sLayKDesCode ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl) off)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p off
      (sLayKDesLen ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl))
      hb regC regQ regT regX (· = regFp) (.opt recvResultT)
      (ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
      (fun bs y => BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) = bs ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))) :=
  desFOKN_drop_fits (self_le_ndesTD _ w) fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ =>
    sLayK_desFOKN hw hPt (.opt recvResultT) rfl M p off hb hblk pre bs y
      ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm, optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩

/-- Exact canonical buffer predicate on `wireSpec (prefixLiftIface ℓ Pt MP w hw0)`. -/
@[expose] def prefixLiftExactBuf {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
    e2eActiveTag g ∧ Q g x ∧
      rawLen = (BitCodec.encode ((prefixWireBij ℓ Pt MP w hw0).toQ g x)).length ∧
      bs = BitCodec.encode ((prefixWireBij ℓ Pt MP w hw0).toQ g x)

private theorem prefixLiftQueryCode_canonOn_core {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hBuf : ∀ g x, e2eActiveTag g → Q g x →
      qBufOK
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)))
    (hRRBad :
      (∀ o, QFree (rrGuardBlk w capS o)) ∨
      (∀ (gS : E2ESessionTag), gS = .dl ∨ gS = .ij →
        ∀ x y, P ⟨.inl (.inr (.inr gS)), x⟩ y →
          prefixLiftAnsPred ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS))) x y)) :
    QueryCodeCanonOn (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hDomLaw : @LawfulBitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) (instBitCodecPrefixLiftDom ℓ Pt MP w hw0) :=
    lawful_wireBij_domCodec Bij (lawful_prefixWire_domain ℓ Pt hLaw)
  have hsplitLenAll : ∀ (g' : (prefixLiftIface ℓ Pt MP w hw0).Tag)
      (x' : ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)
      (y' : ((prefixLiftIface ℓ Pt MP w hw0).cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g'').denote)).length ≤
      (BitCodec.encode (⟨⟨g', x'⟩, y'⟩ : Σ q : (Σ g'' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g'').denote),
        (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q)).length := fun g' x' y' => by
    rw [prefixWireBij_sigma_split, List.length_append]; omega
  intro g hg
  refine primCanonC_mono_time ?_ (fun _ => Nat.le_add_left _ (B * (prefixLiftIface ℓ Pt MP w hw0).qCost g))
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inl ⟨o, ho⟩)
    have hbits : ∀ x, S0.2.bits x = BitCodec.encode (⟨g0, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain) :=
      e2eOpSer_bits MP _ (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh
    have hlay : ∀ x y, layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((prefixLiftIface ℓ Pt MP w hw0).cod g0)
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y = prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y) := by
      intro x y
      rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact Bool.noConfusion ho
      · exact sessCodLay_layEnc (.curve .decEncCheck) y
      · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
      · exact sessCodLay_layEnc .ptEnc y
      · exact sessCodLay_layEnc .ptDec y
      · exact sessCodLay_layEnc (.sym os) y
      · exact sessCodLay_layEnc (.spqr osp) y
      · exact pqxdhOp_layEnc ℓ Pt op x y
    let gCap := e2eOpGuardCap ℓ o
    have hAiff : ∀ x y, prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g0 x y ↔
        (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ gCap := fun x y => by
      dsimp only [prefixLiftAnsPred, g0, gCap]; rw [shortAnsAt_prefixWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
      exact zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := 2 ^ 17) (gCap := 2 ^ 17)
        hw0 g0 S0.2 (wordBaseDesCode_length w) le_rfl hbits hDomLaw
        (fun p off hb hblk => wordBase_desFOKN_cap17 hw0 (aEnc ℓ Pt) (.pbytes 32) RAMMacros.none p off hb hblk)
        (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0)
        (fun x y hA => ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), (hAiff x y).1 hA⟩)
        (wordBaseTD_mono w) (fun x hQx => hBuf g0 x hg hQx)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      by_cases hdyn : isDynAnsE2EOp o = true
      · have hRawDyn := e2eOpRawExt_dyn o hdyn
        have hCapLeDyn : gCap ≤ 18 * ℓ + 2 ^ 18 := by have := e2eOpGuardCap_le_rawExt ℓ o 0; have h0 := hRawDyn 0; dsimp only [gCap]; omega
        simp only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
        refine primCanonC_mono_time
          (zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := 18 * ℓ + 2 ^ 18) (gCap := gCap)
            hw0 g0 S0.2 (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 _ _) hCapLeDyn hbits hDomLaw
            (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
              (sLayK_desFOKN_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0) (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) RAMMacros.none p off hb hblk))
            (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
            (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) (fun x y _ => (hlay x y).symm)
            (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx))
          (fun x => by
            have hr := hRawDyn (BitCodec.encode (Bij.toQ g0 x)).length
            have hdg : (BitCodec.encode (⟨g0, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)).length =
                (BitCodec.encode (Bij.toQ g0 x)).length := rfl
            dsimp only [Bij, g0, gCap, S0] at hr hdg ⊢; rw [hdg, hr]; dsimp only [prefixLiftIface]; omega)
      · have hRawStat := e2eOpRawExt_stat o (Bool.eq_false_iff.2 hdyn)
        simp only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hRawStat]
        exact zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := e2eOpRawExt ℓ o 0) (gCap := gCap)
          hw0 g0 S0.2 (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 _ _) (e2eOpGuardCap_le_rawExt ℓ o 0) hbits hDomLaw
          (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
            (sLayK_desFOKN_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0) (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) RAMMacros.none p off hb hblk))
          (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
          (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) (fun x y _ => (hlay x y).symm)
          (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · -- `.tr`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .tr))
      exact zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := capS) (gCap := capS)
        hw0 g0 (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr))
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) le_rfl
        (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr) hDomLaw
        (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) (sLayK_desFOKN_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0) rfl rfl RAMMacros.none p off hb hblk))
        (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
        (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) (fun _ y _ => by rw [sLay_layEnc]; rcases y with _ | _ <;> rfl)
        (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
    · -- `.ch`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .ch))
      exact zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := capS) (gCap := capS)
        hw0 g0 (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch))
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) le_rfl
        (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch) hDomLaw
        (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w) (sLayK_desFOKN_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0) rfl rfl RAMMacros.none p off hb hblk))
        (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
        (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) (fun _ y _ => by rw [sLay_layEnc]; rcases y with _ | _ <;> rfl)
        (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
    · -- `.dl`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .dl))
      exact queryPrimCanon_stk_core (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK
        (ext := 2 * w + capS + 4) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl))
        (rrGuardBlk_length w capS) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS) (LAns := fun _ => capS)
        (tG := fun _ => rrGuardTime capS) (tD := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
        rfl (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl) (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun _ _ hblk => rrGuardOKAt hw4 g0 (fun _ y => y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff]; rfl)
          (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) hsplitLenAll hblk)
        (fun p off hb hblk => optRecvResult_desFOKN_local hw0 hPt RAMMacros.none p off hb hblk)
        (fun x y hA => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))), ⟨rfl, hA.2⟩, (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1, prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (fun x y hA => by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append]; exact Nat.add_le_add_left ((shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1) _)
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
        (fun p oG _ maxTime x a c' hBG hP ha hpc hnone => hRRBad.elim
          (fun hQrr => runCanonWhere_of_qfree_abort (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) P w qBufOK p (rrGuardBlk w capS oG) hBG (hQrr oG) le_rfl c'
            (by simp [InR, hpc, rrGuardBlk_length, rrGuardLen]) (fun y hy => by rw [rrGuardBlk_length, hnone maxTime] at hy; simp at hy))
          (fun hPArr => absurd (hPArr .dl (Or.inl rfl) x a hP) ha))
    · -- `.ij`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .ij))
      exact queryPrimCanon_stk_core (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK
        (ext := 2 * w + capS + 4) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij))
        (rrGuardBlk_length w capS) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS) (LAns := fun _ => capS)
        (tG := fun _ => rrGuardTime capS) (tD := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
        rfl (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij) (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun _ _ hblk => rrGuardOKAt hw4 g0 (fun _ y => y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff]; rfl)
          (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) hsplitLenAll hblk)
        (fun p off hb hblk => optRecvResult_desFOKN_local hw0 hPt RAMMacros.none p off hb hblk)
        (fun x y hA => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))), ⟨rfl, hA.2⟩, (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1, prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (fun x y hA => by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append]; exact Nat.add_le_add_left ((shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1) _)
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w) (fun x hQx => hBuf g0 x hg hQx)
        (fun p oG _ maxTime x a c' hBG hP ha hpc hnone => hRRBad.elim
          (fun hQrr => runCanonWhere_of_qfree_abort (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) P w qBufOK p (rrGuardBlk w capS oG) hBG (hQrr oG) le_rfl c'
            (by simp [InR, hpc, rrGuardBlk_length, rrGuardLen]) (fun y hy => by rw [rrGuardBlk_length, hnone maxTime] at hy; simp at hy))
          (fun hPArr => absurd (hPArr .ij (Or.inr rfl) x a hP) ha))
    · -- `.cr`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .cr))
      exact zeroLenPrimCanon_stk (O := O) (A := prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P Q qBufOK (ext := capS) (gCap := capS)
        hw0 g0 (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr))
        (optBaseTailDesCode_length w) le_rfl
        (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr) hDomLaw
        (fun p off hb hblk => optBaseTail_desFOKN hw0 (aEnc ℓ Pt) .ghostSt RAMMacros.none p off hb hblk)
        (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
        (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) (fun _ y _ => by rcases y with _ | _ <;> rfl)
        (optBaseTailTD_mono w) (fun x hQx => hBuf g0 x hg hQx)
  · exact hg.elim

/-- **`QueryCodeCanonOn e2eActiveTag` for `prefixLiftQueryCode`**: requires `hPA` ONLY on
`.dl` and `.ij` (every `MPrimG` tag and `.tr`/`.ch`/`.cr` are unconditional in `P`!). -/
theorem prefixLiftQueryCode_canonOn {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hBuf : ∀ g x, e2eActiveTag g → Q g x →
      qBufOK
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)))
    (hRR : ∀ (gS : E2ESessionTag), gS = .dl ∨ gS = .ij →
      ∀ x y, P ⟨.inl (.inr (.inr gS)), x⟩ y →
        prefixLiftAnsPred ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS))) x y) :
    QueryCodeCanonOn (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) :=
  prefixLiftQueryCode_canonOn_core P Q qBufOK hLaw hPt hw4 hBuf (Or.inr hRR)

/-- **`QueryCodeCanonOn e2eActiveTag` for `prefixLiftQueryCode` — UNCONDITIONAL in `P`** given
`∀ o, QFree (rrGuardBlk w capS o)`. -/
theorem prefixLiftQueryCode_canonOn_of_qfree {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    (Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hBuf : ∀ g x, e2eActiveTag g → Q g x →
      qBufOK
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain)))
    (hQrr : ∀ o, QFree (rrGuardBlk w capS o)) :
    QueryCodeCanonOn (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) :=
  prefixLiftQueryCode_canonOn_core P Q qBufOK hLaw hPt hw4 hBuf (Or.inl hQrr)

/-- Stage 1 weakening (`HaltedCompNativeChain.qBufOK₁`): if `Q` forbids `E2ESessionTag` queries,
every canonical `prefixLiftExactBuf` starts with `false`. -/
theorem prefixLiftExactBuf_imp_stage1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop}
    (hNoSess : ∀ (gS : E2ESessionTag) x, ¬ Q (.inl (.inr (.inr gS))) x)
    {rawLen : ℕ} {bs : List Bool} (h : prefixLiftExactBuf MP hw0 Q rawLen bs) :
    bs.head? = some false := by
  obtain ⟨g, x, hg, hQ, -, rfl⟩ := h
  rcases g with (⟨_, _⟩ | (s | gS)) | _
  · rfl
  · nomatch s
  · exact absurd hQ (hNoSess gS x)
  · exact hg.elim

/-- Stage 2 weakening (`HaltedCompNativeChain.qBufOK₂`): `false :: _` is trivial, and any
`E2ESessionTag` query with encoded length `≤ nIO` yields `rawLen ≤ nIO + 1 ∧ ∃ sq, bs = true :: encode sq`. -/
theorem prefixLiftExactBuf_imp_stage2 {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Q : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop}
    (hLen : ∀ (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
        (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) (sq : (SessG ℓ).Domain),
      e2eActiveTag g → Q g x → (prefixWireBij ℓ Pt MP w hw0).toQ g x = .inr sq →
      (BitCodec.encode sq).length ≤ nIO)
    {rawLen : ℕ} {bs : List Bool} (h : prefixLiftExactBuf MP hw0 Q rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq := by
  obtain ⟨g, x, hg, hQ, hlen, hbs⟩ := h
  have hsum : ∀ q : (MPrimG ℓ Pt).Domain ⊕ (SessG ℓ).Domain,
      (∃ m, q = .inl m ∧ BitCodec.encode q = false :: BitCodec.encode m) ∨
      (∃ sq, q = .inr sq ∧ BitCodec.encode q = true :: BitCodec.encode sq) := fun
    | .inl m => Or.inl ⟨m, rfl, rfl⟩ | .inr sq => Or.inr ⟨sq, rfl, rfl⟩
  rcases hsum ((prefixWireBij ℓ Pt MP w hw0).toQ g x) with ⟨m, _, hbe⟩ | ⟨sq, hq, hbe⟩
  · have hb : bs = false :: BitCodec.encode m := hbs.trans hbe; subst hb; trivial
  · have hsq := hLen g x sq hg hQ hq
    have hb : bs = true :: BitCodec.encode sq := hbs.trans hbe
    subst hb; exact ⟨by rw [hlen, hbe, List.length_cons]; omega, sq, rfl⟩

end PrefixLiftCanon

/-! ## §5. Dynamic `compCostAtL` canon compiler (`concreteCompileComp_canonAtL_on`) -/

section CostAtLCanon

/-- **Op- and tag-relativized `compCostAtL` canon compiler (`asmExtCodeC sc qc mc`)**:
mirrors `HaltedCompBounds.asmCompileComp_okAtL_on` (`28 ≤ B`), certifying **`GenCanonCF`** at
`fun ρ => B * compCostAtL cm ρ + X ρ` from any `LoopCanonOK` instance. -/
theorem asmCompileComp_canonAtL_on {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hE : ExtOKOn Uo w RAMMacros.none enc B E)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hL : LoopCanonOK (O := O) P Q qBufOK w enc A B (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    (compileExpr_okAtL (M := RAMMacros.none) (enc := enc) E hE hB hw e he : ExprGenOKF (w := w) (enc := enc) _ _ _ _ e)
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (ho : CompOps Uo cm') (hu : QueriesIn Uq cm') =>
    asmCompileComp_canonOn_on E sc qc mc hE hsc hqc hL hB hw hx ho hu
  revert hO hU
  induction hX with
  | ret e _ h => intro hO _; exact (genCanon_ret e (hExpr e hO)).mono fun ρ => by have := h ρ; simp only [compCostAtL, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc _ X _ _ h ihc ihk =>
    intro hO hU
    refine (genCanon_bind c k (fun ρ => B * (match c.pureEval? ρ with | .some x => compCostAtL k (.cons x ρ) | .none => k.cost) + (X ρ - Xc ρ)) (ihc hO.1 hU.1) (ihk hO.2 hU.2) ?_).mono ?_
    · intro ρ x hx; have := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; omega
      · have heq := eq_of_mem_gsupp_of_pureEval? A hp hx; subst heq; dsimp only; omega
    · intro ρ; have := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | _ <;> simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO hU
    refine (genCanon_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO hU
    refine (genCanon_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO hU
    refine (genCanon_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => intro hO hU; exact hStatic (.sample s e X h) hO hU
  | query g e X h => intro hO hU; exact hStatic (.query g e X h) hO hU
  | iter n e body Xb Y X hb hY h _ => intro hO hU; exact hStatic (.iter n e body Xb Y X hb hY h) hO hU
  | findM K l p Xp X hp h _ => intro hO hU; exact hStatic (.findM K l p Xp X hp h) hO hU
  | anyM K l p Xp X hp h _ => intro hO hU; exact hStatic (.anyM K l p Xp X hp h) hO hU
  | mapM K l f Xf X hf h _ => intro hO hU; exact hStatic (.mapM K l f Xf X hf h) hO hU
  | consumeFirstM K l p mk Xp X hp h _ => intro hO hU; exact hStatic (.consumeFirstM K l p mk Xp X hp h) hO hU
  | foldM K l z f Xf Y X hf hY h _ => intro hO hU; exact hStatic (.foldM K l z f Xf Y X hf hY h) hO hU

/-- **`concreteExtCodeC sc qc` specialization of `asmCompileComp_canonAtL_on`** (`35 ≤ B`). -/
theorem concreteCompileComp_canonAtL_on {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w RAMMacros.none enc B E)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm :=
  asmCompileComp_canonAtL_on E sc qc concreteCompMapCfmCode hE hsc hqc (concreteLoopCanonOK sc qc hB) (by omega) hw hX hO hU

end CostAtLCanon

end Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
