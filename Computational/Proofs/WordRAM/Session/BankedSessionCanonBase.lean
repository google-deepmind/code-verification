/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonLoops -- proof-setup: allow-public-import PrimCanonC, QueryCodeCanonOn, concreteCompileComp_canonOn_on appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PrimClampOKC, QueryCodeClampOKOn, clampWire appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt -- proof-setup: allow-public-import bPost, f8ChalQC_at, dfChalQC_at appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import fig8ChalAnsA_opCap, dfChalAnsA_opCap appear in public signatures
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.RamLib.Instr

/-!
# Canonical Query-Buffer & Clamped-Primitive Base Combinators (`BankedSessionCanonBase`)

**Not trusted.** Provides the generic single-tag `PrimCanonC` + `PrimClampOKC` combinators for
Session native query serializers (`codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)` and
`codeQueryNPost`), unconditional in the external answer predicate `P` (`0` `P → A` assumptions) via
`qfree_pqLenGuardBlk` + `runCanonWhere_of_qfree_abort`:

1. **`runCanonWhere_of_qfree_abort` & `qfree_pqLenGuardBlk` (`§1`)**
2. **`queryPrimCanonClamp_cap` (`codeQueryN`, `§2`)**: simultaneously proves `PrimClampOKC` and
   `PrimCanonC P Q qBufOK` for any `P`, `Q`, and `qBufOK`.
3. **`queryPrimCanonClamp_post_bPost` & `.cr` Challenger Instances (`codeQueryNPost`, `§3`)**:
   simultaneously proves `PrimClampOKC` and `PrimCanonC` at multiplier `bPost w` (`35` on `w ≤ 192`),
   instantiated for `f8ChalQC_at` (`.cr`) and `dfChalQC_at` (`.cr`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionCanonBase

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr
  RAMMacros RAMProgram RAMStep packBits ramInstrPreCost ramStep ramStepWithin unpackWords
  wordsFor writeWords)
open _root_.ReductionDsl (BV256 Comp Env Expr Iface Ops PlainT PtT SMTag SMTagDF Sig Ty
  atomicSessionOps atomicSig ckaStOfV ckaStT emptyOps fig8SmIface fig8SmIfaceDF fig8StOfV
  fig8StT fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CanonQueries (CompCanonG PrimCanonC RunCanonFuel
  RunCanonWhere WireQDom runCanonWhere_det_seq runCanonWhere_out)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast compileExpr
  compileExpr_ok exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr Slots ValFitsW
  ansGuard exprFitsW guardRun numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree isQuery)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update SafeAll execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen PrimOKC.mono_time TailPost
  TailPre envHead envHead_cons framePre_head mem_gsupp_query qEnc qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG CompOKGAt JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ramInstrPreCost_pos)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (mem_supportWhere_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_pure
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_ckaSt_layEnc
  sLay_fsRecvSt_layEnc sLay_fsSendSt_layEnc sLay_opt_map_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay
  layNoNatTag_sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr layNoNatTag
  lawful_wireBij_domCodec length_lt_layEncList regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin
  obind_pure_some ramInstrPreCost_le_of_next runIn runInK runIn_out runIn_step)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (CompClampOKG PrimClampOKC clampWire)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampCrRaw clampNat
  clampNat_eq_self codeQueryNPost codeQueryNPost_length crPostExpr emptyLoopBase_extOK fig8CapNat
  fig8CrRawT fig8CrRawT_adm layEnc_clampNat_length_le natLeavesLt_clampNat
  ofCrRaw ofCrRawSt sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp
  toCrRaw toCrRawSt valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij
  sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8DFG_sigma_split fig8G_sigma_split
  pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (ndesTD65 ndesTD65_mono
  sLayPt_desFOKN_clamp_tight tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsFwd fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (bPost bPost_ge_28 bPost_w_ok dfChalQC_at
  f8ChalQC_at)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap)

/-! ## §1. `QFree` Abort Discharge & `qfree_pqLenGuardBlk` -/

section AbortHelpers

private theorem ramStepWithin_mono_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (p : RAMProgram r)
    {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₁ p c)) :
    c'.time ≤ t₁ ∧ c.time < c'.time ∧
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M t₂ p c) := by
  have hraw := mem_support_ramStep_of_ramStepWithin w M t₁ p c c' h
  unfold ramStepWithin at h ⊢
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at h
  · simp only [hp] at h ⊢
    split_ifs at h with hpre
    · have hpre2 : c.time + ramInstrPreCost w M instr c.data.regs ≤ t₂ := by omega
      have hpos := ramInstrPreCost_pos w M instr c.data.regs
      have hle_t := ramInstrPreCost_le_of_next w M p hp hraw.1
      simp only [hpre2, ↓reduceIte]
      refine ⟨hraw.2, by omega, (mem_support_bind_iff _ _ _).2 ⟨.next c', hraw.1, ?_⟩⟩
      dsimp only
      simp only [hraw.2.trans hle, ↓reduceIte, support_pure, Set.mem_singleton_iff]
    · simp at h

/-- **Aborting `QFree` guard region**: if `is` is a `QFree` block at `[a, a + is.length)` and
`runIn` over `[a, a + is.length)` with deadline `tLim ≥ maxTime` can NEVER exit with `some x`,
then `c` satisfies `RunCanonWhere` on any outer region `[lo, hi)` at `maxTime` for **every**
answer predicate `P`. -/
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
      RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from
    fun c hc hab f => hfuel f c hc hab
  intro fuel
  induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro c hc hab _
    have hk : c.pc - a < is.length := by simp only [InR] at hc; omega
    have hp : p[c.pc]? = some is[c.pc - a] := by
      have h1 := hb (c.pc - a) hk
      rw [show a + (c.pc - a) = c.pc by simp only [InR] at hc; omega,
        List.getElem?_eq_getElem hk] at h1
      exact h1
    refine ⟨?_, fun st hst => ?_⟩
    · have hnq : isQuery is[c.pc - a] = false := hqf is[c.pc - a] (List.getElem_mem hk)
      rw [hp]
      cases hins : is[c.pc - a] <;> simp [hins, isQuery] at hnq ⊢
    · cases st with
      | halt _ _ => trivial
      | fault => trivial
      | next c' =>
        have hst_raw := supportWhere_subset_support P _ hst
        obtain ⟨_, hlt, hstep2⟩ := ramStepWithin_mono_next hle p hst_raw
        have hct : c.time < tLim := by omega
        have hab_step := fun x hx => hab x (by
          rw [runIn_step w RAMMacros.none p a (a + is.length) tLim c hc hct]
          exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hstep2, by
            simpa only [runInK, hlt, ↓reduceIte] using hx⟩)
        have hc'in : InR a (a + is.length) c'.pc := by
          by_contra hout
          apply hab_step c'
          rw [runIn_out w RAMMacros.none p a (a + is.length) tLim c' hout]
          simp
        exact ih c' hc'in hab_step

theorem qfree_pqLenGuardBlk (cap o : ℕ) : QFree (pqLenGuardBlk cap o) := by
  intro i hi
  simp only [pqLenGuardBlk, lenGuardBlk, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem primCanonC_mono_time {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {len req : ℕ} {d u : Ty S}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y₁ Y₂ : d.denote → ℕ}
    (h : PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₁)
    (hle : ∀ x, Y₁ x ≤ Y₂ x) :
    PrimCanonC (O := O) P Q qBufOK w enc A g len req cmP Y₂ :=
  ⟨h.1, fun Δ =>
    let ⟨t, htb, hok⟩ := h.2 Δ
    ⟨t, fun x ρ => (htb x ρ).trans (hle x), hok⟩⟩

private theorem supportWhere_ramStepWithin_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    {ptr len o ol : Fin r} (hp : p[c.pc]? = some (.query ptr len o ol))
    {q : spec.Domain} {rest : List Bool}
    (hdec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest))
    (hst : RAMStep.next c' ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ a : spec.Range q, P q a ∧
      queryOK (spec := spec) w c o q a ∧
      c' = queryCfg (spec := spec) w c ptr len o ol q a := by
  have hstep : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      (if c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime then
        ramStep (spec := spec) w RAMMacros.none p c >>= fun s => match s with
          | .next c'' => if c''.time ≤ maxTime then pure (.next c'') else pure .fault
          | .halt out c'' => if c''.time ≤ maxTime then pure (.halt out c'') else pure .fault
          | .fault => pure .fault
       else pure .fault) := by
    unfold ramStepWithin; rw [hp]; rfl
  rw [hstep] at hst
  by_cases hpre : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ maxTime
  · simp only [hpre, ↓reduceIte] at hst
    have hraw : ramStep (spec := spec) w RAMMacros.none p c =
        (if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
          liftM (OracleSpec.query (spec := unifSpec + spec) (Sum.inr q)) >>= fun a =>
            if Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
                Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
            then pure (RAMStep.next (queryCfg (spec := spec) w c ptr len o ol q a))
            else pure .fault
         else pure .fault) := by
      simp only [ramStep, hp]
      split_ifs with hfit
      · simp only [hdec]; rfl
      · rfl
    rw [hraw] at hst
    by_cases hfit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hfit, ↓reduceIte, bind_assoc] at hst
      obtain ⟨a, hP, ha⟩ := (mem_supportWhere_query_inr_bind q).1 hst
      by_cases hok : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
          Fits w (c.data.regs o + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
      · simp only [hok.1, hok.2, and_self, ↓reduceIte, pure_bind] at ha
        by_cases htm : (queryCfg (spec := spec) w c ptr len o ol q a).time ≤ maxTime
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.next
              (queryCfg (spec := spec) w c ptr len o ol q a))) := by
            simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at ha'
          exact ⟨a, hP, hok, ha'⟩
        · have ha' : RAMStep.next c' ∈ supportWhere P (pure (RAMStep.fault : RAMStep r)) := by
            simpa only [htm, ↓reduceIte] using ha
          rw [supportWhere_pure, Set.mem_singleton_iff] at ha'
          cases ha'
      · simp only [hok, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff,
          reduceCtorEq] at ha
    · simp only [hfit, ↓reduceIte, pure_bind, supportWhere_pure, Set.mem_singleton_iff,
        reduceCtorEq] at hst
  · simp only [hpre, ↓reduceIte, supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

private theorem wireQDom_head_query {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Δ : List (Ty S)} (g : I.Tag) (x : (I.dom g).denote) (ρ' : Env Δ)
    (hQ : WireQDom I A Q (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ'))) :
    Q g x := by
  simp only [wireEval, Expr.eval, WireQDom] at hQ
  exact hQ.1

open Classical in
private theorem guardRun_queryThen_clamp_self {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (A A₀ : AnsPred I) (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hA_imp : ∀ a, A g x a → A₀ g x a ∧ clamp a = a)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun a => ?_
  by_cases ha : A g x a
  · obtain ⟨ha₀, hcl⟩ := hA_imp a ha
    simp [ha, ha₀, hcl]; rfl
  · simp [ha]; rfl

open Classical in
private theorem guardRun_A₀_queryThen_clamp {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T} (A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (g : I.Tag) (x : (I.dom g).denote)
    (clamp : (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ a, clampTag g x a = clamp a)
    {Δ : List (Ty S)} (ρ' : Env Δ)
    {σ : Type} (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A₀
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A₀ g x a then pure (some (clamp a, G a)) else pure none) =
      (simulateQ (ansGuard I A₀)
        (simulateQ (clampWire clampTag)
          (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ')))).run := by
  have h1 : simulateQ (clampWire clampTag)
      (wireEval (Comp.query (O := O) g (.var .zero)) (.cons x ρ')) =
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>=
        fun a => pure (clampTag g x a)) := by
    let fClamp : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) →
        OracleComp (unifSpec + wireSpec I) ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩)) :=
      fun a => pure (clampTag g x a)
    change simulateQ (clampWire clampTag)
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩))) =
      (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fClamp)
    rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)))]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      simulateQ_pure]
    exact bind_pure _
  rw [h1]
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr fun a => ?_
  by_cases ha₀ : A₀ g x a
  · simp [ha₀, hClampEq a]
  · simp [ha₀]

end AbortHelpers

/-! ## §2. Generic `codeQueryN` `PrimClampOKC` + `PrimCanonC` (`queryPrimCanonClamp_cap`) -/

section CodeQueryN

private theorem queryTailN_clamp_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    {rawT : Ty S}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (v : rawT.denote)
    (hA₀ : A₀ g x a)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs v)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc rawT v eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hA₀]))
    (Pre' := TailPre w eP eQ hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := det_seq hG1 h3
    (fun c _ _ _ h => by
      obtain ⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ := h
      exact qSeg3N_safe _ (by omega) (fits_mono (by omega) hFit))
  obtain ⟨gD, hDB⟩ := hD eQ bs v hIn
  have h123 := det_seq h12 hDB
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
      · rw [hQ3, hQ, hQ0]
      · rw [hT3, hT, hQ, hQ0, hTl]; omega
      · rw [hM3, hC3, hm, hC, ← hsplit]; exact hW
      · rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega
      · rw [hHp3, hC, hT]; omega
      · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := det_seq h123 h4
    (fun c _ _ _ h => by
      obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
        -, -⟩, -, -, -, -, -, -, hK⟩ := h
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      refine qSeg4_safe dst _ ?_
      rw [hK _ hKfp, hFp3, hfp]
      exact fits_mono (by omega) hFit)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

private def QTailPre (w : ℕ) (eP eQ : List Bool) (hb dst room tExtra : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb dst tExtra c ∧ c.data.regs regFp + dst + room ≤ hb

private def QTailPost {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (eP : List Bool) (hb dst room tExtra : ℕ)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧
    c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + tExtra ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp →
      (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

open Classical in
/-- Unified core proving both `PrimClampOKC` and `PrimCanonC` for any query template whose body is
`qSeg1 ++ serC ++ [.query] ++ tail` with an `AGuardOK`/`QFree` prefix `guardC`. -/
private theorem queryPrimCanonClamp_core {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ A_g : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a)
    (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC : ℕ → List (RAMInstr numRegs)} {lS lG lTail rMin : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hqfG : ∀ o, QFree (guardC o))
    (hlGpos : 0 < lG) (hlG_le : lG ≤ lTail) (hrMin : 1 ≤ rMin)
    (code : Slots → ℕ → ℕ → List (RAMInstr numRegs))
    (hCodeLen : ∀ offs dst o, (code offs dst o).length = 4 + lS + 1 + lTail)
    {tS L tTail : (I.dom g).denote → ℕ}
    {KeepS : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w RAMMacros.none A_g p o lG regQ regC regT (fun _ => 0) ∨
        ∃ tG, AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hDecomp : ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o hb : ℕ),
      rMin ≤ room → BlockAt p o (code offs dst o) →
      BlockAt p o (qSeg1 (offs.headD 0)) ∧
      BlockAt p (o + 4) (serC (o + 4)) ∧
      p[o + (4 + lS)]? = some (.query regHp regQ regC regT) ∧
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) ∧
      ∀ (x : (I.dom g).denote) (a : (I.cod g).denote), A₀ g x a →
        ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
          BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) lTail
            (QTailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) (qEnc I g x)
              hb dst room (tTail x))
            (fun c c' => c' = gK c ∧
              QTailPost w enc (I.cod g) (clamp x a)
                (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a) hb dst room (tTail x) c c')
            (tTail x) (fun c => pure (some (gK c)))) :
    PrimClampOKC (O := O) A₀ clampTag w enc A code (4 + lS + 1 + lTail) rMin
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tTail x + 5) ∧
    ∀ (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
      (Q : ∀ g' : I.Tag, (I.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) →
      PrimCanonC (O := O) P Q qBufOK w enc A code (4 + lS + 1 + lTail) rMin
        (fun _ => Comp.query g (.var .zero))
        (fun x => 2 * tS x + L x + tTail x + 5) := by
  have hOut' : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
    intro n ws x hO
    obtain ⟨hws, hn⟩ := hOut n ws x hO
    refine ⟨congrArg List.length hws, hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    rw [he]; simpa using hdec x
  have hBadGuard : ∀ (p : RAMProgram numRegs) (o lEnd : ℕ)
      (hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1))) (hlEnd : lG ≤ lEnd)
      (c : RAMCfg numRegs) (x : (I.dom g).denote) (a : (I.cod g).denote),
      c.pc = o + (4 + lS) → ¬ A₀ g x a →
      c.data.regs regQ = (qEnc I g x).length →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a →
      ∀ T', runIn (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1)
          (o + (4 + lS) + 1 + lEnd) T'
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro p o lEnd hBG hlEnd c x a hpc ha₀ hQ hok' T'
    have hag : ¬ A_g g x a := fun hg => ha₀ ((hA₀_eq x a).mpr hg)
    have hne : ∀ i ≠ regT,
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i :=
      fun _ hi => queryCfg_regs_ne hi
    have hRun : ∀ (tG : ℕ → ℕ), AGuardOK w RAMMacros.none A_g p (o + (4 + lS) + 1) lG regQ regC regT tG →
        runIn (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1)
          (o + (4 + lS) + 1 + lEnd) T'
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
      intro tG hG
      obtain ⟨_, hGB⟩ := hG g x a (spec := wireSpec I)
      refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [hag]))
        (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_⟩ T'
      · rw [hne regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne regC (by decide)]; exact hok'.2
      · rw [hne regQ (by decide)]; exact hQ
    rcases hG₀ p _ hBG with hG | ⟨tG, hG⟩
    · exact hRun _ hG
    · exact hRun tG hG
  let timeF : ∀ {Δ : List (Ty S)}, Env ((I.dom g) :: Δ) → ℕ :=
    fun ρ => 2 * tS (envHead ρ) + L (envHead ρ) + tTail (envHead ρ) + 5
  have hHeadBlk : ∀ (Δ : List (Ty S)) (p : RAMProgram numRegs) (offs : Slots) (dst room o hb : ℕ)
      (x : (I.dom g).denote) (ρ' : Env Δ),
      BlockAt p o (qSeg1 (offs.headD 0)) → BlockAt p (o + 4) (serC (o + 4)) →
      ∃ gS : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w RAMMacros.none p o (4 + lS)
          (FramePre w enc (Env.cons x ρ') offs hb dst room (2 * tS x + L x + tTail x + 5))
          (fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
            FramePre w enc (Env.cons x ρ') offs hb dst room (2 * tS x + L x + tTail x + 5) c ∧
            SerFPost regC regQ KeepS (tS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c')
          (4 + tS x) (fun c => pure (some (gS (execs (qSeg1 (offs.headD 0)) c)))) := by
    intro Δ p offs dst room o hb x ρ' hB1 hBS
    let Y := 2 * tS x + L x + tTail x + 5
    have hH1 := straight_spec (spec := wireSpec I) w RAMMacros.none p (qSeg1 (offs.headD 0)) o hB1
    rw [qSeg1_length] at hH1
    obtain ⟨gS, hSB⟩ := hS p (o + 4) hb hBS x
    refine ⟨gS, block_mono (det_seq (block_mono hH1
        (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (Post' := fun d d' => d' = execs (qSeg1 (offs.headD 0)) d ∧
          FramePre w enc (Env.cons x ρ') offs hb dst room Y d)
        (fun d _ hd => by
          obtain ⟨-, hk⟩ := framePre_head hd
          obtain ⟨-, -, -, _, _, hfit, -⟩ := hd
          exact qSeg1_safe _ d (fits_mono (by omega) hfit))
        (fun _ _ _ hd _ h => ⟨h, hd⟩) le_rfl) hSB
      (fun d _ hd _ _ => by
        obtain ⟨hR, _⟩ := framePre_head hd
        obtain ⟨_, _, _, _, _, hfit, -⟩ := hd
        obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) d
        refine ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], ?_⟩
        rw [hC]; exact fits_mono (by omega) hfit))
      (fun _ _ hc => hc)
      (fun _ _ _ hd _ h => ⟨h.2.1, hd, h.2.2⟩) le_rfl⟩
  have hClampCore : ∀ (Δ : List (Ty S)) (p : RAMProgram numRegs) (offs : Slots)
      (dst room o : ℕ), rMin ≤ room → BlockAt p o (code offs dst o) →
      CompClampOKG (O := O) A₀ clampTag w enc A p o (4 + lS + 1 + lTail)
        (Comp.query g (.var .zero)) offs dst room (timeF (Δ := Δ)) := by
    intro Δ p offs dst room o hr hblk ρ hb
    cases ρ with
    | cons x ρ' =>
    dsimp only [CompClampOKG, CompOKGAt, timeF]
    simp only [envHead_cons]
    obtain ⟨hB1, hBS, hIQ, hBG, hTail⟩ := hDecomp p offs dst room o hb hr hblk
    let Y := 2 * tS x + L x + tTail x + 5
    let qEncG := qEnc I g x
    let aEncG := Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x
    have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A₀ g x a →
        BlockSpec (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) lTail
          (QTailPre w (aEncG a) qEncG hb dst room (tTail x))
          (fun c c' => c' = gK c ∧ QTailPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tTail x) c c')
          (tTail x) (fun c => pure (some (gK c))) := fun a =>
      if ha : A₀ g x a then let ⟨gK, h⟩ := hTail x a ha; ⟨gK, fun _ => h⟩
      else ⟨id, fun h => absurd h ha⟩
    choose gK hgK using keyK
    obtain ⟨gS, hH⟩ := hHeadBlk Δ p offs dst room o hb x ρ' hB1 hBS
    have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c)) hH
    obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
        (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
          c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
        c.data.regs regQ = qEncG.length ∧
        c.data.regs regC = c.data.regs regHp + (packBits w qEncG).length ∧
        (packBits w qEncG).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
        c.data.regs regFp + dst + room ≤ hb ∧ Fits w (c.data.regs regHp + Y) := ⟨_, fun _ => Iff.rfl⟩
    have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
      intro c hc; obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; exact fits_mono (by dsimp only [Y]; omega) hF
    have hin : ∀ c, PreQ c → ∃ rest,
        queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
      intro c hc; obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
      obtain ⟨hwsl, _, rest, hdec'⟩ := hOut' _ _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
      exact ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'⟩
    have hok : ∀ c a, PreQ c → A₀ g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
      intro c a hc ha; obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
      have h1 : (aEncG a).length ≤ L x := hL x a ha
      have h2 := packBits_length_le hw (aEncG a)
      exact ⟨fits_mono (show (aEncG a).length ≤ _ by dsimp only [Y]; omega) hF,
        fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by dsimp only [Y]; omega) hF⟩
    have hK : ∀ a, A₀ g x a → JSpec (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1) lTail
        (QTailPre w (aEncG a) qEncG hb dst room (tTail x))
        (fun qc v c' => v = clamp x a ∧ c' = gK a qc ∧
          QTailPost w enc (I.cod g) (clamp x a) (aEncG a) hb dst room (tTail x) qc c')
        (tTail x) (fun c => pure (some (clamp x a, gK a c))) := fun a ha =>
      JSpec.ofDet (clamp x a) (gK a) (hgK a ha)
    have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
          c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
    have hpre : ∀ c a, c.pc = o + (4 + lS) → PreQ c → A₀ g x a →
        QTailPre w (aEncG a) qEncG hb dst room (tTail x)
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) := by
      intro c a _ hc ha; obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
      have h1 : (aEncG a).length ≤ L x := hL x a ha
      have h2 := packBits_length_le hw (aEncG a)
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact fits_mono (show c.data.regs regC + (packBits w (aEncG a)).length ≤ _ by dsimp only [Y]; omega) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; omega
      · rw [hne c a regC (by decide)]
        exact fits_mono (show c.data.regs regC + (aEncG a).length + tTail x ≤ _ by dsimp only [Y]; omega) hF
      · rw [hne c a regFp (by decide)]; exact hfd
    have hbad : ∀ c a, c.pc = o + (4 + lS) → PreQ c → ¬ A₀ g x a →
        queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ T',
        runIn (spec := wireSpec I) w RAMMacros.none p (o + (4 + lS) + 1)
          (o + (4 + lS) + 1 + lTail) T'
          (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none :=
      fun c a hpc hc ha₀ hok' T' =>
        hBadGuard p o lTail hBG hlG_le c x a hpc ha₀ ((hPreQ c).1 hc).2.1 hok' T'
    have ht : ∀ c a, PreQ c → A₀ g x a → 1 + wordsFor w (c.data.regs regQ) +
        (packBits w (aEncG a)).length + tTail x ≤ 1 + tS x + L x + tTail x := by
      intro c a hc ha; obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]
      have h1 : (aEncG a).length ≤ L x := hL x a ha
      have := packBits_length_le hw (aEncG a); omega
    have hQT := JSpec.queryThen (spec := wireSpec I) (o := o + (4 + lS)) (lK := lTail)
      (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A₀ g x a) hok hK
      hpre hbad
      (fun c hc => by obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc; rw [hQ, ← packBits_length hw]; omega) ht
    have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD' => by
      obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD'
      obtain ⟨_, _, h0, hwin, hbhp, hfit', -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOut' _ _ _ hO; subst hc₁
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      refine (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, ?_⟩, ?_, ?_, ?_, h0, ?_, ?_, ?_⟩
      · rw [hm, hC1, hM1, hhp']
      · rw [hn]
      · rw [hcur, hC1, hhp', hwslen]
      · rw [← hwslen]; exact hwsl
      · rw [hhp']; exact hbhp
      · rw [hfp]; exact hwin
      · rw [hhp']; exact hfit')
    rw [show 4 + lS + 1 + lTail = 4 + lS + (1 + lTail) by omega]
    refine ⟨_, ⟨fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩, fun c => ?_⟩
    · simp only [obind_pure_some]
      exact guardRun_queryThen_clamp_self A A₀ g x (clamp x) (hA_imp x)
        (fun a => gK a (queryCfg (spec := wireSpec I) w
          (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
    · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
        a, ha₀, -, hva, hc₂, hTP⟩
      subst v
      obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
      obtain ⟨hwslen, _, -⟩ := hOut' _ _ _ hO
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      subst hc₁ hc₂
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
          c.data.regs regHp + (packBits w qEncG).length := by rw [hcur, hC1, hwslen]
      have hqfp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regFp (by decide)
      have hqhp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regHp (by decide)
      have hqC := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regC (by decide)
      have h1 : (aEncG a).length ≤ L x := hL x a ha₀
      have h4 : (packBits w qEncG).length ≤ tS x := by rw [← hwslen]; exact hwsl
      refine ⟨?_, mem_gsupp_query A g x (clamp x a) (hA_clamp x a ha₀)⟩
      dsimp only [FrameDiscipline]
      refine ⟨by rw [hTfp, hqfp, hfp], ?_, ?_, ?_, ?_⟩
      · rw [hqhp, hhp'] at hTle; exact hTle
      · rw [hqC, hcC] at hTle'; omega
      · rw [hqfp, hfp] at hTR; exact hTR
      · intro i hi hne'
        rw [hTbelow i (by rw [hqhp, hhp']; exact hi) (by rw [hqfp, hfp]; exact hne')]
        show writeWords _ _ _ i = _
        rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
          writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]
    · omega
    · simp only [obind_pure_some]
      exact guardRun_A₀_queryThen_clamp (O := O) A₀ clampTag g x (clamp x) (hClampEq x) ρ'
        (fun a => gK a (queryCfg (spec := wireSpec I) w
          (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))
  refine ⟨⟨hCodeLen, fun Δ => ⟨timeF, fun _ _ => le_rfl, hClampCore Δ⟩⟩, ?_⟩
  intro P Q qBufOK hBuf
  refine ⟨hCodeLen, fun Δ => ⟨timeF, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hr hblk
  refine ⟨(hClampCore Δ p offs dst room o hr hblk).toCompOKG, ?_⟩
  intro ρ hb maxTime c hpc hpre0 _ hQ
  cases ρ with
  | cons x ρ' =>
  have hQx : Q g x := wireQDom_head_query g x ρ' hQ
  let Y := 2 * tS x + L x + tTail x + 5
  have hpreY : FramePre w enc (.cons x ρ') offs hb dst room Y c := by
    simpa [timeF, envHead_cons, Y] using hpre0
  obtain ⟨hB1, hBS, hIQ, hBG, hTail⟩ := hDecomp p offs dst room o hb hr hblk
  obtain ⟨gS, hH⟩ := hHeadBlk Δ p offs dst room o hb x ρ' hB1 hBS
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hH c hpc hpreY
    fun hpc1 hpost1 => ?_
  set c₁ := gS (execs (qSeg1 (offs.headD 0)) c)
  obtain ⟨-, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hpost1
  obtain ⟨-, -, h0, hwin, hbhp, hfit0, -⟩ := hFP
  obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
  obtain ⟨hws_eq, hQ_eq⟩ := hOut _ _ _ hO
  have hhp_eq : c₁.data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
  have hfp_eq : c₁.data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
  have hmem_eq : c₁.data.mem = writeWords c.data.mem (c₁.data.regs regHp) ws := by
    rw [hm, hC1, hM1, hhp_eq]
  have hbuf_eq : unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ) =
      BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain) := by
    have hwf : wordsFor w (c₁.data.regs regQ) = ws.length := by
      rw [hQ_eq, hws_eq, ← packBits_length hw]
    rw [hmem_eq, unpackWords_writeWords_take _ _ _ hwf, hws_eq, hQ_eq]
    obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))
    rw [he]; exact List.take_left
  have hdec_buf : BitCodec.decode (α := (wireSpec I).Domain)
      (unpackWords w c₁.data.mem (c₁.data.regs regHp) (c₁.data.regs regQ)) = some (⟨g, x⟩, []) := by
    rw [hbuf_eq]; exact hdec x
  have hC_eq : c₁.data.regs regC = c₁.data.regs regHp + (packBits w (qEnc I g x)).length := by
    rw [hcur, hC1, hhp_eq, hws_eq]
  have hplen_le : (packBits w (qEnc I g x)).length ≤ tS x := by unfold qEnc; rw [← hws_eq]; exact hwsl
  have hne : ∀ (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c₁.data.regs i := fun _ _ hi => queryCfg_regs_ne hi
  intro fuel
  cases fuel with
  | zero => trivial
  | succ f =>
    intro _
    refine ⟨?_, fun st hst => ?_⟩
    · rw [hpc1, hIQ]; intro _; rw [hbuf_eq, hQ_eq]; exact hBuf x hQx
    · cases st with
      | halt _ _ => trivial
      | fault => trivial
      | next c₂ =>
        obtain ⟨a, _, hok_a, rfl⟩ := supportWhere_ramStepWithin_query w maxTime p
          (by rw [hpc1]; exact hIQ) hdec_buf hst
        change (I.cod g).denote at a
        by_cases ha : A₀ g x a
        · obtain ⟨gK, hKB⟩ := hTail x a ha
          have hLa : (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length ≤ L x := hL x a ha
          have hpk := packBits_length_le hw (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
          have hTpre : QTailPre w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)
              (qEnc I g x) hb dst room (tTail x)
              (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) := by
            refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
            · rw [hne a regC (by decide)]; exact wordsAt_writeWords _ _ _
            · rw [hne a regC (by decide), hC_eq, hhp_eq]
              exact fits_mono (show c.data.regs regHp + (packBits w (qEnc I g x)).length +
                (packBits w (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a)).length ≤
                c.data.regs regHp + Y by dsimp only [Y]; omega) hfit0
            · rw [hne a regQ (by decide)]; exact hQ_eq
            · rw [hne a regC (by decide), hne a regHp (by decide)]; exact hC_eq
            · rw [hne a regHp (by decide), hhp_eq]; exact hbhp
            · rw [hne a regFp (by decide), hfp_eq]; omega
            · rw [hne a regC (by decide), hC_eq, hhp_eq]
              exact fits_mono (show c.data.regs regHp + (packBits w (qEnc I g x)).length +
                (Computational.Proofs.WordRAM.Compile.QueryG.aEnc I g x a).length + tTail x ≤
                c.data.regs regHp + Y by dsimp only [Y]; omega) hfit0
            · rw [hne a regFp (by decide), hfp_eq]; exact hwin
          exact (runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hKB
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a)
            (by simp [queryCfg, hpc1]) hTpre fun _ _ =>
              runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (4 + lS + 1 + lTail)) maxTime _
                (by simp [InR]; omega)) f
        · have hbad_run : ∀ Tm, runIn (spec := wireSpec I) w RAMMacros.none p
              (o + (4 + lS) + 1) (o + (4 + lS) + 1 + lG) Tm
              (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a) = pure none :=
            fun Tm => hBadGuard p o lG hBG le_rfl c₁ x a hpc1 ha hQ_eq hok_a Tm
          exact (runCanonWhere_of_qfree_abort (wireSpec I) P w qBufOK p (guardC (o + (4 + lS) + 1))
            hBG (hqfG _) le_rfl
            (queryCfg (spec := wireSpec I) w c₁ regHp regQ regC regT ⟨g, x⟩ a)
            (by simp [InR, queryCfg, hpc1, hlG, hlGpos])
            (fun y hy => by rw [hlG, hbad_run maxTime] at hy; simp at hy)) f

open Classical in
/-- **Joint `PrimClampOKC` + `PrimCanonC` for `codeQueryN`** with any `QFree` guard `guardC`
(zero `P → A` hypothesis!). -/
theorem queryPrimCanonClamp_cap {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ A_g : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hw : 0 < w) (g : I.Tag)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a)
    (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {tS L capAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD
        (I.cod g) tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (clamp x a) ∧ bs.length ≤ capAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimClampOKC (O := O) A₀ clampTag w enc A (codeQueryN serC guardC desC lS lG)
      (lS + lG + lD + 12) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) ∧
    ∀ (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
      (Q : ∀ g' : I.Tag, (I.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) →
      PrimCanonC (O := O) P Q qBufOK w enc A (codeQueryN serC guardC desC lS lG)
        (lS + lG + lD + 12) 1 (fun _ => Comp.query g (.var .zero))
        (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) := by
  have hLen : ∀ offs dst o, (codeQueryN serC guardC desC lS lG offs dst o).length =
      4 + lS + 1 + (lG + 4 + lD + 3) := fun offs dst o => by
    rw [codeQueryN_length hlS hlG hlD]; omega
  have hCore := queryPrimCanonClamp_core (O := O) (A := A) (A₀ := A₀) (A_g := A_g)
    (clampTag := clampTag) hw g clamp hClampEq hA₀_eq hA_imp hA_clamp hlG hqfG hlGpos (by omega)
    le_rfl (codeQueryN serC guardC desC lS lG) hLen (tTail := fun x => tG (L x) + 4 + tD (capAns x) + 3)
    hKS2 hS hOut hdec (fun p o h => Or.inr ⟨tG, hG₀ p o h⟩) hL fun p offs dst room o hb _ hblk => by
    have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
    simp only [codeQueryN] at hblk; rw [hoG] at hblk
    have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
    have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
      hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
      hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
      hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
      blockAt_cast _ hblk.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
    rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
    have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
      blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    refine ⟨hB1, hBS, by simpa using hBQ 0 (by simp), hBG, fun x a ha => ?_⟩
    obtain ⟨bs, hIn, hbsL, hsp⟩ := hsplitN x a ha
    obtain ⟨gK, hKB⟩ := queryTailN_clamp_local hw g x a (clamp x a) ((hA₀_eq x a).mp ha)
      (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
    have h1 := hmG (hL x a ha); have h2 := hmD hbsL
    have haEncLen : (Compile.QueryG.aEnc I g x a).length = (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
        (q : (g : I.Tag) × (I.dom g).denote) × (wireSpec I).Range q)).length := rfl
    refine ⟨gK, block_mono hKB (fun c _ hc => ?_) (fun c c' _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, ?_⟩) (by omega)⟩
    · obtain ⟨⟨h1', h2', h3', h4', h5', h6', h7'⟩, _⟩ := hc
      exact ⟨h1', h2', h3', h4', h5', h6', fits_mono (by omega) h7'⟩
    · obtain ⟨hfp, hle, hle', hR, hmem⟩ := hTP
      have hC_ge : c.data.regs regHp ≤ c.data.regs regC := by
        have := hc.1.2.2.1; omega
      exact ⟨hfp, hle, le_trans hle' (by change _ ≤ c.data.regs regC + (BitCodec.encode _).length + _; omega),
        hR, fun i hi hout => hmem i (by omega) (by omega)⟩
  have hlEq : 4 + lS + 1 + (lG + 4 + lD + 3) = lS + lG + lD + 12 := by omega
  have htEq : (fun x => 2 * tS x + L x + (tG (L x) + 4 + tD (capAns x) + 3) + 5) =
      (fun x => 2 * tS x + L x + tG (L x) + tD (capAns x) + 12) := by funext x; omega
  rw [hlEq, htEq] at hCore
  exact hCore

end CodeQueryN

/-! ## §3. Generic `codeQueryNPost` `PrimClampOKC` + `PrimCanonC` & `.cr` Specializations -/

section CodeQueryNPost

private def TailPrePost (w : ℕ) (eP eQ : List Bool) (hb dst room tDb TPost : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  TailPre w eP eQ hb (dst + 1) (tDb + TPost + 6) c ∧ c.data.regs regFp + dst + room ≤ hb

private def TailPostPost {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (eP : List Bool) (hb dst room tDb TPost : ℕ)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧
    c.data.regs regHp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ c.data.regs regC + eP.length + (tDb + TPost + 6) ∧
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
    ∀ i, i < c.data.regs regHp →
      (i < c.data.regs regFp + dst ∨ c.data.regs regFp + dst + room ≤ i) →
      c'.data.mem i = c.data.mem i

private theorem queryTailN_post_local {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A₀ : AnsPred I} {p : RAMProgram numRegs} {oG lG lD lPost hb dst room TPost : ℕ}
    {tG tD : ℕ → ℕ} {rawT : Ty S} (hw : 0 < w) (hroom : 3 ≤ room) (g : I.Tag)
    {ePost : Expr (emptyOps S) [rawT] (I.cod g)}
    (x : (I.dom g).denote) (a vOut : (I.cod g).denote) (vRaw : rawT.denote) (hA₀ : A₀ g x a)
    (hvFit : ValFitsW w enc rawT vRaw)
    (heFit : exprFitsW w enc ePost (.cons vRaw .nil))
    (heVal : ePost.eval (.cons vRaw .nil) = vOut)
    (hG : AGuardOK w M A₀ p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → rawT.denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      rawT tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)))
    (hPost : ExprOK w M enc p (oG + (lG + 4 + lD + 3)) lPost ePost [dst + 1] (dst + 2) (room - 2)
      (fun _ => TPost))
    (hFin : BlockAt p (oG + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst))
    (eP eQ bs : List Bool) (hIn : In bs vRaw)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG ((lG + 4 + lD + 3) + lPost + 6)
        (TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
        (fun c c' => c' = gK c ∧
          TailPostPost w enc (I.cod g) vOut eP hb dst room (tD bs.length) TPost c c')
        ((tG eP.length + 4 + tD bs.length + 3) + TPost + 6)
        (fun c => pure (some (gK c))) := by
  obtain ⟨gK1, hK1⟩ := queryTailN_clamp_local (dst := dst + 1) hw g x a vRaw hA₀ hG hS3 hKfp hD
    hS4 eP eQ bs hIn heP heQ hsplit
  have hK1' := block_mono hK1
    (Pre' := TailPrePost w eP eQ hb dst room (tD bs.length) TPost)
    (Post' := fun c c' => c' = gK1 c ∧
      (TailPrePost w eP eQ hb dst room (tD bs.length) TPost c ∧
        TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c c'))
    (fun c _ ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, _⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, fits_mono (by omega) h7⟩)
    (fun _ _ _ hc _ ⟨hEq, hTP⟩ => ⟨hEq, hc, hTP⟩) le_rfl
  obtain ⟨gE, hEB⟩ := hPost (.cons vRaw .nil) hb (spec := wireSpec I)
  dsimp only at hEB
  have hFP_c1 : ∀ c : RAMCfg numRegs,
      TailPrePost w eP eQ hb dst room (tD bs.length) TPost c →
      TailPost w enc rawT vRaw eP hb (dst + 1) (tD bs.length) c (gK1 c) →
      FramePre w enc (.cons vRaw .nil) [dst + 1] hb (dst + 2) (room - 2) TPost (gK1 c) := by
    intro c ⟨⟨_, _, _, hb0, _, _, hFit⟩, _⟩ ⟨hfp1, _, _, hR1, _⟩
    refine ⟨⟨?_, trivial⟩, ?_, hb0, ?_, ?_, ?_, ⟨hvFit, trivial⟩⟩
    · rw [hfp1]; exact hR1
    · intro o' ho'; simp at ho'; omega
    · rw [hfp1]; omega
    · omega
    · exact fits_mono (by omega) hFit
  have h12 := seq_det hK1' hEB (fun c _ hc ⟨_, hTP⟩ => ⟨hFP_c1 c hc hTP, heFit⟩)
  have hFinB := straight_spec (spec := wireSpec I) w M p (copyFin (dst + 2) dst) _ hFin
  rw [copyFin_length] at hFinB
  have hFinB' : BlockSpec (spec := wireSpec I) w M p (oG + ((lG + 4 + lD + 3) + lPost)) 6
      (SafeAll w (copyFin (dst + 2) dst))
      (fun c c' => c' = execs (copyFin (dst + 2) dst) c ∧ True) 6
      (fun c => pure (some (execs (copyFin (dst + 2) dst) c))) := by
    rw [show oG + ((lG + 4 + lD + 3) + lPost) = oG + (lG + 4 + lD + 3) + lPost by omega]
    exact hFinB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl
  have h123 := seq_det h12 hFinB' (fun c _ hc ⟨⟨_, hTP⟩, _, hDisc⟩ =>
    (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom (hFP_c1 c hc hTP) hDisc).1)
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by omega)⟩
  rintro c c₃ - hc - ⟨rfl, ⟨⟨_, hTP⟩, _, hDisc⟩, _⟩
  have hFP1 := hFP_c1 c hc hTP
  have hFinP := (bind_keyC (Γ := []) (ρ := .nil) (offs := []) hroom hFP1 hDisc).2
  rw [copyFin_length, heVal] at hFinP
  obtain ⟨⟨_, _, hcC, _, _, _, _⟩, hwin⟩ := hc
  obtain ⟨hfp1, hle1, hle1', _, hmem1⟩ := hTP
  obtain ⟨hfp2, hle2, hle2', _, hmem2⟩ := hDisc
  obtain ⟨hfp3, hle3, hle3', hmem3, hR3⟩ := hFinP
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfp3, hfp2, hfp1]
  · omega
  · omega
  · rw [hfp2, hfp1] at hR3; exact hR3
  · intro i hi hout
    rw [hmem3 i (by omega) (by rw [hfp2, hfp1]; omega)]
    rw [hmem2 i (by omega) (by rw [hfp1]; omega)]
    exact hmem1 i (by omega) (by omega)

open Classical in
/-- **Joint `PrimClampOKC` + `PrimCanonC` for `codeQueryNPost`** at tight multiplier `bPost w`. -/
theorem queryPrimCanonClamp_post_bPost {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ A_g : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (hClampEq : ∀ x a, clampTag g x a = clamp x a)
    (hA₀_eq : ∀ x a, A₀ g x a ↔ A_g g x a)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    (hqfG : ∀ o, QFree (guardC o)) (hlGpos : 0 < lG)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w RAMMacros.none enc p o lS hb regX regC regQ KeepS
        (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w RAMMacros.none A_g p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w RAMMacros.none enc p o lD hb regC regQ regT regX KeepD
        rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧
      BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimClampOKC (O := O) A₀ clampTag w enc A
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) ∧
    ∀ (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
      (Q : ∀ g' : I.Tag, (I.dom g').denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) →
      PrimCanonC (O := O) P Q qBufOK w enc A
        (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
        ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2))
        (fun _ => Comp.query g (.var .zero))
        (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by
  intro E0 lPost rPost TPost
  obtain ⟨hlP, tPost, htPost, okPost⟩ := compileExpr_ok (M := RAMMacros.none) (enc := enc) E0
    (emptyLoopBase_extOK (bPost_ge_28 w)) (bPost_ge_28 w) (bPost_w_ok w) ePost
  have htPostLe : ∀ ρ : Env [rawT], tPost ρ ≤ TPost := by
    intro ρ; cases ρ with | cons v ρ0 => cases ρ0; have h1 := htPost (.cons v .nil); rw [heZero v] at h1; omega
  have hLen : ∀ offs dst o,
      (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD offs dst o).length =
      4 + lS + 1 + ((lG + 4 + lD + 3) + lPost + 6) := fun offs dst o => by
    rw [codeQueryNPost_length hlS hlG hlD hlP]; omega
  have hCore := queryPrimCanonClamp_core (O := O) (A := A) (A₀ := A₀) (A_g := A_g)
    (clampTag := clampTag) (rMin := max 3 (rPost + 2)) hw g clamp hClampEq hA₀_eq hA_imp hA_clamp
    hlG hqfG hlGpos (by omega) (le_trans (by decide : 1 ≤ 3) (Nat.le_max_left 3 _))
    (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD) hLen
    (tTail := fun x => (tG (L x) + 4 + tD (L x) + 3) + TPost + 6)
    hKS2 hS hOut hdec (fun p o h => Or.inr ⟨tG, hG₀ p o h⟩) hL fun p offs dst room o hb hr hblk => by
    have hroom3 : 3 ≤ room := le_trans (Nat.le_max_left _ _) hr
    have hroomP : rPost ≤ room - 2 := by have := le_trans (Nat.le_max_right _ _) hr; omega
    let l1 := lS + lG + lD + 12
    simp only [codeQueryNPost] at hblk
    have hB1q : BlockAt p o (codeQueryN serC guardC desC lS lG offs (dst + 1) o) := hblk.left.left
    have hBP : BlockAt p (o + l1) (compileExpr w E0 ePost [dst + 1] (dst + 2) (o + l1)) :=
      blockAt_cast _ hblk.left.right (by rw [codeQueryN_length hlS hlG hlD])
    have hBF : BlockAt p (o + l1 + lPost) (copyFin (dst + 2) dst) :=
      blockAt_cast _ hblk.right (by simp [codeQueryN_length hlS hlG hlD, hlP]; omega)
    have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
    simp only [codeQueryN] at hB1q; rw [hoG] at hB1q
    have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hB1q.left.left.left.left.left.left
    have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
      hB1q.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
    have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
      hB1q.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
      hB1q.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
    have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
      hB1q.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
    have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
      blockAt_cast _ hB1q.left.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG]; omega)
    rw [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at hBD
    have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD (dst + 1)) :=
      blockAt_cast _ hB1q.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
    have hoL1 : o + (4 + lS) + 1 + (lG + 4 + lD + 3) = o + l1 := by omega
    have hPostOK : ExprOK w RAMMacros.none enc p (o + (4 + lS) + 1 + (lG + 4 + lD + 3)) lPost ePost
        [dst + 1] (dst + 2) (room - 2) (fun _ => TPost) := by
      rw [hoL1]; exact ExprOK.mono_time (okPost p [dst + 1] (dst + 2) (room - 2) (o + l1) hroomP hBP) htPostLe
    have hBF' : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD + 3) + lPost) (copyFin (dst + 2) dst) := by
      rw [hoL1]; exact hBF
    refine ⟨hB1, hBS, by simpa using hBQ 0 (by simp), hBG, fun x a ha => ?_⟩
    obtain ⟨bs, hIn, hsp⟩ := hsplitN x a ha
    obtain ⟨gK, hKB⟩ := queryTailN_post_local hw hroom3 g x a (clamp x a) (rawClamp x a)
      ((hA₀_eq x a).mp ha) (hRawFit x a ha) (hPostFit x a ha) (hPostEval x a ha)
      (hG₀ p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 hPostOK hBF' _ _ _ hIn rfl rfl hsp
    have hLa := hL x a ha
    have hbsL : bs.length ≤ L x := by
      have h1 := congrArg List.length hsp; simp only [List.length_append] at h1; omega
    have h1 := hmG hLa; have h2 := hmD hbsL
    have haEncLen : (Compile.QueryG.aEnc I g x a).length = (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
        (q : (g : I.Tag) × (I.dom g).denote) × (wireSpec I).Range q)).length := rfl
    refine ⟨gK, block_mono hKB (fun c _ hc => ?_) (fun c c' _ _ _ ⟨hEq, hTP⟩ => ⟨hEq, ?_⟩) (by omega)⟩
    · obtain ⟨⟨h1', h2', h3', h4', h5', _, h7'⟩, hwin⟩ := hc
      exact ⟨⟨h1', h2', h3', h4', h5', by omega, fits_mono (by omega) h7'⟩, hwin⟩
    · obtain ⟨hfp, hle, hle', hR, hmem⟩ := hTP
      exact ⟨hfp, hle, le_trans hle' (by change _ ≤ c.data.regs regC + (BitCodec.encode _).length + _; omega),
        hR, hmem⟩
  have hlEq : 4 + lS + 1 + ((lG + 4 + lD + 3) + lPost + 6) = (lS + lG + lD + 12) + lPost + 6 := by omega
  have htEq : (fun x => 2 * tS x + L x + ((tG (L x) + 4 + tD (L x) + 3) + TPost + 6) + 5) =
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) := by funext x; omega
  rw [hlEq, htEq] at hCore
  exact hCore

/-! ### `.cr` Raw Post-Processor Helpers & `f8ChalQC_cr_canonClamp` / `dfChalQC_cr_canonClamp` -/

private theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

private theorem sLay_list_map_layEnc {ℓ : ℕ} {Pt α : Type} [BitCodec Pt] [BitCodec α]
    {msgT : Ty (atomicSig ℓ Pt)} (hm : msgT.NoTbl) (f : msgT.denote → α)
    (hf : ∀ m, layEnc (aEnc ℓ Pt) (sLay ℓ Pt msgT hm) m = BitCodec.encode (f m)) :
    ∀ xs : List msgT.denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list msgT) hm) xs = BitCodec.encode (xs.map f)
  | [] => by simp only [sLay, layEnc, layEncList, List.map]; rfl
  | x :: xs => by
      have ih := sLay_list_map_layEnc hm f hf xs
      simp only [sLay, layEnc] at ih
      simp only [sLay, layEnc, layEncList, List.map, hf x, ih]; rfl

private theorem layEnc_sLay_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) none = [false] := by simp [sLay, layEnc]

private theorem layEnc_sLay_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h)) x := by simp [sLay, layEnc]

private theorem layEnc_sLay_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (show t.NoTbl from h.1)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt u (show u.NoTbl from h.2)) x.2 := by simp [sLay, layEnc]

private theorem fig8St_layEnc_toCrRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    BitCodec.encode (a.map fig8StOfV) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)) (toCrRaw a) := by
  rw [sLayPt_layEnc_eq_sLay]
  cases a with
  | none =>
      have hnone : toCrRaw (ℓ := ℓ) (Pt := Pt) none = none := rfl
      rw [hnone, layEnc_sLay_none (Pt := Pt)]; rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hvs := sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT)
        (adm_noTbl fsSendStT rfl) fsSendStOfV (sLay_fsSendSt_layEnc _) vs?
      have hvr := sLay_list_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .opt fsRecvStT)
        (adm_noTbl (.opt fsRecvStT) rfl) (Option.map fsRecvStOfV)
        (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRecvStT)
          (adm_noTbl fsRecvStT rfl) fsRecvStOfV (sLay_fsRecvSt_layEnc _))
        ((List.range (tc + 1)).map vrTbl)
      rw [List.map_map] at hvr
      have hcka := sLay_ckaSt_layEnc (ℓ := ℓ) (Pt := Pt) (adm_noTbl ckaStT rfl) γv
      have hcur := sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.opt PtT) (adm_noTbl (.opt PtT) rfl) cur?
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLay_some (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt),
        layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt), layEnc_sLay_prod (Pt := Pt)]
      have hp : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) p = BitCodec.encode p := by
        simp [sLay, layEnc]; rfl
      have hrk : layEnc (aEnc ℓ Pt) (sLay ℓ Pt BV256 trivial) rk = BitCodec.encode rk := by
        simp [sLay, layEnc]; rfl
      have htc : layEnc (aEnc ℓ Pt) (sLay ℓ Pt .nat trivial) tc = BitCodec.encode tc := by
        simp [sLay, layEnc]
      dsimp only
      rw [hp, hrk, hvs, hvr, hcka, hcur, htc]
      change true ::
          (BitCodec.encode (_root_.ReductionDsl.boolToParty p) ++
            (BitCodec.encode rk ++
              (BitCodec.encode (vs?.map fsSendStOfV) ++
                (BitCodec.encode
                  (List.map (Option.map fsRecvStOfV ∘ vrTbl) (List.range (tc + 1))) ++
                  (BitCodec.encode (ckaStOfV γv) ++
                    (BitCodec.encode cur? ++ BitCodec.encode tc)))))) = _
      rw [encode_boolToParty]

private theorem layEncList_take_le {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (L : Lay t) :
    ∀ (xs : List t.denote) (n : ℕ),
      (layEncList enc L (xs.take n)).length ≤ (layEncList enc L xs).length
  | [], _ => by simp [layEncList]
  | _ :: _, 0 => by simp [layEncList]
  | _ :: xs, n + 1 => by
      have ih := layEncList_take_le enc L xs n
      simp only [List.take_succ_cons, layEncList, List.length_cons, List.length_append]; omega

private theorem range_map_getD_self {α : Type} (xs : List (Option α)) :
    (List.range xs.length).map (fun k => xs.getD k none) = xs := by
  refine List.ext_getElem (by simp) fun i _ h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

private theorem opt_noTbl {S : Sig} {t : Ty S} (h : (Ty.opt t).NoTbl) : t.NoTbl := h
private theorem prod_noTbl_fst {S : Sig} {t u : Ty S} (h : (Ty.prod t u).NoTbl) : t.NoTbl := h.1
private theorem prod_noTbl_snd {S : Sig} {t u : Ty S} (h : (Ty.prod t u).NoTbl) : u.NoTbl := h.2
private theorem list_noTbl {S : Sig} {t : Ty S} (h : (Ty.list t).NoTbl) : t.NoTbl := h

private theorem layEnc_sLayPt_some {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.opt t).NoTbl) (x : t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt t) h) (some x) =
      true :: layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (opt_noTbl h)) x := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_prod {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t u : Ty (atomicSig ℓ Pt)} (h : (Ty.prod t u).NoTbl) (x : (Ty.prod t u).denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.prod t u) h) x =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (prod_noTbl_fst h)) x.1 ++
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt u (prod_noTbl_snd h)) x.2 := by simp [sLayPt, layEnc]

private theorem layEnc_sLayPt_list {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {t : Ty (atomicSig ℓ Pt)} (h : (Ty.list t).NoTbl) (xs : List t.denote) :
    layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (.list t) h) xs =
      layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt t (list_noTbl h)) xs := by simp [sLayPt, layEnc]

private theorem toCrRaw_clampCr_length_le {ℓ capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw (clampCr capNat a))).length ≤
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length := by
  refine le_trans
    (b := (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (clampCrRaw capNat a)).length) ?_
    (layEnc_clampNat_length_le (capNat := capNat) fig8CrRawT (adm_noTbl _ fig8CrRawT_adm)
      (toCrRaw a))
  cases a with
  | none => exact le_rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntSend : (Ty.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))).NoTbl := hntRaw.2.2.1
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      let hntCka : (ckaStT (Pt := Pt)).NoTbl := hntRaw.2.2.2.2.1
      let hntPt : (Ty.opt (PtT (Pt := Pt))).NoTbl := hntRaw.2.2.2.2.2.1
      let vs' := clampNat capNat (.opt fsSendStT) hntSend vs?
      let vrList' := ((List.range (tc + 1)).map vrTbl).map (clampNat capNat (.opt fsRecvStT) hntRecv)
      let γv' := clampNat capNat ckaStT hntCka γv
      let cur' := clampNat capNat (.opt PtT) hntPt cur?
      let tc' := min tc capNat
      have hlen' : (vrList'.take (tc' + 1)).length = tc' + 1 := by simp [vrList', tc']
      have hmap : (List.range (tc' + 1)).map (fun k => (vrList'.take (tc' + 1)).getD k none) =
          vrList'.take (tc' + 1) := by
        have h0 := range_map_getD_self (vrList'.take (tc' + 1)); rwa [hlen'] at h0
      have hLHS : toCrRaw (clampCr capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))))) =
          some (p, (rk, (vs', (vrList'.take (tc' + 1), (γv', (cur', tc')))))) := by
        change some (p, (rk, (vs', ((List.range (tc' + 1)).map
            (fun k => (vrList'.take (tc' + 1)).getD k none), (γv', (cur', tc')))))) = _
        rw [hmap]
      have hRHS : clampCrRaw capNat (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs', (vrList', (γv', (cur', tc')))))) := rfl
      have htake := layEncList_take_le (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
        vrList' (tc' + 1)
      rw [hLHS, hRHS]
      simp only [layEnc_sLayPt_some (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt), List.length_cons, List.length_append]
      omega

private theorem natLeavesLt_toCrRaw {ℓ B : ℕ} {Pt : Type}
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (ha : NatLeavesLt B (.opt fig8StT) a) :
    NatLeavesLt B fig8CrRawT (toCrRaw a) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := ha
      refine ⟨hp, hrk, hvs, ?_, hγ, hcur, htc⟩
      intro y hy; obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy; exact hvr k

private theorem clampCr_eq_self {ℓ capNat : ℕ} {Pt : Type}
    (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (hnl : NatLeavesLt (capNat + 1) (.opt fig8StT) a)
    (hcr : ∀ yps, a.map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none) :
    clampCr capNat a = a := by
  unfold clampCr clampCrRaw
  rw [clampNat_eq_self fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a)
    (natLeavesLt_toCrRaw hnl)]
  cases a with
  | none => rfl
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      have hcr' := hcr _ rfl
      dsimp only [toCrRaw, ofCrRaw, toCrRawSt, ofCrRawSt, Option.map]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext k
      have htake : (((List.range (tc + 1)).map vrTbl).take (tc + 1)) =
          (List.range (tc + 1)).map vrTbl := List.take_of_length_le (by simp)
      rw [htake]
      by_cases hk : k < tc + 1
      · have hlen : k < ((List.range (tc + 1)).map vrTbl).length := by simp [hk]
        simp only [List.getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · have hge : ((List.range (tc + 1)).map vrTbl).length ≤ k := by simp; omega
        simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none]
        have hnone : (vrTbl k).map fsRecvStOfV = none := hcr' k (Nat.lt_of_succ_le (Nat.not_lt.1 hk))
        cases hvk : vrTbl k with
        | none => rfl
        | some r => rw [hvk] at hnone; cases hnone

private theorem getD_mem_or_none {α : Type} :
    ∀ (xs : List (Option α)) (k : ℕ), xs.getD k none = none ∨ xs.getD k none ∈ xs
  | [], _ => Or.inl rfl
  | _ :: _, 0 => Or.inr (List.Mem.head _)
  | _ :: xs, k + 1 =>
      match getD_mem_or_none xs k with
      | Or.inl h => Or.inl h
      | Or.inr h => Or.inr (List.Mem.tail _ h)

private theorem valFitsW_ofCrRaw {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : ValFitsW w (aEnc ℓ Pt) fig8CrRawT r) :
    ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, ⟨_, hvr⟩, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k _ => ?_, hγ, hcur, htc⟩
      change ValFitsW w (aEnc ℓ Pt) (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem natLeavesLt_ofCrRaw {ℓ B : ℕ} {Pt : Type}
    {r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote}
    (hr : NatLeavesLt B fig8CrRawT r) :
    NatLeavesLt B (.opt fig8StT) (ofCrRaw r) := by
  cases r with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      obtain ⟨hp, hrk, hvs, hvr, hγ, hcur, htc⟩ := hr
      refine ⟨hp, hrk, hvs, fun k => ?_, hγ, hcur, htc⟩
      change NatLeavesLt B (.opt fsRecvStT) ((vrList.take (tc + 1)).getD k none)
      rcases getD_mem_or_none (vrList.take (tc + 1)) k with h0 | hm
      · rw [h0]; exact trivial
      · exact hvr _ (List.mem_of_mem_take hm)

private theorem ofCrRaw_vR_gt_tcur {ℓ : ℕ} {Pt : Type}
    (r : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (yps : _) (hy : (ofCrRaw r).map fig8StOfV = some yps) :
    ∀ k > yps.tcur, yps.vR k = none := by
  cases r with
  | none => cases hy
  | some v =>
      rcases v with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only [ofCrRaw, Option.map] at hy
      cases hy
      intro k hk
      have htc : (fig8StOfV (ofCrRawSt (p, (rk, (vs?, (vrList, (γv, (cur?, tc)))))))).tcur = tc := rfl
      rw [htc] at hk
      have hge : (vrList.take (tc + 1)).length ≤ k := by
        have := List.length_take_le (tc + 1) vrList; omega
      change (((vrList.take (tc + 1)).getD k none).map fsRecvStOfV) = none
      simp only [List.getD, List.getElem?_eq_none hge, Option.getD_none, Option.map]

private theorem crPostExpr_exprExtra {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote) :
    exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr cap) (.cons v .nil) = 0 := by
  cases v with
  | none => rfl
  | some _ => simp [crPostExpr, exprExtra, Expr.eval, Option.elim, foldrX_zero]

private theorem foldr_step_tbl {α : Type} :
    ∀ (xs : List (Option α)) (m : ℕ), xs.length ≤ m →
      xs.foldr (fun x (acc : ℕ × (ℕ → Option α)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
        (m, fun _ => none) =
      (m - xs.length,
       fun j => if m - xs.length ≤ j ∧ j < m then xs.getD (j - (m - xs.length)) none else none)
  | [], m, _ => by
      apply Prod.ext; · simp
      · funext j; dsimp only [List.foldr, List.length_nil]
        split <;> [ (next h => omega); rfl ]
  | x :: xs, m, hle => by
      simp only [List.length_cons] at hle
      have ih := foldr_step_tbl xs m (by omega)
      simp only [List.foldr_cons, ih, List.length_cons]
      apply Prod.ext; · omega
      · funext j; dsimp only
        split
        · next hj =>
          split
          · have hsub : j - (m - (xs.length + 1)) = 0 := by omega
            rw [hsub]; rfl
          · next h1 => omega
        · next hj =>
          split
          · next h2 =>
            split
            · have hsub : j - (m - (xs.length + 1)) = (j - (m - xs.length)) + 1 := by omega
              rw [hsub]; rfl
            · next h2' => omega
          · next h2 =>
            split <;> [ (next h2' => omega); rfl ]

private theorem crPostExpr_eval {ℓ cap : ℕ} {Pt : Type}
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : match v with
      | none => True
      | some (_, (_, (_, (vrList, (_, (_, tc)))))) => (vrList.take (tc + 1)).length ≤ cap) :
    (crPostExpr cap).eval (.cons v .nil) = ofCrRaw v := by
  cases v with
  | none => rfl
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at hlen
      let L := vrList.take (tc + 1)
      have htake : L.take cap = L := List.take_of_length_le hlen
      have hf := congrArg Prod.snd (foldr_step_tbl L L.length le_rfl)
      simp only [Nat.sub_self, Nat.zero_le, true_and, Nat.sub_zero] at hf
      have hf' : (L.foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
          (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
          (L.length, fun _ => none)).2 = fun k => L.getD k none := by
        rw [hf]; funext k
        by_cases hk : k < L.length
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          have hge : L.length ≤ k := by omega
          simp [List.getD, List.getElem?_eq_none hge]
      have heval :
          (crPostExpr cap).eval
              (.cons (some (p, (rk, (vs?, (vrList, (γv, (cur?, tc))))))) .nil) =
            some (p, (rk, (vs?,
              (((L.take cap).foldr (fun x (acc : ℕ × (ℕ → Option _)) =>
                  (acc.1 - 1, fun j => if j = acc.1 - 1 then x else acc.2 j))
                (L.length, fun _ => none)).2,
              (γv, (cur?, tc)))))) := rfl
      rw [heval, htake, hf']; rfl

private theorem fits_one_of_pos {w : ℕ} (hw : 0 < w) : Fits w 1 := by
  unfold Fits
  have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

private theorem crPostExpr_fitsW {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    (v : (fig8CrRawT (ℓ := ℓ) (Pt := Pt)).denote)
    (htc : match v with
      | none => True
      | some (_, (_, (_, (_, (_, (_, tc)))))) => Fits w (tc + 1)) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons v .nil) := by
  have h1 : Fits w 1 := fits_one_of_pos hw0
  cases v with
  | none => exact ⟨trivial, trivial⟩
  | some s =>
      rcases s with ⟨p, rk, vs?, vrList, γv, cur?, tc⟩
      dsimp only at htc
      dsimp only [crPostExpr, exprFitsW, Expr.eval, Env.get]
      refine ⟨trivial, trivial, trivial, trivial, ⟨⟨⟨trivial, h1, htc⟩, trivial⟩,
        hcap, trivial, ⟨trivial, trivial⟩, fun _ _ _ =>
          ⟨⟨trivial, h1⟩, trivial, ⟨trivial, h1⟩, trivial⟩⟩,
        trivial, trivial, trivial⟩

private theorem crRaw_tc_and_len_le_cap {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (match clampCrRaw capNat a with
      | none => True
      | some (_, (_, (_, (vrList', (_, (_, tc')))))) =>
          (vrList'.take (tc' + 1)).length ≤ cap ∧ tc' + 1 ≤ cap) := by
  cases a with
  | none => exact trivial
  | some v =>
      rcases v with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
      let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
      let hntRecv : (Ty.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))).NoTbl :=
        list_noTbl (prod_noTbl_fst (prod_noTbl_snd (prod_noTbl_snd (prod_noTbl_snd (opt_noTbl hntRaw)))))
      have hgt := length_lt_layEncList (enc := aEnc ℓ Pt)
        (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv) ((List.range (tc + 1)).map vrTbl)
      simp only [List.length_map, List.length_range] at hgt
      have hrawEq : toCrRaw (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))) =
          some (p, (rk, (vs?, ((List.range (tc + 1)).map vrTbl, (γv, (cur?, tc)))))) := rfl
      rw [hrawEq, layEnc_sLayPt_some (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_prod (Pt := Pt), layEnc_sLayPt_prod (Pt := Pt),
        layEnc_sLayPt_list (Pt := Pt)] at hlen
      dsimp only at hlen
      simp only [List.length_cons, List.length_append] at hlen
      have hlenL : (layEncList (aEnc ℓ Pt) (sLayPt ℓ Pt (.opt fsRecvStT) hntRecv)
          ((List.range (tc + 1)).map vrTbl)).length ≤ cap := by omega
      have htc : (tc : ℕ) + 1 ≤ cap := le_trans (Nat.le_of_lt hgt) hlenL
      have htcLe : min (tc : ℕ) capNat + 1 ≤ cap :=
        le_trans (Nat.add_le_add_right (Nat.min_le_left (tc : ℕ) capNat) 1) htc
      change ((((List.range (tc + 1)).map vrTbl).map
          (clampNat capNat (.opt fsRecvStT) hntRecv)).take (min (tc : ℕ) capNat + 1)).length ≤ cap ∧
        min (tc : ℕ) capNat + 1 ≤ cap
      exact ⟨le_trans (List.length_take_le _ _) htcLe, htcLe⟩

private theorem crRaw_valFitsW_of_len {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hcap : Fits w cap) (hcapNat : Fits w capNat)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) fig8CrRawT (clampCrRaw capNat a) :=
  valFitsW_clampNat hcapNat fig8CrRawT (adm_noTbl _ fig8CrRawT_adm) (toCrRaw a) (fits_mono hlen hcap)

private theorem crPost_fitsW_of_len {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hcap : Fits w cap)
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (crPostExpr cap) (.cons (clampCrRaw capNat a) .nil) := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_fitsW hw0 hcap (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s => rcases s with ⟨_, _, _, _, _, _, _⟩; rw [hraw] at hbnd; exact fits_mono hbnd.2 hcap

private theorem crPost_eval_of_len {ℓ cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote}
    (hlen : (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
      (toCrRaw a)).length ≤ cap) :
    (crPostExpr cap).eval (.cons (clampCrRaw capNat a) .nil) = clampCr capNat a := by
  have hbnd := crRaw_tc_and_len_le_cap (capNat := capNat) hlen
  refine crPostExpr_eval (clampCrRaw capNat a) ?_
  cases hraw : clampCrRaw capNat a with
  | none => exact trivial
  | some s => rcases s with ⟨_, _, _, _, _, _, _⟩; rw [hraw] at hbnd; exact hbnd.1

/-- **`.cr` `PrimClampOKC` + `PrimCanonC` on `Fig8G Pt ℓ`** (`f8ChalQC_at` / `f8ChalQC_tight35`). -/
theorem f8ChalQC_cr_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessionPrim.SessOp → ℕ}
    {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (A₀ : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (hA₀ : ∀ x a, A₀ (.inr (.inr .cr)) x a ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmWireBij ℓ Pt) (capTag .cr) (.inr (.inr .cr)) x a)
    (clampFn : (g : (reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).dom g).denote →
      ((reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).cod g).denote →
      ((reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).cod g).denote)
    (hClampCr : ∀ x a, clampFn (.inr (.inr .cr)) x a = clampCr capNat a) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    let A := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) ∧
    ∀ P Q qBufOK,
      (∀ x, Q (.inr (.inr .cr)) x →
        qBufOK (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
        (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) := by
  intro f J_re BR qc A
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  let S0 := fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
  let cap := capTag .cr
  let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
  have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
          (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
    fun _ a => fig8St_layEnc_toCrRaw a
  have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ :
          Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      A₀ (.inr (.inr .cr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
    intro x a
    rw [hA₀ x a]
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
    rw [hlay x a]
  have hBoth := queryPrimCanonClamp_post_bPost
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀)
    (A_g := sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) cap)
    (clampTag := clampFn) (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y,
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧
      v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr .cr))
    (fun _ a => clampCrRaw capNat a) (fun _ a => clampCr capNat a) hClampCr hA₀ ePost
    (crPostExpr_exprExtra cap)
    (fun x a ha0 => crRaw_valFitsW_of_len hcapTag hcapNat ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_fitsW_of_len hw0 hcapTag ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0))
    (fun x a ha =>
      let ⟨ha0, _, hnl, hcr⟩ := ha
      ⟨(hA₀ x a).mpr ha0, clampCr_eq_self a hnl hcr⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨(hA₀ x (clampCr capNat a)).mp ((hlenEq x (clampCr capNat a)).mpr
          (le_trans (toCrRaw_clampCr_length_le a) ha0')),
        valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcapTag hcapNat ha0'),
        natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
        ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr (fig8ToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length
      rw [← fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
      exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcapTag fig8G_sigma_split
      (fig8SmWireBij ℓ Pt) RAMMacros.none p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm
      RAMMacros.none p o hb hblk)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
          (.inr (fig8ToQ ℓ Pt .cr x)) (fig8AnsFwd ℓ Pt .cr x a),
        ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono ha0' hcapTag, rfl⟩,
        sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          fig8G_sigma_split (fig8SmWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
    (fun x a ha0 => by
      let B0 := sessBaseWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8SmWireBij ℓ Pt)
      have hsp := sessWire_pair_split
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        fig8G_sigma_split (fig8SmWireBij ℓ Pt) (.inr (.inr .cr)) x a
      have ha0w := (hA₀ x a).mp ha0
      change (B0.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
        (BitCodec.encode (B0.toQ (.inr (.inr .cr)) x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left ha0w _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)
  exact ⟨hBoth.1.mono_time (fun _ => Nat.le_add_left _ _),
    fun P Q qBufOK hBuf => primCanonC_mono_time (hBoth.2 P Q qBufOK hBuf)
      (fun _ => Nat.le_add_left _ _)⟩

/-- **`.cr` `PrimClampOKC` + `PrimCanonC` on `Fig8DFG Pt ℓ`** (`dfChalQC_at` / `dfChalQC_tight`). -/
theorem dfChalQC_cr_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessionPrim.SessOp → ℕ}
    {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (A₀ : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (hA₀ : ∀ x a, A₀ (.inr (.inr .cr)) x a ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag .cr) (.inr (.inr .cr)) x a)
    (clampFn : (g : (reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).dom g).denote →
      ((reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).cod g).denote →
      ((reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).cod g).denote)
    (hClampCr : ∀ x a, clampFn (.inr (.inr .cr)) x a = clampCr capNat a) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    let A := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) ∧
    ∀ P Q qBufOK,
      (∀ x, Q (.inr (.inr .cr)) x →
        qBufOK (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
        (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) := by
  intro f J_re BR qc A
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  let hntRaw := adm_noTbl _ (fig8CrRawT_adm (ℓ := ℓ) (Pt := Pt))
  let cap := capTag .cr
  let ePost := crPostExpr (ℓ := ℓ) (Pt := Pt) cap
  have hlay : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
          (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a) :=
    fun _ a => fig8St_layEnc_toCrRaw a
  have hdec : ∀ x : (J_re.dom (.inr (.inr .cr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr .cr) : J_re.Tag), x⟩ :
          Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr .cr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr .cr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : Bool) (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      A₀ (.inr (.inr .cr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw a)).length ≤ cap := by
    intro x a
    rw [hA₀ x a]
    change (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a)).length ≤ cap ↔ _
    rw [hlay x a]
  have hBoth := queryPrimCanonClamp_post_bPost
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀)
    (A_g := sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) cap)
    (clampTag := clampFn) (rawT := fig8CrRawT)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y,
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧
      v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr .cr))
    (fun _ a => clampCrRaw capNat a) (fun _ a => clampCr capNat a) hClampCr hA₀ ePost
    (crPostExpr_exprExtra cap)
    (fun x a ha0 => crRaw_valFitsW_of_len hcapTag hcapNat ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_fitsW_of_len hw0 hcapTag ((hlenEq x a).mp ha0))
    (fun x a ha0 => crPost_eval_of_len ((hlenEq x a).mp ha0))
    (fun x a ha =>
      let ⟨ha0, _, hnl, hcr⟩ := ha
      ⟨(hA₀ x a).mpr ha0, clampCr_eq_self a hnl hcr⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨(hA₀ x (clampCr capNat a)).mp ((hlenEq x (clampCr capNat a)).mpr
          (le_trans (toCrRaw_clampCr_length_le a) ha0')),
        valFitsW_ofCrRaw (crRaw_valFitsW_of_len hcapTag hcapNat ha0'),
        natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw (toCrRaw a)),
        ofCrRaw_vR_gt_tcur (clampCrRaw capNat a)⟩)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw)
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)) ∧
        n = (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .cr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length
      rw [← fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr x]
      exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcapTag fig8DFG_sigma_split
      (fig8SmDFWireBij ℓ Pt) RAMMacros.none p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm
      RAMMacros.none p o hb hblk)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      exact ⟨primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
          (.inr (fig8DFToQ ℓ Pt .cr x)) (fig8DFAnsFwd ℓ Pt .cr x a),
        ⟨toCrRaw a, hlay x a, by rw [hlay x a]; exact fits_mono ha0' hcapTag, rfl⟩,
        sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a⟩)
    (fun x a ha0 => by
      let B0 := sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8SmDFWireBij ℓ Pt)
      have hsp := sessWire_pair_split
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (.inr (.inr .cr)) x a
      have ha0w := (hA₀ x a).mp ha0
      change (B0.pairCodec.encode ⟨⟨.inr (.inr .cr), x⟩, a⟩).length ≤
        (BitCodec.encode (B0.toQ (.inr (.inr .cr)) x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left ha0w _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)
  exact ⟨hBoth.1.mono_time (fun _ => Nat.le_add_left _ _),
    fun P Q qBufOK hBuf => primCanonC_mono_time (hBoth.2 P Q qBufOK hBuf)
      (fun _ => Nat.le_add_left _ _)⟩

end CodeQueryNPost

end Computational.Proofs.WordRAM.Session.BankedSessionCanonBase
