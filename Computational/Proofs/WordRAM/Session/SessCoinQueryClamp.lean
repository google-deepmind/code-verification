/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import coinSmallTag appears in exported RedQueriesIn transfers
public import Computational.Proofs.WordRAM.Session.SessCoinCapsOps  -- proof-setup: allow-public-import spkCapOpB, sessSmallHmacOpB, clampQueryCode, and liftSessCoinBaseRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import unqueryPtEqC, unqueryPtEqR, and PtEqTagWit appear in exported signatures
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Coin query-code clamp (`Session/SessCoinQueryClamp`, #22)

**Not trusted.** Proof-side only.

* `compReq_reSampAsm_clamp_eq` / `compileComp_reSampAsm_clamp_eq` / `compileRedB_reSampAsm_clamp_eq`:
  generic congruence of `compileRedB` onto `clampQueryCode U qc` for any assembled
  `reSampEC f (asmExtCodeC sc qc mc)` under `RedQueriesIn (U · = true)`.
* `liftSessCoinBaseRed_queriesIn_small`: `RedOps sessSmallHmacOpB R` gives
  `RedQueriesIn coinSmallTag (liftSessCoinBaseRed … R)`.
* `queriesIn_unqueryPtEqC_of`: `unqueryPtEqC` preserves every `QueriesIn U`.
* `hop2Coin_redQueriesIn_small`: the full Hop-2 coin chain
  `unqueryPtEqR ∘ reSampR f ∘ liftSessCoinBaseRed` from `RedOps spkCapOpB R`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty atomicSessionOps atomicSig
  coinOnlyIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (liftC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC isSamplePt
  liftSessCoinBaseRed noSamp ptStblC reSampEC sessCoinBaseIface sessCoinPtIface sessTblC
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (PtEqTagWit mkPtEqRet unqueryPtEqC
  unqueryPtEqR)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)

namespace Computational.Proofs.WordRAM.Session.SessCoinQueryClamp

/-! ## §1. Generic `ExtCodeC` congruences (local copies of `Fig8PhaseCodecs` private helpers) -/

private theorem compReq_ec_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I)
    (hite : EC₁.iteReq = EC₂.iteReq) (hopt : EC₁.caseOptReq = EC₂.caseOptReq)
    (hsum : EC₁.caseSumReq = EC₂.caseSumReq) (hsmp : EC₁.sampleReq = EC₂.sampleReq)
    (hqry : EC₁.queryReq = EC₂.queryReq) (hitr : EC₁.iterReq = EC₂.iterReq)
    (hfnd : EC₁.findMReq = EC₂.findMReq) (hany : EC₁.anyMReq = EC₂.anyMReq)
    (hmap : EC₁.mapMReq = EC₂.mapMReq) (hcfm : EC₁.consumeFirstMReq = EC₂.consumeFirstMReq)
    (hfld : EC₁.foldMReq = EC₂.foldMReq) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E EC₁ cm = compReq E EC₂ cm
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ => by dsimp only [compReq]; rw [hsmp]
  | _, _, .query _ _ => by dsimp only [compReq]; rw [hqry]
  | _, _, .bind c k => by
      dsimp only [compReq]
      rw [compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld c,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld k]
  | _, _, .ite _ c d => by
      dsimp only [compReq]
      rw [hite, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld c,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld d]
  | _, _, .caseOpt _ n s => by
      dsimp only [compReq]
      rw [hopt, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld n,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld s]
  | _, _, .caseSum _ l r => by
      dsimp only [compReq]
      rw [hsum, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld l,
        compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld r]
  | _, _, .iter _ _ b => by
      dsimp only [compReq]
      rw [hitr, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld b]
  | _, _, .findM _ _ p => by
      dsimp only [compReq]
      rw [hfnd, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .anyM _ _ p => by
      dsimp only [compReq]
      rw [hany, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .mapM _ _ f => by
      dsimp only [compReq]
      rw [hmap, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld f]
  | _, _, .consumeFirstM _ _ p _ => by
      dsimp only [compReq]
      rw [hcfm, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld p]
  | _, _, .foldM _ _ _ f => by
      dsimp only [compReq]
      rw [hfld, compReq_ec_eq E EC₁ EC₂ hite hopt hsum hsmp hqry hitr hfnd hany hmap hcfm hfld f]

private theorem compileComp_ec_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (E : ExtCode O) (EC₁ EC₂ : ExtCodeC O I) (U : I.Tag → Prop)
    (hite : EC₁.ite = EC₂.ite ∧ EC₁.iteLen = EC₂.iteLen)
    (hopt : EC₁.caseOpt = EC₂.caseOpt ∧ EC₁.caseOptLen = EC₂.caseOptLen)
    (hsum : EC₁.caseSum = EC₂.caseSum ∧ EC₁.caseSumLen = EC₂.caseSumLen)
    (hsmp : EC₁.sample = EC₂.sample ∧ EC₁.sampleLen = EC₂.sampleLen)
    (hqry : ∀ g, U g → EC₁.query g = EC₂.query g ∧ EC₁.queryLen g = EC₂.queryLen g)
    (hitr : EC₁.iter = EC₂.iter ∧ EC₁.iterLen = EC₂.iterLen)
    (hfnd : EC₁.findM = EC₂.findM ∧ EC₁.findMLen = EC₂.findMLen)
    (hany : EC₁.anyM = EC₂.anyM ∧ EC₁.anyMLen = EC₂.anyMLen)
    (hmap : EC₁.mapM = EC₂.mapM ∧ EC₁.mapMLen = EC₂.mapMLen)
    (hcfm : EC₁.consumeFirstM = EC₂.consumeFirstM ∧ EC₁.consumeFirstMLen = EC₂.consumeFirstMLen)
    (hfld : EC₁.foldM = EC₂.foldM ∧ EC₁.foldMLen = EC₂.foldMLen) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn U cm →
      compLen E EC₁ cm = compLen E EC₂ cm ∧ compileComp w E EC₁ cm = compileComp w E EC₂ cm
  | _, _, .ret _, _ => ⟨rfl, rfl⟩
  | _, _, .sample _ _, _ =>
      ⟨by dsimp only [compLen, compileComp.compLen]; rw [hsmp.2],
       by dsimp only [compileComp]; rw [hsmp.1]⟩
  | _, _, .query g _, hU => by
      obtain ⟨hq, hql⟩ := hqry g hU
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hql],
        by dsimp only [compileComp]; rw [hq]⟩
  | _, _, .bind c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld k h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2],
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]⟩
  | _, _, .ite _ c d, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld d h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hite.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hite.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .caseOpt _ n s, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld n h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld s h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hopt.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hopt.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .caseSum _ l r, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld l h.1
      obtain ⟨hl2, hc2⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld r h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hsum.2, hl1, hl2],
        by dsimp only [compileComp]; rw [hsum.1, hl1, hl2, hc1, hc2]⟩
  | _, _, .iter _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld b h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hitr.2, hl1],
        by dsimp only [compileComp]; rw [hitr.1, hl1, hc1]⟩
  | _, _, .findM _ _ p, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hfnd.2, hl1],
        by dsimp only [compileComp]; rw [hfnd.1, hl1, hc1]⟩
  | _, _, .anyM _ _ p, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hany.2, hl1],
        by dsimp only [compileComp]; rw [hany.1, hl1, hc1]⟩
  | _, _, .mapM _ _ f, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld f h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hmap.2, hl1],
        by dsimp only [compileComp]; rw [hmap.1, hl1, hc1]⟩
  | _, _, .consumeFirstM _ _ p _, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld p h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hcfm.2, hl1],
        by dsimp only [compileComp]; rw [hcfm.1, hl1, hc1]⟩
  | _, _, .foldM _ _ _ f, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_ec_eq w E EC₁ EC₂ U hite hopt hsum hsmp hqry hitr hfnd
        hany hmap hcfm hfld f h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hfld.2, hl1],
        by dsimp only [compileComp]; rw [hfld.1, hl1, hc1]⟩

/-! ## §2. Clamp congruence for assembled re-sampled codes -/

/-- `compReq` agrees identically under `clampQueryCode U qc`. -/
theorem compReq_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (mc : CompMapCfmCode) (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O (reSampI J f) Γ t) :
    compReq E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compReq E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm :=
  compReq_ec_eq (I := reSampI J f) E (reSampEC f (asmExtCodeC (O := O) sc qc mc))
    (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl cm

/-- Under `QueriesIn (U · = true) cm`, `compLen` and `compileComp` agree under the clamp. -/
theorem compileComp_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (w : ℕ) (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J)
    (qc : QueryCode J) (mc : CompMapCfmCode) (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O (reSampI J f) Γ t) (h : QueriesIn (I := reSampI J f) (fun g => U g = true) cm) :
    compLen E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compLen E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm ∧
    compileComp w E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) cm =
      compileComp w E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) cm :=
  compileComp_ec_eq (I := reSampI J f) w E (reSampEC f (asmExtCodeC (O := O) sc qc mc))
    (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) (fun g => U g = true)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (fun g hU => by
      dsimp only [reSampEC, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, clampQueryCode]
      simp only [hU, ↓reduceIte]
      exact ⟨trivial, trivial⟩)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ cm h

/-- Under `RedQueriesIn (U · = true) R`, `compileRedB` agrees under the clamp. -/
theorem compileRedB_reSampAsm_clamp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : ℕ) (f : SampFn J) (U : J.Tag → Bool) (sc : SampCode J) (qc : QueryCode J)
    (mc : CompMapCfmCode) (E : ExtCode O)
    (R : CostedReduction O (reSampI J f) G Cd rIn aIn aOut out) (rc : RedCode)
    (hU : RedQueriesIn (I := reSampI J f) (fun g => U g = true) R) :
    compileRedB B w E (reSampEC f (asmExtCodeC (O := O) sc qc mc)) R rc =
      compileRedB B w E (reSampEC f (asmExtCodeC (O := O) sc (clampQueryCode U qc) mc)) R rc := by
  have hi := (compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.init hU.init).2
  have hh := (compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.handle hU.handle).2
  have hf := (compileComp_reSampAsm_clamp_eq w f U sc qc mc E R.finish hU.finish).2
  dsimp only [compileRedB, compilePhase]
  rw [hi, hh, hf]

/-! ## §3. `coinSmallTag` from `sessSmallHmacOpB` across the coin lift -/

private theorem queriesIn_all_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all_local hU c, queriesIn_all_local hU k⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      queriesIn_all_local hU body

private theorem queriesIn_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC_local c _ h.1, queriesIn_dropSamplePtC_local k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_local b _ h

/-- Transfer `RedOps sessSmallHmacOpB R` to `RedQueriesIn coinSmallTag` on `liftSessCoinBaseRed`. -/
theorem liftSessCoinBaseRed_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessSmallHmacOpB o = true) R) :
    RedQueriesIn (fun g => coinSmallTag g = true)
      (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R) := by
  have hQU : ∀ o, sessSmallHmacOpB (K := K) (decT := decT) o = true →
      ∀ (ho : (sessTblC ℓ Pt C K Dh encPt encT decT lam o).isSome = true),
      coinSmallTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Sum.inl ⟨o, ho⟩) = true := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) hQ _ <;> first | rfl | (cases o <;> exact hQ)
  have hlift := fun {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ t) (hc : CompOps (fun o => sessSmallHmacOpB o = true) c) =>
    queriesIn_liftC (I := coinOnlyIface ℓ Pt) (Emb := coinEmb (sessPrimSpec ℓ Pt))
      (tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam) (stbl := ptStblC ℓ Pt)
      (U := fun g => coinSmallTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g = true)
      (fun _ _ => rfl) c (CompOps.mono hQU c hc) (queriesIn_all_local (fun _ => rfl) c)
  exact ⟨queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.init h.1),
    queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.handle h.2.1),
    queriesIn_dropSamplePtC_local (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      _ _ (hlift R.finish h.2.2)⟩

/-! ## §4. `unqueryPtEqC` preserves `QueriesIn U` -/

private theorem queriesIn_mkPtEqRet_any {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : ReductionDsl.Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    QueriesIn U (mkPtEqRet (J := J) hp e) := by
  rcases hp with ⟨rfl, rfl⟩; trivial

/-- `unqueryPtEqC` only removes queries, so it preserves every `QueriesIn U`. -/
theorem queriesIn_unqueryPtEqC_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn U cm → QueriesIn U (unqueryPtEqC ptEqTag? cm)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, h => by
      dsimp only [unqueryPtEqC]
      split
      · exact queriesIn_mkPtEqRet_any _ e
      · exact h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h =>
      ⟨queriesIn_unqueryPtEqC_of ptEqTag? c h.1, queriesIn_unqueryPtEqC_of ptEqTag? k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_unqueryPtEqC_of ptEqTag? b h

/-! ## §5. Full Hop-2 coin chain -/

/-- `RedOps spkCapOpB R` gives `RedQueriesIn coinSmallTag` on
`unqueryPtEqR ptEqTag? (reSampR f (liftSessCoinBaseRed … R))`. -/
theorem hop2Coin_redQueriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))
    (ptEqTag? : (g : (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).Tag) →
      Option (PtEqTagWit ((reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).dom g)
        ((reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f).cod g)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedQueriesIn (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      (fun g => coinSmallTag g = true)
      (unqueryPtEqR ptEqTag? (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))) := by
  have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB h)
  exact ⟨queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.init),
    queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.handle),
    queriesIn_unqueryPtEqC_of ptEqTag? _ ((queriesIn_reSampC f _ _).mpr hb.finish)⟩

end Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
