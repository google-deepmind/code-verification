/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets

/-!
# Guarded-support bounds for `Auth.shcr` (`PqCanonAuthShcrChPre`)

Untrusted, proofs only (`Computational/Proofs/`). Discharges the `NoDhSecretsAuth`, `chPre`,
`init` (`scTPk` / `scRR`), `chCD` (`chDone`), `outLen` (`finish`), and parametric `AuthResponse`
bit-length serializer obligations for both raw `shcrAuth1KeyKindProgH S b` and canonicalized/
re-sampled `reSampR2 f (canonAuthPrimR2 W (shcrAuth1KeyKindProgH S b))` (specialized to
`canonAuShcrR2`), keeping the answer predicate `A : AnsPred _` **completely generic** (works
unchanged for uniform `nativeAnsA cap` AND any per-tag `nativeAnsAG capG` with
`capG : AuthPTag → ℕ`):

1. **`NoDhSecretsAuth` transfer (§1):** Syntactic `compNoDhB` is preserved verbatim by
   `canonAuthPrimC W` and `reSampC f` (`compNoDhB_canonAuthPrimC`, `compNoDhB_reSampC`). Applying
   `AuthNoDhSecrets.compNoDhB_sound` yields unconditional `NoDhSecretsAuth` on all emitted
   responses of `handlePre` (`.inl`), `resume`, and `handlePost`.
2. **`chPre` pause-challenge bound (§2):** On `handlePre`, only `sendOPK` and `sendNoOPK` can
   pause (`.inr (c, pv, s')`). Walking `tryPauseC` / `preCheckC` directly proves `s' = s` and
   `c = bu.pqspkB` literally from the input query `t : AuthQuery S`, unconditionally (no state
   invariant, no `A` assumptions), giving `(BitCodec.encode c).length ≤ ((authGame S).encQ t).length`
   and discharging `48 * (BitCodec.encode c).length + 76 ≤ tS` directly for `shcr_dsPre_at`.
3. **`init` / `chCD` (`chDone`) / `outLen` (`finish`) (§3):** Direct `gsupp` facts on
   `canonAuShcrR2.{init,chDone,finish}` matching `shcr_dsCD_at` and `shcr_dsFin_at` at arbitrary `A`.
4. **Parametric `AuthResponse` bit-length bounds (§4):** Exact per-field byte-length → bit-length
   bounds on every non-`dhSecretsResp` constructor of `AuthResponse` (parametric in per-field bounds,
   no hardcoded `8192`), bridging directly into `authRSer_pre_tS_le` / `authRSer_tS_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface PB TwoStageCostedReduction Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes DRKey HandshakeHdr PreKeyBundleInput
  PreKeyMsg QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename liftRen mapComp
  mapExpr tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 shcrAuth1KeyKindProgH shcrKindChDoneC shcrKindFinishC shcrKindHandlePreC
  shcrKindInitC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh
  avoidsDhSecrets_of_not_contains compNoDhB compNoDhB_sound containsDhSecretsB exprNoDhB
  isDhSecretsTy shcrAH_noDh_handlePost shcrAH_noDh_handlePre shcrAH_noDh_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimR2 castPB mapQueryComp mapQueryRed2 tightWidths widenAeadDom
  widenDmkDom widenPBE widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampFixedVal_of_not_needsClamp clampIn2 clampPhase1 clampPhase3 needsClamp
  queriesIn_clampPhase3 reSampC_clampPhase1 reSampC_clampPhase3 renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

/-! ## 1. Syntactic `compNoDhB` preservation & unconditional `NoDhSecretsAuth` -/

private theorem exprNoDhB_cast_eq {k M : ℕ+} (h : k = M) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB k)) :
    exprNoDhB (h ▸ e : Expr pqAtomicOps Γ (PB M)) = exprNoDhB e := by
  cases h; rfl

private theorem exprNoDhB_widenPBE (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PB k)) :
    exprNoDhB (widenPBE k M e) = exprNoDhB e := by
  unfold widenPBE
  split_ifs with h hlt
  · cases h; rfl
  · simp only [castPB]
    rw [exprNoDhB_cast_eq]
    rfl
  · rfl

private theorem exprNoDhB_widenSigDom (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.prod (PB m) (PB 64)))) :
    exprNoDhB (widenSigDom m M e) = exprNoDhB e := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · simp [exprNoDhB, exprNoDhB_widenPBE, isDhSecretsTy]

private theorem exprNoDhB_widenSpqrRecvDom (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (PB c))) :
    exprNoDhB (widenSpqrRecvDom c M e) = exprNoDhB e := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp [exprNoDhB, exprNoDhB_widenPBE, isDhSecretsTy]

private theorem exprNoDhB_widenDmkDom (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PB 32) (.opt (PB s)))) :
    exprNoDhB (widenDmkDom s M e) = exprNoDhB e := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · simp [exprNoDhB, exprNoDhB_widenPBE, isDhSecretsTy]

private theorem exprNoDhB_widenAeadDom (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.prod (PB 32) (.prod (PB 32) (PB 16)))
      (.prod (PB a) (PB b)))) :
    exprNoDhB (widenAeadDom a b A B e) = exprNoDhB e := by
  unfold widenAeadDom
  split_ifs with h
  · rcases h with ⟨h1, h2⟩; cases h1; cases h2; rfl
  · simp [exprNoDhB, exprNoDhB_widenPBE, isDhSecretsTy]

private theorem compNoDhB_canonAuthPTagQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : AuthPTag) (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom g)) :
    compNoDhB (canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) = exprNoDhB e := by
  rcases g with g | g <;> cases g
  all_goals dsimp only [canonAuthPTagQuery]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact exprNoDhB_widenSigDom _ W.sig e
  · exact exprNoDhB_widenSigDom _ W.sig e
  · rfl
  · rfl
  · rfl
  · exact exprNoDhB_widenPBE _ W.hkdf e
  · rfl
  · rfl
  · rfl
  · split_ifs with h
    · rcases h with ⟨h1, h2⟩; cases h1; cases h2; rfl
    · simp [compNoDhB, exprNoDhB, exprNoDhB_widenPBE, isDhSecretsTy]
  · split_ifs with h
    · cases h; exact exprNoDhB_widenSpqrRecvDom _ W.spqrRecvC e
    · simp [compNoDhB, exprNoDhB, exprNoDhB_widenPBE, exprNoDhB_widenSpqrRecvDom, isDhSecretsTy]
  · exact exprNoDhB_widenDmkDom _ W.dmk e
  · split_ifs with h
    · cases h; exact exprNoDhB_widenAeadDom _ _ W.encA W.encM e
    · simp [compNoDhB, exprNoDhB, exprNoDhB_widenPBE, exprNoDhB_widenAeadDom]
  · split_ifs with h
    · cases h; exact exprNoDhB_widenAeadDom _ _ W.decA W.decC e
    · simp [compNoDhB, exprNoDhB, exprNoDhB_widenPBE, exprNoDhB_widenAeadDom]

/-- `mapQueryComp` preserves `compNoDhB` whenever every query substitution preserves `exprNoDhB`. -/
theorem compNoDhB_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hf : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compNoDhB (fQ g e) = exprNoDhB e) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compNoDhB (mapQueryComp fQ c) = compNoDhB c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf c,
        compNoDhB_mapQueryComp fQ hf k]
  | _, _, .ite _ c d => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf c,
        compNoDhB_mapQueryComp fQ hf d]
  | _, _, .caseOpt _ n s => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf n,
        compNoDhB_mapQueryComp fQ hf s]
  | _, _, .caseSum _ l r => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf l,
        compNoDhB_mapQueryComp fQ hf r]
  | _, _, .sample _ _ => rfl
  | _, _, .query g e => hf g e
  | _, _, .iter _ _ body => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf body]
  | _, _, .findM _ _ p => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf p]
  | _, _, .anyM _ _ p => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf p]
  | _, _, .mapM _ _ g => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf g]
  | _, _, .consumeFirstM _ _ p _ => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf p]
  | _, _, .foldM _ _ _ g => by
      simp [mapQueryComp, compNoDhB, compNoDhB_mapQueryComp fQ hf g]

/-- `canonAuthPrimC W` preserves `compNoDhB` identically. -/
theorem compNoDhB_canonAuthPrimC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compNoDhB (canonAuthPrimC W c) = compNoDhB c :=
  compNoDhB_mapQueryComp _ (fun g e => compNoDhB_canonAuthPTagQuery W g e) c

/-- `reSampC f` preserves `compNoDhB` identically. -/
theorem compNoDhB_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compNoDhB (reSampC f c) = compNoDhB c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      simp [reSampC, compNoDhB, compNoDhB_reSampC f c, compNoDhB_reSampC f k]
  | _, _, .ite _ c d => by
      simp [reSampC, compNoDhB, compNoDhB_reSampC f c, compNoDhB_reSampC f d]
  | _, _, .caseOpt _ n s => by
      simp [reSampC, compNoDhB, compNoDhB_reSampC f n, compNoDhB_reSampC f s]
  | _, _, .caseSum _ l r => by
      simp [reSampC, compNoDhB, compNoDhB_reSampC f l, compNoDhB_reSampC f r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp [reSampC, compNoDhB, compNoDhB_reSampC f body]
  | _, _, .findM _ _ p => by simp [reSampC, compNoDhB, compNoDhB_reSampC f p]
  | _, _, .anyM _ _ p => by simp [reSampC, compNoDhB, compNoDhB_reSampC f p]
  | _, _, .mapM _ _ g => by simp [reSampC, compNoDhB, compNoDhB_reSampC f g]
  | _, _, .consumeFirstM _ _ p _ => by simp [reSampC, compNoDhB, compNoDhB_reSampC f p]
  | _, _, .foldM _ _ _ g => by simp [reSampC, compNoDhB, compNoDhB_reSampC f g]

private theorem authPrim_smp_noDh (s : pqAuthPrimIface.smp.Samp) :
    containsDhSecretsB (pqAuthPrimIface.smp.sTy s) = false := by
  cases s with
  | bool => rfl
  | index _ => rfl
  | base b => cases b <;> rfl

private theorem authPrim_cod_noDh (g : pqAuthPrimIface.Tag) :
    containsDhSecretsB (pqAuthPrimIface.cod g) = false := by
  rcases g with g | g <;> cases g <;> rfl

private theorem reSampI_smp_noDh (f : SampFn pqAuthPrimIface)
    (s : (reSampI pqAuthPrimIface f).smp.Samp) :
    containsDhSecretsB ((reSampI pqAuthPrimIface f).smp.sTy s) = false :=
  authPrim_smp_noDh s

private theorem reSampI_cod_noDh (f : SampFn pqAuthPrimIface)
    (g : (reSampI pqAuthPrimIface f).Tag) :
    containsDhSecretsB ((reSampI pqAuthPrimIface f).cod g) = false :=
  authPrim_cod_noDh g

private theorem shcrSt_noDh (S : Setup) (b : QueryBudget) :
    containsDhSecretsB (shcrAuth1KeyKindProgH S b).σ = false := rfl

private theorem authQ_noDh (S : Setup) :
    containsDhSecretsB (authCodec S).Q = false := rfl

private theorem shcrPi_noDh (S : Setup) (b : QueryBudget) :
    containsDhSecretsB (shcrAuth1KeyKindProgH S b).π = false := rfl

private theorem kemY_noDh :
    containsDhSecretsB (.prod (PB 32) (PB 1568)) = false := rfl

private theorem reSampCanon_noDh_sum {σ qT chT pT : Ty pqAtomicSig}
    (hσ : containsDhSecretsB σ = false) (hq : containsDhSecretsB qT = false)
    (W : CanonWidths) (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (cm : Comp pqAtomicOps pqAuthPrimIface [σ, qT]
      (.sum (.prod authRT σ) (.prod chT (.prod pT σ))))
    (hcm : compNoDhB cm = true) (s : σ.denote) (q : qT.denote)
    (r : authRT.denote) (s' : σ.denote)
    (hv : Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampC f (canonAuthPrimC W cm)) (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r := by
  have hc : compNoDhB (reSampC f (canonAuthPrimC W cm)) = true := by
    rw [compNoDhB_reSampC, compNoDhB_canonAuthPrimC]; exact hcm
  have hρ : EnvAvoidsDh (.cons s (.cons q .nil) : Env [σ, qT]) :=
    ⟨avoidsDhSecrets_of_not_contains σ hσ s, avoidsDhSecrets_of_not_contains qT hq q, trivial⟩
  have h := compNoDhB_sound (I := reSampI pqAuthPrimIface f)
    (reSampI_smp_noDh f) (reSampI_cod_noDh f) A
    (reSampC f (canonAuthPrimC W cm)) (.cons s (.cons q .nil)) hρ hc (Sum.inl (r, s')) hv
  exact noDhSecretsAuth_of_avoidsDh r h.2.1

private theorem reSampCanon_noDh_res
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (S : Setup)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (_root_.SignalPqxdh.authSpec S)
      (authCodec S) rIn aIn aOut ch rIn2 out)
    (hσ : containsDhSecretsB R.σ = false) (hπ : containsDhSecretsB R.π = false)
    (hy : containsDhSecretsB rIn2 = false)
    (W : CanonWidths) (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (hcm : compNoDhB R.resume = true) (s : R.σ.denote) (pv : R.π.denote) (y : rIn2.denote)
    (v : (authCodec S).R.denote × R.σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampC f (canonAuthPrimC W R.resume)) (.cons s (.cons pv (.cons y .nil))))) :
    NoDhSecretsAuth v.1 := by
  have hc : compNoDhB (reSampC f (canonAuthPrimC W R.resume)) = true := by
    rw [compNoDhB_reSampC, compNoDhB_canonAuthPrimC]; exact hcm
  have hρ : EnvAvoidsDh (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) :=
    ⟨avoidsDhSecrets_of_not_contains R.σ hσ s, avoidsDhSecrets_of_not_contains R.π hπ pv,
      avoidsDhSecrets_of_not_contains rIn2 hy y, trivial⟩
  have h := compNoDhB_sound (I := reSampI pqAuthPrimIface f)
    (reSampI_smp_noDh f) (reSampI_cod_noDh f) A
    (reSampC f (canonAuthPrimC W R.resume)) (.cons s (.cons pv (.cons y .nil))) hρ hc v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 h.2.1

private theorem reSampCanon_noDh_post {σ qT : Ty pqAtomicSig}
    (hσ : containsDhSecretsB σ = false) (hq : containsDhSecretsB qT = false)
    (W : CanonWidths) (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (cm : Comp pqAtomicOps pqAuthPrimIface [σ, qT] (.prod authRT σ))
    (hcm : compNoDhB cm = true) (s : σ.denote) (q : qT.denote)
    (v : authRT.denote × σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampC f (canonAuthPrimC W cm)) (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hc : compNoDhB (reSampC f (canonAuthPrimC W cm)) = true := by
    rw [compNoDhB_reSampC, compNoDhB_canonAuthPrimC]; exact hcm
  have hρ : EnvAvoidsDh (.cons s (.cons q .nil) : Env [σ, qT]) :=
    ⟨avoidsDhSecrets_of_not_contains σ hσ s, avoidsDhSecrets_of_not_contains qT hq q, trivial⟩
  have h := compNoDhB_sound (I := reSampI pqAuthPrimIface f)
    (reSampI_smp_noDh f) (reSampI_cod_noDh f) A
    (reSampC f (canonAuthPrimC W cm)) (.cons s (.cons q .nil)) hρ hc v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 h.2.1

/-- Unconditional `NoDhSecretsAuth` on canonicalized/re-sampled `handlePre` (generic `W`, `f`,
and `A` — works for uniform `nativeAnsA` AND any per-tag `nativeAnsAG capG`). -/
theorem shcr_reSampCanon_noDhSecrets_handlePre (S : Setup) (b : QueryBudget) (W : CanonWidths)
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (q : (authCodec S).Q.denote)
    (r : (authCodec S).R.denote) (s' : (shcrAuth1KeyKindProgH S b).σ.denote)
    (hv : Sum.inl (r, s') ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampR2 f (canonAuthPrimR2 W (shcrAuth1KeyKindProgH S b))).handlePre
        (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r :=
  reSampCanon_noDh_sum (shcrSt_noDh S b) (authQ_noDh S) W f A
    (shcrAuth1KeyKindProgH S b).handlePre (shcrAH_noDh_handlePre S b) s q r s' hv

/-- Unconditional `NoDhSecretsAuth` on canonicalized/re-sampled `handlePost` (generic `W`, `f`, `A`). -/
theorem shcr_reSampCanon_noDhSecrets_handlePost (S : Setup) (b : QueryBudget) (W : CanonWidths)
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × (shcrAuth1KeyKindProgH S b).σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampR2 f (canonAuthPrimR2 W (shcrAuth1KeyKindProgH S b))).handlePost
        (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 :=
  reSampCanon_noDh_post (shcrSt_noDh S b) (authQ_noDh S) W f A
    (shcrAuth1KeyKindProgH S b).handlePost (shcrAH_noDh_handlePost S b) s q v hv

private theorem canonAuthPrimC_clampPhase3' (W : CanonWidths) {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, rIn2] out) :
    canonAuthPrimC W (clampPhase3 c) = clampPhase3 (canonAuthPrimC W c) := by
  unfold clampPhase3
  split_ifs
  · exact congrArg (Comp.bind _) (AutoPqCanonMiscRen.canonAuthPrimC_compRename W renClamp3 c)
  · rfl

private theorem wireEval_clampPhase3' {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) :
    wireEval (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) =
      wireEval c (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil))) := by
  unfold clampPhase3
  by_cases hn : needsClamp rIn2 = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact wireEval_rename c renClamp3
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))
      (.cons (clampFixedVal rIn2 y) (.cons v₀ (.cons v₁ (.cons y .nil))))
      fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' =>
            cases v'' with
            | zero => rfl
            | succ v''' => nomatch v'''
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

private theorem wireEval_reSamp_canon_clamp3 {w : Nat} (hw0 : 0 < w)
    {t₀ t₁ t₂ a : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, t₂] a)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : t₂.denote) :
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (clampPhase3 c)))
      (.cons v₀ (.cons v₁ (.cons y .nil))) =
    wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c))
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal t₂ y) .nil))) := by
  rw [canonAuthPrimC_clampPhase3', reSampC_clampPhase3, wireEval_clampPhase3']

/-- Specialized `NoDhSecretsAuth` for `canonAuShcrR2.handlePre` (any `A`). -/
theorem canonAuShcr_noDhSecrets_handlePre (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (q : (authCodec S).Q.denote)
    (r : (authCodec S).R.denote) (s' : (canonAuShcrR2 S b w hw0).σ.denote)
    (hv : .inl (r, s') ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw0).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth r :=
  shcr_reSampCanon_noDhSecrets_handlePre S b tightWidths (pqBaseSampFn w hw0) A s q r s' hv

private theorem canonAuthPrimR2_resume_eq {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    (canonAuthPrimR2 W R).resume = canonAuthPrimC W R.resume := rfl

private theorem subst_r2_resume {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {A : AnsPred I} {P : Cd.R.denote → Prop}
    {R₁ R₂ : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    (h : R₁ = R₂)
    (h₂ : ∀ (s : R₂.σ.denote) (pv : R₂.π.denote) (y : rIn2.denote) (v : Cd.R.denote × R₂.σ.denote),
      v ∈ gsupp I A (wireEval R₂.resume (.cons s (.cons pv (.cons y .nil)))) → P v.1) :
    ∀ (s : R₁.σ.denote) (pv : R₁.π.denote) (y : rIn2.denote) (v : Cd.R.denote × R₁.σ.denote),
      v ∈ gsupp I A (wireEval R₁.resume (.cons s (.cons pv (.cons y .nil)))) → P v.1 := by
  subst h; exact h₂

private theorem gsupp_reSampR2_canon_clampIn2_resume {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    {P : Cd.R.denote → Prop}
    (hP : ∀ (s : R.σ.denote) (pv : R.π.denote) (y : rIn2.denote) (v : Cd.R.denote × R.σ.denote),
      v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths R.resume))
          (.cons s (.cons pv (.cons y .nil)))) → P v.1)
    (s : (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (clampIn2 R))).σ.denote)
    (pv : (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (clampIn2 R))).π.denote)
    (y : rIn2.denote)
    (v : Cd.R.denote × (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (clampIn2 R))).σ.denote)
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
      (wireEval (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (clampIn2 R))).resume
        (.cons s (.cons pv (.cons y .nil))))) :
    P v.1 := by
  dsimp only [reSampR2] at s pv v hv ⊢
  rw [canonAuthPrimR2_resume_eq tightWidths (clampIn2 R)] at hv
  dsimp only [canonAuthPrimR2, mapQueryRed2, clampIn2] at s pv v hv
  rw [wireEval_reSamp_canon_clamp3 hw0 R.resume s pv y] at hv
  exact hP s pv (clampFixedVal rIn2 y) v hv

/-- Specialized `NoDhSecretsAuth` for `canonAuShcrR2.resume` (any `A`). -/
theorem canonAuShcr_noDhSecrets_resume (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    ∀ (s : (canonAuShcrR2 S b w hw0).σ.denote) (pv : (canonAuShcrR2 S b w hw0).π.denote)
      (y : Bytes × Bytes) (v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote),
      v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) A
        (wireEval (canonAuShcrR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))) →
      NoDhSecretsAuth v.1 :=
  subst_r2_resume (A := A) (P := fun r : (authCodec S).R.denote => NoDhSecretsAuth r)
    (rfl : canonAuShcrR2 S b w hw0 =
      reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))))
    (gsupp_reSampR2_canon_clampIn2_resume (P := fun r : (authCodec S).R.denote => NoDhSecretsAuth r) hw0 A
      (shcrAuth1KeyKindProgH S b)
      (reSampCanon_noDh_res S (shcrAuth1KeyKindProgH S b) (shcrSt_noDh S b) (shcrPi_noDh S b) kemY_noDh
        tightWidths (pqBaseSampFn w hw0) A (shcrAH_noDh_resume S b)))

/-- Specialized `NoDhSecretsAuth` for `canonAuShcrR2.handlePost` (any `A`). -/
theorem canonAuShcr_noDhSecrets_handlePost (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote)
    (hv : v ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw0).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 :=
  shcr_reSampCanon_noDhSecrets_handlePost S b tightWidths (pqBaseSampFn w hw0) A s q v hv

/-! ## 2. Unconditional `chPre` (`handlePre` `.inr (c, pv, s')` challenge bound) -/

/-- `BitCodec.encode bu.pqspkB` is a sub-slice of `BitCodec.encode bu`. -/
theorem preKeyBundle_pqspkB_encode_le (bu : PreKeyBundleInput) :
    (BitCodec.encode bu.pqspkB).length ≤ (BitCodec.encode bu).length := by
  change (BitCodec.encode bu.pqspkB).length ≤
    (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
      BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
      BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
  simp only [List.length_append]
  omega

/-- `BitCodec.encode bu.pqspkB` fits inside `((authGame S).encQ (.sendOPK u i bu m0 m1)).length`. -/
theorem authQuery_sendOPK_pqspkB_encode_le (S : Setup)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    (BitCodec.encode bu.pqspkB).length ≤
      ((authGame S).encQ (.sendOPK u i bu m0 m1)).length := by
  have hbu := preKeyBundle_pqspkB_encode_le bu
  have he : ((authGame S).encQ (.sendOPK u i bu m0 m1)).length =
      (BitCodec.encode (4 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length := rfl
  rw [he]
  simp only [List.length_append]
  omega

/-- `BitCodec.encode bu.pqspkB` fits inside `((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length`. -/
theorem authQuery_sendNoOPK_pqspkB_encode_le (S : Setup)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bu : PreKeyBundleInput) (m0 m1 : Bytes) :
    (BitCodec.encode bu.pqspkB).length ≤
      ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length := by
  have hbu := preKeyBundle_pqspkB_encode_le bu
  have he : ((authGame S).encQ (.sendNoOPK u i bu m0 m1)).length =
      (BitCodec.encode (5 : Nat) ++ BitCodec.encode u ++ BitCodec.encode i ++
        BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length := rfl
  rw [he]
  simp only [List.length_append]
  omega

private def GPost {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  ∀ y ∈ gsupp I A (wireEval c ρ), P y

private theorem gpost_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop} (h : P (e.eval ρ)) :
    GPost A (.ret e) ρ P := by
  intro y hy; cases mem_gsupp_pure hy; exact h

private theorem gpost_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {Pa : a.denote → Prop} {Pb : b.denote → Prop}
    (hc : GPost A c ρ Pa) (hk : ∀ x, Pa x → GPost A k (.cons x ρ) Pb) :
    GPost A (.bind c k) ρ Pb := by
  intro y hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk x (hc x hx) y hy'

private theorem gpost_bind_any {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {Pb : b.denote → Prop}
    (hk : ∀ x, GPost A k (.cons x ρ) Pb) :
    GPost A (.bind c k) ρ Pb :=
  gpost_bind (fun _ _ => trivial) (fun x _ => hk x)

private theorem gpost_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (hc : b.eval ρ = true → GPost A c ρ P) (hd : b.eval ρ = false → GPost A d ρ P) :
    GPost A (.ite b c d) ρ P := by
  intro y hy
  simp only [wireEval] at hy
  cases h : b.eval ρ with
  | true => simp [h] at hy; exact hc h y hy
  | false => simp [h] at hy; exact hd h y hy

private theorem gpost_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → GPost A n ρ P)
    (hs : ∀ x, e.eval ρ = some x → GPost A s (.cons x ρ) P) :
    GPost A (.caseOpt e n s) ρ P := by
  intro y hy
  simp only [wireEval] at hy
  cases h : e.eval ρ with
  | none => simp [h] at hy; exact hn h y hy
  | some x => simp [h] at hy; exact hs x h y hy

private theorem gpost_sendPre_body {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (tr : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps I Γ t)
    (htr_ret : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    (htr_bind : ∀ {Γ a b} (c : Comp pqAtomicOps pqAuthPrimIface Γ a)
      (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.bind c k) = .bind (tr c) (tr k))
    (htr_ite : ∀ {Γ t} (cond : Expr pqAtomicOps Γ .bool)
      (c d : Comp pqAtomicOps pqAuthPrimIface Γ t),
      tr (.ite cond c d) = .ite cond (tr c) (tr d))
    (htr_caseOpt : ∀ {Γ a b} (e : Expr pqAtomicOps Γ (.opt a))
      (n : Comp pqAtomicOps pqAuthPrimIface Γ b) (s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.caseOpt e n s) = .caseOpt e (tr n) (tr s))
    (S : Setup) (K : Nat) (opk : Bool) (A : AnsPred I)
    {Δ : List (Ty pqAtomicSig)}
    (r : ∀ {t}, Var [embedTy (.prod _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)] t → Var Δ t)
    (ρ : Env Δ) :
    GPost A (tr (compRename r (mapComp tlAuthPrim
      ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
          (Γ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy.prod
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]) (.fst (.var .zero)) fun s =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S K opk s x) fun p =>
        .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
          .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
            (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))) :
        Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
          [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy.prod
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy]
          (.opt (.prod (_root_.SignalPqxdh.LegacyCosted.B 1568)
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy)))))) ρ
      (fun opt => match opt with
        | none => True
        | some (pk, d) =>
            let x := (ρ.get (r .zero)).2
            d.2.1 = x.2.2.1 ∧ pk = x.2.2.1.2.2.2.2.2.2.1) := by
  dsimp only [
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    Comp.letC, Comp.caseOptC, Comp.iteC, mapComp, compRename]
  rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun s0 hs0 => ?_
  rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun x0 hx0 => ?_
  rw [htr_bind, htr_ite]
  refine gpost_bind (a := .opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy))
    (Pa := fun p => match p with | none => True | some d => d.2.1 = x0.2.2.1) ?_ ?_
  · refine gpost_ite (fun _ => by rw [htr_ret]; exact gpost_ret trivial) fun _ => ?_
    rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun _ _ => ?_
    rw [htr_bind]
    refine gpost_bind (a := .opt (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy))
      (Pa := fun pc => match pc with | none => True | some d => d.2.1 = x0.2.2.1) ?_ ?_
    · rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun bu hbu => ?_
      repeat first
        | (rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun _ _ => ?_)
        | (rw [htr_bind]; refine gpost_bind_any fun _ => ?_)
        | (rw [htr_ite]; refine gpost_ite (fun _ => by rw [htr_ret]; exact gpost_ret trivial) fun _ => ?_)
        | (rw [htr_caseOpt]; refine gpost_caseOpt (fun _ => by rw [htr_ret]; exact gpost_ret trivial) fun _ _ => ?_)
      rw [htr_ret]; exact gpost_ret hbu.symm
    · intro pc hpc; rw [htr_caseOpt]
      refine gpost_caseOpt (fun _ => by rw [htr_ret]; exact gpost_ret trivial) fun d hd => ?_
      have hdd : d.2.1 = x0.2.2.1 := by have hpe : pc = some d := hd; simpa [hpe] using hpc
      rw [htr_bind, htr_ret]; refine gpost_bind (gpost_ret rfl) fun _ _ => ?_
      rw [htr_bind]; refine gpost_bind_any fun _ => ?_
      rw [htr_ret]; refine gpost_ret ?_
      change match (if ! _ then none else if _ then some d else none) with
        | none => True | some d' => d'.2.1 = x0.2.2.1
      split_ifs <;> simp [hdd]
  · intro p hp; rw [htr_ret]; refine gpost_ret ?_
    have hx0' : x0 = (ρ.get (r .zero)).2 := hx0.symm
    rcases p with _ | d
    · trivial
    · refine ⟨by rw [← hx0']; exact hp, ?_⟩
      have hd1 : d.2.1 = (ρ.get (r .zero)).2.2.2.1 := by simpa [hx0'] using hp
      exact congrArg (fun b => b.2.2.2.2.2.2.1) hd1

private theorem gpost_caseSum_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps I (a :: Γ) c} {r : Comp pqAtomicOps I (b :: Γ) c}
    {ρ : Env Γ} {P : c.denote → Prop} {x : a.denote}
    (he : e.eval ρ = Sum.inl x) (hl : GPost A l (.cons x ρ) P) :
    GPost A (.caseSum e l r) ρ P := by
  intro y hy
  simp only [wireEval] at hy
  rw [he] at hy
  exact hl y hy

private theorem gpost_caseSum_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps I (a :: Γ) c} {r : Comp pqAtomicOps I (b :: Γ) c}
    {ρ : Env Γ} {P : c.denote → Prop} {x : b.denote}
    (he : e.eval ρ = Sum.inr x) (hr : GPost A r (.cons x ρ) P) :
    GPost A (.caseSum e l r) ρ P := by
  intro y hy
  simp only [wireEval] at hy
  rw [he] at hy
  exact hr y hy

private theorem gpost_tr_wrapInl0 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (tr : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps I Γ t)
    (htr_ret : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    (htr_bind : ∀ {Γ a b} (c : Comp pqAtomicOps pqAuthPrimIface Γ a)
      (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.bind c k) = .bind (tr c) (tr k))
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface Γ a) {ρ : Env Γ}
    {P : a.denote ⊕ b.denote → Prop} (hInl : ∀ x, P (.inl x)) :
    GPost A (tr (.bind m (.ret (.inl .v0)))) ρ P := by
  rw [htr_bind]
  exact gpost_bind_any fun x => by rw [htr_ret]; exact gpost_ret (hInl x)

private theorem gpost_tr_wrapInl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (tr : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps I Γ t)
    (htr_ret : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    (htr_bind : ∀ {Γ a b} (c : Comp pqAtomicOps pqAuthPrimIface Γ a)
      (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.bind c k) = .bind (tr c) (tr k))
    {A : AnsPred I} {Γ Δ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (ren : ∀ {x}, Var Γ x → Var Δ x)
    (m : Comp pqAtomicOps pqAuthPrimIface Γ a) {ρ : Env Δ}
    {P : a.denote ⊕ b.denote → Prop} (hInl : ∀ x, P (.inl x)) :
    GPost A (tr (compRename ren (.bind m (.ret (.inl .v0))))) ρ P := by
  change GPost A (tr (.bind (compRename ren m) (.ret (.inl .v0)))) ρ P
  exact gpost_tr_wrapInl0 tr htr_ret htr_bind _ hInl

private theorem liftRen_comp {S : _root_.ReductionDsl.Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {x : Ty S}
    (ξ₂ : ∀ {a}, Var Γ₂ a → Var Γ₃ a) (ξ₁ : ∀ {a}, Var Γ₁ a → Var Γ₂ a) :
    (fun {a} (v : Var (x :: Γ₁) a) =>
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ₂
        (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ₁ v)) =
      (fun {a} (v : Var (x :: Γ₁) a) =>
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen (fun v => ξ₂ (ξ₁ v)) v) := by
  funext a v; cases v <;> rfl

private theorem exprRename_comp {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
    (ξ₂ : ∀ {a}, Var Γ₂ a → Var Γ₃ a) (ξ₁ : ∀ {a}, Var Γ₁ a → Var Γ₂ a)
    (e : Expr O Γ₁ t) :
    exprRename ξ₂ (exprRename ξ₁ e) = exprRename (fun v => ξ₂ (ξ₁ v)) e := by
  induction e generalizing Γ₂ Γ₃ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
      simp only [exprRename, iha]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      simp only [exprRename, iha, ihb]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [exprRename, ihc, iha, ihb]
  | letE a b iha ihb =>
      simp only [exprRename]; rw [iha, ihb, liftRen_comp]
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      simp only [exprRename]; rw [ihl, ihp, liftRen_comp]
  | caseOpt e n s ihe ihn ihs =>
      simp only [exprRename]; rw [ihe, ihn, ihs, liftRen_comp]
  | caseSum e l r ihe ihl ihr =>
      simp only [exprRename]; rw [ihe, ihl, ihr, liftRen_comp, liftRen_comp]
  | foldrB _ l z f ihl ihz ihf =>
      simp only [exprRename]; rw [ihl, ihz, ihf, liftRen_comp, liftRen_comp]

private theorem compRename_comp {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
    (ξ₂ : ∀ {a}, Var Γ₂ a → Var Γ₃ a) (ξ₁ : ∀ {a}, Var Γ₁ a → Var Γ₂ a)
    (c : Comp O I Γ₁ t) :
    compRename ξ₂ (compRename ξ₁ c) = compRename (fun v => ξ₂ (ξ₁ v)) c := by
  induction c generalizing Γ₂ Γ₃ with
  | ret _ | sample _ _ | query _ _ => simp only [compRename, exprRename_comp]
  | bind _ _ ihc ihk => simp only [compRename]; rw [ihc, ihk, liftRen_comp]
  | ite _ _ _ ihc ihd => simp only [compRename, exprRename_comp, ihc, ihd]
  | caseOpt _ _ _ ihn ihs =>
      simp only [compRename, exprRename_comp]; rw [ihn, ihs, liftRen_comp]
  | caseSum _ _ _ ihl ihr =>
      simp only [compRename, exprRename_comp]; rw [ihl, ihr, liftRen_comp, liftRen_comp]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      simp only [compRename, exprRename_comp]; rw [ih, liftRen_comp]
  | consumeFirstM _ _ _ _ ih =>
      simp only [compRename, exprRename_comp]; rw [ih, liftRen_comp]
  | foldM _ _ _ f ih =>
      simp only [compRename, exprRename_comp]; rw [ih, liftRen_comp, liftRen_comp]

private theorem gpost_tr_retInl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (tr : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps I Γ t)
    (htr_ret : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    {A : AnsPred I} {Γ Δ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (ren : ∀ {x}, Var Γ x → Var Δ x)
    (e : Expr pqAtomicOps Γ a) {ρ : Env Δ}
    {P : a.denote ⊕ b.denote → Prop} (hInl : ∀ x, P (.inl x)) :
    GPost A (tr (compRename ren (.ret (.inl e)))) ρ P := by
  change GPost A (tr (.ret (.inl (exprRename ren e)))) ρ P
  rw [htr_ret]
  exact gpost_ret (hInl _)

private theorem gpost_tr_handlePre_pause {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (tr : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps I Γ t)
    (htr_ret : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), tr (.ret e) = .ret e)
    (htr_bind : ∀ {Γ a b} (c : Comp pqAtomicOps pqAuthPrimIface Γ a)
      (k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.bind c k) = .bind (tr c) (tr k))
    (htr_ite : ∀ {Γ t} (cond : Expr pqAtomicOps Γ .bool)
      (c d : Comp pqAtomicOps pqAuthPrimIface Γ t),
      tr (.ite cond c d) = .ite cond (tr c) (tr d))
    (htr_caseOpt : ∀ {Γ a b} (e : Expr pqAtomicOps Γ (.opt a))
      (n : Comp pqAtomicOps pqAuthPrimIface Γ b) (s : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b),
      tr (.caseOpt e n s) = .caseOpt e (tr n) (tr s))
    (htr_caseSum : ∀ {Γ a b c} (e : Expr pqAtomicOps Γ (.sum a b))
      (l : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) c)
      (rr : Comp pqAtomicOps pqAuthPrimIface (b :: Γ) c),
      tr (.caseSum e l rr) = .caseSum e (tr l) (tr rr))
    (S : Setup) (b : QueryBudget) (A : AnsPred I)
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (t : AuthQuery S) :
    ∀ (c : Bytes) (pv : (shcrAuth1KeyKindProgH S b).π.denote)
      (s' : (shcrAuth1KeyKindProgH S b).σ.denote),
      .inr (c, pv, s') ∈ gsupp I A
        (wireEval (tr (shcrAuth1KeyKindProgH S b).handlePre)
          (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      s' = s ∧
        (match t with
        | .sendOPK _ _ bu _ _ => c = bu.pqspkB
        | .sendNoOPK _ _ bu _ _ => c = bu.pqspkB
        | _ => False) := by
  intro c pv s' hmem
  let P : ((authCodec S).R.denote × (shcrAuth1KeyKindProgH S b).σ.denote) ⊕
      (Bytes × (shcrAuth1KeyKindProgH S b).π.denote × (shcrAuth1KeyKindProgH S b).σ.denote) →
      Prop :=
    fun v => match v with
      | .inl _ => True
      | .inr (c', _, s'') => s'' = s ∧
          match (generalizing := false) t with
          | .sendOPK _ _ bu _ _ => c' = bu.pqspkB
          | .sendNoOPK _ _ bu _ _ => c' = bu.pqspkB
          | _ => False
  have hP_inl : ∀ x, P (.inl x) := fun _ => trivial
  suffices hG : GPost A (tr (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) P by
    simpa [P] using hG (.inr (c, pv, s')) hmem
  unfold shcrKindHandlePreC dispatchAuthQ
  cases t with
  | sendOPK u i bu m0 m1 | sendNoOPK u i bu m0 m1 =>
      repeat (rw [htr_caseSum]; refine gpost_caseSum_inr rfl ?_)
      rw [htr_caseSum]; refine gpost_caseSum_inl rfl ?_
      rw [compRename, htr_bind]
      refine gpost_bind
        (a := .opt (.prod (PB 1568) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pauseTy)))
        (Pa := fun opt => match opt with | none => True | some (pk, _) => pk = bu.pqspkB) ?_ ?_
      · unfold liftAuthPrim1; rw [compRename, htr_bind, compRename, htr_ret]
        refine gpost_bind (gpost_ret rfl) fun pr hpr => ?_
        rw [compRename_comp]; intro opt hopt
        have h := gpost_sendPre_body tr htr_ret htr_bind htr_ite htr_caseOpt S
          (AuthKindFuels.ofBudget S b).K_on _ A _ _ opt hopt
        rcases opt with _ | ⟨pk, d⟩; · trivial
        · rw [← hpr] at h; exact h.2
      · intro opt hopt; rw [compRename, htr_caseOpt]
        refine gpost_caseOpt (fun _ => gpost_tr_wrapInl tr htr_ret htr_bind _ _ hP_inl) fun p hp => ?_
        rw [compRename, htr_ret]; refine gpost_ret ?_; have hpe : opt = some p := hp; rw [hpe] at hopt; exact ⟨rfl, hopt⟩
  | initPrin _ =>
      rw [htr_caseSum]; exact gpost_caseSum_inl rfl (gpost_tr_wrapInl0 tr htr_ret htr_bind _ hP_inl)
  | revealDhSecrets =>
      repeat (rw [htr_caseSum]; refine gpost_caseSum_inr rfl ?_)
      rw [htr_caseSum]; exact gpost_caseSum_inl rfl (gpost_tr_retInl tr htr_ret _ _ hP_inl)
  | registerKey _ =>
      repeat (rw [htr_caseSum]; refine gpost_caseSum_inr rfl ?_)
      exact gpost_tr_wrapInl tr htr_ret htr_bind _ _ hP_inl
  | _ =>
      repeat (rw [htr_caseSum]; refine gpost_caseSum_inr rfl ?_)
      rw [htr_caseSum]; exact gpost_caseSum_inl rfl (gpost_tr_wrapInl tr htr_ret htr_bind _ _ hP_inl)

/-- **Exact `chPre` challenge equality** for canonicalized/re-sampled `handlePre`
(generic `W`, `f`, and `A` — works for uniform `nativeAnsA` AND any per-tag `nativeAnsAG capG`). -/
theorem shcr_reSampCanon_chPre_eq (S : Setup) (b : QueryBudget) (W : CanonWidths)
    (f : SampFn pqAuthPrimIface) (A : AnsPred (reSampI pqAuthPrimIface f))
    (s : (shcrAuth1KeyKindProgH S b).σ.denote) (t : AuthQuery S)
    {c : Bytes} {pv : (shcrAuth1KeyKindProgH S b).π.denote}
    {s' : (shcrAuth1KeyKindProgH S b).σ.denote}
    (hc : .inr (c, pv, s') ∈ gsupp (reSampI pqAuthPrimIface f) A
      (wireEval (reSampR2 f (canonAuthPrimR2 W (shcrAuth1KeyKindProgH S b))).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    s' = s ∧
      match (generalizing := false) t with
      | .sendOPK _ _ bu _ _ => c = bu.pqspkB
      | .sendNoOPK _ _ bu _ _ => c = bu.pqspkB
      | _ => False :=
  gpost_tr_handlePre_pause (fun x => reSampC f (canonAuthPrimC W x))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) S b A s t c pv s' hc

/-- **Specialized `chPre` equality** for `canonAuShcrR2.handlePre` (any `A`). -/
theorem canonAuShcr_chPre_eq (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (t : AuthQuery S)
    {c : Bytes} {pv : (canonAuShcrR2 S b w hw0).π.denote}
    {s' : (canonAuShcrR2 S b w hw0).σ.denote}
    (hc : .inr (c, pv, s') ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    s' = s ∧
      match (generalizing := false) t with
      | .sendOPK _ _ bu _ _ => c = bu.pqspkB
      | .sendNoOPK _ _ bu _ _ => c = bu.pqspkB
      | _ => False :=
  shcr_reSampCanon_chPre_eq S b tightWidths (pqBaseSampFn w hw0) A s t hc

/-- **Unconditional `chPre` bit-length bound against the query encoding:**
every pause challenge `c` emitted by `canonAuShcrR2.handlePre` on query `t` satisfies
`(BitCodec.encode c).length ≤ ((authGame S).encQ t).length` (no state invariant, no `A` guard). -/
theorem canonAuShcr_chPre_bits_le_encQ (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (t : AuthQuery S)
    {c : Bytes} {pv : (canonAuShcrR2 S b w hw0).π.denote}
    {s' : (canonAuShcrR2 S b w hw0).σ.denote}
    (hc : .inr (c, pv, s') ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode c).length ≤ ((authGame S).encQ t).length := by
  have h := (canonAuShcr_chPre_eq S b hw0 A s t hc).2
  cases t with
  | sendOPK u i bu m0 m1 =>
      rw [h]; exact authQuery_sendOPK_pqspkB_encode_le S u i bu m0 m1
  | sendNoOPK u i bu m0 m1 =>
      rw [h]; exact authQuery_sendNoOPK_pqspkB_encode_le S u i bu m0 m1
  | _ => exact False.elim h

/-! ## 3. Guarded-support `init` (`scTPk`/`scRR`), `chCD` (`chDone`), and `outLen` (`finish`) -/

private theorem mapQueryComp_of_kemDecaps' (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    QueriesIn (fun g : AuthPTag => g = Sum.inl .kemDecaps) c →
      mapQueryComp (fun {_Γ} g e =>
        canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c = c := by
  induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query g _ =>
      intro hQ; rcases g with g1 | g2
      · cases g1 <;> first | rfl | cases hQ
      · cases g2 <;> cases hQ
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; simp only [mapQueryComp, ih1 h1, ih2 h2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      intro hQ; simp only [mapQueryComp, ih hQ]

/-- `chDone` returns `scTPk = s.1.2.2.1` identically on `canonAuShcrR2` (any `A`). -/
theorem canonAuShcr_chCD_eq (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (bb : Bool) :
    ∀ c ∈ gsupp _ A (wireEval (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons bb .nil))),
      c = s.1.2.2.1 := by
  intro c hc
  obtain ⟨_, hx, hc⟩ := mem_gsupp_bind hc
  cases mem_gsupp_pure hx
  cases mem_gsupp_pure hc
  rfl

/-- `finish` returns either clamped stage-2 `y.2.take 1568` or `rrCt` of some
`r ∈ s.1.2.2.2.2.2.2.1` (`scRR`). -/
theorem canonAuShcr_finish_mem (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (s : (canonAuShcrR2 S b w hw0).σ.denote) (bb : Bool) (y : Bytes × Bytes) :
    ∀ o ∈ gsupp _ A
      (wireEval (canonAuShcrR2 S b w hw0).finish (.cons s (.cons bb (.cons y .nil)))),
      o = y.2.take 1568 ∨ ∃ r ∈ s.1.2.2.2.2.2.2.1, o = r.2.2.2.2.1 := by
  intro o ho
  have hQfin : QueriesIn (fun g : AuthPTag => g = Sum.inl .kemDecaps)
      (shcrAuth1KeyKindProgH S b).finish :=
    ⟨trivial, ⟨rfl, trivial⟩, trivial⟩
  dsimp only [canonAuShcrR2, reSampR2, canonAuthPrimR2, mapQueryRed2, clampIn2] at s ho
  rw [mapQueryComp_of_kemDecaps' tightWidths _ ((queriesIn_clampPhase3 _ _).mpr hQfin),
      reSampC_clampPhase3, wireEval_clampPhase3'] at ho
  obtain ⟨_, hx, ho''⟩ := mem_gsupp_bind ho
  cases mem_gsupp_pure hx
  obtain ⟨f, hf, ho'''⟩ := mem_gsupp_bind ho''
  cases mem_gsupp_pure ho'''
  rcases f with _ | r
  · exact Or.inl rfl
  · have hr := gsupp_findML_mem (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (A := A)
      _ _ r hf
    exact Or.inr ⟨r, List.mem_of_mem_take hr, rfl⟩

/-! ## 4. Parametric `AuthResponse` bit-length bounds (no hardcoded `8192`) -/

private theorem uint32_encode_length (u : UInt32) : (BitCodec.encode u).length = 32 := by
  change (List.ofFn fun (i : Fin 32) => u.toBitVec.getLsbD i.val).length = 32
  exact List.length_ofFn

private theorem flatMap_pair_len : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len bs]; omega

private theorem encode_nat_lt16_len {n : Nat} (hn : n < 16) :
    (BitCodec.encode n).length ≤ 10 := by
  have h1 : (BitCodec.encode n).length = 2 * (MainSecurity.natToBits n).length + 2 := by
    change (((MainSecurity.natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    rw [List.length_append, flatMap_pair_len]; rfl
  have h2 : (MainSecurity.natToBits n).length ≤ 4 := by
    interval_cases n <;> simp [MainSecurity.natToBits]
  omega

/-- Parametric `DRKey` bit-length bound. -/
theorem drKey_encode_length_le (k : DRKey) {Lrk Lck Lpqr : Nat}
    (hrk : k.rootKey.length ≤ Lrk) (hck : k.chainKey.length ≤ Lck)
    (hpqr : k.pqrKey.length ≤ Lpqr) :
    (BitCodec.encode k).length ≤ 9 * (Lrk + Lck + Lpqr) + 3 := by
  change (BitCodec.encode k.rootKey ++ BitCodec.encode k.chainKey ++
    BitCodec.encode k.pqrKey).length ≤ _
  have h1 := bytes_encode_length k.rootKey
  have h2 := bytes_encode_length k.chainKey
  have h3 := bytes_encode_length k.pqrKey
  simp only [List.length_append]
  omega

/-- Parametric `PreKeyBundleInput` bit-length bound. -/
theorem preKeyBundle_encode_length_le (bu : PreKeyBundleInput)
    {Lik Lspk Lssig Lopk Lpq Lpqsig : Nat}
    (hik : bu.ikB.length ≤ Lik) (hspk : bu.spkB.length ≤ Lspk)
    (hssig : bu.spkSig.length ≤ Lssig)
    (hopk : ∀ p, bu.opkB? = some p → p.2.length ≤ Lopk)
    (hpq : bu.pqspkB.length ≤ Lpq) (hpqsig : bu.pqspkSig.length ≤ Lpqsig) :
    (BitCodec.encode bu).length ≤
      9 * (Lik + Lspk + Lssig + Lopk + Lpq + Lpqsig) + 103 := by
  change (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
    BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
    BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length ≤ _
  have h_ik := bytes_encode_length bu.ikB
  have h_spkid := uint32_encode_length bu.spkId
  have h_spk := bytes_encode_length bu.spkB
  have h_ssig := bytes_encode_length bu.spkSig
  have h_pqid := uint32_encode_length bu.pqspkId
  have h_pq := bytes_encode_length bu.pqspkB
  have h_pqsig := bytes_encode_length bu.pqspkSig
  have h_opk : (BitCodec.encode bu.opkB?).length ≤ 34 + 9 * Lopk := by
    cases ho : bu.opkB? with
    | none =>
        change ([false]).length ≤ 34 + 9 * Lopk
        simp only [List.length_singleton]; omega
    | some p =>
        change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ 34 + 9 * Lopk
        have hp1 := uint32_encode_length p.1
        have hp2 := bytes_encode_length p.2
        have hpl := hopk p ho
        simp only [List.length_cons, List.length_append]
        omega
  simp only [List.length_append]
  omega

/-- Parametric `HandshakeHdr` bit-length bound. -/
theorem handshakeHdr_encode_length_le (h : HandshakeHdr) {Lik Lek Lct : Nat}
    (hik : h.ikAPk.length ≤ Lik) (hek : h.ekAPk.length ≤ Lek) (hct : h.kemCt.length ≤ Lct) :
    (BitCodec.encode h).length ≤ 9 * (Lik + Lek + Lct) + 100 := by
  change (BitCodec.encode h.ikAPk ++ BitCodec.encode h.ekAPk ++ BitCodec.encode h.spkId ++
    BitCodec.encode h.opkId? ++ BitCodec.encode h.pqspkId ++ BitCodec.encode h.kemCt).length ≤ _
  have h1 := bytes_encode_length h.ikAPk
  have h2 := bytes_encode_length h.ekAPk
  have h3 := uint32_encode_length h.spkId
  have h5 := uint32_encode_length h.pqspkId
  have h6 := bytes_encode_length h.kemCt
  have h4 : (BitCodec.encode h.opkId?).length ≤ 33 := by
    cases h.opkId? with
    | none => change ([false]).length ≤ 33; simp
    | some u =>
        change (true :: BitCodec.encode u).length ≤ 33
        have := uint32_encode_length u
        simp only [List.length_cons]; omega
  simp only [List.length_append]
  omega

/-- Parametric `PreKeyMsg` bit-length bound (in `(Lik, Lek, Lkem, Leph, Lspqr, Lct)`). -/
theorem preKeyMsg_encode_length_le (m : PreKeyMsg) {Lik Lek Lkem Leph Lspqr Lct : Nat}
    (hik : m.hdr.ikAPk.length ≤ Lik) (hek : m.hdr.ekAPk.length ≤ Lek)
    (hkem : m.hdr.kemCt.length ≤ Lkem) (heph : m.ephAPk.length ≤ Leph)
    (hspqr : m.pqRatchetMsg.length ≤ Lspqr) (hct : m.aeadCt.length ≤ Lct) :
    (BitCodec.encode m).length ≤ 9 * (Lik + Lek + Lkem + Leph + Lspqr + Lct) + 103 := by
  change (BitCodec.encode m.hdr ++ BitCodec.encode m.ephAPk ++ BitCodec.encode m.pqRatchetMsg ++
    BitCodec.encode m.aeadCt).length ≤ _
  have hh := handshakeHdr_encode_length_le m.hdr hik hek hkem
  have he := bytes_encode_length m.ephAPk
  have hp := bytes_encode_length m.pqRatchetMsg
  have hc := bytes_encode_length m.aeadCt
  simp only [List.length_append]
  omega

/-- Per-constructor byte-length predicate on non-`dhSecretsResp` `AuthResponse` values,
parametric in `L_fixed` (keys/sigs/KEM cts/pks) and `(L_spqr, L_pt, L_ct)`. -/
@[expose] def AuthRespBytesLe (L_fixed L_spqr L_pt L_ct : Nat) : AuthResponse → Prop
  | .noneResp => True
  | .initPrinResp a b => a.length ≤ L_fixed ∧ b.length ≤ L_fixed
  | .pkResp pk => pk.length ≤ L_fixed
  | .corrResp a b => a.length ≤ L_fixed ∧ b.length ≤ L_fixed
  | .bundleResp bu =>
      bu.ikB.length ≤ L_fixed ∧ bu.spkB.length ≤ L_fixed ∧ bu.spkSig.length ≤ L_fixed ∧
      (∀ p, bu.opkB? = some p → p.2.length ≤ L_fixed) ∧
      bu.pqspkB.length ≤ L_fixed ∧ bu.pqspkSig.length ≤ L_fixed
  | .sendFreshResp m =>
      m.hdr.ikAPk.length ≤ L_fixed ∧ m.hdr.ekAPk.length ≤ L_fixed ∧
      m.hdr.kemCt.length ≤ L_fixed ∧ m.ephAPk.length ≤ L_fixed ∧
      m.pqRatchetMsg.length ≤ L_spqr ∧ m.aeadCt.length ≤ L_ct
  | .sendUnfreshResp k rk ck m =>
      k.rootKey.length ≤ L_fixed ∧ k.chainKey.length ≤ L_fixed ∧ k.pqrKey.length ≤ L_fixed ∧
      rk.length ≤ L_fixed ∧ ck.length ≤ L_fixed ∧
      m.hdr.ikAPk.length ≤ L_fixed ∧ m.hdr.ekAPk.length ≤ L_fixed ∧
      m.hdr.kemCt.length ≤ L_fixed ∧ m.ephAPk.length ≤ L_fixed ∧
      m.pqRatchetMsg.length ≤ L_spqr ∧ m.aeadCt.length ≤ L_ct
  | .recvHonestResp => True
  | .recvUnfreshResp k rk ck pt =>
      k.rootKey.length ≤ L_fixed ∧ k.chainKey.length ≤ L_fixed ∧ k.pqrKey.length ≤ L_fixed ∧
      rk.length ≤ L_fixed ∧ ck.length ≤ L_fixed ∧ pt.length ≤ L_pt
  | .drKeyResp k =>
      k.rootKey.length ≤ L_fixed ∧ k.chainKey.length ≤ L_fixed ∧ k.pqrKey.length ≤ L_fixed
  | .rootKdfResp rk ck => rk.length ≤ L_fixed ∧ ck.length ≤ L_fixed
  | .dhSecretsResp _ _ _ _ => False

/-- Parametric `AuthResponse` bit-length bound for all non-`dhSecretsResp` variants:
`≤ 81 * L_fixed + 9 * max (L_spqr + L_ct) L_pt + 128`. -/
theorem authResponse_encode_length_le {L_fixed L_spqr L_pt L_ct : Nat} {r : AuthResponse}
    (hr : AuthRespBytesLe L_fixed L_spqr L_pt L_ct r) :
    (BitCodec.encode r).length ≤ 81 * L_fixed + 9 * max (L_spqr + L_ct) L_pt + 128 := by
  have hnat : ∀ k ≤ 10, (BitCodec.encode (k : Nat)).length ≤ 10 := fun k hk =>
    encode_nat_lt16_len (by omega)
  cases r with
  | noneResp =>
      have := hnat 0 (by decide)
      change (BitCodec.encode (0 : Nat)).length ≤ _; omega
  | initPrinResp a b =>
      have h0 := hnat 1 (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b
      rcases hr with ⟨h1, h2⟩
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append]; omega
  | pkResp pk =>
      have h0 := hnat 2 (by decide)
      have hlen : pk.length ≤ L_fixed := hr
      have hp := bytes_encode_length pk
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode pk).length ≤ _
      simp only [List.length_append]; omega
  | corrResp a b =>
      have h0 := hnat 3 (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b
      rcases hr with ⟨h1, h2⟩
      change (BitCodec.encode (3 : Nat) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append]; omega
  | bundleResp bu =>
      have h0 := hnat 4 (by decide)
      rcases hr with ⟨h1, h2, h3, h4, h5, h6⟩
      have hb := preKeyBundle_encode_length_le bu h1 h2 h3 h4 h5 h6
      change (BitCodec.encode (4 : Nat) ++ BitCodec.encode bu).length ≤ _
      simp only [List.length_append]; omega
  | sendFreshResp m =>
      have h0 := hnat 5 (by decide)
      rcases hr with ⟨h1, h2, h3, h4, h5, h6⟩
      have hm := preKeyMsg_encode_length_le m h1 h2 h3 h4 h5 h6
      change (BitCodec.encode (5 : Nat) ++ BitCodec.encode m).length ≤ _
      simp only [List.length_append]; omega
  | sendUnfreshResp k rk ck m =>
      have h0 := hnat 6 (by decide)
      rcases hr with ⟨hk1, hk2, hk3, hrk, hck, h1, h2, h3, h4, h5, h6⟩
      have hk := drKey_encode_length_le k hk1 hk2 hk3
      have hrl := bytes_encode_length rk
      have hcl := bytes_encode_length ck
      have hm := preKeyMsg_encode_length_le m h1 h2 h3 h4 h5 h6
      change (BitCodec.encode (6 : Nat) ++ BitCodec.encode k ++ BitCodec.encode rk ++
        BitCodec.encode ck ++ BitCodec.encode m).length ≤ _
      simp only [List.length_append]; omega
  | recvHonestResp =>
      have := hnat 7 (by decide)
      change (BitCodec.encode (7 : Nat)).length ≤ _; omega
  | recvUnfreshResp k rk ck pt =>
      have h0 := hnat 8 (by decide)
      rcases hr with ⟨hk1, hk2, hk3, hrk, hck, hpt⟩
      have hk := drKey_encode_length_le k hk1 hk2 hk3
      have hrl := bytes_encode_length rk
      have hcl := bytes_encode_length ck
      have hpl := bytes_encode_length pt
      change (BitCodec.encode (8 : Nat) ++ BitCodec.encode k ++ BitCodec.encode rk ++
        BitCodec.encode ck ++ BitCodec.encode pt).length ≤ _
      simp only [List.length_append]; omega
  | drKeyResp k =>
      have h0 := hnat 9 (by decide)
      rcases hr with ⟨hk1, hk2, hk3⟩
      have hk := drKey_encode_length_le k hk1 hk2 hk3
      change (BitCodec.encode (9 : Nat) ++ BitCodec.encode k).length ≤ _
      simp only [List.length_append]; omega
  | rootKdfResp rk ck =>
      have h0 := hnat 10 (by decide)
      rcases hr with ⟨hrk, hck⟩
      have hrl := bytes_encode_length rk
      have hcl := bytes_encode_length ck
      change (BitCodec.encode (10 : Nat) ++ BitCodec.encode rk ++ BitCodec.encode ck).length ≤ _
      simp only [List.length_append]; omega
  | dhSecretsResp _ _ _ _ => exact False.elim hr

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre
