/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynSimFig8 / dynSimDeliverForge appear in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.SimLiftedCaps  -- proof-setup: allow-public-import simCapOpB appears in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK  -- proof-setup: allow-public-import sessSpqrOpWK appears in exported RedOps theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import sessLiftOpPred appears in exported RedOps theorems
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp

/-!
# Width-Capped `RedOps` for the Dynamic-Identity Outer Sims (`DynSimCaps`, `#22`)

**Not trusted.** Proof-side only.

* `dynSimFig8_redOps_simCap` / `dynSimDeliverForge_redOps_simCap`: `RedOps simCapOpB` on the
  `(idA, idB)`-independent sims, lifted from the `v1SessionRedsHaltedClamped` closers in
  `SimLiftedCaps` via `redOps_elimDynRed_of_inst`.
* `dynSimFig8_redOps_sessSmallHmac` / `dynSimDeliverForge_redOps_sessSmallHmac`: the
  `sessSmallHmacOpB` refinement.
* `reSamp_liftSessBaseRed_simCapOps`: `reSampR` + `liftSessBaseRed` maps `RedOps simCapOpB` to
  `RedOps (sessLiftOpPred spkPureCapB)`.
* `reSamp_liftSessBaseRed_opWK_simCap`: hence `sessSpqrOpWK ≤ 155922` (`≤ 160000`), `ℓ < 10 ^ 6`.
* `dynSimFig8_lifted_opWK` / `dynSimDeliverForge_lifted_opWK`: per-phase
  `RedOps (sessSpqrOpWK · ≤ 160000)` on the lifted, resampled dynamic sims.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Ty
  atomicPureOps atomicSessionOps atomicSig fig8SmIface fig8SmIfaceDF)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynSimCaps

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR compOps_reSampC)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimDeliverForge dynSimDeliverForge_inst
  dynSimFig8 dynSimFig8_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp ptStbl sessBaseIface noSamp
  isSamplePt dropSamplePtC liftSessBaseRed)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK)
open Computational.Proofs.WordRAM.Session.SimLiftedCaps (simCapOpB simCapOpB_imp_sessSmallHmacOpB
  v1SessionRedsHaltedClamped_simDeliverForge_redOps_simCap
  v1SessionRedsHaltedClamped_simFig8_redOps_simCap)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkPureCapB spkPureCapB_cost_le)

section DynLift

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

omit [SampleableType Pt] in
private theorem simCapOpB_mkPure_dynIds :
    ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps (fun o => simCapOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o = true)
        ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
          (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩

/-- **Width-capped `RedOps simCapOpB` on `dynSimFig8`.** -/
theorem dynSimFig8_redOps_simCap (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (simCapOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimFig8_inst]
  exact v1SessionRedsHaltedClamped_simFig8_redOps_simCap
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q

/-- **Width-capped `RedOps simCapOpB` on `dynSimDeliverForge`.** -/
theorem dynSimDeliverForge_redOps_simCap (qep q : ℕ) :
    RedOps (fun o => simCapOpB o = true)
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (simCapOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimDeliverForge_inst]
  exact v1SessionRedsHaltedClamped_simDeliverForge_redOps_simCap
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q

/-- `RedOps sessSmallHmacOpB` on `dynSimFig8` (hmac widths `< 2 ^ 32`). -/
theorem dynSimFig8_redOps_sessSmallHmac (qep q : ℕ) :
    RedOps (fun o => sessSmallHmacOpB o = true)
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) :=
  have h := dynSimFig8_redOps_simCap C K Dh encPt encT decT lam qep q
  ⟨CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.1,
    CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.2.1,
    CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.2.2⟩

/-- `RedOps sessSmallHmacOpB` on `dynSimDeliverForge` (hmac widths `< 2 ^ 32`). -/
theorem dynSimDeliverForge_redOps_sessSmallHmac (qep q : ℕ) :
    RedOps (fun o => sessSmallHmacOpB o = true)
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) :=
  have h := dynSimDeliverForge_redOps_simCap C K Dh encPt encT decT lam qep q
  ⟨CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.1,
    CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.2.1,
    CompOps.mono simCapOpB_imp_sessSmallHmacOpB _ h.2.2⟩

end DynLift

section LiftedOpWK

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [SampleableType Pt] in
private theorem sessSpqrOpWK_le_of_sessLiftOpPred_local
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {P₀ : AtomicPureOp → Prop} {B : ℕ} (hP : ∀ p, P₀ p → (atomicPureOps ℓ Pt).cost p ≤ B)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
    (ho : sessLiftOpPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) P₀ o) :
    sessSpqrOpWK ℓ Pt o ≤ 6922 + 2 * B := by
  rcases o with ((((p | _) | _) | _) | _)
  · have := hP p ho
    change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 6922 + 2 * B
    omega
  all_goals exact ho.elim

omit [DecidableEq Pt] [Zero Pt] in
private theorem compOps_dropSamplePtC_simCap {O' : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} (P : O'.Op → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact hc
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_simCap P c h.1 hc.1, compOps_dropSamplePtC_simCap P k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_simCap P c h.1 hc.2.1,
        compOps_dropSamplePtC_simCap P d h.2 hc.2.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc => ⟨hc.1, compOps_dropSamplePtC_simCap P body h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_simCap P p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ f, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_simCap P f h hc.2.2⟩

/-- **`reSampR` + `liftSessBaseRed` maps `RedOps simCapOpB` to `sessLiftOpPred spkPureCapB`.** -/
theorem reSamp_liftSessBaseRed_simCapOps {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => simCapOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => spkPureCapB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => spkPureCapB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    intro o ho
    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, simCapOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    intro o hQ
    rcases o with (((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_simCap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_simCap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_simCap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1,
    (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

/-- **Base-lift operator cap**: `RedOps simCapOpB R` gives `sessSpqrOpWK ≤ 155922`
(`= 6922 + 2 * 74500`) on every phase of `reSampR f (liftSessBaseRed … R)` (`ℓ < 10 ^ 6`). -/
theorem reSamp_liftSessBaseRed_opWK_simCap (hℓ : ℓ < 10 ^ 6) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => simCapOpB o = true) R) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have h' := reSamp_liftSessBaseRed_simCapOps f h
  have hm : ∀ o, sessLiftOpPred (fun p => spkPureCapB p = true) o →
      sessSpqrOpWK ℓ Pt o ≤ 155922 := fun o ho =>
    sessSpqrOpWK_le_of_sessLiftOpPred_local (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B := 74500)
      (fun _ hp => spkPureCapB_cost_le (Pt := Pt) hℓ hp) o ho
  exact ⟨CompOps.mono hm _ h'.1, CompOps.mono hm _ h'.2.1, CompOps.mono hm _ h'.2.2⟩

/-- Weakening of `reSamp_liftSessBaseRed_opWK_simCap` to the `160000` per-op budget. -/
theorem reSamp_liftSessBaseRed_opWK160k_simCap (hℓ : ℓ < 10 ^ 6) {ιW : Type}
    {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => simCapOpB o = true) R) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have h' := reSamp_liftSessBaseRed_opWK_simCap hℓ f h
  have hm : ∀ o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op,
      sessSpqrOpWK ℓ Pt o ≤ 155922 → sessSpqrOpWK ℓ Pt o ≤ 160000 :=
    fun _ ho => le_trans ho (by decide)
  exact ⟨CompOps.mono hm _ h'.1, CompOps.mono hm _ h'.2.1, CompOps.mono hm _ h'.2.2⟩

variable (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **Per-phase lifted op cap on `dynSimFig8`**: `sessSpqrOpWK ≤ 160000`. -/
theorem dynSimFig8_lifted_opWK (hℓ : ℓ < 10 ^ 6)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (qep q : ℕ) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q))) :=
  reSamp_liftSessBaseRed_opWK160k_simCap hℓ f
    (dynSimFig8_redOps_simCap C K Dh encPt encT decT lam qep q)

/-- **Per-phase lifted op cap on `dynSimDeliverForge`**: `sessSpqrOpWK ≤ 160000`. -/
theorem dynSimDeliverForge_lifted_opWK (hℓ : ℓ < 10 ^ 6)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)))
    (qep q : ℕ) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)
        (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q))) :=
  reSamp_liftSessBaseRed_opWK160k_simCap hℓ f
    (dynSimDeliverForge_redOps_simCap C K Dh encPt encT decT lam qep q)

end LiftedOpWK

end Computational.Proofs.WordRAM.Session.DynSimCaps
