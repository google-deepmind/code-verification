/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import ptSmallTag appears in exported RedQueriesIn transfers
public import Computational.Proofs.WordRAM.Session.SessCoinCapsOps  -- proof-setup: allow-public-import spkCapOpB / sessSpqrOpWK / liftSessBaseRed appear in exported RedOps transfers
public import Computational.Proofs.WordRAM.Session.SessCoinCapsLib  -- proof-setup: allow-public-import compNodes / compLitW / reSampR appear in exported size transfers
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes

/-!
# PtPrf-lift code-size and op/query caps (#22)

**Not trusted.** Proof-side only.

The `LiftCompileSessPt.liftSessBaseRed` (PtPrf-base) analogues of the coin-lift transfers in
`SessCoinCapsLib` / `SessCoinCapsOps` / `SessCoinQueryClamp`, used by the `SessStaticOK` caps of
`spkLeakRed` / `hop2PrfRedK`:

* `compNodes_reSamp_liftPt_le` / `compLitW_reSamp_liftPt_le` (and per-phase forms):
  `≤ 32×` nodes, `≤ 3×` literal width;
* `liftSessBaseRedPt_queriesIn_small`: `RedOps sessSmallHmacOpB R` gives
  `RedQueriesIn ptSmallTag (liftSessBaseRed … R)`; `reSamp_liftSessBaseRedPt_queriesIn_small`
  is the `reSampR` form from `RedOps spkCapOpB R`;
* `reSamp_liftSessBaseRedPt_capOps` / `reSamp_liftSessBaseRedPt_opWK`: `RedOps spkCapOpB R`
  gives `sessLiftOpPred spkPureCapB` and `sessSpqrOpWK ≤ 155922` (`ℓ < 10 ^ 6`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty atomicSessionOps atomicSig)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SpkPtPrfLiftCaps

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC
  queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC queriesIn_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallHmacOpB)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt
  liftSessBaseRed noSamp noSamplePt_sessPt_liftC ptStbl sessBaseIface sessPtIface withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_dropSamplePtC
  compLitW_liftC_le compLitW_reSampC sessTbl_post_exprNodes sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB
  sessSpqrOpWK_le_of_sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (ptSmallTag)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (compOps_dropSamplePtC_coin_cap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_liftC_le)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB spkPureCapB
  spkPureCapB_cost_le)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)

/-! ## §1. Node / literal-width transfers -/

/-- `compNodes` of a re-sampled PtPrf-lifted computation is `≤ 32×` the source. -/
theorem compNodes_reSamp_liftPt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compNodes (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
      (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm))) ≤ 32 * compNodes cm := by
  rw [compNodes_reSampC_eq]
  have hd := compNodes_dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm)
  rw [hd]
  exact compNodes_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (sessTbl_post_exprNodes _ C K Dh encPt encT decT lam) cm

/-- `compLitW` of a re-sampled PtPrf-lifted computation is `≤ 3×` the source. -/
theorem compLitW_reSamp_liftPt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    compLitW (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
      (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm))) ≤ 3 * compLitW cm := by
  rw [compLitW_reSampC]
  have hd := compLitW_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) cm)
    (noSamplePt_sessPt_liftC W C K Dh encPt encT decT lam I cm)
  rw [hd]
  exact compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) cm

/-- Phase-wise `compNodes` transfer for `reSampR f (liftSessBaseRed … R)`. -/
theorem compNodes_liftSessBasePt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init ≤
        32 * compNodes R.init ∧
      compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle ≤
        32 * compNodes R.handle ∧
      compNodes (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish ≤
        32 * compNodes R.finish :=
  ⟨compNodes_reSamp_liftPt_le f R.init, compNodes_reSamp_liftPt_le f R.handle,
    compNodes_reSamp_liftPt_le f R.finish⟩

/-- Phase-wise `compLitW` transfer for `reSampR f (liftSessBaseRed … R)`. -/
theorem compLitW_liftSessBasePt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) :
    compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).init ≤
        3 * compLitW R.init ∧
      compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).handle ≤
        3 * compLitW R.handle ∧
      compLitW (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).finish ≤
        3 * compLitW R.finish :=
  ⟨compLitW_reSamp_liftPt_le f R.init, compLitW_reSamp_liftPt_le f R.handle,
    compLitW_reSamp_liftPt_le f R.finish⟩

/-! ## §2. `ptSmallTag` across the PtPrf lift -/

private theorem queriesIn_all_pt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_all_pt hU c, queriesIn_all_pt hU k⟩
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      queriesIn_all_pt hU body

private theorem queriesIn_dropSamplePtC_pt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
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
      fun _ h => ⟨queriesIn_dropSamplePtC_pt c _ h.1, queriesIn_dropSamplePtC_pt k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC_pt b _ h

/-- Transfer `RedOps sessSmallHmacOpB R` to `RedQueriesIn ptSmallTag` on the PtPrf lift
`LiftCompileSessPt.liftSessBaseRed`. -/
theorem liftSessBaseRedPt_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessSmallHmacOpB o = true) R) :
    RedQueriesIn (fun g => ptSmallTag g = true)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) := by
  have hQU : ∀ o, sessSmallHmacOpB (K := K) (decT := decT) o = true →
      ∀ (ho : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true),
      ptSmallTag (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := I) (Sum.inl ⟨o, ho⟩) = true := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) hQ _ <;> first | rfl | (cases o <;> exact hQ)
  have hlift := fun {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I) Γ t) (hc : CompOps (fun o => sessSmallHmacOpB o = true) c) =>
    queriesIn_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (U := fun g => ptSmallTag (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) g = true)
      (fun _ _ => rfl) c (CompOps.mono hQU c hc) (queriesIn_all_pt (fun _ => rfl) c)
  exact ⟨queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      _ _ (hlift R.init h.1),
    queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      _ _ (hlift R.handle h.2.1),
    queriesIn_dropSamplePtC_pt (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      _ _ (hlift R.finish h.2.2)⟩

/-- `reSampR` form: `RedOps spkCapOpB R` gives `RedQueriesIn ptSmallTag` on
`reSampR f (liftSessBaseRed … R)`. -/
theorem reSamp_liftSessBaseRedPt_queriesIn_small {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => ptSmallTag g = true)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have hb := liftSessBaseRedPt_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB h)
  exact ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
    (queriesIn_reSampC f _ _).mpr hb.finish⟩

/-! ## §3. Operator caps across the PtPrf lift -/

/-- **`reSampR` + PtPrf `liftSessBaseRed` maps `RedOps spkCapOpB` to
`sessLiftOpPred spkPureCapB`.** -/
theorem reSamp_liftSessBaseRedPt_capOps {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => spkPureCapB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => spkPureCapB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    intro o ho
    rcases o with (((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, spkCapOpB o = true →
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
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1,
    (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

/-- **PtPrf-lift operator cap**: `RedOps spkCapOpB R` gives `sessSpqrOpWK ≤ 155922`
(`= 6922 + 2 * 74500`) on every phase of `reSampR f (liftSessBaseRed … R)` (`ℓ < 10 ^ 6`). -/
theorem reSamp_liftSessBaseRedPt_opWK {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => spkCapOpB o = true) R) :
    RedOps (fun o => sessSpqrOpWK ℓ Pt o ≤ 155922)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  have h' := reSamp_liftSessBaseRedPt_capOps f h
  have hm : ∀ o, sessLiftOpPred (fun p => spkPureCapB p = true) o →
      sessSpqrOpWK ℓ Pt o ≤ 155922 := fun o ho =>
    sessSpqrOpWK_le_of_sessLiftOpPred (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (B := 74500)
      (fun _ hp => spkPureCapB_cost_le (Pt := Pt) hℓ hp) o ho
  exact ⟨CompOps.mono hm _ h'.1, CompOps.mono hm _ h'.2.1, CompOps.mono hm _ h'.2.2⟩

end Computational.Proofs.WordRAM.Session.SpkPtPrfLiftCaps
