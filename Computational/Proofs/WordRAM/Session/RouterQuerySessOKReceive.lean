/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge  -- proof-setup: allow-public-import SlotHybCallOK appears in exported receiveBody_of_kd_slot_substOK_le signature

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKReceive`

**Not trusted.** §2E `receiveBody` (`real` & `slot`, Asymmetric `(capK, capQ)`), unified over
`AutoSessRestHybJudge.HybJudge`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Comp Env Expr Iface PlainT Ty atomicFig8Ops atomicSessionOps atomicSig
  fig8PubAdT fsaeadHeaderIface lctT unifSamplers wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKReceive

open Computational.Proofs.ReductionDsl.FsAtomicBundles (prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (hybSessStTy liftFsCoinComp
  liftFsExpr renId1 saltSlotStAtomTy slotOtccaImpl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge SlotHybCallOK
  realHybJudge slotHybCallOK_of_real slotHybIface slotHybJudge)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv fig8PubAdShp maxWNat wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK HybHsAtomTy
  ShieldLe aeadRDecOfKdBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono HybSrcOps HybSrcTy
  KcSlotInv genUpToBody_real_sessOK_le genUpToBudget hybSessInv_of_withKc kcSlotInv_of_hybSessInv
  multiMacroBundle_noMLoops prependNewSkippedBody_real_sessOK)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec (decIdxBody_of_kd_real_sessOK_le
  decIdxBody_of_kd_slot_substOK_le decIdxSlotOfKdBudget env1_eta env2_eta env3_eta env4_eta
  env5_eta hybSessInv_of_withSkipped)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds)

section HybMonadicSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

/-- Closed `Bkd`-parameterized budget for `receiveBody` on `real` sessions. -/
@[expose] def receiveRealOfKdBudget (capK capQ Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW + aeadRDecOfKdBudget (w := w) capQ Bkd opW

/-- Closed `Bkd`-parameterized budget for `receiveBody` on `slot` sessions. -/
@[expose] def receiveSlotOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW +
    decIdxSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

private theorem receive_idx_bound {u i rIdx : ℕ}
    (hr : rIdx ≤ u * (maxForwardJumps + 1))
    (h1 : ¬ i < rIdx + 1)
    (h2 : ¬ maxForwardJumps < i - rIdx - 1) :
    i ≤ (u + 1) * (maxForwardJumps + 1) := by
  have : (u + 1) * (maxForwardJumps + 1) = u * (maxForwardJumps + 1) + (maxForwardJumps + 1) :=
    Nat.succ_mul u (maxForwardJumps + 1)
  omega

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem condWin_eval
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.orE
          (Γ := [.prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
            CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.lt (.fst (.snd (.snd (.fst .v0))))
            (.add (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx (.fst (.snd .v0))) (.nat 1)))
          (.lt (.nat maxForwardJumps)
            (.sub (.sub (.fst (.snd (.snd (.fst .v0))))
              (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx (.fst (.snd .v0)))) (.nat 1)))))).eval
      (.cons d .nil) =
    (if decide (d.1.2.2.1 < d.2.1.1.1.2.2 + 1) = true then true
     else decide (maxForwardJumps < d.1.2.2.1 - d.2.1.1.1.2.2 - 1)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem skippedRemoveRet_eval
    (m : PlainT.denote) (om : (Ty.opt PlainT).denote)
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [CryptoGames.FSAEAD.Costed.bt .msg, .opt (CryptoGames.FSAEAD.Costed.bt .msg),
            .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
          (.pair
            (CryptoGames.FSAEAD.Thm5.Costed.skippedRemoveE
              (.fst (.snd .v2))
              (.fst (.snd (.snd (.fst .v2)))))
            (.snd (.snd .v2)))))).eval
      (.cons m (.cons om (.cons d .nil))) =
    (some (d.1.2.2.1, m),
      ((d.2.1.1, (d.2.1.2.1, (d.2.1.2.2.1, (d.2.1.2.2.2.1,
        fun idx => if idx = d.1.2.2.1 then false else d.2.1.2.2.2.2 idx)))),
       d.2.2)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem withSkippedRet_eval
    (sk' : ℕ → Bool) (m : PlainT.denote) (om : (Ty.opt PlainT).denote)
    (s' : (hybSessStTy ℓ Pt).denote)
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [.tbl .bool, CryptoGames.FSAEAD.Costed.bt .msg, .opt (CryptoGames.FSAEAD.Costed.bt .msg),
            CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1))
          (.pair
            (CryptoGames.FSAEAD.Thm5.Costed.withSkippedE (.fst .v3) .v0)
            (.snd .v3))))).eval
      (.cons sk' (.cons m (.cons om (.cons s' (.cons d .nil))))) =
    (some (d.1.2.2.1, m),
      ((s'.1.1, (s'.1.2.1, (s'.1.2.2.1, (s'.1.2.2.2.1, sk')))), s'.2)) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem genArg_eval
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [.prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.fst (.snd (.snd (.fst .v0))))
          (.snd .v0)))).eval (.cons d .nil) =
    (d.1.2.2.1, d.2) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem decIdxArg3_eval
    (s' : (hybSessStTy ℓ Pt).denote)
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.snd (.fst .v1))))
              (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1)))))))
          (.fst .v0)))).eval
      (.cons s' (.cons d .nil)) =
    ((d.1.1, (d.1.2.2.1, (d.1.2.1, d.1.2.2.2))), s'.1) := rfl

omit [SampleableType Pt] in
private theorem noneS'_eval
    (om : (Ty.opt PlainT).denote) (s' : (hybSessStTy ℓ Pt).denote)
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [.opt (CryptoGames.FSAEAD.Costed.bt .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.none : Expr (HybSrcOps ℓ Pt C encT idOf) _ (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg))))
          .v1))).eval (.cons om (.cons s' (.cons d .nil))) =
    (none, s') := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem prepArg_eval
    (m : PlainT.denote) (om : (Ty.opt PlainT).denote) (s' : (hybSessStTy ℓ Pt).denote)
    (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [CryptoGames.FSAEAD.Costed.bt .msg, .opt (CryptoGames.FSAEAD.Costed.bt .msg),
            CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
              (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx (.fst (.snd .v3)))
          (.pair (.fst (.snd (.snd (.fst .v3)))) (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped (.fst .v2)))))).eval
      (.cons m (.cons om (.cons s' (.cons d .nil)))) =
    (d.2.1.1.1.2.2, (d.1.2.2.1, s'.1.2.2.2.2)) := rfl

set_option maxHeartbeats 600000 in
/-- Unified `real`/`slot` `HybJudge` certificate for `receiveBody`. -/
private theorem receiveBody_hyb_ok
    {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK capQ u jPos mSlot Bgen Bdec : ℕ} (la : Bool)
    (h1w : Fits w 1) (hMfjFit : Fits w maxForwardJumps)
    (hlimFit : Fits w ((u + 1) * (maxForwardJumps + 1)))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)))
    (hNlGen : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos))
    (hNlDec : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec)))
    (hNlPrep : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps))
    (hDecRen : ∀ {Γ'}, CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := Γ')
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec) =
      (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec)).renameM renId1)
    (hGen : CallBodyOK
      (dom := .prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) s =>
        (ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
         KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2)) ∧
        StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos)
      (fun ts s' st' =>
        (s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
         KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2)) ∧
        StIn st') Bgen)
    (hDec : CallBodyOK
      (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
         d.1.2.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.2.1 ∧
         Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) d.1.2.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
        StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot (some sDec))
      (fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s') Bdec)
    (hPrep : CallBodyOK
      (dom := .prod .nat (.prod .nat (.tbl .bool)))
      (fun (x : (Ty.prod .nat (.prod .nat (.tbl .bool))).denote) s =>
        (x.1 ≤ u * (maxForwardJumps + 1) ∧
         x.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
         (∀ idx, x.2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))) ∧ StOut s)
      (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps)
      (fun _ sk' s' => (∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) ∧ StOut s') 0) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK
      (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := []) ae G 1 1
        maxForwardJumps jPos mSlot la (some sDec))
      (fun d rs s' =>
        ((∀ i' m', rs.1 = some (i', m') →
            i' = d.1.2.2.1 ∧ i' ≤ (u + 1) * (maxForwardJumps + 1) ∧
            Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
         rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s')
      (Bgen + Bdec) := by
  intro ae G
  let lim := (u + 1) * (maxForwardJumps + 1)
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
      CryptoGames.FSAEAD.Thm5.Costed.stTy
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)
  let OutAtom : Ty (atomicSig ℓ Pt) := .prod (.opt (.prod .nat PlainT)) (hybSessStTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d =>
    Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
    Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
    HybSessInv capK u (maxWNat w) d.2
  let QOut : Env [DomAtom] → OutAtom.denote → St → Prop := fun ρ rs s' =>
    ((∀ i' m', rs.1 = some (i', m') →
        i' = (envHd ρ).1.2.2.1 ∧ i' ≤ lim ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
     rs.2.1.1 = (envHd ρ).2.1.1 ∧ rs.2.1.2.1 = (envHd ρ).2.1.2.1 ∧
     HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s'
  have hRetNone : ∀ {P' : Env [DomAtom] → St → Prop}, (∀ ρ s, P' ρ s → PDom (envHd ρ) ∧ StIn s) →
      OK (Γ := [DomSrc]) P'
        (.ret (.pair (.none : Expr (HybSrcOps ℓ Pt C encT idOf) [DomSrc]
          (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg)))) (.snd (.var .zero))))
        QOut 0 := fun hP' => by
    refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
    · rfl
    · intro ρ s hp
      obtain ⟨h0, hs⟩ := hP' ρ s hp
      rw [env1_eta ρ]
      exact ⟨⟨(fun _ _ h => by cases h), rfl, rfl, HybSessInv.mono (Nat.le_succ u) h0.2.2.2⟩, hStMono _ hs⟩
  refine J.toCallBodyOK (J.conseq
    (B := max Bdec (max 0 (max 0 (Bgen + Bdec))))
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ ?_ (Nat.two_pow_pos w) ?_ ?_
  · rfl
  · -- Branch 1: `skippedContainsE` is true
    refine J.conseq
      (J.bind (Γ := [DomSrc]) (a := .opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (Q1 := fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s') ?_ ?_)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Bdec).le
    · refine J.callC_pure _ _ _ hDecRen hNlDec ?_ (Nat.two_pow_pos w) hDec ?_ ?_
      · rfl
      · intro ρ s hp
        rcases hp.1.1.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
        rw [env1_eta ρ]
        exact ⟨⟨hp.1.1.1, hp.1.1.2.2.1.1, hp.1.1.2.1, hp.1.1.2.2.1.2, h10⟩, hp.1.2⟩
      · exact fun _ _ _ _ _ hq => hq
    · refine J.conseq (B := max 0 0) (J.caseOpt_pure .v0 rfl (Nat.two_pow_pos w) ?_ ?_)
        (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
      · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
        · rfl
        · intro ρ s hp
          rcases hp.1.1 with ⟨_, hP⟩
          rw [env2_eta ρ]
          exact ⟨⟨(fun _ _ h => by cases h), rfl, rfl, HybSessInv.mono (Nat.le_succ u) hP.1.1.2.2.2⟩, hp.1.2.2⟩
      · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
        · rfl
        · intro ρ s hp
          rcases ρ with _ | ⟨m, _ | ⟨om, _ | ⟨d, _ | _⟩⟩⟩
          rcases hp.1.1 with ⟨_, hP⟩
          have hsk : d.2.1.2.2.2.2 d.1.2.2.1 = true := hP.2
          have hi : d.1.2.2.1 ≤ lim :=
            (hP.1.1.2.2.2.2.2.2.2.1 _ hsk).trans (Nat.mul_le_mul_right _ (Nat.le_succ u))
          have hsatOpt : Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) om := hp.1.2.1
          have hev : om = some m := hp.2
          rw [hev] at hsatOpt
          have hmono := HybSessInv.mono (Nat.le_succ u) hP.1.1.2.2.2
          have hinv' := hybSessInv_of_withSkipped hmono
            (sk := fun idx => if idx = d.1.2.2.1 then false else d.2.1.2.2.2.2 idx) fun idx hidx => by
              split_ifs at hidx; exact hmono.2.2.2.2.1 idx hidx
          exact Eq.mp
            (congrArg (fun rs : OutAtom.denote => QOut (.cons d .nil) rs s)
              (skippedRemoveRet_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) m om d).symm)
            ⟨⟨(fun _ _ h => by cases h; exact ⟨rfl, hi, hsatOpt⟩), rfl, rfl, hinv'⟩, hp.1.2.2⟩
  · -- Guard 2: window check (`condWin`, `noOpsB = true`)
    refine J.ite_noOps _ ?_ ?_ (hRetNone fun _ _ h => h.1.1) ?_
    · rfl
    · intro ρ _ hp _
      have hr : (envHd ρ).2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1) := hp.1.1.2.2.2.2.2.1
      have hrFit : (envHd ρ).2.1.1.1.2.2 + 1 < 2 ^ w :=
        lt_of_le_of_lt (Nat.succ_le_succ hr) (lt_of_le_of_lt (by
          change u * (maxForwardJumps + 1) + 1 ≤ (u + 1) * (maxForwardJumps + 1)
          rw [Nat.succ_mul]; omega) hlimFit)
      rw [env1_eta ρ]
      refine ⟨⟨trivial, ⟨trivial, h1w, hrFit⟩⟩, ?_⟩
      split_ifs
      · exact trivial
      · exact ⟨hMfjFit, ⟨⟨trivial, trivial⟩, h1w⟩⟩
    · -- Guard 3: `condLa` (`pureBoundE = some 0`)
      refine J.ite_pure _ ?_ (Nat.two_pow_pos w) (hRetNone fun _ _ h => h.1.1.1) ?_
      · rfl
      -- Branch 3: `genUpToC` then `decIdxBody` then `prependNewSkippedBody`
      refine J.bind (Γ := [DomSrc]) (a := CryptoGames.FSAEAD.Thm5.Costed.stTy)
        (Q1 := fun ρ s' st' =>
          (envHd ρ).1.2.2.1 ≤ lim ∧
          s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧ s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧
          HybSessInv capK (u + 1) (maxWNat w) s' ∧ StIn st') ?_ ?_
      · refine J.callC_pure _ _ _ ?_ hNlGen ?_ (Nat.two_pow_pos w) hGen ?_ ?_
        · rfl
        · rfl
        · intro ρ s hp
          rcases ρ with _ | ⟨d, _ | _⟩
          have hr : d.2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1) := hp.1.1.1.1.2.2.2.2.2.1
          have hb := (condWin_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d).symm.trans hp.1.2
          split_ifs at hb with h1
          have hi := receive_idx_bound hr (of_decide_eq_false (Bool.eq_false_iff.mpr h1)) (of_decide_eq_false hb)
          rw [genArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d]
          exact ⟨⟨hi, kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ (Nat.le_succ u)) hp.1.1.1.1.2.2.2⟩, hp.1.1.1.2⟩
        · intro ρ s' _ s1 hp hq
          rcases ρ with _ | ⟨d, _ | _⟩
          have hr : d.2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1) := hp.1.1.1.1.2.2.2.2.2.1
          have hb := (condWin_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d).symm.trans hp.1.2
          split_ifs at hb with h1
          have hi := receive_idx_bound hr (of_decide_eq_false (Bool.eq_false_iff.mpr h1)) (of_decide_eq_false hb)
          rw [genArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) d] at hq
          have hinv1 := hybSessInv_of_withKc (Nat.le_succ u) hp.1.1.1.1.2.2.2 hq.1.2.2.2
          have hq1 : s'.1.1 = d.2.1.1 := hq.1.1
          have hq2 : s'.1.2.1 = d.2.1.2.1 := hq.1.2.1
          have hq3 : s'.1.2.2.2 = d.2.1.2.2.2 := hq.1.2.2.1
          have hsEq : s' = ((d.2.1.1, (d.2.1.2.1, (s'.1.2.2.1, d.2.1.2.2.2))), s'.2) :=
            Prod.ext (Prod.ext hq1 (Prod.ext hq2 (Prod.ext rfl hq3))) rfl
          exact ⟨hi, hq1, hq2, hq3, hsEq.symm ▸ hinv1, hq.2⟩
      · refine J.conseq
          (J.bind (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy, DomSrc])
            (a := .opt (CryptoGames.FSAEAD.Costed.bt .msg))
            (Q1 := fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s') ?_ ?_)
          (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Bdec).le
        · refine J.callC_pure _ _ _ hDecRen hNlDec ?_ (Nat.two_pow_pos w) hDec ?_ ?_
          · rfl
          · intro ρ s hp
            rcases hp.1 with ⟨_, hP⟩
            rcases hp.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
            have h1 := hP.1.1.1.1.1; have h2 := hP.1.1.1.1.2.2.1.1
            have h3 := hP.1.1.1.1.2.1; have h4 := hP.1.1.1.1.2.2.1.2
            have hst := hp.2.2.2.2.2.2
            rcases ρ with _ | ⟨s', _ | ⟨d, _ | _⟩⟩
            rw [decIdxArg3_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) s' d]
            exact ⟨⟨h1, h2, h3, h4, h10⟩, hst⟩
          · exact fun _ _ _ _ _ hq => hq
        · refine J.conseq (B := max 0 0) (J.caseOpt_pure .v0 rfl (Nat.two_pow_pos w) ?_ ?_)
            (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
          · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
            · rfl
            · intro ρ s hp
              rcases ρ with _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩
              rcases hp.1.1 with ⟨_, hPrev⟩
              have hg := hPrev.2
              have hst := hp.1.2.2
              exact Eq.mp
                (congrArg (fun rs : OutAtom.denote => QOut (.cons d .nil) rs s)
                  (noneS'_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) om s' d).symm)
                ⟨⟨(fun _ _ h => by cases h), hg.2.1, hg.2.2.1, hg.2.2.2.2.1⟩, hst⟩
          · refine J.conseq
              (J.bind (Γ := [CryptoGames.FSAEAD.Costed.bt .msg, .opt (CryptoGames.FSAEAD.Costed.bt .msg),
                  CryptoGames.FSAEAD.Thm5.Costed.stTy, DomSrc])
                (a := .tbl .bool)
                (Q1 := fun _ sk' s' => (∀ idx, sk' idx = true → idx ≤ lim) ∧ StOut s') ?_ ?_)
              (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero 0).le
            · refine J.callC_pure _ _ _ ?_ hNlPrep ?_ (Nat.two_pow_pos w) hPrep ?_ ?_
              · rfl
              · rfl
              · intro ρ s hp
                rcases ρ with _ | ⟨m, _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩⟩
                rcases hp.1.1 with ⟨_, hPrev⟩
                rcases hPrev.1 with ⟨_, hP⟩
                have hg := hPrev.2
                rw [prepArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) m om s' d]
                exact ⟨⟨hP.1.1.1.1.2.2.2.2.2.1, hg.1, hg.2.2.2.2.1.2.2.2.2.1⟩, hp.1.2.2⟩
              · exact fun _ _ _ _ _ hq => hq
            · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
              · rfl
              · intro ρ s hp
                rcases ρ with _ | ⟨sk', _ | ⟨m, _ | ⟨om, _ | ⟨s', _ | ⟨d, _ | _⟩⟩⟩⟩⟩
                rcases hp.1 with ⟨_, hCase⟩
                rcases hCase.1.1 with ⟨_, hPrev⟩
                have hg := hPrev.2
                have hsatOpt : Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) om := hCase.1.2.1
                have hev : om = some m := hCase.2
                rw [hev] at hsatOpt
                have hinv' := hybSessInv_of_withSkipped hg.2.2.2.2.1 hp.2.1
                exact Eq.mp
                  (congrArg (fun rs : OutAtom.denote => QOut (.cons d .nil) rs s)
                    (withSkippedRet_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) sk' m om s' d).symm)
                  ⟨⟨(fun _ _ h => by cases h; exact ⟨rfl, hg.1, hsatOpt⟩), hg.2.1, hg.2.2.1, hinv'⟩, hp.2.2⟩

theorem receiveBody_of_kd_real_sessOK_le
    {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax)
    (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK capQ Bkd) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let I₀ := Iface.withSamp
      (CryptoGames.PRG.Costed.prgIface
        (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
      (CryptoGames.OTCCA.Costed.idealSamplers
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    ∃ Brcv : ℕ, ShieldLe Brcv (receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)] =>
          Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) (envHd ρ).1.1 ∧
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1.2.1 ∧
          Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).1.2.2 ∧
          HybSessInv capK u (maxWNat w) (envHd ρ).2)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := []) ae G 1 1
              maxForwardJumps jPos mSlot la (some (fun _ => .ret .none))))))
        (fun ρ rs =>
          (∀ i' m', rs.1 = some (i', m') →
            i' = (envHd ρ).1.2.2.1 ∧
            i' ≤ (u + 1) * (maxForwardJumps + 1) ∧
            Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
          rs.2.1.1 = (envHd ρ).2.1.1 ∧
          rs.2.1.2.1 = (envHd ρ).2.1.2.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Brcv := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  have hMfjFit : Fits w maxForwardJumps := by
    have : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    show maxForwardJumps < 2 ^ w; omega
  have hlimFit : Fits w ((u + 1) * (maxForwardJumps + 1)) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le
    (idOf := idOf) (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hlimFit hjPos hBK opW hHK hS
  obtain ⟨Bdec, hBdec_le, hDec0⟩ := decIdxBody_of_kd_real_sessOK_le
    (idOf := idOf) (capK := capK) (capQ := capQ) (mSlot := mSlot) hKQ hmSlot1 hBK hBQ opW hHQ hKd
  have hPrep0 := prependNewSkippedBody_real_sessOK (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) hu hBK
  have hBody := receiveBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)) la
    h1w hMfjFit hlimFit (fun _ => True) (fun _ => True) (fun _ h => h) (fun _ => .ret .none)
    trivial trivial trivial (fun {_} => rfl)
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hDec0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hPrep0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
  refine ⟨Bgen + Bdec, ⟨Nat.add_le_add hBgen_le.out hBdec_le.out⟩,
    SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl⟩

theorem receiveBody_of_kd_slot_substOK_le
    {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (nf la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax)
    (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK capQ Bkd) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let sDec : ∀ {Γ'},
        Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (HybSrcOps ℓ Pt C encT idOf)
          (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) := fun iae =>
      Comp.query
        (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    ∃ Brcv : ℕ, ShieldLe Brcv (receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
          (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
          CryptoGames.FSAEAD.Thm5.Costed.stTy)
        (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) s =>
          (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
           Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
           Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
           HybSessInv capK u (maxWNat w) d.2) ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (s idx)))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := []) ae G 1 1
          maxForwardJumps jPos mSlot la (some sDec))
        (fun d rs s' =>
          ((∀ i' m', rs.1 = some (i', m') →
              i' = d.1.2.2.1 ∧ i' ≤ (u + 1) * (maxForwardJumps + 1) ∧
              Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
           rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧
           HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (s' idx))) Brcv := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  have hMfjFit : Fits w maxForwardJumps := by
    have : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    show maxForwardJumps < 2 ^ w; omega
  have hlimFit : Fits w ((u + 1) * (maxForwardJumps + 1)) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  have hTblMono : ∀ s, TblInv u s → TblInv (u + 1) s :=
    fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)
  obtain ⟨Bgen, hBgen_le, hGenR⟩ := genUpToBody_real_sessOK_le
    (idOf := idOf) (lim := (u + 1) * (maxForwardJumps + 1)) (jPos := jPos) hlimFit hjPos hBK opW hHK hS
  obtain ⟨Bdec, hBdec_le, hDec0⟩ := decIdxBody_of_kd_slot_substOK_le
    (idOf := idOf) (capK := capK) (capQ := capQ) (u := u) (mSlot := mSlot) nf
    hKQ hu hmSlot1 hBK hBQ opW hHK hHQ hS hKd
  have hPrepR := prependNewSkippedBody_real_sessOK (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) hu hBK
  have hGen0 := slotHybCallOK_of_real (idOf := idOf) qImpl
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos)
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos)
    rfl rfl
    (Pm := fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) =>
      ts.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (ts.2.1.2.2.1, ts.2.2))
    (Qm := fun ts s' =>
      s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK ((u + 1) * (maxForwardJumps + 1)) (s'.1.2.2.1, s'.2))
    hGenR (TblInv u)
  have hPrep0 := slotHybCallOK_of_real (idOf := idOf) qImpl
    (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps)
    (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps)
    rfl rfl
    (Pm := fun (x : (Ty.prod .nat (.prod .nat (.tbl .bool))).denote) =>
      x.1 ≤ u * (maxForwardJumps + 1) ∧
      x.2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
      (∀ idx, x.2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)))
    (Qm := fun _ sk' => ∀ idx, sk' idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
    hPrepR (TblInv (u + 1))
  have hBody := receiveBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) la
    h1w hMfjFit hlimFit (TblInv u) (TblInv (u + 1)) hTblMono
    (fun iae => Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec iae)
    (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl)
    (fun {_} => rfl) hGen0 hDec0 hPrep0
  exact ⟨Bgen + Bdec, ⟨Nat.add_le_add hBgen_le.out hBdec_le.out⟩, hBody⟩

end

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKReceive
