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
import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKTrCh`

**Not trusted.** §3 `real*Step`/`slot*Step` (`Cr`, `Cs`, `Tr`, `Ch`), unified over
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
  fig8PubAdT fsRecvStT fsSendStT fsaeadHeaderIface lctT slotOtccaTargetIface unifSamplers
  wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh

open Computational.Proofs.ReductionDsl.FsAtomicBundles (multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 hybSessStTy liftBaseSamp
  liftFsCoinComp liftFsExpr liftFsSlotComp renId1 saltSlotStAtomTy slotOtccaImpl slotSessStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge realHybIface
  realHybJudge slotHybCallOK_of_real slotHybIface slotHybJudge)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_bind)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_renameM)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv SlotSessInv fig8PubAdShp le_maxWNat_of_fits maxWNat wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (HybHsAtomTy
  SessOK.liftRe_ret_pure ShieldLe noOpsB)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono HybSrcOps HybSrcTy
  KcSlotInv SessOK.liftCallC_real SessOK.liftRe_ret_noOps SubstOK.liftCallC_slot
  corruptSenderBody_real_sessOK_le env_cons_eta genUpToBody_real_sessOK_le genUpToBudget
  hybSessInv_of_withKc kcSlotInv_of_hybSessInv multiMacroBundle_noMLoops
  noOpsB_liftFsExpr_compilePureExpr senderKeyBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec (encIdxBody_real_sessOK_le
  encIdxBody_slot_substOK_le encIdxRealBudget encIdxSlotBudget env1_eta env2_eta env4_eta)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (envTopFst noMLoopsB)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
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

/-! ### §3. Full 1-Stage `real*Step` and `slot*Step` Session Step Certificates -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hybSessInv_of_tx_cons {K u maxNat nextIdx : ℕ}
    {a : fig8PubAdT (ℓ := ℓ) (Pt := Pt).denote}
    {m : PlainT (ℓ := ℓ) (Pt := Pt).denote}
    {ct : wireSaltCtT (ℓ := ℓ) (Pt := Pt).denote}
    {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K (u + 1) maxNat s')
    (hnext : nextIdx ≤ u + 1) (hlen : s'.1.2.1.1.length ≤ u)
    (ha : Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K maxNat) a)
    (hm : Sat (aEnc ℓ Pt) PlainT (K + 2, K) m)
    (hct : Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K) ct) :
    HybSessInv K (u + 1) maxNat
      ((((((s'.1.1.1.1.1, nextIdx), s'.1.1.1.2), s'.1.1.2),
        (((nextIdx, (a, (m, (nextIdx, ct)))) :: s'.1.2.1.1, s'.1.2.1.2), s'.1.2.2))), s'.2) := by
  rcases hs' with ⟨_, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, h12⟩
  refine ⟨hnext, h2, h3, h4, h5, Nat.succ_le_succ hlen, h7, ?_, h9, h10, h11, h12⟩
  intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
  · exact ⟨hnext, hnext, ha, hm, hct⟩
  · exact h8 r hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hybSessInv_of_ch_cons {K u maxNat nextIdx : ℕ}
    {a : fig8PubAdT (ℓ := ℓ) (Pt := Pt).denote}
    {m : PlainT (ℓ := ℓ) (Pt := Pt).denote}
    {ct : wireSaltCtT (ℓ := ℓ) (Pt := Pt).denote}
    {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K (u + 1) maxNat s')
    (hnext : nextIdx ≤ u + 1) (hlen : s'.1.2.1.1.length ≤ u) (hlenCh : s'.1.2.1.2.length ≤ u)
    (ha : Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp K maxNat) a)
    (hm : Sat (aEnc ℓ Pt) PlainT (K + 2, K) m)
    (hct : Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp K) ct) :
    HybSessInv K (u + 1) maxNat
      ((((((s'.1.1.1.1.1, nextIdx), s'.1.1.1.2), s'.1.1.2),
        (((nextIdx, (a, (m, (nextIdx, ct)))) :: s'.1.2.1.1, nextIdx :: s'.1.2.1.2), s'.1.2.2))), s'.2) := by
  rcases hs' with ⟨_, h2, h3, h4, h5, _, _, h8, h9, h10, h11, h12⟩
  refine ⟨hnext, h2, h3, h4, h5, Nat.succ_le_succ hlen, Nat.succ_le_succ hlenCh,
    ?_, ?_, h10, h11, h12⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨hnext, hnext, ha, hm, hct⟩
    · exact h8 r hmem
  · intro c hc; rcases List.mem_cons.mp hc with rfl | hmem
    · exact hnext
    · exact h9 c hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_flags_recvIdx {K v maxNat rIdxNew : ℕ}
    {en' wn' lf' : Bool} {s' : (hybSessStTy ℓ Pt).denote}
    (hs' : HybSessInv K v maxNat s') (hrNew : rIdxNew ≤ v * (maxForwardJumps + 1)) :
    HybSessInv K v maxNat
      ((((s'.1.1.1.1, (s'.1.1.1.2.1, rIdxNew)), (en', (wn', lf'))), s'.1.2), s'.2) :=
  ⟨hs'.1, hs'.2.1, hrNew, hs'.2.2.2⟩

theorem liftRealHybStep_call0
    {qSrc rSrc : HybSrcTy ℓ Pt}
    (body : Comp (HybSrcOps ℓ Pt C encT idOf)
      ((Iface.withSamp
          (CryptoGames.PRG.Costed.prgIface
            (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
              (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
          (CryptoGames.OTCCA.Costed.idealSamplers
            (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
            (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      [.prod qSrc CryptoGames.FSAEAD.Thm5.Costed.stTy, qSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod rSrc CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf)
      ((Iface.withSamp
          (CryptoGames.PRG.Costed.prgIface
            (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
              (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
          (CryptoGames.OTCCA.Costed.idealSamplers
            (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
            (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      [.prod qSrc CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod rSrc CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (hbody : body = body0.renameM renId1)
    {Pm : (Ty.prod (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc)
      (hybSessStTy ℓ Pt)).denote → Prop}
    {Qm : (Ty.prod (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc)
      (hybSessStTy ℓ Pt)).denote →
      (Ty.prod (mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy rSrc)
        (hybSessStTy ℓ Pt)).denote → Prop}
    {Bm : ℕ}
    (hm : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => Pm (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) body0)))
      (fun ρ y => Qm (envHd ρ) y) Bm) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc,
          hybSessStTy ℓ Pt] =>
        Pm (envHd ρ, envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))))
      (fun ρ y => Qm (envHd ρ, envHd (envTl ρ)) y) Bm := by
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  exact SessOK.liftCallC_real M (Γ := [qSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy])
    (.pair (.var .zero) (.var (.succ .zero))) body body0 hbody (Pm := Pm) (Qm := Qm) hm
    (SessOK.liftRe_ret_pure
      (Q := fun (ρ : Env [mapTy M.baseTy qSrc, hybSessStTy ℓ Pt]) p => p = (envHd ρ, envHd (envTl ρ)))
      (.pair (.var .zero) (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
      fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hq => hq ▸ hp) (fun _ _ _ _ hq hy => hq ▸ hy) (Nat.zero_add Bm).le

theorem liftSlotHybStep_call0
    {qSrc rSrc : HybSrcTy ℓ Pt} (nf : Bool) (qSim : ℕ)
    (body : Comp (HybSrcOps ℓ Pt C encT idOf)
      ((CryptoGames.OTCCA.Costed.otccaIface
          (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
          (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)
          (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      [.prod qSrc CryptoGames.FSAEAD.Thm5.Costed.stTy, qSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod rSrc CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (body0 : Comp (HybSrcOps ℓ Pt C encT idOf)
      ((CryptoGames.OTCCA.Costed.otccaIface
          (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
          (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)
          (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      [.prod qSrc CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod rSrc CryptoGames.FSAEAD.Thm5.Costed.stTy))
    (hbody : body = body0.renameM renId1)
    (hml : noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) body0)) = true)
    {Pm : ((Ty.prod (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc) (hybSessStTy ℓ Pt)).prod
      (.tbl (saltSlotStAtomTy ℓ Pt))).denote → Prop}
    {Qm : ((Ty.prod (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc) (hybSessStTy ℓ Pt)).prod
      (.tbl (saltSlotStAtomTy ℓ Pt))).denote →
      ((Ty.prod (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy rSrc) (hybSessStTy ℓ Pt)).prod
        (.tbl (saltSlotStAtomTy ℓ Pt))).denote → Prop}
    {Bm : ℕ}
    (hm : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (envTopFst (Δ := [mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc,
        .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]))
      (.snd (.var .zero))
      (fun ρ => Pm (envHd ρ))
      (liftFsSlotComp (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) body0))
      (fun ρ y => Qm (envHd ρ) y) Bm) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy qSrc,
          .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))] =>
        Pm ((envHd ρ, (envHd (envTl ρ)).1), (envHd (envTl ρ)).2))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftSlotHybStep
          ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim
          (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
            (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))))
      (fun ρ (res : (Ty.prod (mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy rSrc)
          (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
        Qm ((envHd ρ, (envHd (envTl ρ)).1), (envHd (envTl ρ)).2)
          ((res.1, res.2.1), res.2.2)) Bm := by
  let M := multiMacroBundle (Pt := Pt) C ℓ encT idOf
  have hSub := (SubstOK.liftCallC_slot M (Γ := [qSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy])
    (Δ := [mapTy M.baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))])
    (qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2 (.snd (.var (.succ .zero)))
    (.pair (.var .zero) (.var (.succ .zero))) body body0 hbody hml (Pm := Pm) (Qm := Qm) hm
    (SessOK.liftRe_ret_pure
      (Q := fun (ρ : Env [mapTy M.baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]) xr =>
        xr = ((envHd ρ, (envHd (envTl ρ)).1), (envHd (envTl ρ)).2))
      (.pair (.pair (.var .zero) (.fst (.var (.succ .zero)))) (.snd (.var (.succ .zero))))
      rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hq => hq ▸ hp) (fun _ _ _ _ hq hy => hq ▸ hy) (Nat.zero_add Bm).le).sessOK
  exact (SessOK.liftRe_bind
    (Qb := fun (ρ : Env [mapTy M.baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))])
      (res : (Ty.prod (mapTy M.baseTy rSrc) (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
      Qm ((envHd ρ, (envHd (envTl ρ)).1), (envHd (envTl ρ)).2) ((res.1, res.2.1), res.2.2))
    hSub
    (SessOK.liftRe_ret_pure
      (Q := fun (ρ' : Env (.prod (.prod (mapTy M.baseTy rSrc) (hybSessStTy ℓ Pt)) (.tbl (saltSlotStAtomTy ℓ Pt)) ::
          [mapTy M.baseTy qSrc, .prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt))]))
        (res : (Ty.prod (mapTy M.baseTy rSrc) (.prod (hybSessStTy ℓ Pt) (.tbl (saltSlotStAtomTy ℓ Pt)))).denote) =>
        Qm ((envHd (envTl ρ'), (envHd (envTl (envTl ρ'))).1), (envHd (envTl (envTl ρ'))).2)
          ((res.1, res.2.1), res.2.2))
      (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero))))
      rfl (Nat.two_pow_pos w) fun ρ' hp _ => by have hq := hp.2; rw [env_cons_eta ρ']; exact hq)).conseq
    (B' := Bm) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bm).le

/-! #### 1. `realCrStep`, `slotCrStep`, `realCsStep`, & `slotCsStep` -/

theorem realCrStep_sessOK {capK u : ℕ} :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realCrStep ℓ Pt C Dh encPt encT lam))
      (fun _ rs => rs.1 = none ∧ HybSessInv capK (u + 1) (maxWNat w) rs.2) 0 :=
  SessOK.liftRe_ret_pure
    (Q := fun _ (rs : (Ty.prod (.opt (.prod fsSendStT fsRecvStT)) (hybSessStTy ℓ Pt)).denote) =>
      rs.1 = none ∧ HybSessInv capK (u + 1) (maxWNat w) rs.2)
    (.pair .none (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by have hmono := HybSessInv.mono (Nat.le_succ u) hp; rw [env2_eta ρ]; exact ⟨rfl, hmono⟩

theorem slotCrStep_sessOK {capK u : ℕ} :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, slotSessStTy ℓ Pt] => SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotCrStep ℓ Pt C Dh encPt encT lam))
      (fun _ rs => rs.1 = none ∧ SlotSessInv capK (u + 1) (maxWNat w) rs.2) 0 :=
  SessOK.liftRe_ret_pure
    (Q := fun _ (rs : (Ty.prod (.opt (.prod fsSendStT fsRecvStT)) (slotSessStTy ℓ Pt)).denote) =>
      rs.1 = none ∧ SlotSessInv capK (u + 1) (maxWNat w) rs.2)
    (.pair .none (.var (.succ .zero))) rfl (Nat.two_pow_pos w)
    fun ρ hp _ => by have hmono := SlotSessInv.mono le_rfl (Nat.le_succ u) le_rfl hp; rw [env2_eta ρ]; exact ⟨rfl, hmono⟩

theorem realCsStep_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (la : Bool)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realCsStep
            ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Bcs := by
  obtain ⟨Bcs, hBcs_le, hCs0⟩ := corruptSenderBody_real_sessOK_le (idOf := idOf) (u := u) hu la hBK opW hHK hS
  refine ⟨Bcs, hBcs_le, ?_⟩
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  exact SessOK.liftCallC_real (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (Γ := [.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy]) (.var (.succ .zero))
    (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody ae G 1 1 (2 * qR + 4) la)
    (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (Γ := []) ae G 1 1 (2 * qR + 4) la) rfl
    (Pm := fun s => HybSessInv capK u (maxWNat w) s)
    (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HybSessInv capK u (maxWNat w) rs.2)
    hCs0
    (SessOK.liftRe_ret_pure (Q := fun (ρ : Env [.unit, hybSessStTy ℓ Pt]) s => s = envHd (envTl ρ))
      (.var (.succ .zero)) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env2_eta ρ]; rfl)
    (fun _ _ hp hs => hs ▸ hp) (fun _ _ _ _ _ hq => ⟨hq.1, HybSessInv.mono (Nat.le_succ u) hq.2⟩) (Nat.zero_add Bcs).le

theorem slotCsStep_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (la : Bool)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.unit, slotSessStTy ℓ Pt] => SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotCsStep
            ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
          SlotSessInv capK (u + 1) (maxWNat w) rs.2) Bcs := by
  obtain ⟨Bcs, hBcs_le, hRealCs⟩ := realCsStep_sessOK_le (idOf := idOf) (u := u) hu la hBK opW hHK hS
  refine ⟨Bcs, hBcs_le, ?_⟩
  let I0 := fsaeadHeaderIface ℓ Pt
  let P0 : Env [.unit, slotSessStTy ℓ Pt] → Prop := fun ρ => SlotSessInv capK u (maxWNat w) (envHd (envTl ρ))
  have hStep1 : SessOK w (aEnc ℓ Pt) Af Wdf P0
      (liftReC C K Dh encPt encT decT lam I0 hw0 (.ret (.fst (.var (.succ .zero)))))
      (fun _ hybSt => HybSessInv capK u (maxWNat w) hybSt) 0 :=
    SessOK.liftRe_ret_pure (Q := fun _ hybSt => HybSessInv capK u (maxWNat w) hybSt)
      (.fst (.var (.succ .zero))) rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        have h1 := hp.1; rw [env2_eta ρ]; exact h1
  have hStep2 := SessOK.liftRe_renameM Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renSwap2 hRealCs
    (P' := fun ρ' : Env [hybSessStTy ℓ Pt, .unit, slotSessStTy ℓ Pt] => P0 (envTl ρ') ∧ HybSessInv capK u (maxWNat w) (envHd ρ'))
    (Q' := fun _ (rs : (Ty.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HybSessInv capK (u + 1) (maxWNat w) rs.2)
    (fun ρ' hp hρ' => by
      have hfit0 : ValFitsW w (aEnc ℓ Pt) (hybSessStTy ℓ Pt) (envHd ρ') := by rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
      refine ⟨.cons () (.cons (envHd ρ') .nil), hp.2, ⟨trivial, hfit0, trivial⟩, fun _ v => ?_, fun _ hy => hy⟩
      cases v with | zero => exact Subsingleton.elim _ _ | succ w0 => cases w0 with | zero => rw [env_cons_eta ρ']; rfl | succ w1 => nomatch w1)
  have hStep3 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ'' : Env [.prod (.opt fsSendStT) (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt, .unit, slotSessStTy ℓ Pt] =>
        (P0 (envTl (envTl ρ'')) ∧ HybSessInv capK u (maxWNat w) (envHd (envTl ρ''))) ∧
        (Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) (envHd ρ'').1 ∧ HybSessInv capK (u + 1) (maxWNat w) (envHd ρ'').2))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))
      (fun _ (out : (Ty.prod (.opt fsSendStT) (slotSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) out.1 ∧ SlotSessInv capK (u + 1) (maxWNat w) out.2) 0 :=
    SessOK.liftRe_ret_pure
      (Q := fun _ (out : (Ty.prod (.opt fsSendStT) (slotSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) out.1 ∧ SlotSessInv capK (u + 1) (maxWNat w) out.2)
      (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))
      rfl (Nat.two_pow_pos w) fun ρ'' hp _ => by
        have htbl : ∀ idx, SaltSlotInv capK (u + 1) (maxWNat w) ((envHd (envTl (envTl (envTl ρ'')))).2 idx) :=
          fun idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (hp.1.1.2 idx)
        rw [env4_eta ρ'']; exact ⟨hp.2.1, hp.2.2, htbl⟩
  exact (SessOK.liftRe_bind hStep1 ((SessOK.liftRe_bind hStep2 hStep3).conseq (B' := Bcs) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bcs).le)).conseq
    (B' := Bcs) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bcs).le

/-! #### 2. `realTrStep`, `slotTrStep`, `realChStep`, & `slotChStep` -/

@[expose] def realTrStepBudget (capK Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW + encIdxRealBudget (idOf := idOf) (w := w) capK Bs128 opW

@[expose] def slotTrStepBudget (capK uMax qR Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  genUpToBudget (w := w) capK Bs256 opW +
    encIdxSlotBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

private abbrev trRetSrcExpr (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (HybSrcOps ℓ Pt C encT idOf)
      [CryptoGames.FSAEAD.Costed.bt .ct, CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
         CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
  let ct0 : Expr (HybSrcOps ℓ Pt C encT idOf) _ (CryptoGames.FSAEAD.Costed.bt .ct) := .var .zero
  let s'0 : Expr (HybSrcOps ℓ Pt C encT idOf) _ CryptoGames.FSAEAD.Thm5.Costed.stTy := .var (.succ .zero)
  let x0 : Expr (HybSrcOps ℓ Pt C encT idOf) _
      (.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) := .var (.succ (.succ .zero))
  let st'0 := Expr.fst s'0
  let nextIdx := Expr.add (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent (.fst (.snd x0))) (.nat 1)
  let recE := Expr.pair nextIdx (.pair (.fst (.fst x0)) (.pair (.snd (.fst x0)) (.pair nextIdx ct0)))
  .pair (.some (.pair nextIdx ct0))
    (.pair (CryptoGames.FSAEAD.Thm5.Costed.mkHS
      (CryptoGames.FSAEAD.Thm5.Costed.hsB st'0) nextIdx
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsWin st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsLf st'0)
      (.cons recE (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st'0))
      (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st'0)) (.snd s'0))

private abbrev chRetSrcExpr (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (HybSrcOps ℓ Pt C encT idOf)
      [CryptoGames.FSAEAD.Costed.bt .ct, CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
           (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
         CryptoGames.FSAEAD.Thm5.Costed.stTy]
      (.prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) :=
  let ct0 : Expr (HybSrcOps ℓ Pt C encT idOf) _ (CryptoGames.FSAEAD.Costed.bt .ct) := .var .zero
  let s'0 : Expr (HybSrcOps ℓ Pt C encT idOf) _ CryptoGames.FSAEAD.Thm5.Costed.stTy := .var (.succ .zero)
  let x0 : Expr (HybSrcOps ℓ Pt C encT idOf) _
      (.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) := .var (.succ (.succ .zero))
  let st'0 := Expr.fst s'0
  let st0 := Expr.fst (.snd x0)
  let nextIdx := Expr.add (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st0) (.nat 1)
  let msg0 := Expr.ite (CryptoGames.FSAEAD.Thm5.Costed.hsB st0) (.snd (.snd (.fst x0))) (.fst (.snd (.fst x0)))
  let recE := Expr.pair nextIdx (.pair (.fst (.fst x0)) (.pair msg0 (.pair nextIdx ct0)))
  .pair (.some (.pair nextIdx ct0))
    (.pair (CryptoGames.FSAEAD.Thm5.Costed.mkHS
      (CryptoGames.FSAEAD.Thm5.Costed.hsB st'0) nextIdx
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsWin st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsLf st'0)
      (.cons recE (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st'0))
      (.cons nextIdx (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st'0))
      (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st'0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st'0) (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st'0)) (.snd s'0))

omit [SampleableType Pt] in
private theorem trRet_fitsW (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote)
    (h1w : Fits w 1) (hlsFit : v3.2.1.1.1.1.2 + 1 < 2 ^ w) (hlenFit : v2.1.2.1.1.length + 1 < 2 ^ w) :
    exprFitsW w (aEnc ℓ Pt)
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (trRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf)))
      (.cons v1 (.cons v2 (.cons v3 .nil))) :=
  ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial⟩,
    ⟨⟨⟨⟨trivial, ⟨trivial, h1w, hlsFit⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨⟨⟨trivial, h1w, hlsFit⟩, ⟨trivial, ⟨trivial, ⟨⟨trivial, h1w, hlsFit⟩, trivial⟩⟩⟩⟩,
            trivial, hlenFit⟩, trivial⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩

omit [SampleableType Pt] in
private theorem trRetSrcExpr_eval
    (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (trRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf))).eval
      (.cons v1 (.cons v2 (.cons v3 .nil))) =
    (let nextIdxV := v3.2.1.1.1.1.2 + 1
     (some (nextIdxV, v1),
      (((((v2.1.1.1.1.1, nextIdxV), v2.1.1.1.2), v2.1.1.2),
        (((nextIdxV, (v3.1.1, (v3.1.2, (nextIdxV, v1)))) :: v2.1.2.1.1,
          v2.1.2.1.2),
         v2.1.2.2)),
       v2.2))) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem chEncArg_eval
    (v1 : (hybSessStTy ℓ Pt).denote)
    (v2 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Expr.pair
          (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy,
            .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
                (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
              CryptoGames.FSAEAD.Thm5.Costed.stTy])
          (.pair (.add (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent (.fst (.snd (.var (.succ .zero))))) (.nat 1))
            (.pair (.fst (.fst (.var (.succ .zero))))
              (.ite (CryptoGames.FSAEAD.Thm5.Costed.hsB (.fst (.snd (.var (.succ .zero)))))
                (.snd (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero))))))))
          (.fst (.var .zero))))).eval
      (.cons v1 (.cons v2 .nil)) =
    ((v2.2.1.1.1.1.2 + 1, (v2.1.1, if v2.2.1.1.1.1.1 = true then v2.1.2.2 else v2.1.2.1)), v1.1) := rfl

omit [SampleableType Pt] in
private theorem chRetSrcExpr_eval
    (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) :
    (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (chRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf))).eval
      (.cons v1 (.cons v2 (.cons v3 .nil))) =
    (let nextIdxV := v3.2.1.1.1.1.2 + 1
     let msgV := if v3.2.1.1.1.1.1 then v3.1.2.2 else v3.1.2.1
     (some (nextIdxV, v1),
      (((((v2.1.1.1.1.1, nextIdxV), v2.1.1.1.2), v2.1.1.2),
        (((nextIdxV, (v3.1.1, (msgV, (nextIdxV, v1)))) :: v2.1.2.1.1,
          nextIdxV :: v2.1.2.1.2),
         v2.1.2.2)),
       v2.2))) := rfl

omit [SampleableType Pt] in
private theorem chRet_fitsW (v1 : wireSaltCtT.denote) (v2 : (hybSessStTy ℓ Pt).denote)
    (v3 : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote)
    (h1w : Fits w 1) (hlsFit : v3.2.1.1.1.1.2 + 1 < 2 ^ w)
    (hlenFit : v2.1.2.1.1.length + 1 < 2 ^ w) (hlenChFit : v2.1.2.1.2.length + 1 < 2 ^ w) :
    exprFitsW w (aEnc ℓ Pt)
      (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (chRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf)))
      (.cons v1 (.cons v2 (.cons v3 .nil))) := by
  have hmsgFit : exprFitsW w (aEnc ℓ Pt)
      (Expr.ite (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.fst (.fst (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))))
        (.snd (.snd (.fst (.var (.succ (.succ .zero))))))
        (.fst (.snd (.fst (.var (.succ (.succ .zero)))))))
      (.cons v1 (.cons v2 (.cons v3 .nil))) := by
    refine ⟨trivial, ?_⟩; split_ifs <;> exact trivial
  exact ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial⟩,
    ⟨⟨⟨⟨trivial, ⟨trivial, h1w, hlsFit⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨⟨⟨trivial, h1w, hlsFit⟩, ⟨trivial, ⟨hmsgFit, ⟨⟨trivial, h1w, hlsFit⟩, trivial⟩⟩⟩⟩,
            trivial, hlenFit⟩, ⟨⟨trivial, h1w, hlsFit⟩, trivial, hlenChFit⟩⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩

/-- Unified `real`/`slot` `HybJudge` certificate for `transmitBody`. -/
private theorem transmitBody_hyb_ok
    {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK u jPos mSlot Bgen Benc : ℕ}
    (h1w : Fits w 1) (hu1Fit : Fits w (u + 1)) (hu1MaxNat : u + 1 ≤ maxWNat w)
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sIdeal : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (sEnc : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (hNlGen : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos))
    (hNlEnc : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc)))
    (hEncRen : CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
        (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy,
          .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
            CryptoGames.FSAEAD.Thm5.Costed.stTy])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc) =
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc)).renameM renId1)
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
    (hEnc : CallBodyOK
      (dom := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)
      (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
        (d.1.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
        StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s') Benc) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK
      (dom := .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (d : (Ty.prod (.prod fig8PubAdT PlainT) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := []) ae G 1 1
        maxForwardJumps jPos mSlot sIdeal (some sEnc))
      (fun _ rs s' =>
        (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s')
      (Bgen + Benc) := by
  intro ae G
  let lim := (u + 1) * (maxForwardJumps + 1)
  refine J.toCallBodyOK (J.conseq (B := max 0 (Bgen + Benc)) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ ?_ (Nat.two_pow_pos w) ?_ ?_
  · rfl
  · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
    · rfl
    · intro ρ s hp; rw [env1_eta ρ]; exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) hp.1.1.2.2⟩, hStMono _ hp.1.2⟩
  refine J.bind
    (Γ := [.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
      CryptoGames.FSAEAD.Thm5.Costed.stTy])
    (a := CryptoGames.FSAEAD.Thm5.Costed.stTy)
    (Q1 := fun ρ s' st' =>
      s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧
      HybSessInv capK (u + 1) (maxWNat w) s' ∧ StIn st') ?_ ?_
  · refine J.callC_noOps _ _ _ rfl hNlGen ?_ hGen ?_ ?_ ?_
    · rfl
    · intro ρ _ hp _
      rw [env1_eta ρ]
      exact ⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.add_le_add_right hp.1.1.2.2.1 1) hu1Fit⟩, trivial⟩
    · intro ρ s hp
      have hls1 : (envHd ρ).2.1.1.1.1.2 + 1 ≤ lim :=
        (Nat.add_le_add_right hp.1.1.2.2.1 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [env1_eta ρ]
      exact ⟨⟨hls1, kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ (Nat.le_succ u)) hp.1.1.2.2⟩, hp.1.2⟩
    · intro ρ s' _ _ hp hq
      rw [env1_eta ρ] at hq
      have hinv1 := hybSessInv_of_withKc (Nat.le_succ u) hp.1.1.2.2 hq.1.2.2.2
      have hsEq : s' = (((envHd ρ).2.1.1, ((envHd ρ).2.1.2.1, (s'.1.2.2.1, (envHd ρ).2.1.2.2.2))), s'.2) := by
        rcases s' with ⟨⟨m1, ⟨t1, ⟨kc1, r1⟩⟩⟩, sl1⟩; dsimp only at hq; rw [hq.1.1, hq.1.2.1, hq.1.2.2.1]; rfl
      exact ⟨hq.1.1, hq.1.2.1, hsEq.symm ▸ hinv1, hq.2⟩
  · refine J.conseq
      (J.bind (Q1 := fun _ ct st' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut st') ?_ ?_)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Benc).le
    · refine J.callC_noOps _ _ _ hEncRen hNlEnc ?_ hEnc ?_ ?_ ?_
      · rfl
      · intro ρ _ hp _
        rcases hp.1 with ⟨_, hP⟩
        rw [env2_eta ρ]
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.2.1 1) hu1Fit⟩, trivial⟩, trivial⟩
      · intro ρ s hp
        rcases hp.1 with ⟨_, hP⟩
        rcases hp.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
        rw [env2_eta ρ]
        exact ⟨⟨(Nat.add_le_add_right hP.1.1.2.2.1 1).trans hu1MaxNat, hP.1.1.1, hP.1.1.2.1, h10⟩, hp.2.2.2.2⟩
      · exact fun _ _ _ _ _ hq => hq
    · refine J.ret_noOps (trRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf) rfl ?_ ?_
      · intro ρ _ hp _
        rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
        have hlsFit : (envHd (envTl (envTl ρ))).2.1.1.1.1.2 + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.2.1 1) hu1Fit
        have hlenFit : (envHd (envTl ρ)).1.2.1.1.length + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.fst hA.2.2.1 ▸ hP.1.1.2.2.2.2.2.2.2.1)) hu1Fit
        rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
        exact trRet_fitsW v1 v2 v3 h1w hlsFit hlenFit
      · intro ρ s hp
        rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
        have hnext : (envHd (envTl (envTl ρ))).2.1.1.1.1.2 + 1 ≤ u + 1 := Nat.add_le_add_right hP.1.1.2.2.1 1
        have hlen : (envHd (envTl ρ)).1.2.1.1.length ≤ u := congrArg Prod.fst hA.2.2.1 ▸ hP.1.1.2.2.2.2.2.2.2.1
        have hinv' := hybSessInv_of_tx_cons hA.2.2.2.1 hnext hlen hP.1.1.1 hP.1.1.2.1 hp.2.1
        have hct := hp.2.1; have hst := hp.2.2
        rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
        exact Eq.mp
          (congrArg (fun x : (Ty.prod (.opt lctT) (hybSessStTy ℓ Pt)).denote =>
              (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) x.1 ∧
                HybSessInv capK (u + 1) (maxWNat w) x.2) ∧ StOut s)
            (trRetSrcExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2 v3).symm)
          ⟨⟨⟨hnext, hct⟩, hinv'⟩, hst⟩

/-- Unified `real`/`slot` `HybJudge` certificate for `challengeBody`. -/
private theorem challengeBody_hyb_ok
    {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK u jPos mSlot Bgen Benc : ℕ}
    (h1w : Fits w 1) (hu1Fit : Fits w (u + 1)) (hu1MaxNat : u + 1 ≤ maxWNat w)
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sIdeal : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (sEnc : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (hNlGen : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos))
    (hNlEnc : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc)))
    (hEncRen : CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
        (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy,
          .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
              (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
            CryptoGames.FSAEAD.Thm5.Costed.stTy])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc) =
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc)).renameM renId1)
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
    (hEnc : CallBodyOK
      (dom := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)
      (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
        (d.1.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
        StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot sIdeal (some sEnc))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s') Benc) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK
      (dom := .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (d : (Ty.prod (.prod fig8PubAdT (.prod PlainT PlainT)) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := []) ae G 1 1
        maxForwardJumps jPos mSlot sIdeal (some sEnc))
      (fun _ rs s' =>
        (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s')
      (Bgen + Benc) := by
  intro ae G
  let lim := (u + 1) * (maxForwardJumps + 1)
  refine J.toCallBodyOK (J.conseq (B := max 0 (Bgen + Benc)) ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ ?_ (Nat.two_pow_pos w) ?_ ?_
  · rfl
  · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
    · rfl
    · intro ρ s hp; rw [env1_eta ρ]; exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) hp.1.1.2.2.2⟩, hStMono _ hp.1.2⟩
  refine J.bind
    (Γ := [.prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
      CryptoGames.FSAEAD.Thm5.Costed.stTy])
    (a := CryptoGames.FSAEAD.Thm5.Costed.stTy)
    (Q1 := fun ρ s' st' =>
      s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧
      HybSessInv capK (u + 1) (maxWNat w) s' ∧ StIn st') ?_ ?_
  · refine J.callC_noOps _ _ _ rfl hNlGen ?_ hGen ?_ ?_ ?_
    · rfl
    · intro ρ _ hp _
      rw [env1_eta ρ]
      exact ⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.add_le_add_right hp.1.1.2.2.2.1 1) hu1Fit⟩, trivial⟩
    · intro ρ s hp
      have hls1 : (envHd ρ).2.1.1.1.1.2 + 1 ≤ lim :=
        (Nat.add_le_add_right hp.1.1.2.2.2.1 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      rw [env1_eta ρ]
      exact ⟨⟨hls1, kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ (Nat.le_succ u)) hp.1.1.2.2.2⟩, hp.1.2⟩
    · intro ρ s' _ _ hp hq
      rw [env1_eta ρ] at hq
      have hinv1 := hybSessInv_of_withKc (Nat.le_succ u) hp.1.1.2.2.2 hq.1.2.2.2
      have hsEq : s' = (((envHd ρ).2.1.1, ((envHd ρ).2.1.2.1, (s'.1.2.2.1, (envHd ρ).2.1.2.2.2))), s'.2) := by
        rcases s' with ⟨⟨m1, ⟨t1, ⟨kc1, r1⟩⟩⟩, sl1⟩; dsimp only at hq; rw [hq.1.1, hq.1.2.1, hq.1.2.2.1]; rfl
      exact ⟨hq.1.1, hq.1.2.1, hsEq.symm ▸ hinv1, hq.2⟩
  · refine J.conseq
      (J.bind (Q1 := fun _ ct st' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut st') ?_ ?_)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (Nat.add_zero Benc).le
    · refine J.callC_noOps _ _ _ hEncRen hNlEnc ?_ hEnc ?_ ?_ ?_
      · rfl
      · intro ρ _ hp _
        rcases hp.1 with ⟨_, hP⟩
        have hlsFit : (envHd (envTl ρ)).2.1.1.1.1.2 + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.add_le_add_right hP.1.1.2.2.2.1 1) hu1Fit
        rw [env2_eta ρ]
        refine ⟨⟨⟨trivial, h1w, hlsFit⟩, trivial, trivial, ?_⟩, trivial⟩
        split_ifs <;> exact trivial
      · intro ρ s hp
        rcases hp.1 with ⟨_, hP⟩
        rcases hp.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, h10, _, _⟩
        have hnext : (envHd (envTl ρ)).2.1.1.1.1.2 + 1 ≤ maxWNat w :=
          (Nat.add_le_add_right hP.1.1.2.2.2.1 1).trans hu1MaxNat
        have had := hP.1.1.1; have hm0 := hP.1.1.2.1; have hm1 := hP.1.1.2.2.1; have hst := hp.2.2.2.2
        rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩
        have hmsg : Sat (aEnc ℓ Pt) PlainT (capK + 2, capK)
            (if v2.2.1.1.1.1.1 = true then v2.1.2.2 else v2.1.2.1) := by
          cases v2.2.1.1.1.1.1
          · exact hm0
          · exact hm1
        exact Eq.mp
          (congrArg (fun d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote =>
              (d.1.1 ≤ maxWNat w ∧ Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
                Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
                (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
            (chEncArg_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2).symm)
          ⟨⟨hnext, had, hmsg, h10⟩, hst⟩
      · exact fun _ _ _ _ _ hq => hq
    · refine J.ret_noOps (chRetSrcExpr (ℓ := ℓ) (Pt := Pt) C encT idOf) rfl ?_ ?_
      · intro ρ _ hp _
        rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
        have hinv0 := hP.1.1.2.2.2
        have hlsFit : (envHd (envTl (envTl ρ))).2.1.1.1.1.2 + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.add_le_add_right hinv0.1 1) hu1Fit
        have hlenFit : (envHd (envTl ρ)).1.2.1.1.length + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.fst hA.2.2.1 ▸ hinv0.2.2.2.2.2.1)) hu1Fit
        have hlenChFit : (envHd (envTl ρ)).1.2.1.2.length + 1 < 2 ^ w :=
          lt_of_le_of_lt (Nat.succ_le_succ (congrArg Prod.snd hA.2.2.1 ▸ hinv0.2.2.2.2.2.2.1)) hu1Fit
        rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
        exact chRet_fitsW v1 v2 v3 h1w hlsFit hlenFit hlenChFit
      · intro ρ s hp
        rcases hp.1 with ⟨_, hA⟩; rcases hA.1 with ⟨_, hP⟩
        have hinv0 := hP.1.1.2.2.2
        have hnext : (envHd (envTl (envTl ρ))).2.1.1.1.1.2 + 1 ≤ u + 1 := Nat.add_le_add_right hinv0.1 1
        have hlen : (envHd (envTl ρ)).1.2.1.1.length ≤ u := congrArg Prod.fst hA.2.2.1 ▸ hinv0.2.2.2.2.2.1
        have hlenCh : (envHd (envTl ρ)).1.2.1.2.length ≤ u := congrArg Prod.snd hA.2.2.1 ▸ hinv0.2.2.2.2.2.2.1
        have hmsg : Sat (aEnc ℓ Pt) PlainT (capK + 2, capK)
            (if (envHd (envTl (envTl ρ))).2.1.1.1.1.1
              then (envHd (envTl (envTl ρ))).1.2.2 else (envHd (envTl (envTl ρ))).1.2.1) := by
          split_ifs <;> [exact hP.1.1.2.2.1; exact hP.1.1.2.1]
        have hinv' := hybSessInv_of_ch_cons hA.2.2.2.1 hnext hlen hlenCh hP.1.1.1 hmsg hp.2.1
        have hct := hp.2.1; have hst := hp.2.2
        rcases ρ with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
        exact Eq.mp
          (congrArg (fun x : (Ty.prod (.opt lctT) (hybSessStTy ℓ Pt)).denote =>
              (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) x.1 ∧
                HybSessInv capK (u + 1) (maxWNat w) x.2) ∧ StOut s)
            (chRetSrcExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) (C := C) (encT := encT) (idOf := idOf) v1 v2 v3).symm)
          ⟨⟨⟨hnext, hct⟩, hinv'⟩, hst⟩

theorem realTrStep_sessOK_le {capK u jPos mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Btr : ℕ, ShieldLe Btr (realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT PlainT, hybSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2 ∧
          HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realTrStep
            ℓ Pt C Dh encPt encT idOf lam jPos mSlot))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Btr := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let lim := (u + 1) * (maxForwardJumps + 1)
  have hlimFit : Fits w lim := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)) (by omega)
  have hu1Fit : Fits w (u + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hlimFit
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le (idOf := idOf) (lim := lim) (jPos := jPos) hlimFit hjPos hBK opW hHK hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_real_sessOK_le (idOf := idOf) (mSlot := mSlot) hmSlot1 hBK opW hHK hS
  let sIdealR : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a
  have hBody := transmitBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    h1w hu1Fit (le_maxWNat_of_fits hu1Fit) (fun _ => True) (fun _ => True) (fun _ h => h)
    sIdealR (fun x => sIdealR (.fst x))
    trivial trivial rfl
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hEnc0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
  refine ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    liftRealHybStep_call0 (qSrc := .prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
      (rSrc := .opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))) _ _ rfl
      (Pm := fun d => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2 ∧ HybSessInv capK u (maxWNat w) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2)
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotTrStep_sessOK_le {capK u N uMax qR j Bbool Bs128 Bs256 : ℕ} (nf : Bool)
    (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Btr : ℕ, ShieldLe Btr (slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT PlainT, slotSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2 ∧
          SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotTrStep
            ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
          SlotSessInv capK (u + 1) (maxWNat w) rs.2) Btr := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let lim := (u + 1) * (maxForwardJumps + 1)
  have hlimFit : Fits w lim := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)) (by omega)
  have hu1Fit : Fits w (u + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hlimFit
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  obtain ⟨Bgen, hBgen_le, hGenR⟩ := genUpToBody_real_sessOK_le (idOf := idOf) (lim := lim) (jPos := N)
    hlimFit (lt_of_le_of_lt (Nat.le_succ N) hN1) hBK opW hHK hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_slot_substOK_le (idOf := idOf) (capK := capK) (u := u) (mSlot := N)
    nf hu hN1 hBK opW hHK hS
  have hGen0 := slotHybCallOK_of_real (idOf := idOf) qImpl
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps N)
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps N)
    rfl rfl
    (Pm := fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) =>
      ts.1 ≤ lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (ts.2.1.2.2.1, ts.2.2))
    (Qm := fun ts s' =>
      s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2))
    hGenR (TblInv u)
  let sIdealS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a
  let sEncS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun iam => .bind (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdealS (.fst (exprWk1 iam))) (.ret (.var .zero)))
  have hBody := transmitBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl)
    h1w hu1Fit (le_maxWNat_of_fits hu1Fit) (TblInv u) (TblInv (u + 1))
    (fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)) sIdealS sEncS
    (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) rfl hGen0 hEnc0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    (liftSlotHybStep_call0 nf (2 * qR + 4)
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae G 1 1 maxForwardJumps N N sIdealS (some sEncS))
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (Γ := []) ae G 1 1 maxForwardJumps N N sIdealS (some sEncS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun dr =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) dr.1.1.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) dr.1.1.2 ∧
         HybSessInv capK u (maxWNat w) dr.1.2) ∧ TblInv u dr.2)
      (Qm := fun _ r =>
        (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) r.1.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) r.1.2) ∧ TblInv (u + 1) r.2)
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

theorem realChStep_sessOK_le {capK u jPos mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bch : ℕ, ShieldLe Bch (realTrStepBudget (idOf := idOf) (w := w) capK Bs128 Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), hybSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2 ∧
          HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realChStep
            ℓ Pt C Dh encPt encT idOf lam jPos mSlot))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Bch := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let lim := (u + 1) * (maxForwardJumps + 1)
  have hlimFit : Fits w lim := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)) (by omega)
  have hu1Fit : Fits w (u + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hlimFit
  obtain ⟨Bgen, hBgen_le, hGen0⟩ := genUpToBody_real_sessOK_le (idOf := idOf) (lim := lim) (jPos := jPos) hlimFit hjPos hBK opW hHK hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_real_sessOK_le (idOf := idOf) (mSlot := mSlot) hmSlot1 hBK opW hHK hS
  let sIdealR : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a
  have hBody := challengeBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    h1w hu1Fit (le_maxWNat_of_fits hu1Fit) (fun _ => True) (fun _ => True) (fun _ h => h)
    sIdealR (fun x => sIdealR (.fst x))
    trivial trivial rfl
    (SessOK.conseq hGen0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
    (SessOK.conseq hEnc0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl)
  refine ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    liftRealHybStep_call0
      (qSrc := .prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
      (rSrc := .opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))) _ _ rfl
      (Pm := fun d => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
        HybSessInv capK u (maxWNat w) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2)
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotChStep_sessOK_le {capK u N uMax qR j Bbool Bs128 Bs256 : ℕ} (nf : Bool)
    (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bch : ℕ, ShieldLe Bch (slotTrStepBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), slotSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2 ∧
          SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotChStep
            ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) rs.1 ∧
          SlotSessInv capK (u + 1) (maxWNat w) rs.2) Bch := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let lim := (u + 1) * (maxForwardJumps + 1)
  have hlimFit : Fits w lim := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)) (by omega)
  have hu1Fit : Fits w (u + 1) := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hlimFit
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  obtain ⟨Bgen, hBgen_le, hGenR⟩ := genUpToBody_real_sessOK_le (idOf := idOf) (lim := lim) (jPos := N)
    hlimFit (lt_of_le_of_lt (Nat.le_succ N) hN1) hBK opW hHK hS
  obtain ⟨Benc, hBenc_le, hEnc0⟩ := encIdxBody_slot_substOK_le (idOf := idOf) (capK := capK) (u := u) (mSlot := N)
    nf hu hN1 hBK opW hHK hS
  have hGen0 := slotHybCallOK_of_real (idOf := idOf) qImpl
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps N)
    (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps N)
    rfl rfl
    (Pm := fun (ts : (Ty.prod .nat (hybSessStTy ℓ Pt)).denote) =>
      ts.1 ≤ lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (ts.2.1.2.2.1, ts.2.2))
    (Qm := fun ts s' =>
      s'.1.1 = ts.2.1.1 ∧ s'.1.2.1 = ts.2.1.2.1 ∧ s'.1.2.2.2 = ts.2.1.2.2.2 ∧
      KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2))
    hGenR (TblInv u)
  let sIdealS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a
  let sEncS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun iam => .bind (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdealS (.fst (exprWk1 iam))) (.ret (.var .zero)))
  have hBody := challengeBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl)
    h1w hu1Fit (le_maxWNat_of_fits hu1Fit) (TblInv u) (TblInv (u + 1))
    (fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)) sIdealS sEncS
    (multiMacroBundle_noMLoops _ rfl) (multiMacroBundle_noMLoops _ rfl) rfl hGen0 hEnc0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bgen + Benc, ⟨Nat.add_le_add hBgen_le.out hBenc_le.out⟩,
    (liftSlotHybStep_call0 nf (2 * qR + 4)
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae G 1 1 maxForwardJumps N N sIdealS (some sEncS))
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (Γ := []) ae G 1 1 maxForwardJumps N N sIdealS (some sEncS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun dr =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) dr.1.1.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) dr.1.1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) dr.1.1.2.2 ∧
         HybSessInv capK u (maxWNat w) dr.1.2) ∧ TblInv u dr.2)
      (Qm := fun _ r =>
        (Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) r.1.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) r.1.2) ∧ TblInv (u + 1) r.2)
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

end

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh
