/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported #48/#49 package signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg, fsCertAns, fsQC, fig8XI/XS/XF, and fig8QinOf appear in exported #48/#49 signatures
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8SimFsEngine
import Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch
import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA
import Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp

/-!
# Closed `#48` (`redFSPriv`) & `#49` (`redFSPrivCoin`) `Fig8SimPkg` Packages (`Session/Fig8SimFsInst`)

**Not trusted.** Discharges both FS-AEAD Figure-8 reductions (`#48 redFSPriv` and
`#49 redFSPrivCoin`) via a single shared `compilePureAuxRed` package builder parameterized by
the `finish` phase certificate.

LEAVES: SESS-FIG8-9 (#48), SESS-FIG8-10 (#49).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaSMCodec ckaSMQ)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (redFSPrivUniCoinProg redFSPrivUniProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Env Expr IdKey Ty Var fsaeadHeaderIface fig8SmCodec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsInst

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaToFig8Adapters compileFsAtomic
  fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_ckaOpMacro exprOps_fig8AdaptQ
  exprOps_fig8AdaptR exprOps_fig8SplitIn redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_finish_sessOK ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptR_match_and_outBound)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (liftReE_cpa_noOp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsEs FsEsSrcTy FsSig)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimFsEngine (FsEsInv FsMacroCerts fsB0 fsB0_eq
  fsCertAnsRe_gsuppFiniteAll fsMacroCerts_of_slice implUniEC_fs_esInv_sessOK
  redFSPrivUniCoin_finish_fs_sessOK redFSPrivUni_finish_fs_sessOK redFSPrivUni_init_fs_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch (ExtEpochEs ExtEpochVp
  fsCacheExtInv_of_fsHsInv implUniEC_handle_extEpoch_post)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (SessOK.and_post fsCertAnsRe)
open Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp (adaptQVal_fsQin_bounds
  fig8QinOf_valFitsW fig8SimPkg_clamped_redFSPriv fig8SimPkg_clamped_redFSPrivCoin
  fig8SimPkg_compileFsAtomic)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)

private theorem env_get_zero_eq {S : ReductionDsl.Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get .zero = envHd ρ := by cases ρ; rfl

private theorem env_get_succ_eq {S : ReductionDsl.Sig} {a u : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ u) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

private theorem withValFitsW {w : ℕ} {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T}
    {enc : (b : S.Base) → S.den b → List Bool} {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : ReductionDsl.Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

section CorePkg

private abbrev FsHandleCtx (ℓ : ℕ) (Pt : Type) : List (Ty (FsSig ℓ Pt)) :=
  [FsEsSrcTy ℓ Pt,
   ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
     (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
     (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
     (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)]

private abbrev fsRsrc {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (q qep' i : ℕ) :
    CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
  redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i

private noncomputable def redFSPrivUniCommon_fig8SimPkg
    {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 1)
    (Rsrc : CostedReduction
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q))
      (fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8G Pt ℓ)
      (ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hEqInit : Rsrc.σ = (fsRsrc (ℓ := ℓ) C Dh encPt encT idOf lam q qep' i).σ ∧
      HEq Rsrc.init (fsRsrc (ℓ := ℓ) C Dh encPt encT idOf lam q qep' i).init ∧
      HEq Rsrc.handle (fsRsrc (ℓ := ℓ) C Dh encPt encT idOf lam q qep' i).handle)
    (hFinCert : ∀ (hfin : GsuppFiniteAll _ (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)))
        (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam (pos_of_ramWordWindow hWin)
          (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
          (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
            (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W)
        (P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [Rsrc.σ, .bool]) → Prop),
      let _ := mc
      SessOK w (aEnc ℓ Pt)
        (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
        (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
          (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W P
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (compilePureAuxComp (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))) Rsrc.finish))
        (fun _ _ => True) fig8XF) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compilePureAuxRed
        (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc) := by
  rcases Rsrc with ⟨σ0, init0, handle0, finish0⟩
  rcases hEqInit with ⟨rfl, hInitEq, hHandleEq⟩
  cases eq_of_heq hInitEq
  cases eq_of_heq hHandleEq
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam hw0
  let qc := fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q
  have hfin : GsuppFiniteAll _ _ :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLawfulPt C K Dh encPt encT decT lam
  have mc := fsMacroCerts_of_slice hWin hℓ hW hq32 hLawfulPt hPt
    C K Dh encPt encT decT idOf lam hfin
  have hi2 : i < qep' + 2 := by omega
  let MB := fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
  let Rsrc' := { fsRsrc (ℓ := ℓ) C Dh encPt encT idOf lam q qep' i with finish := finish0 }
  let R₀ := compilePureAuxRed MB (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc'
  have hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀ :=
    redOps_compilePureAuxRed _ _ Rsrc'
      (exprOps_ckaOpMacro idOf (fsB0 q)) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial
  let Reach : ℕ → R₀.σ.denote → Prop := fun k s =>
    (FsEsInv qep' q n i (q - k) s.1 ∧ ExtEpochEs i s.1 ∧ s.2 = (idOf .A, idOf .B)) ∧
      ValFitsW w (aEnc ℓ Pt) R₀.σ s
  have hQinVal := fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW
  have hInit0 := ckaCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc'
    (Pin := fun _ => True)
    (Qc := fun y => FsEsInv qep' q n i 0 y.2 ∧ ExtEpochEs i y.2)
    (Qout := fun y => FsEsInv qep' q n i (q - q) y.2.1 ∧ ExtEpochEs i y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
    (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      hWin.1 hWin.2 RAMMacros.none idOf hfin qc)
    (redFSPrivUni_init_fs_sessOK hWin hq32 hqep hi2 mc)
    (fun _ ⟨h1, h2, h3⟩ => by rw [Nat.sub_self]; exact ⟨h1, ⟨h2, h3⟩, rfl⟩)
  have hXI : 560000 + (fig8XI ℓ q - 560000) ≤ fig8XI ℓ q := by
    have hge : 560000 ≤ fig8XI ℓ q := by
      dsimp only [fig8XI]
      exact le_trans (le_trans (by decide : 560000 ≤ 2 ^ 32 * 2) (Nat.mul_le_mul_left (2 ^ 32) (by omega)))
        (Nat.le_add_left _ _)
    omega
  refine Fig8SimPkg.of_sessOK hWin.1 hWin.2 hfin qc R₀ hOps₀ Reach hQinVal
    (fun _ _ _ hR => hR.2) ?_ (fun k hk t ht => ?_) (fun k _ => ?_)
  · exact (withValFitsW hInit0).conseq (fun _ h => h) (fun _ _ _ ⟨h1, hvf⟩ => ⟨h1, hvf.2⟩) hXI
  · let kStep := q - (k + 1)
    have hkStep : kStep ≤ q := Nat.sub_le _ _
    have hkSucc : kStep + 1 = q - k := by dsimp only [kStep]; omega
    let qencT := (fig8SmCodec ℓ Pt).qenc t
    let Pst : FsEs ℓ Pt → Prop := fun es => FsEsInv qep' q n i kStep es ∧ ExtEpochEs i es
    let Pc : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (FsHandleCtx ℓ Pt)) → Prop :=
      fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal qencT ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
    have hesCore := liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans)
      (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W) (P := Pc)
      (Q := fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i kStep ev ∧ ExtEpochVp i ev.1.1.1 ∧ ExtEpochVp i ev.1.1.2)
      MB (Expr.var (Γ := FsHandleCtx ℓ Pt) .zero) rfl (fun _ _ _ => trivial)
      (fun ρ hP _ => by
        rw [show (compilePureAuxExpr MB (Expr.var (Γ := FsHandleCtx ℓ Pt) .zero)).eval ρ = ρ.get .zero from rfl,
          env_get_zero_eq]
        exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2⟩)
    have hDisp := implUniEC_fs_esInv_sessOK hWin hℓ hW hq32 hPt hqep hi2 hkStep
      (ExtVp := ExtEpochVp i) (fun _ h => h) mc hesCore
      (liftReE_cpa_noOp (W := FsG Pt ℓ) (K := K) (decT := decT)
        (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := Ans)
        (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W) (P := Pc)
        MB (Expr.var (Γ := FsHandleCtx ℓ Pt) (.succ .zero)) rfl (fun _ _ _ => trivial)
        (fun ρ hP _ => by
          rw [show (compilePureAuxExpr MB (Expr.var (Γ := FsHandleCtx ℓ Pt) (.succ .zero))).eval ρ =
              ρ.get (.succ .zero) from rfl, env_get_succ_eq, env_get_zero_eq, hP.2.1]
          exact adaptQVal_fsQin_bounds hPt t ht))
    have hExt := implUniEC_handle_extEpoch_post (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (idOf := idOf) (lam := lam) (B0 := fsB0 q)
      (hw0 := hw0) (A := Ans) (Γ0 := []) (P := fun ρ => Pc ρ ∧ Pc ρ)
      (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
      (fun _ hP => ⟨hP.1.1.2, fsCacheExtInv_of_fsHsInv hP.1.1.1.2⟩)
    have hStep0 := ckaCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc'
      (Pst := Pst) (q := qencT)
      (Qc := fun _ out => (FsEsInv qep' q n i (q - k) out.2 ∧ ExtEpochEs i out.2) ∧
        Fig8RMatch t (adaptRVal out.1 qencT) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal out.1 qencT))
      (Qout := fun v => (FsEsInv qep' q n i (q - k) v.2.1 ∧ ExtEpochEs i v.2.1 ∧ v.2.2 = (idOf .A, idOf .B)) ∧
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      ((SessOK.and_post (P2 := Pc) hDisp hExt).conseq (fun _ h => ⟨h, h⟩)
        (fun _ out _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hext'⟩ => by
          rw [hkSucc] at hes'
          exact ⟨⟨hes', hext'⟩, fig8AdaptR_match_and_outBound t out.1 h1 h2 h3 h4 h5⟩) le_rfl)
      (fun _ _ _ _ ⟨⟨hes', hext'⟩, hm, hob⟩ => ⟨⟨hes', hext', rfl⟩, hm, hob⟩)
    exact (withValFitsW hStep0).conseq
      (fun _ ⟨⟨⟨h1, h2, h3⟩, _⟩, hqEq⟩ => ⟨⟨h1, h2⟩, h3, hqEq⟩)
      (fun _ _ _ ⟨⟨hR, hm, hob⟩, hvf⟩ => ⟨⟨hR, hvf.2⟩, hm, hob⟩) le_rfl
  · have hFin0 := ckaCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (hw0 := hw0) idOf MB.opMacro MB.sampMacro MB.queryMacro Rsrc'
      (Pst := fun _ => True) (Qout := fun _ => True) (hFinCert hfin mc _)
    exact hFin0.conseq (fun _ h => ⟨trivial, h.1.2.2⟩) (fun _ _ _ _ => trivial) le_rfl

end CorePkg

/-- **Closed `Fig8SimPkg` for `#48 SESS-FIG8-9` (`redFSPriv i`)**. -/
noncomputable def redFSPriv_fig8SimPkg
    {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPriv i) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, heq⟩ := hPtF; exact fun p => (heq p).le.trans hk
  have hfin : GsuppFiniteAll _ _ :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
  have hQinVal := fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW
  refine fig8SimPkg_clamped_redFSPriv hWin.1 hWin.2 hfin
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) hQinVal qep i hi fun qep' hqep' hi' => ?_
  change Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
    (pos_of_ramWordWindow hWin) n q (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
    (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1))
      (redFSPrivUniProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps i))
  rw [← fsB0_eq q]
  exact fig8SimPkg_compileFsAtomic hWin.1 hWin.2 hfin
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) hQinVal (fsB0 q) _ fun _ =>
      redFSPrivUniCommon_fig8SimPkg hWin hℓ hq32 hW hLaw hPt C K Dh encPt encT decT (idsOf idA idB) lam hqep' hi'
        (redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i) ⟨rfl, HEq.rfl, HEq.rfl⟩
        (fun _ mc _ => redFSPrivUni_finish_fs_sessOK hWin hq32 hqep' (by omega) mc)

/-- **Closed `Fig8SimPkg` for `#49 SESS-FIG8-10` (`redFSPrivCoin i`)**. -/
noncomputable def redFSPrivCoin_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).fig8.redFSPrivCoin i) := by
  have hfin : GsuppFiniteAll _ _ :=
    fsCertAnsRe_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hWin hLawfulPt C K Dh encPt encT decT lam
  have hQinVal := fig8QinOf_valFitsW (Pt := Pt) hWin hℓ hW
  refine fig8SimPkg_clamped_redFSPrivCoin hWin.1 hWin.2 hfin
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) hQinVal qep i hi fun qep' hqep' hi' => ?_
  change Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
    (pos_of_ramWordWindow hWin) n q (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
    (compileFsAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1))
      (redFSPrivUniCoinProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep' maxForwardJumps i))
  rw [← fsB0_eq q]
  exact fig8SimPkg_compileFsAtomic hWin.1 hWin.2 hfin
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) hQinVal (fsB0 q) _ fun _ =>
      redFSPrivUniCommon_fig8SimPkg hWin hℓ hq32 hW hLawfulPt hPt C K Dh encPt encT decT (idsOf idA idB) lam hqep' hi'
        (redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i) ⟨rfl, HEq.rfl, HEq.rfl⟩
        (fun _ mc _ => redFSPrivUniCoin_finish_fs_sessOK mc)

end Computational.Proofs.WordRAM.Session.Fig8SimFsInst
