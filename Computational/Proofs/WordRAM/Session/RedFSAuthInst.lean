/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst  -- proof-setup: allow-public-import RedFSAuth4ArmCert, Fig8SimPkg, SessAdvUnliftSimHoles, and router/slice types appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.RedFSAuthDlIj
import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure

/-!
# Unconditional `#47` (`redFSAuth`) `Fig8SimPkg` & `SessAdvUnliftSimHoles` Instantiation (`Session/RedFSAuthInst`, C7C)

**Not trusted.** Wires `RedFSAuthDlIj.redFSAuth_hDlIj_of_router` (`.dl` & `.ij` receive-side arms)
together with `RedFSAuthPkgInst.routerQueryCert_fsAuth`, `fsAuth_dlIj_budget_le_fig8XS`, and
`redFSAuth_fig8SimPkg_of_dlIj` / `redFSAuth_sessAdvUnliftSimHoles_of_dlIj` to close leaf **`#47`
(`redFSAuth`, `SESS-FIG8-8`)** unconditionally at the frozen `(fig8XI ℓ q, fig8XS ℓ n q, fig8XF)`
budgets, with named kernel-checked Regime A (`ℓ = 64` and `ℓ = 999999`) and Regime B (`w = 192,
ℓ = 999999, n = 2 ^ 130`, zero `ramWireMax`) theorem witnesses.

LEAVES: `#47` (`redFSAuth`, `SESS-FIG8-8`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G FsG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Expr IdKey Ty atomicFig8Ops atomicSig fig8SmCodec fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthInst

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 fsMultiPureAuxBundle
  fsaeadMultiAtomicIface liftEnvFst routerQueryMacro routerStTy)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8RedParamsInst fig8XF fig8XI fig8XS
  fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessionClassesAbs sharedWF_fs)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (RedFSAuth4ArmCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIj (fsAuth_wd_cs_le fsAuth_wd_dl_le
  fsAuth_wd_ij_le fsCertAns_dl_bounds fsCertAns_ij_bounds redFSAuthDlIjRecvB
  redFSAuth_hDlIj_of_router)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjPure (msgOutOK_of_bytes_sum)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (fsAuthRouterQBudget
 fsAuth_dlIj_budget_le_fig8XS fsAuth_rInv_of fsAuth_rInv_to redFSAuth4ArmCert_of_dlIj
 redFSAuthDlIjRecvBOfCap redFSAuth_fig8SimPkg_of_dlIj redFSAuth_regimeA_hW redFSAuth_regimeB_hW
 routerQueryCert_fsAuth)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach lPubOfExpr_eval_bytes_sum_le
  localRouterOut_dl_idx_le localRouterOut_ij_idx_le)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)

/-! ## §1. Unconditional `.dl`/`.ij`, `RedFSAuth4ArmCert`, `Fig8SimPkg`, & `SessAdvUnliftSimHoles` -/

/-- **Completely closed `hDlIj` for `#47 redFSAuth`** at `fig8XS ℓ n q` (`RouterQueryCert` and
`redFSAuthDlIjRecvB ≤ fig8XS` both discharged unconditionally!). -/
theorem redFSAuth_hDlIj_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2))
    (hj : j < q + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp)
        {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨
       (∃ p c, tq = .inl (.inr (p, c)))) →
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
            (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ v =>
          FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
            ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt)
            (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
            tq v.1.1)
        (fig8XS ℓ n q) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  have hEqB : ∀ (f : CryptoGames.PRFPRNG.FSHdrTag → ℕ),
      redFSAuthDlIjRecvB ℓ w n q f = redFSAuthDlIjRecvBOfCap (2 ^ 22) ℓ w n q f := fun f => by
    dsimp only [redFSAuthDlIjRecvB, redFSAuthDlIjRecvBOfCap]
    simp only [Nat.add_assoc]
  have hxS : redFSAuthDlIjRecvB ℓ w n q
      (fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) ℓ w n q (min (2 * q) (q + 2)) Pt (idsOf idA idB)) ≤ fig8XS ℓ n q := by
    rw [hEqB]
    exact fsAuth_dlIj_budget_le_fig8XS (cIn := 2 ^ 22) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (idsOf idA idB) hWin hℓ (by norm_num)
  exact redFSAuth_hDlIj_of_router hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
    stage la j qep' tL t hqep' htL
    (routerQueryCert_fsAuth hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' ht hj)
    fsAuth_rInv_of fsAuth_rInv_to
    (fun _ hu _ _ =>
      ⟨hu,
       fun _ => fsAuth_wd_cs_le hWin hLawfulPt C K Dh encPt encT decT lam,
       fun _ => trivial⟩)
    (fun _ hu x _ hhdr hser hLoc =>
      ⟨hu,
       fun _ =>
         fsAuth_wd_dl_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2 hhdr hLoc.2.1 hser,
       fun _ => hLoc⟩)
    (fun _ hu x _ hhdr hser hLoc =>
      ⟨hu,
       fun _ =>
         fsAuth_wd_ij_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2 hhdr hLoc.2.1 hser,
       fun _ => hLoc⟩)
    (fun u hu x y1 hser hQP idx mo hy => by
      rcases hQP.2 with ⟨_, hCert⟩ | ⟨_, hLoc⟩
      · subst hy
        obtain ⟨hi, hm⟩ := fsCertAns_dl_bounds x.2 hCert
        exact ⟨hi.trans (le_max_right _ _), hm⟩
      · have hi := localRouterOut_dl_idx_le hLoc hy
        have hiMax : idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat := by
          have h1 : (u + 1) * (maxForwardJumps + 1) ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hi.trans h1).trans (le_max_left _ _)
        refine ⟨hiMax, fun ⟨pv, pl⟩ hmsg => ?_⟩
        subst hmsg
        have hsum := lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hLoc.2 idx pv pl hy)
        rw [bv8List_encode_length] at hser
        dsimp only [sessQueryMaxF8] at hser
        exact msgOutOK_of_bytes_sum hsum (by omega))
    (fun u hu x y1 hser hQP idx mo hy => by
      rcases hQP.2 with ⟨_, hCert⟩ | ⟨_, hLoc⟩
      · subst hy
        obtain ⟨hi, hm⟩ := fsCertAns_ij_bounds x.2 hCert
        exact ⟨hi.trans (le_max_right _ _), hm⟩
      · have hi := localRouterOut_ij_idx_le hLoc hy
        have hiMax : idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat := by
          have h1 : (u + 1) * (maxForwardJumps + 1) ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hi.trans h1).trans (le_max_left _ _)
        refine ⟨hiMax, fun ⟨pv, pl⟩ hmsg => ?_⟩
        subst hmsg
        have hsum := lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hLoc.2 idx pv pl hy)
        rw [bv8List_encode_length] at hser
        dsimp only [sessQueryMaxF8] at hser
        exact msgOutOK_of_bytes_sum hsum (by omega))
    hxS

/-- **Unconditional `Fig8SimPkg` for `#47 redFSAuth`** matching
`Fig8SimResidualInst.Fig8SimPkgs.redFSAuth` verbatim! -/
noncomputable def redFSAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSAuth stage la j tL t) :=
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hlen⟩ := hPtF
    exact fun p => (hlen p).trans_le hk
  redFSAuth_fig8SimPkg_of_dlIj hWin hℓ hW hLawfulPt hPtF C K idA idB Dh encPt encT decT lam
    tL htL t ht j hj stage la fun qep' hqep' htL' ht' =>
      redFSAuth_hDlIj_closed hWin hℓ hW hLawfulPt hPt512 C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t hqep' htL' ht' hj

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n := by
  unfold RAMWidthOK
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- Kernel-checked `RAMWidthOK` witness for **Regime A at `ℓ = 999999`**
(`w = 64, ℓ = 999999, n = 2 ^ 20, q = 100, qep = 105`). -/
theorem redFSAuth_regimeA_maxℓ_hW :
    RAMWidthOK 64 (2 * sessionRAMTimeMax 999999 105 100 (2 ^ 20)) (2 ^ 20) := by
  refine ramWidthOK_of_mul_lt_pow ?_
  have hlog1 : Nat.log 2 (105 + 1) < 7 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have hlog2 : Nat.log 2 105 < 7 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have _hlog3 : Nat.log 2 (100 + 1) < 7 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by norm_num)).mpr (by norm_num)
  have hmf : maxForwardJumps = 25000 := rfl
  unfold sessionRAMTimeMax MainSecurity.RAMBound.ramTime MainSecurity.RAMBound.ramTimeK
    MainSecurity.RAMBound.ramQueryIOK MainSecurity.RAMBound.ramTime0
    fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
    spkHopBudgetN spkLeakRedUBudgetN
  rw [hmf]
  have hr2 : 2 ^ 12 * (100 + 2 + 1) * (Nat.log 2 (105 + 1) + 1) ≤ 2 ^ 12 * 103 * 8 :=
    Nat.mul_le_mul_left _ (by linarith)
  have hr3 : min (2 ^ 12 * (100 + 2 + 1) ^ 2 * (25000 + (Nat.log 2 (105 + 1) + 1)))
      (2 ^ 14 * (100 + 2 + 1) ^ 2 + 2 ^ 15 * (100 + 2 + 1) * (25000 + (Nat.log 2 (105 + 1) + 1))) ≤
      2 ^ 14 * 103 ^ 2 + 2 ^ 15 * 103 * 25008 :=
    (Nat.min_le_right _ _).trans (by linarith)
  have hr4 : min
      (2 ^ 10 * (100 + 1) ^ 2 + 2 ^ 9 * 25000 * (100 + 1) +
        2 ^ 8 * (100 + 1) * (Nat.log 2 105 + 1))
      ((100 + 1) * (64 * (999999 + 512) + 64 * (Nat.log 2 (100 + 1) + 1) +
        64 * (Nat.log 2 105 + 1) + 2 ^ 9 * 25000)) ≤
      2 ^ 10 * 101 ^ 2 + 2 ^ 9 * 25000 * 101 + 2 ^ 8 * 101 * 8 :=
    (Nat.min_le_left _ _).trans (by linarith)
  linarith

end Computational.Proofs.WordRAM.Session.RedFSAuthInst
