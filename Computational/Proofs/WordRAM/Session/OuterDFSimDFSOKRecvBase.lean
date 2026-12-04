/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost  -- proof-setup: allow-public-import dfStepT, fwdOrElseOptE, fwdMkCE, fwdHonestCE, and fwdScAcceptUpdateE appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv  -- proof-setup: allow-public-import shared target-polymorphic receive SOK engine
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend  -- proof-setup: allow-public-import DFQuerySuite, DFReach, and spqrSiteD1600 appear in exported SessOK theorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# DF-Specific Receive Helpers & `DFQuerySuite` Wrappers (`OuterDFSimDFSOKRecvBase`)

**Not trusted.** Thin DF-specific companion to `AutoSessOuterdfSimRecv` providing `dfStepShp`,
`dfStepShpAmb`, `fwdMkCE*`, `fwdOrElseOptE_sessOK`, `fwdHonestCE_df_sessOK`,
`fwdScAcceptUpdateE_df_sessOK`, and `DFQuerySuite` instantiations of the polymorphic receive
theorems from `AutoSessOuterdfSimRecv`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (boolEq pGet pSet posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr IdKey Iface PK PlainT PtT SMTagDF Ty
  U32 U64 Var atomicPureOps atomicSessionOps atomicSig fig8CtT fig8HdrT fig8SmIfaceDF fsRecvStT
  lctT lpubT recvResultT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdHonestCE fwdMkCE fwdOrElseOptE fwdScAcceptUpdateE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE isZeroPtOptAtomicE
  kDecOutT lctSaltEqOfLctAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  keptEvalAtomicE keptRecvAtomicE optPtEqAtomicE sameWireFig8AtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure scBase scKept scMk
  scSent scSnaps srecCt srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (defaultMcPlain_poly_sessOK lctSaltEqOfLctAtomicE_poly_sessOK unconsB_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytesEq_siteD1600_le dfQuerySuite_toPolyPrim exprFitsW_of_noGrowE exprWork_of_noOpE exprWork_pureOp_step len_le_of_sat_bytes32 liftSessReE_and_sessOK liftSessReE_caseSum_sessOK liftSessReE_findB_sessOK liftSessReE_not_sessOK liftSessReE_pureOp_sessOK noGrow_sessOK noOp_fits_sessOK pure_mem_gsupp_poly sat_bv256 sat_bytes32_of_len_le sat_ex_mono sat_keptShp_mono sat_optPt sat_pk sat_plain sat_simBaseShpAmb_of_simBaseShp sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb sat_u32 sat_u64 simBaseShpAmb simFullShpAmb wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (bytesEq_honest_ioFits
  bytesEq_honest_work_le eqFig8CAtomicE_poly_sessOK findRevHonestIdxE_poly_sessOK
  injOKAtomicE_poly_sessOK isZeroPtOptAtomicE_poly_sessOK kemOnDeliverPostAtomicE_poly_sessOK
  keptEvalAtomicE_poly_sessOK keptRecvAtomicE_poly_sessOK optPtEqAtomicE_poly_sessOK
  sameWireFig8AtomicE_poly_sessOK sentEvalAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF honestBytesShp
  honestFig8CtShp keptShp listCap natCap outerPrimCap simBaseShp simFullShp simMirShp skCap
  spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReE liftSessReE_of_qFree)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section DFSpecificRecv

@[expose] def dfStepShp (ℓ q j : ℕ) {Pt : Type} : Shp (dfStepT ℓ Pt) :=
  (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j)))

/-- Shape for `dfStepT ℓ Pt` with explicit `ambCap` ceiling on `ssAmb`. -/
@[expose] def dfStepShpAmb (ℓ q j ambCap : ℕ) {Pt : Type} : Shp (dfStepT ℓ Pt) :=
  (simFullShpAmb ℓ q j ambCap, (listCap q j, honestFig8CtShp ℓ (natCap j)))



section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_dfStepShpAmb_of_dfStepShp {q j : ℕ}
 {st : (dfStepT ℓ Pt).denote}
 (hst : SatE (dfStepT ℓ Pt) (dfStepShp ℓ q j) st) :
    SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st :=
  ⟨sat_simFullShpAmb_of_simFullShp hst.1, hst.2⟩


omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_dfStepShp_succ_of_dfStepShpAmb {q j : ℕ}
 {st : (dfStepT ℓ Pt).denote}
 (hst : SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st) :
    SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) st :=
  ⟨sat_simFullShp_succ_of_simFullShpAmb hst.1, sat_ex_mono (Nat.le_succ j) hst.2⟩

/-! ### Renaming bridges (`renExpr` / `renComp` / `wkTop1CompH` / `singletonWk`) -/


theorem fwdMkCE_pred_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
 {Qt : Env Γ → ℕ → Prop}
 {QT : Env Γ → Option Pt → Prop}
 {Qlct : Env Γ → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
 {honestCE : Expr (aSessOps) Γ
 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
 {tE : Expr (aSessOps) Γ .nat}
 {T?E : Expr (aSessOps) Γ (.opt PtT)}
 {lctE : Expr (aSessOps) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
 {Bh Bt BT Blct : ℕ}
 (hhon : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) honestCE) (fun ρ c? => ∀ c, c? = some c → Qc ρ c) Bh)
 (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tE) Qt Bt)
 (hT : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) T?E) QT BT)
 (hlct : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) lctE) Qlct Blct)
 (hmk : ∀ ρ t T? lct, P ρ → Qt ρ t → QT ρ T? → Qlct ρ lct → Qc ρ ((t, T?), lct)) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE))
      Qc (Bh + Bt + BT + Blct + 16000) := by
  let hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  dsimp only [fwdMkCE, eLet]
  have harg := liftSessReE_pair_sessOK hhon (liftSessReE_pair_sessOK ht (liftSessReE_pair_sessOK hT hlct))
  let tTop := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (.prod .nat (.prod (.opt PtT) (lctT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (∀ c, (envHd ρ₁).1 = some c → Qc (envTl ρ₁) c) ∧ Qt (envTl ρ₁) (envHd ρ₁).2.1 ∧
      QT (envTl ρ₁) (envHd ρ₁).2.2.1 ∧
      Qlct (envTl ρ₁) (envHd ρ₁).2.2.2
  have hscrut : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0 (.fst .v0))
      (fun ρ₁ c? => ∀ c, c? = some c → Qc (envTl ρ₁) c) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1
  have hnone : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.pair (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0)))))
      (fun ρ₁ c' => Qc (envTl ρ₁) c') 16000 :=
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, t, T?, lct⟩, ρ₀⟩)
      exact hmk ρ₀ t T? lct hp₁.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2) <~ (Nat.zero_le _)
  let P2 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ Qc (envTl (envTl ρ₂)) (envHd ρ₂)
  have hsalt := (lctSaltEqOfLctAtomicE_poly_sessOK hw64 hw192
    (noGrow_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := IDF) (hw0 := hw0)
      (A := A) (WD := WD16 hw0 qc)
      (P := P2) (Q := fun _ _ => True) .v0 rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := IDF) (hw0 := hw0)
      (A := A) (WD := WD16 hw0 qc)
      (P := P2) (Q := fun _ _ => True) (.snd (.snd (.snd .v1))) rfl
      (fun _ _ _ => trivial))) <~T (by omega : 0 + 0 + 16000 ≤ 16000)
  have hthen : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam IDF hw0 .v0)
      (fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2
  have helse : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.pair (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd .v1)))))
      (fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, t, T?, lct⟩, ρ₀⟩⟩)
      exact hmk ρ₀ t T? lct hp₂.1.1 hp₂.1.2.2.1 hp₂.1.2.2.2.1 hp₂.1.2.2.2.2
  have hsome := (liftSessReE_ite_sessOK hsalt hthen helse).conseq
    (fun _ h => h) (fun (_ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) _ _ h => h)
    (by omega : 16000 + 0 ≤ 16000)
  have hcase := (liftSessReE_caseOpt_sessOK (Q := fun (ρ₁ : Env (tTop :: Γ)) c' => Qc (envTl ρ₁) c')
    hscrut hnone hsome) <~ (by omega : 0 + 16000 ≤ 16000)
  exact (liftSessReE_letE_sessOK (Qb := Qc) harg hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `fwdOrElseOptE C K Dh encPt encT decT lam e1 e2` (`≤ B1 + B2`). -/
theorem fwdOrElseOptE_sessOK
 {ιW : Type} {W : OracleSpec ιW}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Γ : List (Ty (sSig))} {α : Ty (sSig)}
 {P : Env Γ → Prop}
 {e1 e2 : Expr (aSessOps) Γ (.opt α)}
 {Qx : Env Γ → α.denote → Prop} {B1 B2 : ℕ}
 (h1 : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e1) (fun ρ ox => ∀ v, ox = some v → Qx ρ v) B1)
 (h2 : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 e2) (fun ρ oy => ∀ v, oy = some v → Qx ρ v) B2) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (fwdOrElseOptE C K Dh encPt encT decT lam e1 e2))
      (fun ρ oz => ∀ v, oz = some v → Qx ρ v) (B1 + B2) := by
  dsimp only [fwdOrElseOptE, eLet]
  have harg := liftSessReE_pair_sessOK h1 h2
  let tTop := Ty.prod (.opt α) (.opt α)
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (∀ v, (envHd ρ₁).1 = some v → Qx (envTl ρ₁) v) ∧ (∀ v, (envHd ρ₁).2 = some v → Qx (envTl ρ₁) v)
  have hcase : SOKw A WD P1 (liftSessReE C K Dh encPt encT decT lam I hw0
        (.caseOpt (.fst .v0) (.snd .v0) (.some .v0)))
      (fun ρ₁ oz => ∀ v, oz = some v → Qx (envTl ρ₁) v) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ v hv => by
      rcases ρ₁ with (_ | ⟨⟨ox, oy⟩, _⟩)
      dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hv
      cases ox with
      | none => exact hp₁.2.2 v hv
      | some x0 =>
          have := Option.some.inj hv
          subst this
          exact hp₁.2.1 _ rfl
  exact (liftSessReE_letE_sessOK (Qb := fun (ρ : Env Γ) oz => ∀ v, oz = some v → Qx ρ v) harg hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `SessOK` for `toWireAtomicE cE` under `Fits w (400 * M + 2 ^ 31)` when `c.2.2.1.1.length ≤ M`:
output wire has length `≤ M + 8` and dynamic work `≤ Bc + 100 * M + 40000` (Regime B ready!). -/

theorem fwdHonestCE_df_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {Bs Bq Bw : ℕ}
 (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
 (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) s) Bs)
 (hqP : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) Bq)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ wv => wv.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdHonestCE C K Dh encPt encT decT lam L sE qBE wE))
      (fun _ c? => ∀ c, c? = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) := by
  let hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  dsimp only [fwdHonestCE, eLet]
  have harg := liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hqP hw)
  let tTop := Ty.prod (simBaseT ℓ Pt) (.prod .bool (B 32))
  let hPairT := Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let hPairShp : Shp hPairT := (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) (envHd ρ₁).1 ∧ True ∧ (envHd ρ₁).2.2.length ≤ W_cap
  have hlst : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0 (ssHonest (.fst .v0)))
      (fun _ xs => (xs.take L).length ≤ L ∧ ∀ p ∈ xs.take L, SatE hPairT hPairShp p) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩)
      have hh := hp₁.2.1.2.2.2.2.1
      exact ⟨List.length_take_le L _, fun p hp => hh.2 p (List.mem_of_mem_take hp)⟩
  let predE : Expr (aSessOps) (hPairT :: tTop :: Γ) .bool :=
    .and (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
      (boolEq (.eqN (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0)) (.not (.fst (.snd .v1))))
  have hpred : SOKw A (WD16 hw0 qc)
      (fun ρ₂ : Env (hPairT :: tTop :: Γ) =>
        P1 (envTl ρ₂) ∧ SatE hPairT hPairShp (envHd ρ₂))
      (liftSessReE C K Dh encPt encT decT lam IDF hw0 predE)
      (fun _ _ => True) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₂ hp₂ _ => ?_) (fun _ _ _ => trivial) (fun ρ₂ hp₂ _ => ?_)
    · rcases ρ₂ with (_ | ⟨⟨hw0', c0⟩, _ | ⟨⟨s0, qB0, wv⟩, ρTail⟩⟩)
      have hhLen : hw0'.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.1
      have hwLen : wv.length ≤ W_cap := hp₂.1.2.2.2
      have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
      have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
      have h0fit : Fits w 0 := fits_mono (by omega) h2fit
      let ρCur : Env (hPairT :: tTop :: Γ) := .cons (hw0', c0) (.cons (s0, (qB0, wv)) ρTail)
      refine ⟨⟨⟨trivial, trivial⟩, trivial, bytesEq_honest_ioFits Pt hw192 hℓ hWio hhLen hwLen⟩, ?_⟩
      dsimp only [boolEq, exprFitsW]
      refine ⟨⟨⟨h2fit, trivial⟩, h0fit⟩, ?_⟩
      cases (Expr.eqN (O := aSessOps) (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0)).eval ρCur
      · exact exprFitsW_of_noGrowE w (sEnc) _ rfl _
      · exact exprFitsW_of_noGrowE w (sEnc) _ rfl _
    · rcases ρ₂ with (_ | ⟨⟨hw0', c0⟩, _ | ⟨⟨s0, qB0, wv⟩, ρTail⟩⟩)
      have hhLen : hw0'.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.1
      let bEqE : Expr (aSessOps) (hPairT :: tTop :: Γ) .bool :=
        boolEq (.eqN (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0)) (.not (.fst (.snd .v1)))
      have h0 : exprWork (WD16 hw0 qc).f bEqE (.cons (hw0', c0) (.cons (s0, (qB0, wv)) ρTail)) = 0 :=
        exprWork_of_noOpE _ bEqE rfl _
      change ((0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (hw0', wv)) +
        exprWork (WD16 hw0 qc).f bEqE (.cons (hw0', c0) (.cons (s0, (qB0, wv)) ρTail)) ≤ 150 * ℓ + 2 ^ 27
      rw [h0, Nat.add_zero, Nat.zero_add]
      exact bytesEq_honest_work_le hw64 qc hhLen
  have hfind : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam IDF hw0
        (.findB L (ssHonest (.fst .v0)) predE))
      (fun _ p? => ∀ p, p? = some p → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) p.2)
      (L * (150 * ℓ + 2 ^ 27)) :=
    (liftSessReE_findB_sessOK L L hL hlst hpred).conseq
      (fun _ h => h) (fun _ _ _ h p hp => (h p hp).1.2) (by rw [Nat.zero_add])
  have hmap := liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tTop :: Γ)) c? => ∀ c, c? = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    hfind
    (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h)) (noGrow_sessOK (.some (.snd .v0)) rfl
      (fun ρ₂ hp₂ _ c hc => by
        rcases ρ₂ with (_ | ⟨p, _⟩)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hc
        injection hc with hcEq; subst hcEq; exact hp₂.2))
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) c? => ∀ c, c? = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    harg hmap).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)


theorem injOKAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (W_cap : ℕ)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {wE : Expr (aSessOps) Γ (B 32)}
 {Bw : ℕ}
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ bs => bs.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by
          omega) (injOKAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) wE))
      (fun _ _ => True)
      (Bw + 873 * W_cap + 2 ^ 20) :=
  injOKAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) W_cap hw

theorem isZeroPtOptAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {tOptE : Expr (aSessOps) Γ (.opt PtT)}
 {Bt : ℕ}
 (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tOptE) (fun _ _ => True) Bt) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by
          omega) (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) tOptE))
      (fun _ _ => True)
      (Bt + 2 ^ 20) :=
  isZeroPtOptAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) ht

theorem optPtEqAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a b : Expr (aSessOps) Γ (.opt PtT)}
 {Ba Bb : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ _ => True) Ba)
 (hb : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) b) (fun _ _ => True) Bb) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (optPtEqAtomicE a b)) (fun _ _ => True) (Ba + Bb + 2 ^ 20) :=
  optPtEqAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) ha hb

theorem sameWireFig8AtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {c1 c2 : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc1 Bc2 : ℕ}
 (hc1 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c1) (fun _ v => v.2.2.1.1.length ≤ L_honest ℓ) Bc1)
 (hc2 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c2) (fun _ v => v.2.2.1.1.length ≤ W_cap) Bc2) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sameWireFig8AtomicE c1 c2))
      (fun _ _ => True) (Bc1 + Bc2 + 150 * ℓ + 2 ^ 27 + 2 ^ 21) :=
  sameWireFig8AtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) W_cap hWio hc1 hc2

theorem eqFig8CAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (W_cap : ℕ) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {c1 c2 : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc1 Bc2 : ℕ}
 (hc1 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c1) (fun _ v => v.2.2.1.1.length ≤ L_honest ℓ) Bc1)
 (hc2 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c2) (fun _ v => v.2.2.1.1.length ≤ W_cap) Bc2) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (eqFig8CAtomicE c1 c2))
      (fun _ _ => True) (Bc1 + Bc2 + 150 * ℓ + 2 ^ 28) :=
  eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) W_cap hWio hc1 hc2

theorem keptRecvAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (T q j wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {kE : Expr (aSessOps) Γ (keptT ℓ Pt)}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bk Bc : ℕ}
 (hk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) kE) (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) Bk)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (keptRecvAtomicE idA idB T kE cE))
      (fun _ k' => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k')
      (Bk + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) :=
  keptRecvAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite) T q j wLen hTMfjFit hnc1 hTSk hWio hk hc

theorem keptEvalAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (T B_cap q j ncC wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hB : Fits w B_cap)
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hBnc : B_cap ≤ ncC)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {kE : Expr (aSessOps) Γ (keptT ℓ Pt)}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bk Bc : ℕ}
 (hk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) kE) (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) Bk)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE) (fun _ c => c.1.1 ≤ ncC ∧ c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (keptEvalAtomicE idA idB T B_cap kE cE))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (Bk + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) :=
  keptEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite) T B_cap q j ncC wLen hTMfjFit hB hnc1 hTSk hBnc hWio hk hc

theorem sentEvalAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (L B_cap q j ncC W_c wLen : ℕ)
 (hL : Fits w L) (hB : Fits w B_cap)
 (hncFit : Fits w (natCap (j + 1)))
 (hWcIo : Fits w (100 * W_c + 2 ^ 30))
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sentE : Expr (aSessOps) Γ (.list (sentEntryT ℓ Pt))}
 {cE c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bs Bc Bc' : ℕ}
 (hsent : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sentE) (fun _ sent => SatE (.list (sentEntryT ℓ Pt))
 (listCap q j, (honestFig8CtShp ℓ (natCap j), ((1, 256), natCap j))) sent) Bs)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ W_c) Bc)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
 (fun _ c' => c'.1.1 ≤ ncC ∧ c'.2.2.1.1.length ≤ wLen) Bc') :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sentEvalAtomicE idA idB L B_cap sentE cE c'E))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ ncC ∧ r.2.1 ≤ B_cap)
      (Bs + Bc + Bc' + L * (150 * ℓ + 2 ^ 28) + 2271 * wLen + 13000 * ℓ + 2 ^ 37) :=
  sentEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite) L B_cap q j ncC W_c wLen hL hB hncFit hWcIo hWio hsent hc hc'

theorem kemOnDeliverPostAtomicE_df_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (L q j : ℕ) (hL1 : Fits w (L + 1))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {qBE : Expr (aSessOps) Γ .bool}
 {jOptE : Expr (aSessOps) Γ (.opt .nat)}
 {rrOptE : Expr (aSessOps) Γ
 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {Bq Bj Brr Btr : ℕ}
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) Bq)
 (hjOpt : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) jOptE) (fun _ _ => True) Bj)
 (hrrOpt : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) rrOptE) (fun _ _ => True) Brr)
 (htr : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) Btr) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (kemOnDeliverPostAtomicE L qBE jOptE rrOptE trE))
      (fun _ tr' => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
      (Bq + Bj + Brr + Btr + 2 ^ 34) :=
  kemOnDeliverPostAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (dfQuerySuite_toPolyPrim hPt hSuite) L q j hL1 hqB hjOpt hrrOpt htr

end AutoVars

end DFSpecificRecv

abbrev noGrow_sessOK := @AutoSessOuterdfSimPolyBase.noGrow_sessOK
abbrev defaultMcPlain_df_sessOK := @AutoSessOuterdfSimPolyAux.defaultMcPlain_poly_sessOK
abbrev findRevHonestIdxE_df_sessOK := @AutoSessOuterdfSimRecv.findRevHonestIdxE_poly_sessOK
abbrev lctSaltEqOfLctAtomicE_df_sessOK := @AutoSessOuterdfSimPolyAux.lctSaltEqOfLctAtomicE_poly_sessOK

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase
