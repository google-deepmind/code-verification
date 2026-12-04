/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg  -- proof-setup: allow-public-import spkLeakRedHaltedTier1, spkLeakRedRInProgHaltedReal, spkInitHaltedC, spkStepHaltedC, spkHaltedStTy appear in public SessOK statements here
public import Computational.Proofs.WordRAM.Session.SpkEpoch0Step  -- proof-setup: allow-public-import E0GsFit, E0TrackFit, E0RespFit, e0Cap, e0Grow, smRATy, spkPtPrfLiftCtx appear in public SessOK statements here
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.SessionCostedHalt
import Mathlib.Tactic.Linarith

/-!
# `Session/SpkLeakSimReach`

**Not trusted.** Shared base interface, `Reach` invariant, `init` / `finish` certificates, and
4-arm `handle` dispatcher for ledger leaf `#27` (`SESS-SPK-3`, `v1SpkHaltedTier1.spkLeakRed`) over
`spkPtPrfLiftCtx` (`SessBaseTightRuntimeBounds`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 Comp Env Expr Ty atomicSessionOps atomicSig e2eSessionCodec
  extractPtPrfIface)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 coinE2EIface
  liftCompCoins liftExpr liftTy sessGroupOp)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (sendOrChallArgT
  spkDlArmHaltedC spkHaltedStTy spkInitHaltedC spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (spkIjArmC spkInitArgT
  spkInitGsE2EE)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed qepClamp)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW ok_bind
  ok_caseSum ok_letE ok_monoB ok_op_sat ok_pairE ok_postQ ok_scalarOp ok_trivE ok_unitE shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_idKeyPairLitE ok_initFixedSpkBobE
  ok_spkInitAliceE2EE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_ptDh ok_rootExpandPrg)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0RespFit E0TrackFit e0Cap
  e0Grow e0StFit_valFitsW e0_bv256_fit e0_ok_initTrack e0_ok_trivFit e0_qenc_valFitsW)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_qenc_ch e0_qenc_dl e0_qenc_ij
  e0_qenc_tr)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds SpkLiftCtx
  sessBaseTightRuntimeBounds_of_sessOK spkOpDomSlope spkOpQConst spkPtPrfLiftCtx
  spkPtPrfLiftCtx_ok_ptPrfQuery)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkLeakSimReach

/-! ## §1. State Invariants & Reachability for `spkLeakRed` -/

section Fit

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Halted-state fit for `spkLeakRed` (`spkHaltedStTy ℓ Pt`): `st.1.2` (`e2eGsTy`) fits at epoch cap
`e` and size cap `N`, and `st.2` (`kemSessTrackT`) fits at size cap `N` (`st.1.1 : BitVec 256` fits
unconditionally once `64 ≤ w`). -/
@[expose] def SpkLeakStFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w e N : ℕ)
    (st : (spkHaltedStTy ℓ Pt).denote) : Prop :=
  E0GsFit ℓ Pt e N st.1.2 ∧ E0TrackFit ℓ Pt w N st.2

theorem SpkLeakStFit.mono {w e₁ e₂ N₁ N₂ : ℕ} (he : e₁ ≤ e₂) (hN : N₁ ≤ N₂)
    {st : (spkHaltedStTy ℓ Pt).denote} (h : SpkLeakStFit ℓ Pt w e₁ N₁ st) :
    SpkLeakStFit ℓ Pt w e₂ N₂ st :=
  ⟨h.1.mono he hN, h.2.mono hN⟩

/-- **Reach invariant** for `spkLeakRedRInProgHaltedReal`: `k` counts remaining queries (`init`
establishes `k = q`, each step transitions `k + 1 ↦ k`), with epoch cap `(q - k) + 1 ≥ 1` so
`ok_receiveSpkAtomicC`'s `1 ≤ epMax` hypothesis holds at every step. -/
@[expose] def SpkLeakReach (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w q : ℕ) (_x : BitVec 256) (k : ℕ)
    (st : (spkHaltedStTy ℓ Pt).denote) : Prop :=
  k ≤ q ∧ SpkLeakStFit ℓ Pt w ((q - k) + 1) (e0Cap (q - k)) st

/-- Send/challenge request fit (`sendOrChallArgT ℓ Pt`): both plaintexts encode within `n`. -/
@[expose] def SpkSendReqOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ)
    (r : (sendOrChallArgT ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt .plain r.2.2.1).length ≤ n ∧ (aEnc ℓ Pt .plain r.2.2.2.1).length ≤ n

theorem spkLeakStFit_valFitsW {w e N : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hN : N + 2 ^ 32 < 2 ^ 64) {st : (spkHaltedStTy ℓ Pt).denote}
    (h : SpkLeakStFit ℓ Pt w e N st) :
    ValFitsW w (aEnc ℓ Pt) (spkHaltedStTy ℓ Pt) st := by
  have hst := e0StFit_valFitsW ℓ w Pt hCF hw64 hN (s := (st.1.2, st.2)) ⟨h.1, h.2⟩
  exact ⟨⟨e0_bv256_fit ℓ w Pt hw64 st.1.1, hst.1⟩, hst.2⟩

theorem spkLeakReach_valFitsW {w q : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hq : q < 2 ^ 31) (x : BitVec 256) (k : ℕ) {st : (spkHaltedStTy ℓ Pt).denote}
    (h : SpkLeakReach ℓ Pt w q x k st) :
    ValFitsW w (aEnc ℓ Pt) (spkHaltedStTy ℓ Pt) st :=
  spkLeakStFit_valFitsW hCF hw64
    (by have hc : e0Cap (q - k) = 8 + 4 * (q - k) := rfl
        omega) h.2

end Fit

/-! ## §2. Generic `SpkLiftCtx` Helpers for `spkInitHaltedC` -/

section GenericInit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `SessOK` for `.ptBase` (`sessGroupOp .ptBase .unit`, budget `2 ^ 21`). -/
theorem ok_ptBase (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    CtxOK ctx P (.ret (sessGroupOp .ptBase .unit)) (fun _ _ => True) (2 ^ 21) :=
  ok_monoB ctx
    (ok_op_sat ctx (.inl (.inl (.inr .ptBase))) (.grp .ptBase)
      (fun h => nomatch h) rfl rfl () .unit
      (Ba := 0) (Bq := 2 ^ 21)
      (ok_unitE ctx)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops,
            ReductionDsl.atomicGroupOps, ReductionDsl.AtomicGroupOp.dom,
            ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap]; omega)
      (fun _ _ _ _ _ => trivial))
    (by omega)

/-- Initial `spkInitGsE2EE` establishes `E0GsFit ℓ Pt 1 8` within `2 ^ 36 + 2 ^ 24`. -/
theorem ok_spkInitGs (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (idA idB : IdentityKey) :
    CtxOK ctx (fun (_ : Env [liftTy (Pt := Pt) (spkInitArgT ℓ)]) => True)
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
      (fun _ g => E0GsFit ℓ Pt 1 8 g) (2 ^ 36 + 2 ^ 24) := by
  dsimp only [spkInitGsE2EE, liftExpr,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  refine ok_postQ (B' := 2 ^ 36 + 2 ^ 24) ctx (ok_pairE ctx _ _
    (ok_pairE ctx _ _
      (ok_spkInitAliceE2EE (epMax := 1) (Γ := [spkInitArgT ℓ]) ctx (by decide) _ _
        (ok_idKeyPairLitE (Γ := [spkInitArgT ℓ]) ctx idA idB)
        (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
      (ok_initFixedSpkBobE (epMax := 1) (Γ := [spkInitArgT ℓ]) ctx (by decide) _ _
        (ok_idKeyPairLitE (Γ := [spkInitArgT ℓ]) ctx idA idB)
        (ok_postQ (B' := 2 ^ 20) ctx (ok_pairE ctx _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_pairE ctx _ _
            (ok_pairE ctx _ _
              (ok_scalarOp ctx (.bv256Lit 0) rfl .unit (Q := fun _ _ => True) (Ba := 0)
                (ok_unitE ctx) fun _ _ _ _ => trivial)
              (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
            (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)))
          (fun _ _ _ _ => trivial) (by omega))))
    (ok_trivE (B := 0)
      (Q := fun _ r => ∀ gA gB, GhostSnapTightW ℓ Pt 1 gA → GhostSnapTightW ℓ Pt 1 gB →
        E0GsFit ℓ Pt 1 8 ((gA, gB), r))
      ctx _ rfl fun _ _ _ gA gB hA hB => by
        refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first
          | exact Nat.zero_le _
          | (intro _ hx; cases hx)
          | (intro _; exact Nat.zero_le _)))
    (fun _ y _ h => h.2 y.1.1 y.1.2 h.1.1 h.1.2) (by norm_num)

end GenericInit

/-! ## §3. `spkCtx`, Certificates, & 4-Arm Contracts -/

section CertDefs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt

/-- Concrete `SpkLiftCtx` (`extractPtPrfBaseIface`) for `spkLeakRed`. -/
noncomputable abbrev spkCtx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- **Init contract** for `spkLeakRed`. -/
@[expose] def SpkLeakInitCert (idA idB : IdentityKey) (n q : ℕ) : Prop :=
  ∀ x : BitVec 256,
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => ρ.get .zero = x)
      (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam)
      (fun _ (v : (Ty.prod .unit (spkHaltedStTy ℓ Pt)).denote) =>
        SpkLeakReach ℓ Pt w q x q v.2)
      (spkSessXI ℓ q n)

/-- **Finish contract** for `spkLeakRed`. -/
@[expose] def SpkLeakFinCert (idA idB : IdentityKey) (n q qep : ℕ) : Prop :=
  ∀ (x : BitVec 256) (k : ℕ) (b : Bool), k ≤ q →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => SpkLeakReach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).finish
      (fun _ _ => True)
      (spkSessXF ℓ q n)

/-- **Arm 1 contract (send / challenge)**: closed 1-variable `spkSendOrChallHaltedC`. -/
@[expose] def SpkLeakSendArmCert (n q qep Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)]) =>
        SpkLeakStFit ℓ Pt w e N (envHd ρ).1 ∧ SpkSendReqOK ℓ Pt n (envHd ρ).2)
      (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2) Barm

/-- **Arm 2 contract (deliver)**: closed 1-variable `spkDlArmHaltedC`. -/
@[expose] def SpkLeakDlArmCert (n q Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))]) =>
        SpkLeakStFit ℓ Pt w e N (envHd ρ).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2) Barm

/-- **Arm 3 contract (inject)**: closed 1-variable `spkIjArmC`. -/
@[expose] def SpkLeakIjArmCert (n q qep Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt)
          (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2) Barm

/-- Lifted corrupt-arm computation inside `spkStepHaltedC`. -/
noncomputable abbrev spkCrA (q : ℕ) :
    Comp AOps PrfI [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (drCrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := coinE2EIface PrfI) q
      (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

/-- **Arm 4 contract (corrupt)**: closed 1-variable `spkCrA`. -/
@[expose] def SpkLeakCrArmCert (q Barm : ℕ) : Prop :=
  ∀ e N, 1 ≤ e → N < 2 ^ 40 → e ≤ N →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1)
      (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) Barm

/-- **Step contract** for `spkLeakRed`. -/
@[expose] def SpkLeakStepCert (n q qep : ℕ) : Prop :=
  ∀ (x : BitVec 256) (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
    CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => SpkLeakReach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (v : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k v.2)
      (spkSessXS ℓ q n)

end CertDefs

/-! ## §4. Init, Finish, Dispatcher, & Top-Level Reducer -/

section Proofs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **Init certificate** for `spkInitHaltedC`. -/
theorem spkLeakInitCert (idA idB : IdentityKey) {n q : ℕ} :
    SpkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q := by
  intro x
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  dsimp only [spkInitHaltedC, atomicDraw256]
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 6)
    ctx.ok_drawBool ?_ (by unfold spkSessXI; omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 12)
    ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 18)
    ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 38 - 24)
    ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := (0 + (0 + 2 ^ 21 + 2 ^ 21) + 2 ^ 21) + 2 ^ 26)
    (Bk := 2 ^ 36 + 2 ^ 37 + 2 ^ 26)
    (spkPtPrfLiftCtx_ok_ptPrfQuery hLaw hWin hPt768 hCapFit _
      (ok_ptDh ctx _ (ok_postQ ctx (ok_pairE ctx _ _
        (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
        (ok_ptDh ctx _ (ok_postQ ctx (ok_pairE ctx _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_ptBase ctx))
          (fun _ _ _ _ => trivial) le_rfl)))
        (fun _ _ _ _ => trivial) le_rfl)))
    ?_ (by norm_num)
  refine ok_postQ (B' := 2 ^ 36 + 2 ^ 37 + 2 ^ 26) ctx (ok_pairE ctx _ _
    (ok_unitE ctx)
    (ok_pairE ctx _ _
      (ok_pairE ctx _ _
        (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
        (ok_letE ctx _ _ (Qa := fun _ _ => True) (Qu := fun _ g => E0GsFit ℓ Pt 1 8 g)
          (Ba := 2 ^ 22) (Bb := 2 ^ 36 + 2 ^ 24) (B := 2 ^ 36 + 2 ^ 25)
          (ok_postQ (B' := 2 ^ 22) ctx (ok_pairE ctx _ _
            (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
            (ok_pairE ctx _ _
              (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
              (ok_pairE ctx _ _
                (ok_rootExpandPrg ctx _
                  (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
                (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))))
            (fun _ _ _ _ => trivial) (by omega))
          (ctx.ok_wk1Comp (.ret (liftExpr (spkInitGsE2EE idA idB)))
            (P := fun _ => True) (Q := fun _ g => E0GsFit ℓ Pt 1 8 g)
            (ok_spkInitGs ctx idA idB)
            (fun _ _ => trivial) (fun _ _ _ h => h))
          (by norm_num)))
      (ok_pairE ctx _ _
        (e0_ok_initTrack (ctx := ctx) (pqE := .v1) (hpq := rfl))
        (e0_ok_trivFit (ctx := ctx) (e := .nil) (h := rfl)))))
    (fun _ y _ h => ?_) (by norm_num)
  refine ⟨le_rfl, ?_⟩
  rw [Nat.sub_self]
  obtain ⟨_, ⟨_, hg⟩, ⟨hv, hs, hA, hB, hz1, hz2⟩, hh, hhv⟩ := h
  refine ⟨hg, ⟨hv, hhv⟩, ?_, ?_, hA, hB, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · rw [hs]; exact Nat.zero_le _
  · rw [hh]; exact Nat.zero_le _
  · intro e he; rw [hs] at he; cases he
  · intro z hz; rw [hh] at hz; cases hz
  · rw [hz1]; exact Nat.zero_le _
  · rw [hz2]; exact Nat.zero_le _

/-- **Finish certificate**: `finish` is op-free (`exprTrivFits = true`). -/
theorem spkLeakFinCert (idA idB : IdentityKey) {n q qep : ℕ} :
    SpkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q qep :=
  fun _ _ _ _ =>
    ok_trivE _ _ rfl fun _ _ _ => trivial

theorem SpkLeakSendArmCert.mono {n q qep Barm Barm' : ℕ}
    (h : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakDlArmCert.mono {n q Barm Barm' : ℕ}
    (h : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakIjArmCert.mono {n q qep Barm Barm' : ℕ}
    (h : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

theorem SpkLeakCrArmCert.mono {q Barm Barm' : ℕ}
    (h : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Barm)
    (hB : Barm ≤ Barm') :
    SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Barm' :=
  fun e N he1 hN he => ok_monoB _ (h e N he1 hN he) hB

/-- **Step dispatcher**: combines the 4 arm certificates into `SpkLeakStepCert`. -/
theorem spkLeakStepCert_of_armBudgets {n q qep Bs Bd Bi Bc : ℕ} (hq : q < 2 ^ 31)
    (hSend : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      n q qep Bs)
    (hDl : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      n q qep Bi)
    (hCr : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    SpkLeakStepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · intro _ _ _ hk
    exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨h1, h2, h3, h4⟩ := hB hq1
  have hSend' := hSend.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h1
  have hDl' := hDl.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h2
  have hIj' := hIj.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h3
  have hCr' := hCr.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h4
  let Barm := spkSessXS ℓ q n
  intro x k t hk ht
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let e0 := (q - (k + 1)) + 1
  let N0 := e0Cap (q - (k + 1))
  have he1 : 1 ≤ e0 := Nat.succ_pos _
  have hN : N0 < 2 ^ 40 := by
    show 8 + 4 * (q - (k + 1)) < 2 ^ 40
    omega
  have he : e0 ≤ N0 := by
    show (q - (k + 1)) + 1 ≤ 8 + 4 * (q - (k + 1))
    omega
  have hpost : ∀ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k y.2 := by
    intro y h
    have he_eq : e0 + 1 = (q - k) + 1 := by dsimp only [e0]; omega
    have hN_eq : N0 + e0Grow = e0Cap (q - k) := by
      show 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k)
      omega
    rw [he_eq, hN_eq] at h
    exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [spkStepHaltedC]
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => SpkSendReqOK ℓ Pt n a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b))
    (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨st, _ | ⟨qq, _⟩⟩
      have hqenc : qq = (e2eSessionCodec ℓ Pt).qenc t := hp.2
      rcases hqq : qq with trA | (chA | restB)
      · rw [hqq] at hqenc
        have htr := (e0_qenc_tr t hqenc.symm).trans ht
        exact ⟨htr, htr⟩
      · rw [hqq] at hqenc
        have hch := e0_qenc_ch t hqenc.symm
        exact ⟨hch.1.trans ht, hch.2.trans ht⟩
      · rw [hqq] at hqenc
        exact hqenc.symm)
    ?_ ?_ (by omega)
  · -- Arm 1: `.tr` / `.ch`
    refine ok_bind ctx
      (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)).denote) =>
        SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2)
      (Bc := 0) (Bk := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨a, _ | ⟨st, _ | ⟨_, _⟩⟩⟩
        exact ⟨hp.1.1.2, hp.2⟩)
      (ctx.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt))
        (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep)
        (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2)
        (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
        (SessOK.conseq (hSend' e0 N0 he1 hN he)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy))
      (by omega)
  · -- Remaining `.dl` / `.ij` / `.cr`
    refine ok_caseSum ctx _ _ _
      (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
      (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b)))
      (Be := 0) (Bbody := Barm)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨dlA | ijCrB, _⟩
        · exact hp.2
        · exact hp.2)
      ?_ ?_ (by omega)
    · -- Arm 2: `.dl`
      refine ok_bind ctx
        (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
          SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
        (Bc := 0) (Bk := Barm)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨dlA, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2, (e0_qenc_dl t hp.2).trans ht⟩)
        (ctx.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32)))
          (spkDlArmHaltedC C K Dh encPt encT decT lam q)
          (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
          (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
          (SessOK.conseq (hDl' e0 N0 he1 hN he)
            (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
          (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy))
        (by omega)
    · -- `.ij` / `.cr`
      refine ok_caseSum ctx _ _ _
        (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
        (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b))))
        (Be := 0) (Bbody := Barm)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨ijA | crB, _⟩
          · exact hp.2
          · exact hp.2)
        ?_ ?_ (by omega)
      · -- Arm 3: `.ij`
        refine ok_bind ctx
          (Qa := fun _ (v : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
            (.prod .bool (B 32)))).denote) =>
            E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n)
          (Bc := 0) (Bk := Barm)
          (ok_trivE ctx _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨ijA, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩
            exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩)
          ?_ (by omega)
        refine ok_bind ctx
          (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256
            (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2)
          (Bc := Barm) (Bk := 0)
          (ctx.ok_wk1Comp
            (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
            (spkIjArmC C K Dh encPt encT decT lam q qep)
            (P := fun v => E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n)
            (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2)
            (SessOK.conseq (hIj' e0 N0 he1 hN he)
              (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
            (fun _ hp => hp.2) (fun _ _ _ hy => hy))
          (ok_trivE ctx _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨y, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
          (by omega)
      · -- Arm 4: `.cr`
        refine ok_bind ctx
          (Qa := fun _ (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) =>
            E0GsFit ℓ Pt e0 N0 v.1)
          (Bc := 0) (Bk := Barm)
          (ok_trivE ctx _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨crB, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩
            exact hp.1.1.1.1.2.1)
          ?_ (by omega)
        refine ok_bind ctx
          (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2)
          (Bc := Barm) (Bk := 0)
          (ctx.ok_wk1Comp (a := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool)
            (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
            (P := fun v => E0GsFit ℓ Pt e0 N0 v.1)
            (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2)
            (SessOK.conseq (hCr' e0 N0 he1 hN he)
              (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
            (fun _ hp => hp.2) (fun _ _ _ hy => hy))
          (ok_trivE ctx _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨y, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
          (by omega)

/-- **`#27` from the 4 arm certificates**: `SessBaseTightRuntimeBounds` on
`(v1SpkHaltedTier1 …).spkLeakRed` given `SpkLeak{Send,Dl,Ij,Cr}ArmCert` at `qep' = min qep (q + 4)`. -/
def spkLeakRed_tightRuntime_of_arms (idA idB : IdentityKey) {n qep q Bs Bd Bi Bc : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSend : SpkLeakSendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      n q (min qep (q + 4)) Bs)
    (hDl : SpkLeakDlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : SpkLeakIjArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      n q (min qep (q + 4)) Bi)
    (hCr : SpkLeakCrArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    SessBaseTightRuntimeBounds n q hLaw hWin
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed := by
  have hOps := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  dsimp only [v1SpkHaltedTier1] at hOps ⊢
  rw [mkSpkCostedRedsHalted_spkLeakRed] at hOps ⊢
  unfold spkLeakRedHaltedTier1 at hOps ⊢
  simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  have hq : q < 2 ^ 31 := by omega
  exact sessBaseTightRuntimeBounds_of_sessOK hLaw hWin
    (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
    (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht)
    _ hOps (SpkLeakReach ℓ Pt w q)
    (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 hq x k hR)
    (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB)
    (spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hq hSend hDl hIj hCr hB)
    (spkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB)

end Proofs

end Computational.Proofs.WordRAM.Session.SpkLeakSimReach
