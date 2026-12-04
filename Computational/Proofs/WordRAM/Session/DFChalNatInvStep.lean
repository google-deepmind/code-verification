/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, simDeliverForgeInitHaltedC, dfSendStepHaltedC, dfSendArgTH, dfRecvArgTH appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import dfFullT appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd -- proof-setup: allow-public-import dfRecvHookC appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost -- proof-setup: allow-public-import dfRecvInT, dfRecvOutT appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr -- proof-setup: allow-public-import simDeliverForgeSendCorrSpec appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvChal -- proof-setup: allow-public-import gsupp_liftSessReC_sub_suppCA appears in exported bridge
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef -- proof-setup: allow-public-import CtNatLt60, F8ChalNatBase, DFChalNatInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt -- proof-setup: allow-public-import dfChalAnsA_at appears in exported DFQa
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, RAMWordWindow, liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported dfExtra
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC -- proof-setup: allow-public-import gsupp_liftSessReC_sub_suppC appears in init bridge
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA -- proof-setup: allow-public-import SuppCA appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap, sessOpAnsCap appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename

/-!
# `#52` `dfStep_base_pres` + `Extra := HonestSerLeDF ∧ DFChalNatInv` init/step (`DFChalNatInvStep`)

**Not trusted** (`Computational/Proofs/` only).

Provides the `#52` (`simDeliverForge`) counterpart of `F8ChalNatInvDispatch` + `SimFig8Extra51` +
`F8ChalNatInvInit` + `F8ChalNatInvStep`:

1. `dfStep_base_pres`: generic `SuppCA` preservation through `dfStepHaltedC` for any predicate
   `P : (dfFullT ℓ Pt).denote → Prop` on `s.1` preserved by the send, receive (`dfRecvHookC`), and
   corrupt (`simDeliverForgeSendCorrSpec.corrC`) arms.
2. `DFQa` and `gsupp_liftSessReC_sub_suppCA_df`: the answer-aware `gsupp → SuppCA` bridge at
   `dfChalAnsA_opCap`, plus `CtNatLt60` / `< 2 ^ 60` extractors on `.tr`, `.ch`, `.dl`, `.ij`
   answers at `fig8CapNat = 2 ^ 60 - 1`.
3. `dfChalNatInv_initSuppC`, `dfChalNatInv_init`, and `simDeliverForgeInitHaltedC_honestSerLe'`:
   closed init proofs for both `DFChalNatInv` and `HonestSerLeDF`.
4. `dfExtra`, `dfExtra_init`, `dfExtra_chalNat_init`, `dfExtra_step`, and
   `dfChalNat_hNStep_of_arms`: `Extra := HonestSerLeDF ∧ DFChalNatInv (min qep (q + 4))` init/step
   assembly for `#52`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (Comp Env GhostStT Iface PlainT SMTagDF Ty atomicSessionOps atomicSig
  e2eSessionCodec fig8CtT fig8SmIfaceDF lpubT smQT smRT)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC simDeliverForgeInitHaltedC
  wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvInT
  dfRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvChal (gsupp_liftSessReC_sub_suppCA)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF honestSerLe_nil)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.DFChalNatInvStep

/-! ## §1. Generic `SuppCA` preservation across `dfStepHaltedC` -/

section Dispatch

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- **Generic `SuppCA` preservation through `dfStepHaltedC` (`#52` twin of
`F8ChalNatInvDispatch.dispatch_base_pres`).** Any predicate `P` on `s.1 : (dfFullT ℓ Pt).denote`
preserved by the send, receive (`dfRecvHookC`), and corrupt (`simDeliverForgeSendCorrSpec.corrC`)
arms is preserved by `dfStepHaltedC` (the `kemTrackT` component `s.2` is orthogonal to `P`). -/
theorem dfStep_base_pres
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (Qa : (g : (fig8SmIfaceDF ℓ Pt).Tag) →
      ((fig8SmIfaceDF ℓ Pt).dom g).denote → ((fig8SmIfaceDF ℓ Pt).cod g).denote → Prop)
    (idA idB : IdentityKey) (qep q : ℕ)
    (P : (dfFullT ℓ Pt).denote → Prop)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hSend : ∀ (x : (dfSendArgTH ℓ Pt).denote) v,
      SuppCA tbl Qa
        (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) idA idB qep q (.var (.succ .zero))
          (.fst (.var .zero)) (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))
        (.cons x (.cons s (.cons qv .nil))) v →
      P v.2.1)
    (hRecv : ∀ (inp : (dfRecvInT ℓ Pt).denote) (vr : (dfRecvOutT ℓ Pt).denote),
      inp.1 = s.1 →
      SuppCA tbl Qa (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)
        (.cons inp .nil) vr →
      P vr.2)
    (hCorr : ∀ (qB : Bool) vc,
      SuppCA tbl Qa
        ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC
          (.fst (.var (.succ (.succ .zero)))) (.var .zero))
        (Env.cons qB (Env.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inr qB)
          (.cons s (.cons qv .nil)))) vc →
      P vc.2) :
    ∀ v, SuppCA tbl Qa (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)
      (.cons s (.cons qv .nil)) v → P v.2.1 := by
  intro v hv
  obtain ⟨ve, _, hbr⟩ := hv
  cases ve with
  | inl x =>
      exact hSend x v hbr
  | inr rest =>
      obtain ⟨ve2, hve2, hbr2⟩ := hbr
      dsimp only [SuppE, Env.get] at hve2
      subst hve2
      cases ve2 with
      | inl y =>
          obtain ⟨vi, -, hrest1⟩ := hbr2
          obtain ⟨vr, hhook, hret⟩ := hrest1
          obtain ⟨vinp, hvinp, hwk⟩ := hhook
          obtain ⟨va1, va2, hva1, hva2, rfl⟩ := hvinp
          obtain ⟨vs0, hvs0, rfl⟩ := hva1
          dsimp only [SuppE, Env.get] at hvs0 hva2
          rw [hvs0, hva2] at hwk
          have hcall : SuppCA tbl Qa
              (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)
              (.cons (s.1, y) .nil) vr := by
            refine suppCA_renameM tbl Qa (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)
              ?_ hwk
            intro _ w
            cases w with
            | zero => rfl
            | succ w' => nomatch w'
          obtain ⟨_, vb, -, hvb, rfl⟩ := hret
          obtain ⟨vb1, _, hvb1, -, rfl⟩ := hvb
          obtain ⟨vz, hvz, rfl⟩ := hvb1
          dsimp only [SuppE, Env.get] at hvz
          rw [hvz]
          exact hRecv (s.1, y) vr rfl hcall
      | inr qB =>
          obtain ⟨vc, hcorr, hret⟩ := hbr2
          obtain ⟨_, vb, -, hvb, rfl⟩ := hret
          obtain ⟨vb1, _, hvb1, -, rfl⟩ := hvb
          obtain ⟨vz, hvz, rfl⟩ := hvb1
          dsimp only [SuppE, Env.get] at hvz
          rw [hvz]
          exact hCorr qB vc hcorr

end Dispatch

/-! ## §2. `DFQa` bridge at `dfChalAnsA_opCap` and `< 2 ^ 60` answer extractors -/

section DFQaBridge

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Challenger-answer constraint for `fig8SmIfaceDF`: the per-tag `dfChalAnsA_at` guard at
`.inr (.inr g)`. -/
@[expose] def DFQa (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    (g : (withAtomicSmp (fig8SmIfaceDF ℓ Pt)).Tag) →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).dom g).denote →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).cod g).denote → Prop :=
  fun g x y => dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr g)) x y

/-- **Bridge at `dfChalAnsA_opCap`**: guarded supports of lifted `fig8SmIfaceDF` session comps lie
in `SuppCA sessTblL (DFQa …)`. -/
theorem gsupp_liftSessReC_sub_suppCA_df (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (capOp : SessionPrim.SessOp → ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
        (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w capOp capTag capNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ)) :
    SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (DFQa C K Dh encPt encT decT lam w capTag capNat) c ρ v :=
  gsupp_liftSessReC_sub_suppCA C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
    (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat) c ρ hv

private theorem fig8CapNat_succ_eq : fig8CapNat + 1 = 2 ^ 60 := by decide

/-- Any `some c` answer to `.tr` under `DFQa … fig8CapNat` satisfies `CtNatLt60 c`. -/
theorem dfQa_tr_lt60 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : SMTagDF → ℕ}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : DFQa C K Dh encPt encT decT lam w capTag fig8CapNat .tr x (some c)) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
  have hN := h.2.2
  exact ⟨fig8CapNat_succ_eq ▸ hN.1.1, fig8CapNat_succ_eq ▸ hN.2.1⟩

/-- Any `some c` answer to `.ch` under `DFQa … fig8CapNat` satisfies `CtNatLt60 c`. -/
theorem dfQa_ch_lt60 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : SMTagDF → ℕ}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .ch).denote) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : DFQa C K Dh encPt encT decT lam w capTag fig8CapNat .ch x (some c)) :
    CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
  have hN := h.2.2
  exact ⟨fig8CapNat_succ_eq ▸ hN.1.1, fig8CapNat_succ_eq ▸ hN.2.1⟩

/-- Any `some (.inr (t, (i, m?)))` answer to `.dl` under `DFQa … fig8CapNat` has `t < 2 ^ 60`. -/
theorem dfQa_dl_lt60 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : SMTagDF → ℕ}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .dl).denote) (t i : ℕ)
    (m? : (Ty.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote)
    (h : DFQa C K Dh encPt encT decT lam w capTag fig8CapNat .dl x (some (.inr (t, (i, m?))))) :
    t < 2 ^ 60 :=
  fig8CapNat_succ_eq ▸ h.2.2.1

/-- Any `some (.inr (t, (i, m?)))` answer to `.ij` under `DFQa … fig8CapNat` has `t < 2 ^ 60`. -/
theorem dfQa_ij_lt60 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capTag : SMTagDF → ℕ}
    (x : ((fig8SmIfaceDF ℓ Pt).dom .ij).denote) (t i : ℕ)
    (m? : (Ty.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote)
    (h : DFQa C K Dh encPt encT decT lam w capTag fig8CapNat .ij x (some (.inr (t, (i, m?))))) :
    t < 2 ^ 60 :=
  fig8CapNat_succ_eq ▸ h.2.2.1

end DFQaBridge

/-! ## §3. `#52` Init (`DFChalNatInv` and `HonestSerLeDF`) -/

section Init

/-- **Init (`SuppC` level).** Every `SuppC` output of `simDeliverForgeInitHaltedC` satisfies both
`HonestSerLeDF` and `DFChalNatInv qep`. -/
theorem dfInitHaltedC_honestAndChalNat_suppC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (qep : ℕ)
    (ρ : Env [Ty.unit]) :
    ∀ v, SuppC tbl (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ρ v →
      HonestSerLeDF v.2 ∧ DFChalNatInv qep v.2 := by
  intro v hv
  obtain ⟨_, -, hret⟩ := hv
  obtain ⟨_, vs, -, hs, rfl⟩ := hret
  obtain ⟨vfull, _, hfull, -, rfl⟩ := hs
  obtain ⟨vsc, vex, hvsc, hvex, rfl⟩ := hfull
  have hex' : vex = [] := suppE_eq_eval_of_qFree tbl _ _ rfl hvex
  subst hex'
  obtain ⟨vb, _, hb, -, rfl⟩ := hvsc
  obtain ⟨vm, _, hm, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨vh, _, hh, ⟨vch, _, hch, -, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hb
  have hm' := suppE_eq_eval_of_qFree tbl _ _ rfl hm
  have hh' := suppE_eq_eval_of_qFree tbl _ _ rfl hh
  have hch' := suppE_eq_eval_of_qFree tbl _ _ rfl hch
  subst hm' hh' hch'
  refine ⟨honestSerLe_nil, ⟨⟨Nat.zero_le _, Nat.zero_le _⟩,
    fun _ hr => absurd hr List.not_mem_nil,
    fun g hg => ?_,
    fun _ hg => absurd hg List.not_mem_nil,
    fun _ hw => absurd hw List.not_mem_nil⟩,
    fun _ hc => absurd hc List.not_mem_nil⟩
  rcases List.mem_singleton.mp hg with rfl
  exact Nat.two_pow_pos 60

/-- **`DFChalNatInv` at `#52` halted init (`gsupp` level).** -/
theorem dfChalNatInv_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qep : ℕ) (ρ : Env [Ty.unit]) :
    ∀ v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) ρ),
      DFChalNatInv qep v.2 :=
  fun v hv => (dfInitHaltedC_honestAndChalNat_suppC C K Dh encPt encT decT lam _ qep ρ v
    (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hv)).2

/-- **Closed `HonestSerLeDF` at `#52` halted init (`gsupp` level).** -/
theorem simDeliverForgeInitHaltedC_honestSerLe' {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (ρ : Env [Ty.unit]) :
    ∀ v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) ρ),
      HonestSerLeDF v.2 :=
  fun v hv => (dfInitHaltedC_honestAndChalNat_suppC C K Dh encPt encT decT lam _ 0 ρ v
    (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ ρ hv)).1

end Init

/-! ## §4. `#52` `Extra := HonestSerLeDF ∧ N` init/step & `DFChalNatInv` step assembly -/

section Extra52

attribute [local irreducible] dfStepHaltedC simDeliverForgeInitHaltedC liftSessReC

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- The `#52` `Extra` instance: `HonestSerLeDF` together with a companion invariant `N`. -/
@[expose] def dfExtra (N : (dfHaltedT ℓ Pt).denote → Prop) (s : (dfHaltedT ℓ Pt).denote) : Prop :=
  HonestSerLeDF s ∧ N s

/-- `hExtraInit` for `dfExtra N` (the `HonestSerLeDF` half is discharged unconditionally). -/
theorem dfExtra_init
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (N : (dfHaltedT ℓ Pt).denote → Prop)
    (hNInit : ∀ v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (.cons () .nil)),
      N v.2) :
    ∀ v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (.cons () .nil)),
      dfExtra N v.2 :=
  fun v hv => ⟨simDeliverForgeInitHaltedC_honestSerLe' (pos_of_ramWordWindow hWin) C K Dh encPt
    encT decT lam _ _ v hv, hNInit v hv⟩

/-- Closed `hExtraInit` at `dfExtra (DFChalNatInv qep')` (both halves discharged). -/
theorem dfExtra_chalNat_init
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep' : ℕ) :
    ∀ v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (.cons () .nil)),
      dfExtra (DFChalNatInv qep') v.2 :=
  dfExtra_init hWin C K Dh encPt encT decT lam (DFChalNatInv qep')
    (dfChalNatInv_init (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam _ qep' _)

/-- `hExtraStep` combiner for `dfExtra N` (`hHonStep` plugs in
`OuterDFSimHonestSerLePresDF.dfStepHaltedC_honestSerLe`). -/
theorem dfExtra_step
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (N : (dfHaltedT ℓ Pt).denote → Prop)
    (hHonStep : ∀ (idA idB : IdentityKey) (s : (dfHaltedT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote),
      HonestSerLeDF s →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons qv .nil))),
        HonestSerLeDF v.2)
    (hNStep : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra N s → ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        N v.2) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra N s → ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        dfExtra N v.2 :=
  fun idA idB k s hk hR hEx t ht v hv =>
    ⟨hHonStep idA idB s ((e2eSessionCodec ℓ Pt).qenc t) hEx.1 v hv,
      hNStep idA idB k s hk hR hEx t ht v hv⟩

/-- **`hNStep` assembly for `DFChalNatInv (min qep (q + 4))` from the three `SuppCA` arms** (`b1`
send + corr, `b2` recv), mirroring `F8ChalNatInvStep.f8ChalNat_hNStep_of_arms`. -/
theorem dfChalNat_hNStep_of_arms
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hSend : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (x : (dfSendArgTH ℓ Pt).denote) v,
      SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) idA idB (min qep (q + 4)) q (.var (.succ .zero))
          (.fst (.var .zero)) (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))
        (.cons x (.cons s (.cons qv .nil))) v →
      DFChalNatInv (min qep (q + 4)) v.2)
    (hRecv : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (inp : (dfRecvInT ℓ Pt).denote) (vr : (dfRecvOutT ℓ Pt).denote),
      inp.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        (dfRecvHookC C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons inp .nil) vr →
      F8ChalNatBase (min qep (q + 4)) vr.2.1.1 ∧ (∀ c ∈ vr.2.2, CtNatLt60 c))
    (hCorr : ∀ (idA idB : IdentityKey) (s : (dfHaltedT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (qB : Bool) vc,
      DFChalNatInv (min qep (q + 4)) s →
      SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (DFQa C K Dh encPt encT decT lam w (fig8DFAnsCap ℓ q n) fig8CapNat)
        ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q).corrC
          (.fst (.var (.succ (.succ .zero)))) (.var .zero))
        (Env.cons qB (Env.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inr qB)
          (.cons s (.cons qv .nil)))) vc →
      F8ChalNatBase (min qep (q + 4)) vc.2.1.1 ∧ (∀ c ∈ vc.2.2, CtNatLt60 c)) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        DFChalNatInv (min qep (q + 4)) v.2 := by
  intro idA idB k s hk hR hEx t _ v hv
  have hA := gsupp_liftSessReC_sub_suppCA_df (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat _ _ hv
  exact dfStep_base_pres _ _ idA idB (min qep (q + 4)) q
    (fun st => F8ChalNatBase (min qep (q + 4)) st.1.1 ∧ ∀ c ∈ st.2, CtNatLt60 c)
    s ((e2eSessionCodec ℓ Pt).qenc t)
    (fun x v' h => hSend idA idB k s hk hR hEx _ x v' h)
    (fun inp vr hinp h => hRecv idA idB k s hk hR hEx inp vr hinp h)
    (fun qB vc h => hCorr idA idB s _ qB vc hEx.2 h) v hA

end Extra52

end Computational.Proofs.WordRAM.Session.DFChalNatInvStep
