/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedStepDispatchC, recvHookOfBranchesC, recvNewOfFwdC, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, smRTFitsTS, outerSessTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK -- proof-setup: allow-public-import CryptoQuerySuite appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import spqrSiteD1600, outerSessXS, RawSnapsWF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import kemTrackReachShp, smRTFitsTS_of_arms_lt1M appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8QuerySuite, F8Reach appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame -- proof-setup: allow-public-import knownSeedBudget, semFwdHookAtomicC_sessOK, recvSameBranchAtomicC_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeF8, HonestSerLeDF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionWireMin appears in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Recv
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Send
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift

/-!
# Assembled #51 / #52 per-step `compQFit` into `sessChalQDom … (sessQueryMaxF8 ℓ n)`
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Env Expr SMTag SMTagDF atomicSessionOps e2eSessionCodec fig8SmIface fig8SmIfaceDF
  smQT smQenc)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH dfClassTH
  dfHaltedT dfRecvArgTH dfStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrBody
  simFig8StepCorrC)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmDFChalPrefix fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fig8SmDFDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (exprFitsW_of_noGrowE)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bytes_of_le)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (fits_wire_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_inj layEnc_len_le_tyDomBits
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach dfReach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_caseOpt_qFree
  liftSessReC_caseSum_qFree liftSessReC_ite_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF HonestSerLeF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFRecv (dfStepHaltedC_recv_qfit)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted (dfStepHaltedC_send_qfit)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Recv (simHaltedStepDispatchC_recv_qfit)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Send (simFig8HaltedStepSendC_qfit)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift (compQFit_liftSessReC_of_queriesIn)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "sEnc" => aEnc ℓ Pt

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem hPt_of_hPtF
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨kPt, hk512, hkPt⟩ := hPtF
  exact fun p => (hkPt p).trans_le hk512

private theorem bytes_len_bounds_of_enc_le {ℓ n : ℕ} {c : Bytes}
    (hEnc : (BitCodec.encode c).length ≤ n) :
    c.length ≤ L_inj ℓ n ∧ 9 * c.length + 1 ≤ n := by
  have hcLen := bv8List_encode_length c
  have h9 : 9 * c.length + 1 ≤ n := by omega
  exact ⟨by dsimp only [L_inj]; omega, h9⟩

omit [BitCodec Pt] [SampleableType Pt] in
/-- `extractHaltedRecvOptE = some x` ⇒ the receive-arm byte bounds required by the recv stub. -/
private theorem extract_some_len {n : ℕ}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) (st : (simHaltedT ℓ Pt).denote)
    (x : Bool × Bytes × Bool)
    (hx : (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt) (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)).eval
      (.cons st (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) = some x) :
    x.2.1.length ≤ L_inj ℓ n ∧ 9 * x.2.1.length + 1 ≤ n := by
  dsimp only [Q_sess] at hQ
  rcases inp with ((((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _)
  · cases hx
  · cases hx
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']
    have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · dsimp only [extractHaltedRecvOptE, e2eSessionCodec, smQenc, Expr.v0, Expr.eval, Env.get] at hx
    injection hx with hx'; rw [← hx']
    have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · cases hx

omit [DecidableEq Pt] in
private theorem fig8DFToQ_encode_len_le
    (g₀ : SMTagDF) (sh : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀))
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (hx : Sat sEnc _ sh x) :
    (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length ≤ 24 + tyDomBits _ sh := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀)
    (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀)) sh x hx
  have hb := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc sEnc (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).dom g₀)
          (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀))) x).length := by
    rw [fig8SmDFChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    have htag : ([true] ++ fig8SmDFChalPrefix g₀).length ≤ 24 := by
      cases g₀ <;> decide
    exact Nat.add_le_add_right htag _
  have hsum : (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length =
      (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length + 1 := rfl
  rw [hb, hsum] at hl
  omega

end AutoVars

private theorem dfCorrArm_qfit {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
    ∀ (ρ₂ : Env [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]),
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero)) (.ret (.pair (.fst (.var .zero))
              (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))) ρ₂ := by
  intro hw0 J A Qd sc ρ₂
  refine compQFit_liftSessReC_of_queriesIn C K Dh encPt encT decT lam hw0
    (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) A (fun g => g = SMTagDF.cr) ?_ _ ?_ ρ₂
  · intro g hg x
    subst hg
    have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) SMTagDF.cr () x trivial
    have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom SMTagDF.cr) () = 1 := rfl
    rw [htb] at hl
    exact le_trans hl (by dsimp only [sessQueryMaxF8]; omega)
  · exact ⟨⟨trivial, trivial, rfl, trivial, trivial⟩, trivial⟩

/-- Extracts `rarg.2.1.length ≤ L_inj ℓ n` and `9 * rarg.2.1.length + 1 ≤ n` on the `.inl rarg`
receive arm of `classifySmQEH` from `Q_sess ℓ n inp`. -/
private theorem classifySmQEH_recv_wire_bounds {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {inp : (SessG ℓ).Domain} (hQ : Q_sess ℓ n inp) {ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]}
    (hqEq : envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) {rarg : (dfRecvArgTH ℓ Pt).denote}
    (hcls : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.var (.succ .zero))).eval ρ = .inr (.inl rarg)) :
    rarg.2.1.length ≤ L_inj ℓ n ∧ 9 * rarg.2.1.length + 1 ≤ n := by
  rcases ρ with (_ | ⟨st, _ | ⟨qv, _⟩⟩)
  dsimp only [envHd, envTl, e2eSessionCodec] at hqEq
  subst hqEq
  dsimp only [Q_sess] at hQ
  rcases inp with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
  · cases hcls
  · cases hcls
  · cases hcls
    have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · cases hcls
    have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hQ
    simp only [List.length_cons, List.length_append] at henc
    exact bytes_len_bounds_of_enc_le (c := c) (by omega)
  · cases hcls

/-- **[C4B] DF handle (all of `dfStepHaltedC`: send, recv/df-probe, corr).** -/
private theorem dfStepHaltedC_qfit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) {P : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → DFReach ℓ q k (envHd ρ) ∧
      envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp ∧ HonestSerLeDF (envHd ρ)) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q)) ρ := by
  intro hw0 J A Qd ρ hp hρ
  have hpr := hP ρ hp
  have hclsFit : ValFitsW w (aEnc ℓ Pt) (dfClassTH ℓ Pt)
      ((classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.var (.succ .zero))).eval ρ) :=
    exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ
      (exprFitsW_of_noGrowE w (aEnc ℓ Pt) (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (.var (.succ .zero))) rfl ρ)
  dsimp only [dfStepHaltedC]
  rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
    (classifySmQEH (.var (.succ .zero))) _ _ rfl]
  dsimp only [compQFit]
  cases hcls : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.var (.succ .zero))).eval ρ with
  | inl sarg =>
      rw [hcls] at hclsFit
      let ρ₁ := Env.cons sarg ρ
      exact dfStepHaltedC_send_qfit hWin hPt hℓ hq32 hk0 hkq hW hqep C K idA idB Dh encPt encT decT lam
        (P := fun ρ' => ρ' = ρ₁)
        (fun ρ' hp' => by subst hp'; exact hpr.1)
        ρ₁ rfl ⟨hclsFit, hρ⟩
  | inr rhs =>
      rw [hcls] at hclsFit
      rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.var .zero) _ _ rfl]
      dsimp only [compQFit]
      cases hrhs : (rhs : (dfRecvArgTH ℓ Pt).denote ⊕ Bool) with
      | inl rarg =>
          rw [hrhs] at hcls hclsFit
          obtain ⟨hlenInj, h9len⟩ := classifySmQEH_recv_wire_bounds hQ hpr.2.1 hcls
          let ρ₂ := Env.cons rarg (.cons
            (show (ReductionDsl.Ty.sum (dfRecvArgTH ℓ Pt) .bool).denote from Sum.inl rarg) ρ)
          exact dfStepHaltedC_recv_qfit hWin hPt hℓ hq32 hk0 hkq hW hqep C K idA idB Dh encPt encT decT lam inp hQ
            (P := fun ρ' => ρ' = ρ₂)
            (fun ρ' hp' => by subst hp'; exact ⟨hpr.1, hpr.2.1, hlenInj, h9len, hpr.2.2⟩)
            ρ₂ rfl ⟨hclsFit, hclsFit, hρ⟩
      | inr b =>
          exact dfCorrArm_qfit hWin C K idA idB Dh encPt encT decT lam
            (.cons b (.cons (show (ReductionDsl.Ty.sum (dfRecvArgTH ℓ Pt) .bool).denote from Sum.inr b) ρ))

/-- **#52: per-step `compQFit` for the DF handle `dfStepHaltedC`.** -/
theorem dfStepHaltedC_compQFit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J) (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  have _ := hLawfulPt
  have _ := hnMin
  intro hw0 J
  have hw64 : 64 ≤ w := hWin.1
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk
  exact dfStepHaltedC_qfit (k := k + 1) hWin (hPt_of_hPtF hPtF) hℓ hq32 (Nat.succ_pos k) hkq hW
    hqep C K idA idB Dh encPt encT decT lam inp hQ
    (P := fun ρ => ρ = .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))
    (by rintro ρ rfl; exact ⟨hReach, rfl, hHon⟩) _ rfl
    ⟨dfReach_valFitsW hw64 hℓ hq32 hkq hReach, valFitsW_smQenc hw64 hℓ hW inp hQ, trivial⟩

/-- **#51: per-step `compQFit` for the F8 halted raw step `simFig8HaltedRawStepC`.** -/
theorem simFig8HaltedRawStepC_compQFit {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (simHaltedT ℓ Pt).denote) (hReach : F8Reach ℓ q (k + 1) s) (hHon : HonestSerLeF8 s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    compQFit (I := J) (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  have _ := hLawfulPt
  have _ := hnMin
  intro hw0 J
  have hw64 : 64 ≤ w := hWin.1
  have hkq : k + 1 ≤ q := Nat.succ_le_of_lt hk
  have hPt := hPt_of_hPtF hPtF
  have hfit : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil) :
        Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) :=
    ⟨f8Reach_valFitsW hw64 hℓ hq32 hkq hReach, valFitsW_smQenc hw64 hℓ hW inp hQ, trivial⟩
  have hqf1 : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt)
        (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) = true := rfl
  have hqf2 : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt)
        (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) = true := rfl
  dsimp only [simFig8HaltedRawStepC, simHaltedStepDispatchC]
  rw [liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ hqf1,
    liftSessReC_ite_qFree C K Dh encPt encT decT lam _ hw0 _ _ _ hqf2]
  dsimp only [compQFit]
  split
  · split
    · -- send / challenge arm
      exact simFig8HaltedStepSendC_qfit (k := k + 1) hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW
        hqep C K idA idB Dh encPt encT decT lam inp hQ
        (P := fun ρ => ρ = .cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))
        (by rintro ρ rfl; exact ⟨hReach, rfl, hHon⟩) _ rfl hfit
    · -- corrupt arm: only `.cr` queries, of constant wire length
      refine compQFit_liftSessReC_of_queriesIn C K Dh encPt encT decT lam hw0
        (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) _ (fun g => g = SMTag.cr) ?_ _ ?_ _
      · rintro g rfl x
        have h2 : (BitCodec.encode ((fig8SmWireBij ℓ Pt).toQ SMTag.cr x)).length = 2 := by
          cases x <;> rfl
        rw [h2]
        unfold sessQueryMaxF8
        omega
      · refine ⟨⟨trivial, trivial, (queriesIn_renameM _ _).mpr ?_⟩, trivial⟩
        simp only [simFig8StepCorrC, simFig8StepCorrBody, QueriesIn, and_true]
  · -- receive arm
    rename_i x hx
    exact simHaltedStepDispatchC_recv_qfit (k := k + 1) hWin hPt hℓ hq32 (Nat.succ_pos k) hkq hW
      hqep C K idA idB Dh encPt encT decT lam inp hQ
      (P := fun ρ₁ => ρ₁ = .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)))
      (by
        rintro ρ₁ rfl
        have hl := extract_some_len inp hQ s x hx
        exact ⟨hReach, rfl, hl.1, hl.2, hHon⟩) _ rfl
      ⟨⟨trivial, valFitsW_bytes_of_le (M := L_inj ℓ n)
          (fits_mono (by omega) (fits_wire_of_ramWidthOK hℓ hW).1)
          (extract_some_len inp hQ s x hx).1, trivial⟩, hfit⟩

end Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble
