/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0KemTrFit, e0Ctx, CtxOK appear in public theorems here
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost  -- proof-setup: allow-public-import stepKemFailSendAtomicC appears in public theorem ok_stepKemFailSendAtomicC
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem
import Mathlib.Tactic.Linarith

/-!
# `Session/SpkEpoch0SendKem`

**Not trusted.** S2/S4 KemFail braid-tracker helper shared by ledger leaves #25 (`epoch0Red`)
and #26 (`uniformStartRed`): word-fit and tight (`≤ 2^36`) dynamic-work certificates for
`issue1275FixEsC`, `honestExchangeFailsAtomicC`, `nextKemCandAtomicC`, `stepPostKemSendE`,
and `stepKemFailSendAtomicC`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (pGet pSet)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes coinBytes_length)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr Ops Ty U32 U64 Var atomicPureOps
  atomicSessionOps atomicSig bits coinOnlyIface)
open SessionPrim (SessOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT
  kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (boolEqE boolOrE
  bytes2EqLitE ekSideIsAE encRandBvAtomicE honestExchangeFailsAtomicC isHeaderReceivedV1E
  isKeysUnsampledV1E issue1275FixEsC issue1275ScanStepE nextKemCandAtomicC nextKemCoinsAtomicE
  stepKemFailSendAtomicC stepPostKemSendE swapPairsStepE trE_c trE_cand trE_e trE_sendCtr
  trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet sOpPure sOpSpqr)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
 withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK capShp envHd_cons envTl_cons
  env_get_succ env_get_zero exprFitsW_of_trivFits exprTrivFits exprWork_sessPureOp_le fitsW_of_lt64
  fw_scalarPureOp ok_bind ok_caseOpt ok_caseOptE ok_caseSum ok_ite ok_iter_pure ok_letE ok_monoB
  ok_noOpE ok_noneE ok_op_sat ok_pairE ok_postQ ok_pureE ok_scalarOp ok_sndE ok_trivE ok_unitE
  sat_capShp_of_encode_le shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0KemTrFit e0Ctx)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (fits_of_lt64 fw_boolOrE
  fw_bytes2EqLitE fw_bytesCatK fw_bytesDropK_4096 fw_bytesDropK_wide fw_bytesEqK
  fw_bytesLenK fw_bytesLitNil fw_bytesTakeK_4096 fw_bytesTakeK_wide fw_encRandBvE
  fw_tagByteTestE ok_notE)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noSamp_liftE_local spkOpCapTight
  spkOpDomSlope spkOpQConst)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem

section PureHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem eval_pGet_false {S' : ReductionDsl.Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) (hp : p.eval ρ = false) :
    (pGet m p).eval ρ = (m.eval ρ).1 := by
  change (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) = (m.eval ρ).1; rw [hp]; rfl

private theorem eval_pGet_true {S' : ReductionDsl.Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) (hp : p.eval ρ = true) :
    (pGet m p).eval ρ = (m.eval ρ).2 := by
  change (if p.eval ρ = true then (m.eval ρ).2 else (m.eval ρ).1) = (m.eval ρ).2; rw [hp]; rfl

private theorem eval_pSet_false {S' : ReductionDsl.Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (v : Expr O' Γ t) (ρ : Env Γ)
    (hp : p.eval ρ = false) :
    (pSet m p v).eval ρ = (v.eval ρ, (m.eval ρ).2) := by
  change (if p.eval ρ = true then ((m.eval ρ).1, v.eval ρ) else (v.eval ρ, (m.eval ρ).2)) = _
  rw [hp]; rfl

private theorem eval_pSet_true {S' : ReductionDsl.Sig} {O' : Ops S'} {Γ : List (Ty S')} {t : Ty S'}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (v : Expr O' Γ t) (ρ : Env Γ)
    (hp : p.eval ρ = true) :
    (pSet m p v).eval ρ = ((m.eval ρ).1, v.eval ρ) := by
  change (if p.eval ρ = true then ((m.eval ρ).1, v.eval ρ) else (v.eval ρ, (m.eval ρ).2)) = _
  rw [hp]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem eval_sOpPure {Γ : List (Ty ASig)} (op : AtomicPureOp)
    (ea : Expr AOps Γ ((atomicPureOps ℓ Pt).dom op)) (ρ : Env Γ) :
    (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) op ea).eval ρ = AtomicPureOp.eval ℓ Pt op (ea.eval ρ) := rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem eval_bytesCat_2048_32 {Γ : List (Ty ASig)}
    (ea : Expr AOps Γ (.prod (B 2048) (B 32))) (ρ : Env Γ) :
    (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesCat 2048 32) ea : Expr AOps Γ (B 2080)).eval ρ =
      (ea.eval ρ).1 ++ (ea.eval ρ).2 := rfl

omit [SampleableType Pt] in
private theorem fw_pSet {Γ : List (Ty ASig)} {t : Ty ASig}
    (m : Expr AOps Γ (.prod t t)) (p : Expr AOps Γ .bool) (v : Expr AOps Γ t) (ρ : Env Γ)
    (hm : exprFitsW w (aEnc ℓ Pt) m ρ) (hp : exprFitsW w (aEnc ℓ Pt) p ρ)
    (hv : exprFitsW w (aEnc ℓ Pt) v ρ) :
    exprFitsW w (aEnc ℓ Pt) (pSet m p v) ρ := by
  unfold pSet
  refine ⟨⟨hm, hp, hv⟩, trivial, ?_⟩
  cases (Expr.fst (O := AOps) (.snd .v0)).eval (Env.cons ((m.pair (p.pair v)).eval ρ) ρ) <;>
    exact ⟨trivial, trivial⟩

private theorem fw_bytesLit2048 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt)
        (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (Γ := Γ) (.bytesLit 2048 []) .unit) ρ ∧
      exprWork ctx.W.f
        (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (Γ := Γ) (.bytesLit 2048 []) .unit) ρ ≤ 2 ^ 22 :=
  fw_bytesLitNil ctx 2048 (by decide) ρ

private theorem fw_encRandBvAtomicE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rqE : Expr AOps Γ BV512) (ρ : Env Γ)
    (hfa : exprFitsW w (aEnc ℓ Pt) rqE ρ) :
    exprFitsW w (aEnc ℓ Pt) (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) rqE) ρ ∧
      exprWork ctx.W.f (encRandBvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) rqE) ρ ≤ exprWork ctx.W.f rqE ρ + 2 ^ 24 :=
  fw_encRandBvE ctx rqE ρ hfa

end PureHelpers

section KemCerts

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem fw_issue1275ScanStepE
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rem : Bytes) (optB : Option Bool) (ρ1 : Env Γ)
    (hρ : EnvFitsW w (aEnc ℓ Pt) (Env.cons (t := .prod (B 512) (.opt .bool)) (rem, optB) ρ1))
    (hrem : rem.length ≤ 512) :
    let scanT : Ty ASig := .prod (B 512) (.opt .bool)
    let ρ0 := Env.cons (t := scanT) (rem, optB) ρ1
    let stepE := issue1275ScanStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
    exprFitsW w (aEnc ℓ Pt) stepE ρ0 ∧
      exprWork ctx.W.f stepE ρ0 ≤ 2 ^ 24 ∧
      (stepE.eval ρ0).1.length ≤ 512 := by
  have heq : issue1275ScanStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ) =
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275ScanStepE
        (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.sessionEmbed
          ℓ Pt C K Dh encPt encT decT lam) (Γ := Γ) := rfl
  dsimp only; rw [heq]
  exact Computational.Proofs.WordRAM.Session.SpkLeakSendKem.fw_issue1275ScanStepE
    ℓ w Pt C K Dh encPt encT decT lam ctx rem optB ρ1 hρ hrem

private theorem fw_swapPairsStepE
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} (rem acc : Bytes) (ρ1 : Env Γ)
    (hrem : rem.length ≤ 2048) (hacc : acc.length ≤ 2048) :
    let swapT : Ty ASig := .prod (B 2048) (B 2048)
    let ρw := Env.cons (t := swapT) (rem, acc) ρ1
    let stepE := swapPairsStepE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
    exprFitsW w (aEnc ℓ Pt) stepE ρw ∧
      exprWork ctx.W.f stepE ρw ≤ 39000000 ∧
      (stepE.eval ρw).1.length ≤ 2048 ∧ (stepE.eval ρw).2.length ≤ 2048 := by
  intro swapT ρw stepE
  dsimp only [stepE]
  unfold swapPairsStepE
  let remE : Expr AOps (swapT :: Γ) (B 2048) := .fst .v0
  let accE : Expr AOps (swapT :: Γ) (B 2048) := .snd .v0
  have hlen := fw_bytesLenK ctx 2048 (by decide) remE ρw
    trivial (by show rem.length ≤ 4096; omega)
  let condE : Expr AOps (swapT :: Γ) .bool :=
    .lt (.nat 1)
      (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesLen 2048) remE)
  have hcondF : exprFitsW w (aEnc ℓ Pt) condE ρw :=
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), hlen.1⟩
  let b0E : Expr AOps (swapT :: Γ) (B 1) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesTakeK 2048 1) remE
  have hb0 := fw_bytesTakeK_4096 ctx 2048 1 (by decide) remE ρw
    trivial (by show rem.length ≤ 4096; omega)
  let dr1E : Expr AOps (swapT :: Γ) (B 2048) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesDrop 2048) (.pair (.nat 1) remE)
  have hdr1 := fw_bytesDropK_4096 ctx 2048 (by decide) (.pair (.nat 1) remE) ρw
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩
    (by show (1 : ℕ) ≤ 4096; norm_num) (by show rem.length ≤ 4096; omega)
  let b1E : Expr AOps (swapT :: Γ) (B 1) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesTakeK 2048 1) dr1E
  have hb1 := fw_bytesTakeK_4096 ctx 2048 1 (by decide) dr1E ρw hdr1.1
    (by dsimp only [dr1E]; rw [eval_sOpPure]
        show (rem.drop 1).length ≤ 4096; rw [List.length_drop]; omega)
  let swE : Expr AOps (swapT :: Γ) (B 2) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesCat 1 1) (.pair b1E b0E)
  have hb1L : (b1E.eval ρw).length ≤ 1 := by
    dsimp only [b1E]; rw [eval_sOpPure]; exact List.length_take_le 1 _
  have hb0L : (b0E.eval ρw).length ≤ 1 := by
    dsimp only [b0E]; rw [eval_sOpPure]; exact List.length_take_le 1 _
  have hsw := fw_bytesCatK ctx 1 1 (by decide) (.pair b1E b0E) ρw
    ⟨hb1.1, hb0.1⟩ (by show (b1E.eval ρw).length ≤ 2048; omega)
    (by show (b0E.eval ρw).length ≤ 64; omega)
  have hswL : (swE.eval ρw).length ≤ 2 := by
    change (b1E.eval ρw ++ b0E.eval ρw).length ≤ 2
    rw [List.length_append]; omega
  let dr2E : Expr AOps (swapT :: Γ) (B 2048) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesDrop 2048) (.pair (.nat 2) remE)
  have hdr2 := fw_bytesDropK_4096 ctx 2048 (by decide) (.pair (.nat 2) remE) ρw
    ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩
    (by show (2 : ℕ) ≤ 4096; norm_num) (by show rem.length ≤ 4096; omega)
  let catAE : Expr AOps (swapT :: Γ) (B 2050) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesCat 2048 2) (.pair accE swE)
  have hcatA := fw_bytesCatK ctx 2048 2 (by decide) (.pair accE swE) ρw
    ⟨trivial, hsw.1⟩ hacc (by show (swE.eval ρw).length ≤ 64; omega)
  let acc'E : Expr AOps (swapT :: Γ) (B 2048) :=
    sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.bytesTakeK 2050 2048) catAE
  have hacc' := fw_bytesTakeK_4096 ctx 2050 2048 (by decide) catAE ρw hcatA.1
    (by change (acc ++ swE.eval ρw).length ≤ 4096
        rw [List.length_append]; omega)
  refine ⟨⟨hcondF, ?_⟩, ?_, ?_⟩
  · cases condE.eval ρw
    · exact trivial
    · exact ⟨hdr2.1, hacc'.1⟩
  · have hw0a : exprWork ctx.W.f remE ρw = 0 := rfl
    have hw0p1 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1) remE) ρw = 0 := rfl
    have hw0p2 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2) remE) ρw = 0 := rfl
    have hwp_sw : exprWork ctx.W.f (Expr.pair (O := AOps) b1E b0E) ρw =
        exprWork ctx.W.f b1E ρw + exprWork ctx.W.f b0E ρw := rfl
    have hwp_cat : exprWork ctx.W.f (Expr.pair (O := AOps) accE swE) ρw =
        0 + exprWork ctx.W.f swE ρw := rfl
    have hswW : exprWork ctx.W.f swE ρw ≤ exprWork ctx.W.f (Expr.pair (O := AOps) b1E b0E) ρw + 4000000 := hsw.2
    have hcatAW : exprWork ctx.W.f catAE ρw ≤ exprWork ctx.W.f (Expr.pair (O := AOps) accE swE) ρw + 4000000 := hcatA.2
    have hdr2W : exprWork ctx.W.f dr2E ρw ≤ exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2) remE) ρw + 4000000 := hdr2.2
    have hacc'W : exprWork ctx.W.f acc'E ρw ≤ exprWork ctx.W.f catAE ρw + 7200000 := hacc'.2
    have hb0W : exprWork ctx.W.f b0E ρw ≤ exprWork ctx.W.f remE ρw + 7200000 := hb0.2
    have hdr1W : exprWork ctx.W.f dr1E ρw ≤ exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1) remE) ρw + 4000000 := hdr1.2
    have hb1W : exprWork ctx.W.f b1E ρw ≤ exprWork ctx.W.f dr1E ρw + 7200000 := hb1.2
    have htotW : exprWork ctx.W.f dr2E ρw + exprWork ctx.W.f acc'E ρw ≤ 38000000 := by
      linarith [hdr2W, hacc'W, hcatAW, hwp_cat, hswW, hwp_sw, hb1W, hdr1W, hb0W, hw0p1, hw0p2, hw0a]
    have hlenW : exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesLen 2048) remE) ρw ≤ 500000 := by
      have h : exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesLen 2048) remE) ρw ≤
          exprWork ctx.W.f remE ρw + 500000 := hlen.2
      linarith [h, hw0a]
    change (0 + exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesLen 2048) remE) ρw) +
        max (exprWork ctx.W.f dr2E ρw + exprWork ctx.W.f acc'E ρw) 0 ≤ 39000000
    omega
  · change (if condE.eval ρw = true then (dr2E.eval ρw, acc'E.eval ρw) else (rem, acc)).1.length ≤ 2048 ∧
      (if condE.eval ρw = true then (dr2E.eval ρw, acc'E.eval ρw) else (rem, acc)).2.length ≤ 2048
    cases condE.eval ρw
    · exact ⟨hrem, hacc⟩
    · refine ⟨?_, ?_⟩
      · dsimp only [dr2E]; rw [eval_sOpPure]
        show (rem.drop 2).length ≤ 2048
        rw [List.length_drop]; omega
      · dsimp only [acc'E]; rw [eval_sOpPure]
        exact List.length_take_le 2048 _

/-- Certificate for `issue1275FixEsC` on an input `es` of `aEnc`-length `≤ 2 ^ 17`:
preserves `(aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17` within `Ba + 45100000000`. -/
theorem ok_issue1275FixEsC
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (esE : Expr AOps Γ (B 2080)) {Ba : ℕ}
    (hes : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret esE)
      (fun _ es => (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17) Ba) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (issue1275FixEsC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) esE)
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 17) (Ba + 45100000000) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold issue1275FixEsC
  let scanT : Ty ASig := .prod (B 512) (.opt .bool)
  let swapT : Ty ASig := .prod (B 2048) (B 2048)
  refine ok_bind ctx
    (Qa := fun _ (es : (B (ℓ := ℓ) (Pt := Pt) 2080).denote) =>
      (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17)
    (Bc := Ba) (Bk := 45100000000) hes ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (p : scanT.denote) => p.1.length ≤ 512)
    (Bc := 2 ^ 28 + 256 * 2 ^ 24) (Bk := 40500000000) ?_ ?_ (by omega)
  · refine ok_iter_pure ctx 256 _ _ (fun _ _ (p : scanT.denote) => p.1.length ≤ 512)
      (Be := 2 ^ 28) (Bb := 2 ^ 24)
      (by norm_num) ?_ ?_ ?_
    · exact ctx.qFree_of_pure _ rfl rfl
    · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
      rcases ρ with _ | ⟨es, ρ0⟩
      let ρe := Env.cons (t := B 2080) es ρ0
      have hesL : es.length ≤ 2 ^ 17 := by
        have h9 := aEnc_bytes_length ℓ Pt 2080 es
        have hb : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17 := hp.2
        omega
      have hdr := fw_bytesDropK_wide ctx 2080 (by decide)
        (.pair (.nat 1536) .v0 : Expr AOps _ (.prod .nat (B 2080))) ρe
        ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩
        (by show (1536 : ℕ) ≤ 4096; norm_num) hesL
      have htk := fw_bytesTakeK_wide ctx 2080 512 (by decide) (by decide)
        (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (.bytesDrop 2080) (.pair (.nat 1536) .v0)) ρe hdr.1
        (by rw [eval_sOpPure]; show (es.drop 1536).length ≤ 2 ^ 20; rw [List.length_drop]; omega)
      have hw0 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1536) .v0) ρe = 0 := rfl
      refine ⟨⟨htk.1, trivial⟩, ?_, List.length_take_le _ _⟩
      have hdrW : exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesDrop 2080) (.pair (.nat 1536) .v0))
          ρe ≤ exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 1536) .v0) ρe + 2 ^ 25 := hdr.2
      have htkW : exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.bytesTakeK 2080 512)
            (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
              (lam := lam) (.bytesDrop 2080) (.pair (.nat 1536) .v0)))
          ρe ≤ exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.bytesDrop 2080) (.pair (.nat 1536) .v0))
            ρe + 2 ^ 27 := htk.2
      change exprWork ctx.W.f _ ρe + 0 ≤ 2 ^ 28
      omega
    · intro j _
      refine ok_pureE ctx _ rfl rfl fun ρ hp hρ => ?_
      rcases ρ with _ | ⟨⟨rem, optB⟩, ρ1⟩
      exact fw_issue1275ScanStepE ℓ w Pt C K Dh encPt encT decT lam ctx rem optB ρ1 hρ hp.2
  · refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
      (Bb := 0) (Bbody := 40500000000)
      (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial) ?_ ?_ (by omega)
    · refine ok_bind ctx
        (Qa := fun _ (p : swapT.denote) => p.1.length ≤ 2048 ∧ p.2.length ≤ 2048)
        (Bc := 2 ^ 28 + 1024 * 39000000) (Bk := 2 ^ 28) ?_ ?_ (by omega)
      · refine ok_iter_pure ctx 1024 _ _
          (fun _ _ (p : swapT.denote) => p.1.length ≤ 2048 ∧ p.2.length ≤ 2048)
          (Be := 2 ^ 28) (Bb := 39000000)
          (by norm_num) ?_ ?_ ?_
        · exact ctx.qFree_of_pure _ rfl rfl
        · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
          rcases ρ with _ | ⟨sc, _ | ⟨es, ρ0⟩⟩
          let ρi := Env.cons (t := scanT) sc (.cons (t := B 2080) es ρ0)
          have hesL : es.length ≤ 2 ^ 20 := by
            have h9 := aEnc_bytes_length ℓ Pt 2080 es
            have hb : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17 := hp.1.1.2
            omega
          have htk := fw_bytesTakeK_wide ctx 2080 2048 (by decide) (by decide) .v1 ρi trivial hesL
          have hlit := fw_bytesLit2048 ctx (Γ := scanT :: B 2080 :: Γ) ρi
          have hwv1 : exprWork ctx.W.f (.v1 : Expr AOps (scanT :: B 2080 :: Γ) (B 2080)) ρi = 0 := rfl
          refine ⟨⟨htk.1, hlit.1⟩, ?_, List.length_take_le _ _,
            by show ([] : Bytes).length ≤ 2048; decide⟩
          have htkW : exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (.bytesTakeK 2080 2048) .v1) ρi ≤
              exprWork ctx.W.f (.v1 : Expr AOps (scanT :: B 2080 :: Γ) (B 2080)) ρi + 2 ^ 27 := htk.2
          change exprWork ctx.W.f _ ρi + exprWork ctx.W.f _ ρi ≤ 2 ^ 28
          omega
        · intro j _
          refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
          rcases ρ with _ | ⟨⟨rem, acc⟩, ρ1⟩
          exact fw_swapPairsStepE ℓ w Pt C K Dh encPt encT decT lam ctx rem acc ρ1 hp.2.1 hp.2.2
      · refine ok_pureE ctx _ rfl rfl fun ρ hp _ => ?_
        rcases ρ with _ | ⟨⟨rem2, acc2⟩, _ | ⟨sc, _ | ⟨es, ρ0⟩⟩⟩
        have hacc2 : acc2.length ≤ 2048 := hp.2.2
        have hesL : es.length ≤ 2 ^ 17 := by
          have h9 := aEnc_bytes_length ℓ Pt 2080 es
          have hb : (aEnc ℓ Pt (.bytes 2080) es).length ≤ 2 ^ 17 := hp.1.1.1.2
          omega
        let ρt := Env.cons (t := swapT) (rem2, acc2)
          (.cons (t := scanT) sc (.cons (t := B 2080) es ρ0))
        let dropTailE : Expr AOps (swapT :: scanT :: B 2080 :: Γ) (B 2080) :=
          sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (.bytesDrop 2080) (.pair (.nat 2048) .v2)
        let tail32E : Expr AOps (swapT :: scanT :: B 2080 :: Γ) (B 32) :=
          sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (.bytesTakeK 2080 32) dropTailE
        have hdr := fw_bytesDropK_wide ctx 2080 (by decide)
          (.pair (.nat 2048) .v2 : Expr AOps _ (.prod .nat (B 2080))) ρt
          ⟨fits_of_lt64 ctx.hw64 (by norm_num), trivial⟩
          (by show (2048 : ℕ) ≤ 4096; norm_num) hesL
        have htk := fw_bytesTakeK_wide ctx 2080 32 (by decide) (by decide) dropTailE ρt hdr.1
          (by dsimp only [dropTailE]; rw [eval_sOpPure]
              show (es.drop 2048).length ≤ 2 ^ 20; rw [List.length_drop]; omega)
        have htailL : (tail32E.eval ρt).length ≤ 32 := by
          dsimp only [tail32E]; rw [eval_sOpPure]; exact List.length_take_le 32 _
        have hcat := fw_bytesCatK ctx 2048 32 (by decide)
          (.pair (.snd .v0) tail32E) ρt
          ⟨trivial, htk.1⟩ hacc2
          (by show (tail32E.eval ρt).length ≤ 64; omega)
        refine ⟨hcat.1, ?_, ?_⟩
        · have hw1 : exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2048) .v2) ρt = 0 := rfl
          have hdr0 : exprWork ctx.W.f dropTailE ρt ≤
              exprWork ctx.W.f (Expr.pair (O := AOps) (.nat 2048) .v2) ρt + 2 ^ 25 := hdr.2
          have htk0 : exprWork ctx.W.f tail32E ρt ≤
              exprWork ctx.W.f dropTailE ρt + 2 ^ 27 := htk.2
          have hw2 : exprWork ctx.W.f (Expr.pair (O := AOps) (.snd .v0) tail32E) ρt =
              0 + exprWork ctx.W.f tail32E ρt := rfl
          have hcat2 : exprWork ctx.W.f (t := B 2080)
              (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (.bytesCat 2048 32) (.pair (.snd .v0) tail32E)) ρt ≤
              exprWork ctx.W.f (Expr.pair (O := AOps) (.snd .v0) tail32E) ρt + 4000000 := hcat.2
          have hcatW : exprWork ctx.W.f (t := B 2080)
              (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (.bytesCat 2048 32) (.pair (.snd .v0) tail32E)) ρt ≤
              2 ^ 28 := by
            omega
          exact hcatW
        · change (aEnc ℓ Pt (.bytes 2080)
              ((sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (.bytesCat 2048 32)
                (.pair (.snd .v0) tail32E)).eval ρt)).length ≤ 2 ^ 17
          rw [eval_bytesCat_2048_32, aEnc_bytes_length]
          show 9 * (acc2 ++ tail32E.eval ρt).length + 1 ≤ 2 ^ 17
          rw [List.length_append]
          omega
    · refine ok_trivE ctx _ rfl fun ρ hp _ => ?_
      rcases ρ with _ | ⟨_, _ | ⟨es, ρ0⟩⟩
      exact hp.1.1.2

/-- Certificate for `honestExchangeFailsAtomicC`: runs in `≤ Ba + Bb + 52000000000`. -/
theorem ok_honestExchangeFailsAtomicC
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (seedE : Expr AOps Γ BV512) (randE : Expr AOps Γ BV256) {Ba Bb : ℕ}
    (hseed : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.ret seedE) (fun _ _ => True) Ba)
    (hrand : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.ret randE) (fun _ _ => True) Bb) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (honestExchangeFailsAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) seedE randE)
      (fun _ _ => True) (Ba + Bb + 52000000000) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold honestExchangeFailsAtomicC
  let seedOutT : Ty ASig := .prod (B 64) (.prod (B 1152) (B 2400))
  let enc1OutT : Ty ASig := .prod (B 960) (.prod (B 2080) BV256)
  refine ok_bind ctx
    (Qa := fun _ (v : seedOutT.denote × BitVec 256) =>
      Sat (aEnc ℓ Pt) seedOutT (capShp ℓ Pt (2 ^ 17) seedOutT) v.1)
    (Bc := (Ba + 1200000000) + Bb) (Bk := 50800000000)
    (ok_postQ ctx
      (ok_pairE ctx _ _
        (ok_op_sat ctx (.inr .kem768FromSeed) (.spqr .kem768FromSeed) (fun h => nomatch h)
          rfl rfl (2, 512) seedE (Ba := Ba) (Bq := 1200000000)
          (ok_postQ ctx hseed (fun _ (v : BitVec 512) _ _ =>
            ⟨le_rfl, by show (BitCodec.encode v).length ≤ 512; rw [encode_bitVec_length]⟩)
            le_rfl)
          (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
                ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
                spkOpDomSlope, spkOpQConst, shpEncCap, BV512]; omega)
          (fun _ _ _ _ hsat => hsat))
        hrand)
      (fun _ _ _ h => h.1) le_rfl) ?_ (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : enc1OutT.denote) =>
      Sat (aEnc ℓ Pt) enc1OutT (capShp ℓ Pt (2 ^ 17) enc1OutT) v)
    (Be := 1200000000) (Bbody := 49600000000)
    (ok_postQ ctx
      (ok_op_sat ctx (.inr .kem768Encaps1) (.spqr .kem768Encaps1) (fun h => nomatch h)
        rfl rfl (capShp ℓ Pt (2 ^ 17) (B 64), (1, 256)) _ (Ba := 0) (Bq := 1200000000)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨⟨⟨hdr, _⟩, rnd⟩, _⟩
          exact ⟨hp.2.1, ⟨le_rfl, by show (BitCodec.encode rnd).length ≤ 256; rw [encode_bitVec_length]⟩⟩)
        (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
              ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
              spkOpDomSlope, spkOpQConst, shpEncCap, capShp, B, BV256]; omega)
        (fun _ _ _ _ hsat => hsat))
      (fun _ y _ hy => by cases y <;> exact hy) le_rfl)
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 1200000000) (Bbody := 48400000000)
    (ok_notE ctx _
      (ok_op_sat ctx (.inr .kem768ValidPk) (.spqr .kem768ValidPk) (fun h => nomatch h)
        rfl rfl (capShp ℓ Pt (2 ^ 17) (B 64), capShp ℓ Pt (2 ^ 17) (B 1152)) _
        (Ba := 0) (Bq := 1200000000)
        (ok_trivE ctx _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨⟨⟨hdr, ek, _⟩, _⟩, _⟩⟩
          exact ⟨hp.1.2.1, hp.1.2.2.1⟩)
        (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
              ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
              spkOpDomSlope, spkOpQConst, shpEncCap, capShp, B]; omega)
        (fun _ y _ _ _ => by cases y <;> trivial)))
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (es' : (B (ℓ := ℓ) (Pt := Pt) 2080).denote) =>
      (aEnc ℓ Pt (.bytes 2080) es').length ≤ 2 ^ 17)
    (Bc := 0 + 45100000000) (Bk := 3000000000)
    (ok_issue1275FixEsC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam _
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨_, es, _⟩, _⟩
        exact hp.1.2.2.1.2))
    ?_ (by omega)
  refine ok_monoB ctx
    (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ ct2 => Sat (aEnc ℓ Pt) (B 128) (capShp ℓ Pt (2 ^ 17) (B 128)) ct2)
      (Be := 1200000000) (Bbody := 1200000000 + 2 ^ 20)
      (ok_postQ ctx
        (ok_op_sat ctx (.inr .kem768Encaps2) (.spqr .kem768Encaps2) (fun h => nomatch h)
          rfl rfl (capShp ℓ Pt (2 ^ 17) (B 2080), capShp ℓ Pt (2 ^ 17) (B 1152)) _
          (Ba := 0) (Bq := 1200000000)
          (ok_trivE ctx _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨es', _ | ⟨_, _ | ⟨⟨⟨_, ek, _⟩, _⟩, _⟩⟩⟩
            exact ⟨sat_capShp_of_encode_le hPt768 (B 2080) ⟨⟩ rfl es' hp.2,
              hp.1.1.1.2.2.1⟩)
          (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
                ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
                spkOpDomSlope, spkOpQConst, shpEncCap, capShp, B]; omega)
          (fun _ _ _ _ hsat => hsat))
        (fun _ y _ hy => by cases y <;> exact hy) le_rfl)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_caseOptE ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
        (Be := 1200000000) (Bbody := 2 ^ 20)
        (ok_postQ ctx
          (ok_op_sat ctx (.inr .kem768Decaps) (.spqr .kem768Decaps) (fun h => nomatch h)
            rfl rfl (capShp ℓ Pt (2 ^ 17) (B 2400),
              (capShp ℓ Pt (2 ^ 17) (B 960), capShp ℓ Pt (2 ^ 17) (B 128))) _
            (Ba := 0) (Bq := 1200000000)
            (ok_trivE ctx _ rfl fun ρ hp _ => by
              rcases ρ with _ | ⟨ct2, _ | ⟨_, _ | ⟨⟨ct1, _⟩, _ | ⟨⟨⟨_, _, dk⟩, _⟩, _⟩⟩⟩⟩
              exact ⟨hp.1.1.1.1.2.2.2, hp.1.1.1.2.1, hp.2⟩)
            (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
                  ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
                  spkOpDomSlope, spkOpQConst, shpEncCap, capShp, B]; omega)
            (fun _ _ _ _ _ => trivial))
          (fun _ y _ _ => by cases y <;> trivial) le_rfl)
        (ok_trivE ctx _ rfl fun _ _ _ => trivial)
        (ok_pureE ctx _ rfl rfl fun ρ _ hρ => by
          have hsc := fw_scalarPureOp ctx .bv256Eq rfl (.pair .v0 (.snd (.snd .v3))) ρ hρ
            ⟨trivial, trivial⟩
          have hw0 : exprWork ctx.W.f (.pair .v0 (.snd (.snd .v3)) : Expr AOps _ (.prod BV256 BV256)) ρ = 0 := rfl
          rw [hw0] at hsc
          exact ⟨hsc.1, hsc.2.trans (by norm_num), trivial⟩)))
    (by omega)

/-- Certificate for `nextKemCandAtomicC`: runs in `≤ Ba + Bb + Bc + 54000000000`. -/
theorem ok_nextKemCandAtomicC
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) {Ba Bb Bc : ℕ}
    (htr : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20) Ba)
    (hqB : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bb)
    (hrq : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rqE)
      (fun _ _ => True) Bc) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (nextKemCandAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) trE qBE rqE)
      (fun _ _ => True) (Ba + Bb + Bc + 54000000000) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold nextKemCandAtomicC
  let candInT : Ty ASig := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  refine ok_bind ctx
    (Qa := fun _ (v : (kemTrackT ℓ Pt).denote × (Bool × BitVec 512)) =>
      (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) v.1.2.2.1.2).length ≤ 2 ^ 20)
    (Bc := Ba + (Bb + Bc)) (Bk := 54000000000)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB hrq))
      (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := 54000000000)
    (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial)
    ?_
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 29) (Bbody := 53000000000)
    (ok_pureE ctx _ rfl rfl fun ρ hp hρ => by
      rcases ρ with _ | ⟨⟨t, qb, rq⟩, ρ0⟩
      set ρc := Env.cons (t := candInT) (t, (qb, rq)) ρ0
      have hv1L : ((pGet (O' := AOps) (trE_st (.fst .v0)) (.fst (.snd .v0))).eval ρc).length ≤
          2 ^ 20 := by
        cases qb
        · rw [eval_pGet_false _ _ _ rfl]
          have h9 := aEnc_bytes_length ℓ Pt 32 t.2.2.1.1
          have hb : (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 := hp.1.2.1
          change t.2.2.1.1.length ≤ 2 ^ 20; omega
        · rw [eval_pGet_true _ _ _ rfl]
          have h9 := aEnc_bytes_length ℓ Pt 32 t.2.2.1.2
          have hb : (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 := hp.1.2.2
          change t.2.2.1.2.length ≤ 2 ^ 20; omega
      have hu64 := fw_scalarPureOp ctx .u64ToNat rfl (trE_e (.fst .v0)) ρc hρ trivial
      have hek : exprFitsW w (aEnc ℓ Pt)
          (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (trE_e (.fst .v0))) ρc :=
        ⟨⟨fits_of_lt64 ctx.hw64 (by norm_num), hu64.1⟩, fits_of_lt64 ctx.hw64 (by norm_num)⟩
      have hbeq : exprFitsW w (aEnc ℓ Pt)
          (boolEqE (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (trE_e (.fst .v0))) (.fst (.snd .v0))) ρc :=
        ⟨hek, by split <;> trivial⟩
      have hhdr := fw_tagByteTestE ctx (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))) 0x3a#8
        ρc hρ (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρc) hv1L
      have hw1 : exprWork ctx.W.f (trE_e (O' := AOps) (.fst .v0)) ρc = 0 := rfl
      have hw2 : exprWork ctx.W.f (pGet (O' := AOps) (trE_st (.fst .v0)) (.fst (.snd .v0)))
          ρc = 0 := rfl
      refine ⟨⟨hbeq, hhdr.1⟩, ?_, by split <;> trivial⟩
      have hw_beq : exprWork ctx.W.f
          (boolEqE (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (trE_e (.fst .v0))) (.fst (.snd .v0))) ρc =
          exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) .u64ToNat (trE_e (.fst .v0))) ρc + 0 + max 0 0 := rfl
      change exprWork ctx.W.f
          (boolEqE (ekSideIsAE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (trE_e (.fst .v0))) (.fst (.snd .v0))) ρc +
        exprWork ctx.W.f
          (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) ρc ≤ 2 ^ 29
      rw [hw_beq]
      have hhdrW : exprWork ctx.W.f
          (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) ρc ≤
          exprWork ctx.W.f (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))) ρc + 2 ^ 28 := hhdr.2
      dsimp only [sOpPure] at hu64 ⊢
      omega)
    ?_
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  refine ok_caseSum ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Be := 0) (Bbody := 53000000000)
    (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) ?_ (by omega)
  refine ok_caseSum ctx _ _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Be := 0) (Bbody := 53000000000)
    (ok_trivE ctx _ rfl fun _ _ _ => by split <;> trivial)
    ?_
    (ok_trivE ctx _ rfl fun _ _ _ => trivial) (by omega)
  refine ok_bind ctx (Qa := fun _ _ => True)
    (Bc := 0 + 2 ^ 24 + 52000000000) (Bk := 2 ^ 24)
    (ok_honestExchangeFailsAtomicC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam .v0 _
      (Ba := 0) (Bb := 2 ^ 24)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_pureE ctx _ rfl rfl fun ρ _ _ => by
        have hr := fw_encRandBvAtomicE ctx (.snd (.snd .v2)) ρ trivial
        have hw0 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v2)) ρ = 0 := rfl
        exact ⟨hr.1, by omega, trivial⟩))
    (ok_pureE ctx _ rfl rfl fun ρ _ _ => by
      have hr := fw_encRandBvAtomicE ctx (.snd (.snd .v3)) ρ trivial
      have hw0 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v3)) ρ = 0 := rfl
      refine ⟨⟨trivial, by split; exact ⟨trivial, hr.1⟩; exact trivial⟩, ?_, trivial⟩
      dsimp only [exprWork, Expr.v0, Expr.v1]
      omega)
    (by omega)

/-- Certificate for `stepPostKemSendE`: advances `E0KemTrFit N` to `N + 1` within
`Ba + Bb + Bc + Bd + 10500000000`. -/
theorem ok_stepPostKemSendE
    {L N : ℕ} (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) (candE : Expr AOps Γ (.opt (.prod BV512 BV256)))
    {Ba Bb Bc Bd : ℕ}
    (htr : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => E0KemTrFit ℓ w Pt N t) Ba)
    (hqB : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bb)
    (hrq : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rqE)
      (fun _ _ => True) Bc)
    (hcand : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret candE)
      (fun _ _ => True) Bd) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.ret (stepPostKemSendE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) L trE qBE rqE candE))
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Ba + Bb + Bc + Bd + 10500000000) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold stepPostKemSendE eLet
  let inT : Ty ASig :=
    .prod (kemTrackT ℓ Pt) (.prod .bool (.prod BV512 (.opt (.prod BV512 BV256))))
  let braidOutT : Ty ASig :=
    .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))
  let eBraidIn : Expr AOps (inT :: Γ) (.prod (B 32) BV512) :=
    .pair (pGet (trE_st (.fst .v0)) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
  refine ok_letE ctx _ _
    (Qa := fun _ (v : inT.denote) => E0KemTrFit ℓ w Pt N v.1)
    (Ba := Ba + (Bb + (Bc + Bd))) (Bb := 10500000000)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB (ok_pairE ctx _ _ hrq hcand)))
      (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_monoB ctx
    (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ (bo : braidOutT.denote) =>
        Sat (aEnc ℓ Pt) braidOutT (capShp ℓ Pt (2 ^ 20) braidOutT) bo)
      (Be := 9000000000) (Bbody := 1500000000)
      (ok_sndE ctx _
        (ok_postQ ctx
          (ok_op_sat ctx (.inr .spqrBraidSend) (.spqr .spqrBraidSend) (fun h => nomatch h)
            rfl rfl (capShp ℓ Pt (2 ^ 20) (B 32), (2, 512)) eBraidIn (Ba := 0) (Bq := 9000000000)
            (ok_trivE ctx eBraidIn rfl fun ρ hp _ => by
              rcases ρ with _ | ⟨⟨t, qb, rq, _⟩, _⟩
              refine ⟨?_, ⟨le_rfl, by show (BitCodec.encode rq).length ≤ 512; rw [encode_bitVec_length]⟩⟩
              change Sat _ _ _ ((pGet (O' := AOps) (trE_st (.fst .v0)) (.fst (.snd .v0))).eval _)
              cases qb
              · rw [eval_pGet_false _ _ _ rfl]
                exact sat_capShp_of_encode_le hPt768 (B 32) ⟨⟩ rfl t.2.2.1.1 hp.2.2.2.1
              · rw [eval_pGet_true _ _ _ rfl]
                exact sat_capShp_of_encode_le hPt768 (B 32) ⟨⟩ rfl t.2.2.1.2 hp.2.2.2.2.1)
            (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
                  ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
                  spkOpDomSlope, spkOpQConst, shpEncCap, capShp, B, BV512]; omega)
            (fun _ _ _ _ hsat => hsat))
          (fun _ y _ hy => by rcases y with ⟨_, _ | bo⟩ <;> [exact trivial; exact hy.2]) le_rfl))
      ?_ ?_)
    (by omega)
  · refine ok_trivE ctx _ rfl fun ρ hp hρ => ?_
    rcases ρ with _ | ⟨⟨t, qb, rq, cand⟩, ρ0⟩
    obtain ⟨hvt, hsb, hb1, hb2, hsfx, hc1, hc2⟩ := hp.1.2
    have hvc : ValFitsW w (aEnc ℓ Pt) (.opt (.prod BV512 BV256)) cand := hρ.1.2.2.2
    have htrC : E0KemTrFit ℓ w Pt (N + 1)
        (t.1, (t.2.1, (t.2.2.1, (t.2.2.2.1, (t.2.2.2.2.1, cand))))) :=
      ⟨⟨hvt.1, hvt.2.1, hvt.2.2.1, hvt.2.2.2.1, hvt.2.2.2.2.1, hvc⟩,
        hsb.trans (Nat.le_succ N), hb1, hb2, hsfx,
        fun i => (hc1 i).trans (Nat.le_succ N), fun i => (hc2 i).trans (Nat.le_succ N)⟩
    exact ⟨htrC, htrC⟩
  · refine ok_pureE ctx _ rfl rfl fun ρ hp hρ => ?_
    rcases ρ with _ | ⟨⟨newV1, msgEp, ctOpt, sfx⟩, _ | ⟨⟨t, qb, rq, cand⟩, ρ0⟩⟩
    have hp_tr : E0KemTrFit ℓ w Pt N t := by
      have h := hp.1.2
      rwa [envTl_cons, envHd_cons] at h
    obtain ⟨hvt, hsb, hb1, hb2, hsfx, hc1, hc2⟩ := hp_tr
    have hbo : Sat (aEnc ℓ Pt) braidOutT (capShp ℓ Pt (2 ^ 20) braidOutT)
        (newV1, (msgEp, (ctOpt, sfx))) := by
      have h := hp.2
      rwa [envHd_cons] at h
    have hnewV1Enc : (aEnc ℓ Pt (.bytes 32) newV1).length ≤ 2 ^ 20 := hbo.1.2
    have hsfxEnc : (aEnc ℓ Pt (.bytes 64) sfx).length ≤ 2 ^ 20 := hbo.2.2.2.2
    let ρs := Env.cons (t := braidOutT) (newV1, (msgEp, (ctOpt, sfx)))
      (Env.cons (t := inT) (t, (qb, (rq, cand))) ρ0)
    have hv1QL : ((pGet (O' := AOps) (trE_st (.fst .v1)) (.fst (.snd .v1))).eval ρs).length ≤
        2 ^ 20 := by
      cases qb
      · rw [eval_pGet_false _ _ _ rfl]
        have h9 := aEnc_bytes_length ℓ Pt 32 t.2.2.1.1
        change t.2.2.1.1.length ≤ 2 ^ 20; omega
      · rw [eval_pGet_true _ _ _ rfl]
        have h9 := aEnc_bytes_length ℓ Pt 32 t.2.2.1.2
        change t.2.2.1.2.length ≤ 2 ^ 20; omega
    have hepU64 := fw_scalarPureOp ctx .u64ToNat rfl (.fst (.snd .v0)) ρs hρ trivial
    let epIdxE : Expr AOps (braidOutT :: inT :: Γ) .nat :=
      .sub (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) .u64ToNat (.fst (.snd .v0))) (.nat 1)
    have hepIdxF : exprFitsW w (aEnc ℓ Pt) epIdxE ρs :=
      ⟨hepU64.1, fits_of_lt64 ctx.hw64 (by norm_num)⟩
    let kVal : ℕ := (pGet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs
      (epIdxE.eval ρs)
    have hctrLe : kVal ≤ N := by
      dsimp only [kVal]
      cases qb
      · rw [eval_pGet_false _ _ _ rfl]; exact hc1 _
      · rw [eval_pGet_true _ _ _ rfl]; exact hc2 _
    have hctrTblF : exprFitsW w (aEnc ℓ Pt)
        (pGet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρs :=
      exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρs
    let n1E : Expr AOps (braidOutT :: inT :: Γ) .nat :=
      .add (.tget (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) epIdxE) (.nat 1)
    have hn1F : exprFitsW w (aEnc ℓ Pt) n1E ρs :=
      ⟨⟨hctrTblF, hepIdxF⟩, fits_of_lt64 ctx.hw64 (by norm_num),
        fits_of_lt64 ctx.hw64 (by show kVal + 1 < 2 ^ 64; omega)⟩
    have hctrBv := fw_scalarPureOp ctx .u32OfNat rfl n1E ρs hρ hn1F
    let sentBE : Expr AOps (braidOutT :: inT :: Γ) (.list (kemSentEntryT ℓ Pt)) :=
      .appendL (L + 1) (trE_sentB (.fst .v1))
        (.cons (.pair (.pair (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
          (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) .u32OfNat n1E)) .nil)
    have hsentBF : exprFitsW w (aEnc ℓ Pt) sentBE ρs :=
      ⟨fits_of_lt64 ctx.hw64 (by omega), trivial, ⟨⟨⟨trivial, trivial⟩, hctrBv.1⟩, trivial,
        fits_of_lt64 ctx.hw64 (by show ([] : List _).length + 1 < 2 ^ 64; norm_num)⟩⟩
    let sendCtrE : Expr AOps (braidOutT :: inT :: Γ) (.prod (.tbl .nat) (.tbl .nat)) :=
      pSet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))
        (.tset (pGet (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) epIdxE n1E)
    have hsendCtrF : exprFitsW w (aEnc ℓ Pt) sendCtrE ρs :=
      fw_pSet _ _ _ ρs trivial trivial ⟨hctrTblF, hepIdxF, hn1F⟩
    let stE : Expr AOps (braidOutT :: inT :: Γ) (.prod (B 32) (B 32)) :=
      pSet (O' := AOps) (trE_st (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)
    have hstF : exprFitsW w (aEnc ℓ Pt) stE ρs :=
      exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρs
    let c'E : Expr AOps (braidOutT :: inT :: Γ) (kemCoinsT ℓ Pt) :=
      nextKemCoinsAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (trE_c (.fst .v1)) (pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.fst (.snd (.snd .v1)))
    have hc'FW : exprFitsW w (aEnc ℓ Pt) c'E ρs ∧ exprWork ctx.W.f c'E ρs ≤ 2 ^ 30 := by
      dsimp only [c'E]
      unfold nextKemCoinsAtomicE eLet
      have hpstF : exprFitsW w (aEnc ℓ Pt)
          (pGet (O' := AOps) (trE_st (.fst .v1)) (.fst (.snd .v1))) ρs :=
        exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρs
      let tupTy : Ty ASig := .prod (kemCoinsT ℓ Pt) (.prod (B 32) BV512)
      let argC : Expr AOps (braidOutT :: inT :: Γ) tupTy :=
        .pair (trE_c (.fst .v1))
          (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
      let tupC : tupTy.denote := (t.2.1,
        ((pGet (O' := AOps) (trE_st (.fst .v1)) (.fst (.snd .v1))).eval ρs, rq))
      have harg_eq : argC.eval ρs = tupC := rfl
      have htupCV : ValFitsW w (aEnc ℓ Pt) tupTy tupC := by
        refine ⟨hvt.2.1, ?_, hρ.2.1.2.2.1⟩
        dsimp only [tupC]
        cases qb
        · rw [eval_pGet_false _ _ _ rfl]; exact hvt.2.2.1.1
        · rw [eval_pGet_true _ _ _ rfl]; exact hvt.2.2.1.2
      have hwArg : exprWork ctx.W.f argC ρs = 0 := rfl
      have hc0_eval : (Expr.fst (O := AOps) (Γ := tupTy :: braidOutT :: inT :: Γ) .v0).eval
          (Env.cons (t := tupTy) tupC ρs) = t.2.1 := rfl
      cases hc0 : t.2.1 with
      | inl u =>
        let ρc1 := Env.cons (t := .unit) u (.cons (t := tupTy) tupC ρs)
        have hρc1 : EnvFitsW w (aEnc ℓ Pt) ρc1 := ⟨trivial, htupCV, hρ⟩
        have hku := fw_tagByteTestE ctx (.fst (.snd .v1)) 0x0a#8 ρc1 hρc1 trivial hv1QL
        have hwv1 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v1)) ρc1 = 0 := rfl
        have hw_v0 : exprWork ctx.W.f (.v0 : Expr AOps (tupTy :: braidOutT :: inT :: Γ) tupTy)
            (Env.cons tupC ρs) = 0 := rfl
        have hw_v1 : exprWork ctx.W.f (.v1 : Expr AOps (.unit :: tupTy :: braidOutT :: inT :: Γ) tupTy)
            ρc1 = 0 := rfl
        refine ⟨⟨⟨trivial, hpstF, trivial⟩, ?_⟩, ?_⟩
        · rw [harg_eq]
          refine ⟨trivial, ?_⟩
          rw [hc0_eval, hc0]
          exact ⟨hku.1, by cases (isKeysUnsampledV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.fst (.snd .v1))).eval ρc1 <;> trivial⟩
        · change exprWork ctx.W.f argC ρs + exprWork ctx.W.f _ (Env.cons (argC.eval ρs) ρs) ≤ 2 ^ 30
          rw [hwArg, harg_eq]
          dsimp only [exprWork]
          rw [hc0_eval, hc0]
          dsimp only [Sum.elim, exprWork]
          have hkuW : exprWork ctx.W.f
              (isKeysUnsampledV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                (decT := decT) (lam := lam) (.fst (.snd .v1))) ρc1 ≤
              exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v1)) ρc1 + 2 ^ 28 := hku.2
          dsimp only [ρc1] at hkuW hwv1 hw_v1
          omega
      | inr s2 =>
        have hs2_eval : (.v0 : Expr AOps
              (.sum BV512 (.prod BV512 BV256) :: tupTy :: braidOutT :: inT :: Γ)
              (.sum BV512 (.prod BV512 BV256))).eval
            (Env.cons (t := .sum BV512 (.prod BV512 BV256)) s2 (Env.cons (t := tupTy) tupC ρs)) = s2 := rfl
        have hw_v0a : exprWork ctx.W.f (.v0 : Expr AOps (tupTy :: braidOutT :: inT :: Γ) tupTy)
            (Env.cons tupC ρs) = 0 := rfl
        cases s2 with
        | inl seed =>
          let ρc2 := Env.cons (t := BV512) seed
            (.cons (t := .sum BV512 (.prod BV512 BV256)) (.inl seed)
              (.cons (t := tupTy) tupC ρs))
          have hseedV : ValFitsW w (aEnc ℓ Pt) BV512 seed := by
            have hv : ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) t.2.1 := hvt.2.1
            rw [hc0] at hv; exact hv
          have hρc2 : EnvFitsW w (aEnc ℓ Pt) ρc2 := ⟨hseedV, hseedV, htupCV, hρ⟩
          have hhr := fw_tagByteTestE ctx (.fst (.snd .v2)) 0x3a#8 ρc2 hρc2 trivial hv1QL
          have her := fw_encRandBvAtomicE ctx (.snd (.snd .v2)) ρc2 trivial
          have hwv1 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v2)) ρc2 = 0 := rfl
          have hwv2 : exprWork ctx.W.f (Expr.snd (O := AOps) (.snd .v2)) ρc2 = 0 := rfl
          have hw_v0b : exprWork ctx.W.f
              (.v0 : Expr AOps (.sum BV512 (.prod BV512 BV256) :: tupTy :: braidOutT :: inT :: Γ)
                (.sum BV512 (.prod BV512 BV256)))
              (Env.cons (.inl seed) (Env.cons tupC ρs)) = 0 := rfl
          have hw_v0c : exprWork ctx.W.f
              (.v0 : Expr AOps (BV512 :: .sum BV512 (.prod BV512 BV256) :: tupTy :: braidOutT :: inT :: Γ) BV512)
              ρc2 = 0 := rfl
          refine ⟨⟨⟨trivial, hpstF, trivial⟩, ?_⟩, ?_⟩
          · rw [harg_eq]
            refine ⟨trivial, ?_⟩
            rw [hc0_eval, hc0]
            refine ⟨trivial, ?_⟩
            rw [hs2_eval]
            exact ⟨hhr.1, by
              cases (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) (.fst (.snd .v2))).eval ρc2
              · exact trivial
              · exact ⟨trivial, her.1⟩⟩
          · change exprWork ctx.W.f argC ρs + exprWork ctx.W.f _ (Env.cons (argC.eval ρs) ρs) ≤ 2 ^ 30
            rw [hwArg, harg_eq]
            dsimp only [exprWork]
            rw [hc0_eval, hc0]
            dsimp only [Sum.elim, exprWork]
            rw [hs2_eval]
            dsimp only [Sum.elim, exprWork]
            have hhrW : exprWork ctx.W.f
                (isHeaderReceivedV1E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                  (decT := decT) (lam := lam) (.fst (.snd .v2))) ρc2 ≤
                exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v2)) ρc2 + 2 ^ 28 := hhr.2
            dsimp only [ρc2] at hhrW her hwv1 hwv2 hw_v0c
            omega
        | inr sp =>
          have hw_v0b : exprWork ctx.W.f
              (.v0 : Expr AOps (.sum BV512 (.prod BV512 BV256) :: tupTy :: braidOutT :: inT :: Γ)
                (.sum BV512 (.prod BV512 BV256)))
              (Env.cons (.inr sp) (Env.cons tupC ρs)) = 0 := rfl
          have hw_v0c : exprWork ctx.W.f
              (.v0 : Expr AOps (.prod BV512 BV256 :: .sum BV512 (.prod BV512 BV256) :: tupTy :: braidOutT :: inT :: Γ)
                (.prod BV512 BV256))
              (Env.cons sp (Env.cons (.inr sp) (Env.cons tupC ρs))) = 0 := rfl
          refine ⟨⟨⟨trivial, hpstF, trivial⟩, ?_⟩, ?_⟩
          · rw [harg_eq]
            refine ⟨trivial, ?_⟩
            rw [hc0_eval, hc0]
            refine ⟨trivial, ?_⟩
            rw [hs2_eval]
            exact trivial
          · change exprWork ctx.W.f argC ρs + exprWork ctx.W.f _ (Env.cons (argC.eval ρs) ρs) ≤ 2 ^ 30
            rw [hwArg, harg_eq]
            dsimp only [exprWork]
            rw [hc0_eval, hc0]
            dsimp only [Sum.elim, exprWork]
            rw [hs2_eval]
            dsimp only [Sum.elim, exprWork]
            omega
    let trCandE : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) :=
      trMk (O' := AOps) (trE_e (.fst .v1)) (trE_c (.fst .v1)) (trE_st (.fst .v1))
        (trE_sentB (.fst .v1)) (trE_sendCtr (.fst .v1)) (.snd (.snd (.snd .v1)))
    let trFullE : Expr AOps (braidOutT :: inT :: Γ) (kemTrackT ℓ Pt) :=
      trMk (O' := AOps) (trE_e (.fst .v1)) c'E stE sentBE sendCtrE (.snd (.snd (.snd .v1)))
    have htrCandF : exprFitsW w (aEnc ℓ Pt) trCandE ρs :=
      exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρs
    have hfullF : exprFitsW w (aEnc ℓ Pt) (.pair trFullE trCandE) ρs :=
      ⟨⟨trivial, hc'FW.1, hstF, hsentBF, hsendCtrF, trivial⟩, htrCandF⟩
    have hvalOut := exprFitsW_val w (aEnc ℓ Pt) (.pair trFullE trCandE) ρs hρ hfullF
    refine ⟨hfullF, ?_, ?_, ?_⟩
    · have hw_pget1 : exprWork ctx.W.f
          (pGet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))) ρs = 0 := rfl
      have hw_pget2 : exprWork ctx.W.f (Expr.fst (O := AOps) (.snd .v0)) ρs = 0 := rfl
      have hw_pset_st : exprWork ctx.W.f stE ρs = 0 := rfl
      have hw_n1 : exprWork ctx.W.f n1E ρs =
          exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .u64ToNat (.fst (.snd .v0))) ρs := by
        change (0 + (exprWork ctx.W.f _ ρs + 0)) + 0 = _
        omega
      have hw_pset_ctr : exprWork ctx.W.f sendCtrE ρs =
          exprWork ctx.W.f epIdxE ρs + exprWork ctx.W.f n1E ρs := by
        change (0 + (0 + (0 + exprWork ctx.W.f epIdxE ρs + exprWork ctx.W.f n1E ρs))) +
          (0 + max (0 + 0) (0 + 0)) = _
        omega
      have hw_epIdx : exprWork ctx.W.f epIdxE ρs =
          exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .u64ToNat (.fst (.snd .v0))) ρs := by
        change exprWork ctx.W.f _ ρs + 0 = _
        omega
      have hw_sentB : exprWork ctx.W.f sentBE ρs =
          exprWork ctx.W.f (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .u32OfNat n1E) ρs := by
        change 0 + (((0 + 0) + exprWork ctx.W.f _ ρs) + 0) = _
        omega
      have hw_trCand : exprWork ctx.W.f trCandE ρs = 0 := rfl
      have hw_pair : exprWork ctx.W.f (.pair trFullE trCandE) ρs =
          (0 + (exprWork ctx.W.f c'E ρs + (exprWork ctx.W.f stE ρs +
            (exprWork ctx.W.f sentBE ρs + (exprWork ctx.W.f sendCtrE ρs + 0))))) +
          exprWork ctx.W.f trCandE ρs := rfl
      change exprWork ctx.W.f (.pair trFullE trCandE) ρs ≤ 1500000000
      rw [hw_pair, hw_pset_st, hw_sentB, hw_pset_ctr, hw_epIdx, hw_trCand]
      dsimp only [sOpPure] at hepU64 hctrBv hw_n1 ⊢
      omega
    · refine ⟨hvalOut.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hsbN : @LE.le ℕ _ t.2.2.2.1.length N := hsb
        change ((t.2.2.2.1 ++ [((msgEp, sfx), _)]).take (L + 1)).length ≤ N + 1
        exact (List.length_take_le' _ _).trans (by rw [List.length_append, List.length_singleton]; omega)
      · change (aEnc ℓ Pt (.bytes 32) (stE.eval ρs).1).length ≤ 2 ^ 20
        cases qb
        · rw [eval_pSet_false _ _ _ _ rfl]; exact hnewV1Enc
        · rw [eval_pSet_true _ _ _ _ rfl]; exact hb1
      · change (aEnc ℓ Pt (.bytes 32) (stE.eval ρs).2).length ≤ 2 ^ 20
        cases qb
        · rw [eval_pSet_false _ _ _ _ rfl]; exact hb2
        · rw [eval_pSet_true _ _ _ _ rfl]; exact hnewV1Enc
      · intro e he
        change e ∈ sentBE.eval ρs at he
        dsimp only [sentBE, trE_sentB, Expr.eval, Expr.v0, Expr.v1, Env.get, ρs] at he
        rcases List.mem_append.mp (List.mem_of_mem_take he) with he0 | he1
        · exact hsfx e he0
        · rw [List.mem_singleton] at he1
          subst he1
          exact hsfxEnc
      · intro i
        change (sendCtrE.eval ρs).1 i ≤ N + 1
        cases qb
        · rw [eval_pSet_false _ _ _ _ rfl]
          change (if i = epIdxE.eval ρs then n1E.eval ρs
            else (pGet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs i) ≤ N + 1
          split
          · show kVal + 1 ≤ N + 1
            omega
          · rw [eval_pGet_false _ _ _ rfl]; exact (hc1 i).trans (Nat.le_succ N)
        · rw [eval_pSet_true _ _ _ _ rfl]
          exact (hc1 i).trans (Nat.le_succ N)
      · intro i
        change (sendCtrE.eval ρs).2 i ≤ N + 1
        cases qb
        · rw [eval_pSet_false _ _ _ _ rfl]
          exact (hc2 i).trans (Nat.le_succ N)
        · rw [eval_pSet_true _ _ _ _ rfl]
          change (if i = epIdxE.eval ρs then n1E.eval ρs
            else (pGet (O' := AOps) (trE_sendCtr (.fst .v1)) (.fst (.snd .v1))).eval ρs i) ≤ N + 1
          split
          · show kVal + 1 ≤ N + 1
            omega
          · rw [eval_pGet_true _ _ _ rfl]; exact (hc2 i).trans (Nat.le_succ N)
    · refine ⟨hvalOut.2, hsb.trans (Nat.le_succ N), hb1, hb2, hsfx,
        fun i => (hc1 i).trans (Nat.le_succ N), fun i => (hc2 i).trans (Nat.le_succ N)⟩

/-- **Shared KemFail braid-tracker send step certificate** (discharges `#26`'s `E0KemSendStepSpec`
and `#25`'s tracker send step): from `E0KemTrFit N` (`L < 2^40`, `N < 2^40`), both returned tracker
states `(trFull, trCandOnly)` satisfy `E0KemTrFit (N + 1)` within `Bt + Bq + Br + 2 ^ 36`. -/
theorem ok_stepKemFailSendAtomicC
    (L N : ℕ) {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) (qBE : Expr AOps Γ .bool)
    (rqE : Expr AOps Γ BV512) {Bt Bq Br : ℕ}
    (hL : L < 2 ^ 40) (hN : N < 2 ^ 40)
    (htr : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hqB : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bq)
    (hrq : CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rqE)
      (fun _ _ => True) Br) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) L trE qBE rqE)
      (fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
        E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
      (Bt + Bq + Br + 2 ^ 36) := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  unfold stepKemFailSendAtomicC
  refine ok_bind ctx
    (Qa := fun _ (v : (kemTrackT ℓ Pt).denote × (Bool × BitVec 512)) =>
      E0KemTrFit ℓ w Pt N v.1)
    (Bc := Bt + (Bq + Br)) (Bk := 2 ^ 36)
    (ok_postQ ctx (ok_pairE ctx _ _ htr (ok_pairE ctx _ _ hqB hrq))
      (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (_ : Option (BitVec 512 × BitVec 256)) => True)
    (Bc := 0 + 0 + 0 + 54000000000) (Bk := 0 + 0 + 0 + 0 + 10500000000)
    (ok_nextKemCandAtomicC ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (Ba := 0) (Bb := 0) (Bc := 0)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨t, _⟩, _⟩
        exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial))
    (ok_stepPostKemSendE ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hL hN
      (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0
      (Ba := 0) (Bb := 0) (Bc := 0) (Bd := 0)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨t, _⟩, _⟩⟩
        exact hp.1.2)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial)
      (ok_trivE ctx _ rfl fun _ _ _ => trivial))
    (by omega)

end KemCerts

end Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem
