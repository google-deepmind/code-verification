/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMulti* appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported signatures
import Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase

/-!
# Zero-Heartbeat `MultiFsSrcBoundsSharp` Bounds for `OuterDF` Stage-2 Multi-FS Programs

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Consolidates the 5 `TightAdviceOuterDFFs{Engine,Paper,Shifted,BucketT,BucketF}` modules into one
compact module with **zero heartbeat overrides** by decomposing each program into per-metric
and per-branch `auto_ast` sub-lemmas.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (CostedReduction Expr Ty)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astCompQF astExprM astExprQF
  macroLenSpec opWSpec tightLenSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine (MultiFsSrcBoundsSharp
  ckaCoinBranchDFRed_multiFsSharp)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (ckaOpL ckaOpW ckaQOp ckaTOpL
  ckaTOpL_le_ckaOpL6 ckaVarC compLoopCtrlNodes compLoopCtrlNodes_eq_ast compOpW_eq_ast
  compQWeight_eq_ast compSQWeight_eq_ast compSmallCtrlNodes compSmallCtrlNodes_eq_ast
  compVarOpQ_eq_ast qfCompLen qfCompLen_eq_ast)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compSQWeight compVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (routerQLenCapSharpVal
  routerQOpWCap)

open Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase (flatVarOpQSpec varOpQSpec_eq_flat)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF

/-! ## §1. Polymorphic Zero-HB Sub-Lemmas & `MultiFsSrcBoundsSharp` Generator -/

section PolyMultiFs

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "PO" =>
  CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "PI" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK

local notation "PolyDFRed" =>
  CostedReduction PO PI
    (CryptoGames.SM.specDF (CryptoGames.SM.Construction.PartyState Γ T RSt SS RS) M CCoins
      (Header T × E))
    (CryptoGames.PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
    Ty.unit Ty.unit Ty.bool Ty.bool

/-! ### Shared Hoisted Sub-Computations (`vRecvC`, `vSendC`, `fsRecv`, Engine Arms) -/

set_option maxRecDepth 4096 in
private theorem fsMulti_vRecv_qf (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s c rec_) ≤
      60984 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
        astExprQF (fun o => !ckaQOp o) spT spM c + astExprQF (fun o => !ckaQOp o) spT spM rec_ := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_vSend_qf (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s m pair r) ≤
      93072 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
        astExprQF (fun o => !ckaQOp o) spT spM m + astExprQF (fun o => !ckaQOp o) spT spM pair +
        astExprQF (fun o => !ckaQOp o) spT spM r := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_vRecv_opW (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := opWSpec (O := PO) PI ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s c rec_) ≤
      61500 + astExprM sp h + astExprM sp ctx + astExprM sp p +
        astExprM sp s + astExprM sp c + astExprM sp rec_ := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_vSend_opW (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let sp := opWSpec (O := PO) PI ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s m pair r) ≤
      68500 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
        astExprM sp m + astExprM sp pair + astExprM sp r := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_vRecv_varC (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s c rec_) ≤
      567 + astExprM sp h + astExprM sp ctx + astExprM sp p +
        astExprM sp s + astExprM sp c + astExprM sp rec_ := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_vSend_varC (L B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) (la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) h ctx p s m pair r) ≤
      750 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
        astExprM sp m + astExprM sp pair + astExprM sp r := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_fsRecv_qf (L B : ℕ) (la : Bool) (Δcka : ℕ)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (t : Expr PO Γ' _) (v : Expr PO Γ' _) (hdr : Expr PO Γ' _)
    (e : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B la Δcka h ctx p t v hdr e rec_) ≤
      35396 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM t +
        astExprQF (fun o => !ckaQOp o) spT spM v + astExprQF (fun o => !ckaQOp o) spT spM hdr +
        astExprQF (fun o => !ckaQOp o) spT spM e + astExprQF (fun o => !ckaQOp o) spT spM rec_ := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_fsRecv_opW (L B : ℕ) (la : Bool) (Δcka : ℕ)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (t : Expr PO Γ' _) (v : Expr PO Γ' _) (hdr : Expr PO Γ' _)
    (e : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := opWSpec (O := PO) PI ckaOpW
    astCompM sp
      (CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B la Δcka h ctx p t v hdr e rec_) ≤
      61200 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp t +
        astExprM sp v + astExprM sp hdr + astExprM sp e + astExprM sp rec_ := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_fsRecv_varC (L B : ℕ) (la : Bool) (Δcka : ℕ)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (t : Expr PO Γ' _) (v : Expr PO Γ' _) (hdr : Expr PO Γ' _)
    (e : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Construction.fsMultiDFBucketPaperFsRecvC L B la Δcka h ctx p t v hdr e rec_) ≤
      329 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp t +
        astExprM sp v + astExprM sp hdr + astExprM sp e + astExprM sp rec_ := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vSend_qf (L B Δcka Δbucket qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la)
        h ctx p s m pair r) ≤
      100445 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
        astExprQF (fun o => !ckaQOp o) spT spM m + astExprQF (fun o => !ckaQOp o) spT spM pair +
        astExprQF (fun o => !ckaQOp o) spT spM r := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vSend_opW (L B Δcka Δbucket qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let sp := opWSpec (O := PO) PI ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la)
        h ctx p s m pair r) ≤
      68500 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
        astExprM sp m + astExprM sp pair + astExprM sp r := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vSend_varC (L B Δcka Δbucket qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (m : Expr PO Γ' _) (pair : Expr PO Γ' _) (r : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vSendC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la)
        h ctx p s m pair r) ≤
      898 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
        astExprM sp m + astExprM sp pair + astExprM sp r := by
  intro sp; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vRecv_true_qf (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep true tL par la)
        h ctx p s c rec_) ≤
      42800 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
        astExprQF (fun o => !ckaQOp o) spT spM c + astExprQF (fun o => !ckaQOp o) spT spM rec_ := by
  intro spT spM; have hFr := bucket_fsRecv_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hFr; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vRecv_false_qf (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep false tL par la)
        h ctx p s c rec_) ≤
      68081 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
        astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
        astExprQF (fun o => !ckaQOp o) spT spM c + astExprQF (fun o => !ckaQOp o) spT spM rec_ := by
  intro spT spM; have hFr := bucket_fsRecv_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hFr; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vRecv_opW (L B Δcka Δbucket qep : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := opWSpec (O := PO) PI ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la)
        h ctx p s c rec_) ≤
      61200 + astExprM sp h + astExprM sp ctx + astExprM sp p +
        astExprM sp s + astExprM sp c + astExprM sp rec_ := by
  intro sp; have hFr := bucket_fsRecv_opW (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hFr; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vRecv_true_varC (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep true tL par la)
        h ctx p s c rec_) ≤
      429 + astExprM sp h + astExprM sp ctx + astExprM sp p +
        astExprM sp s + astExprM sp c + astExprM sp rec_ := by
  intro sp; have hFr := bucket_fsRecv_varC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hFr; auto_ast

set_option maxRecDepth 4096 in
private theorem bucket_vRecv_false_varC (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool)
    {Γ' : List _} (h : Expr PO Γ' _) (ctx : Expr PO Γ' _) (p : Expr PO Γ' _)
    (s : Expr PO Γ' _) (c : Expr PO Γ' _) (rec_ : Expr PO Γ' _) :
    let sp := flatVarOpQSpec (O := PO) PI ckaVarC (fun _ => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (CryptoGames.SM.Construction.hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep false tL par la)
        h ctx p s c rec_) ≤
      594 + astExprM sp h + astExprM sp ctx + astExprM sp p +
        astExprM sp s + astExprM sp c + astExprM sp rec_ := by
  intro sp; have hFr := bucket_fsRecv_varC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hFr; auto_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_deliver_qf (L B Δcka maxSkip : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃t1 t2 u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L maxSkip
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: t1 :: t2 :: .prod _ u :: Γ') (.fst .v3) .v0) ≤ 90000 := by
  intro spT spM; have hVr := fsMulti_vRecv_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
  dsimp only at hVr; have _ := ckaTOpL_le_ckaOpL6; auto_ast

/-- Emit 9 polymorphic per-metric `auto_ast` lemmas. -/
local macro "mk_df_multi_poly" nm:ident params:bracketedBinder* " => "
    prog:term "," lIf:num "," lH:num "," w:num "," ql:num "," qw:num "," v:num ","
    sc:num "," sq:num "," lc:num : command => do
  let nQfIf := Lean.mkIdent (nm.getId.appendAfter "_qfIf")
  let nQfH := Lean.mkIdent (nm.getId.appendAfter "_qfH")
  let nOp := Lean.mkIdent (nm.getId.appendAfter "_opW")
  let nQl := Lean.mkIdent (nm.getId.appendAfter "_qLen")
  let nQw := Lean.mkIdent (nm.getId.appendAfter "_qOpW")
  let nVr := Lean.mkIdent (nm.getId.appendAfter "_varC")
  let nSc := Lean.mkIdent (nm.getId.appendAfter "_sc")
  let nSq := Lean.mkIdent (nm.getId.appendAfter "_sq")
  let nLc := Lean.mkIdent (nm.getId.appendAfter "_lc")
  let mkInst (f : Lean.Term) : Lean.MacroM Lean.Term :=
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK))
  let tVrQf ← mkInst (← `(fsMulti_vRecv_qf))
  let tVsQf ← mkInst (← `(fsMulti_vSend_qf))
  let tDelQf ← mkInst (← `(fsMulti_deliver_qf))
  let tBVsQf ← mkInst (← `(bucket_vSend_qf))
  let tBVrTQf ← mkInst (← `(bucket_vRecv_true_qf))
  let tBVrFQf ← mkInst (← `(bucket_vRecv_false_qf))
  let tVrOp ← mkInst (← `(fsMulti_vRecv_opW))
  let tVsOp ← mkInst (← `(fsMulti_vSend_opW))
  let tBVsOp ← mkInst (← `(bucket_vSend_opW))
  let tBVrOp ← mkInst (← `(bucket_vRecv_opW))
  let tVrVc ← mkInst (← `(fsMulti_vRecv_varC))
  let tVsVc ← mkInst (← `(fsMulti_vSend_varC))
  let tBVsVc ← mkInst (← `(bucket_vSend_varC))
  let tBVrTVc ← mkInst (← `(bucket_vRecv_true_varC))
  let tBVrFVc ← mkInst (← `(bucket_vRecv_false_varC))
  let c1a ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfIf $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
            R₀.finish ≤ $lIf := by
      intro R₀; simp only [qfCompLen_eq_ast]; have _ := ckaTOpL_le_ckaOpL6; auto_ast)
  let c1b ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfH $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
          R₀.handle ≤ $lH := by
      intro R₀
      have hVr := $tVrQf
      have hVs := $tVsQf
      have hDel := $tDelQf
      have hBVs := $tBVsQf
      have hBVrT := $tBVrTQf
      have hBVrF := $tBVrFQf
      dsimp only at hVr hVs hDel hBVs hBVrT hBVrF
      simp only [qfCompLen_eq_ast]; have _ := ckaTOpL_le_ckaOpL6; auto_ast)
  let c2 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nOp $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ $w := by
      intro R₀
      have hVr := $tVrOp
      have hVs := $tVsOp
      have hBVs := $tBVsOp
      have hBVr := $tBVrOp
      dsimp only at hVr hVs hBVs hBVr
      simp only [compOpW_eq_ast]; auto_ast)
  let c3 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQl $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
          compQWeight routerQLenCapSharpVal R₀.finish ≤ $ql := by
      intro R₀; simp only [compQWeight_eq_ast]; auto_ast)
  let c4 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQw $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
          compQWeight routerQOpWCap R₀.finish ≤ $qw := by
      intro R₀; simp only [compQWeight_eq_ast]; auto_ast)
  let c5 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nVr $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        (compVarCount R₀.init + compOpW ckaVarC R₀.init +
            compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
          (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
            compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
          (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
            compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ $v := by
      intro R₀
      have hVr := $tVrVc
      have hVs := $tVsVc
      have hBVs := $tBVsVc
      have hBVrT := $tBVrTVc
      have hBVrF := $tBVrFVc
      dsimp only at hVr hVs hBVs hBVrT hBVrF
      simp only [compVarOpQ_eq_ast, varOpQSpec_eq_flat]; auto_ast)
  let c6 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSc $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
          compSmallCtrlNodes R₀.finish ≤ $sc := by
      intro R₀; simp only [compSmallCtrlNodes_eq_ast]; auto_ast)
  let c7 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSq $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ $sq := by
      intro R₀; simp only [compSQWeight_eq_ast]; auto_ast)
  let c8 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nLc $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle +
          compLoopCtrlNodes R₀.finish ≤ $lc := by
      intro R₀; simp only [compLoopCtrlNodes_eq_ast]; auto_ast)
  return ⟨Lean.mkNullNode #[c1a.raw, c1b.raw, c2.raw, c3.raw, c4.raw, c5.raw, c6.raw, c7.raw, c8.raw]⟩

mk_df_multi_poly redFSAuthDFPaperMultiProg_multiFsSharp_poly
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t,
    51100, 598900, 325000, 1215000, 4680000, 8400, 660, 50, 1

mk_df_multi_poly redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp_poly
    (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) =>
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      L B Δcka qep maxSkip l tStar authH la,
    51100, 613900, 325000, 1215000, 4680000, 8700, 660, 50, 1

mk_df_multi_poly redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip true la tL par,
    57000, 372000, 253800, 1012000, 3720000, 5680, 500, 33, 1

mk_df_multi_poly redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip false la tL par,
    57000, 452000, 253800, 1012000, 3720000, 6230, 540, 36, 1

end PolyMultiFs

/-! ## §2. Exported `MultiFsSrcBoundsSharp` Instantiations -/

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem add3_le_of_if_h {a b c m n k : Nat} (h1 : a + c ≤ m) (h2 : b ≤ n) (h3 : m + n ≤ k) :
    a + b + c ≤ k := by omega

local macro "mk_df_multi_inst" nm:ident poly:ident params:bracketedBinder* " | " args:ident* " => "
    prog:term "," b0:term "," lSum:num "," w:num "," ql:num "," qw:num "," v:num ","
    sc:num "," sq:num "," lc:num : command => do
  let nQfIf := Lean.mkIdent (poly.getId.appendAfter "_qfIf")
  let nQfH := Lean.mkIdent (poly.getId.appendAfter "_qfH")
  let nOp := Lean.mkIdent (poly.getId.appendAfter "_opW")
  let nQl := Lean.mkIdent (poly.getId.appendAfter "_qLen")
  let nQw := Lean.mkIdent (poly.getId.appendAfter "_qOpW")
  let nVr := Lean.mkIdent (poly.getId.appendAfter "_varC")
  let nSc := Lean.mkIdent (poly.getId.appendAfter "_sc")
  let nSq := Lean.mkIdent (poly.getId.appendAfter "_sq")
  let nLc := Lean.mkIdent (poly.getId.appendAfter "_lc")
  `(command|
    theorem $nm $params:bracketedBinder* :
        MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) $b0 $lSum $w $ql $qw $v $sc $sq $lc ($prog) :=
      ⟨add3_le_of_if_h ($nQfIf $args*) ($nQfH $args*) (by omega),
        $nOp $args*, $nQl $args*, $nQw $args*, $nVr $args*, $nSc $args*, $nSq $args*, $nLc $args*⟩)

mk_df_multi_inst redFSAuthDFPaperMultiProg_multiFsSharp redFSAuthDFPaperMultiProg_multiFsSharp_poly
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) |
    L B Δcka qep maxSkip la tL t =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t,
    B, 650000, 325000, 1215000, 4680000, 8400, 660, 50, 1

mk_df_multi_inst redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp_poly
    (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) |
    L B Δcka qep maxSkip l tStar authH la =>
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      L B Δcka qep maxSkip l tStar authH la,
    B, 665000, 325000, 1215000, 4680000, 8700, 660, 50, 1

mk_df_multi_inst redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip true la tL par,
    B, 429000, 253800, 1012000, 3720000, 5680, 500, 33, 1

mk_df_multi_inst redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip false la tL par,
    B, 509000, 253800, 1012000, 3720000, 6230, 540, 36, 1

/-- Concrete `MultiFsSrcBoundsSharp` for the coin-branched `B_fs_u` shallow program. -/
theorem redFSAuthDFPaperMultiBucketCoin_multiFsSharp [Zero Pt] (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B 938900 507600 2024000 7440000 11930 1060 71 2
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT defaultIdOf lam B
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip true la tL par)
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip false la tL par)) :=
  ckaCoinBranchDFRed_multiFsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) B _ _
    (redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)
    (redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF
