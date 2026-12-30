/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import redPRNGAuthBucketHybridProg / redFSAuthMultiBucketProg appear in exported signatures
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs  -- proof-setup: allow-public-import redPRNGAuthDFPaperBucketSplitProgGen appears in exported signature
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import shifted DF shallow programs appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA  -- proof-setup: allow-public-import redCKAAuthDFPaperBucketProgGen appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import challSimDF'PaperProg appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.RedCKA  -- proof-setup: allow-public-import redCKA* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import redFSPrivUni* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import redPRNGPriv* appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.Theorem1  -- proof-setup: allow-public-import challSimProg / privRedBProg appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds  -- proof-setup: allow-public-import dummyPrngDFShallowProg appears in exported signature
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported signature
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import compOpW / RedOps appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import defaultIdOf / elimDynRed / pureOpLiftFig8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMultiDFAtomicExt appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes / cka* / sm* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import compQWeight / compSQWeight / compVarCount appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import MultiFsSrcBounds / routerQ*Cap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import cWeight appears in exported signatures
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Unified Shallow Reduction AST Bounds & Multi-FS Core (`DynSpkRegimeEngine`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Consolidates single-session `Fig8`/`OuterDF` `cWeight` bounds, `XS` challenge-simulator bounds,
`MultiFsSrcBoundsSharp`, sharp DF router transfer, and `redFSAuthMultiBucketProg_srcBounds`
with **zero heartbeat overrides**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty bits fsaeadHeaderIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompQF astExprM
  astExprQF macroLenSpec opWSpec tightLenSpec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf elimDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (compileFsMultiDFAtomicExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (ckaOpL ckaOpW ckaQOp ckaSampL
  ckaTOpL ckaTOpL_le_ckaOpL6 ckaVarC compLitW_eq_ast compLoopCtrlNodes compLoopCtrlNodes_eq_ast
  compLoopCtrlNodes_renameM compOpW_eq_ast compQWeight_eq_ast compSmallCtrlNodes
  compSmallCtrlNodes_eq_ast compSmallCtrlNodes_renameM compVarOpQ_eq_ast exprQFree qfCompLen
  qfCompLen_eq_ast qfCompLen_renameM qfExprLen smDFQueryL smMOpL smOpW smQOp smQueryL smSampL
  smTOpL)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_renameM liftCompLen
  sessOpLenTight sessOpWTight tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compQWeight_renameM
  compSQWeight compVarCount compVarCount_renameM exprVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds
  elimDynRed_compileFsMultiDFAtomicExt_sharp_core routerQLenCap routerQLenCapSharpVal routerQOpWCap)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)

open Computational.Proofs.WordRAM.Session.DynSpkFlatCostBase (cWeight_eq_flat flatCWeightSpec
  flatVarOpQSpec varOpQSpec_eq_flat)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine

private def ckaOpCWFlat : CryptoGames.CKA.CKAOp → Nat
  | .ckaInitA => 520800 | .ckaInitB => 17360 | .ckaSend => 1128400 | .ckaReceive => 564200
  | .prngInit => 8680 | .prngUp => 607600 | .fsInitSender => 43400 | .fsInitReceiver => 65100
  | .fsSend => 4152000 | .fsReceive _ => 9174000 | .eqT => 260400 | .eqI => 260400
  | .eqM => 868500 | .eqE => 564500 | .lamI => 260400 | .defaultE => 227500

private def ckaSampCWFlat : CKASamp → Nat | .i => 99820 | _ => 45570

private theorem ckaOpCWFlat_eq : ∀ o, 434 * ckaOpL o + ckaOpW o = ckaOpCWFlat o := by
  intro o; cases o <;> dsimp only [ckaOpL, ckaOpW, ckaOpCWFlat]
private theorem ckaSampCWFlat_eq : ∀ s, 434 * ckaSampL s = ckaSampCWFlat s := by
  intro s; cases s <;> dsimp only [ckaSampL, ckaSampCWFlat]
private theorem ckaQ1150_eq : 434 * 1150 = 499100 := rfl

/-! ## §1. Shallow `cWeight` Bounds for Single-Session `Fig8` / `OuterDF` Reductions -/

section ShallowCW

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cw" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cw" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local macro "with_cka_ops" fn:ident "[" args:term,* "]" : term =>
  `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) $args*)

local macro "have_cw_e" h:ident "[" i:term "," cs:term "," cq:term "]" : tactic =>
  `(tactic| have _ := $h (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (I' := $i) (cSFlat := $cs) (cQFlat := $cq))

local macro "have_cw_e_ck" h:ident : tactic =>
  `(tactic| have _ := $h (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE))

local macro "have_cw" h:ident "[" args:term,* "]" : tactic =>
  `(tactic| have _ := $h (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) $args*)

private theorem optNatLit_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃Γ'⦄ (o : Option ℕ) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.optNatLit (O' := OO_cw) (Γ' := Γ') o) ≤ 13888 := by
  cases o <;> auto_ast

private theorem cEpMgmtE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (Δ qep : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p bad : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cEpMgmtE Δ qep s p bad) ≤
    4420000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) bad := by
  auto_ast

private theorem cRecordE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L Δ : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) (st' : ReductionDsl.Expr OO_cw Γ' vpT)
    (r : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cRecTy (KC := KC) (Γ := Γ)
      (CCoins := CCoins) (T := T) (I := I) (KR := KR) (RSt := RSt) (K := K) (SS := SS)
      (RS := RS) (M := M) (E := E)))
    (isChall : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cRecordE L Δ s p st' r isChall) ≤
    5000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) st' +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) r +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) isChall := by
  auto_ast

private theorem cInTransitE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool)
    (c : ReductionDsl.Expr OO_cw Γ' (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cInTransitE L s p c) ≤
    4000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) c := by
  auto_ast

private theorem cAcceptE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) (st' : ReductionDsl.Expr OO_cw Γ' vpT)
    (pos : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.posTy)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cAcceptE L s p st' pos) ≤
    5530000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) st' +
      2 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) pos := by
  auto_ast

private theorem cMustBeCorrectE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L maxSkip : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool)
    (r : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cRecTy (KC := KC) (Γ := Γ)
      (CCoins := CCoins) (T := T) (I := I) (KR := KR) (RSt := RSt) (K := K) (SS := SS)
      (RS := RS) (M := M) (E := E))) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cMustBeCorrectE L maxSkip s p r) ≤
    4000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) r := by
  auto_ast

private theorem cTrivialE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L Δ : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (pos : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.posTy)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cTrivialE L Δ s pos) ≤
    4000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) pos := by
  auto_ast

private theorem cAfterCorrE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cAfterCorrE L s p) ≤
    46750000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  auto_ast

private theorem cAfterCorrShiftedE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L l : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cAfterCorrShiftedE L l s p) ≤
    52050000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  auto_ast

private theorem cAuthOKE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L Δ : ℕ) (tLStar : ReductionDsl.Expr OO_cw Γ' (.opt .nat))
    (tStar : ReductionDsl.Expr OO_cw Γ' .nat)
    (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cAuthOKE L Δ tLStar tStar s) ≤
    5000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) tLStar +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) tStar +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s := by
  auto_ast

private theorem cCorrAllowedE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cCorrAllowedE L s p) ≤
    3000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  auto_ast

private theorem cCorrAllowedPaperE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cCorrAllowedPaperE L s p) ≤
    2000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  auto_ast

private theorem leakDoomE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L : ℕ) (π : CryptoGames.SM.Engine.Policy)
    (g g' : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.leakDoomE L π g g') ≤
    3000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) g +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) g' := by
  have_cw_e_ck optNatLit_flatCW_le
  auto_ast

private theorem corrDoomE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (π : CryptoGames.SM.Engine.Policy)
    (g : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (p : ReductionDsl.Expr OO_cw Γ' .bool) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.corrDoomE π g p) ≤
    2000000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) g +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  have_cw_e_ck optNatLit_flatCW_le
  rcases π with ⟨_ | _, tL, tS⟩ <;> auto_ast

private theorem cTrivialB1E_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT : Ty S_cw⦄ ⦃Γ'⦄
    (L tStar : ℕ) (s : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.cGsTy vpT))
    (pos : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.posTy)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.cTrivialB1E L tStar s pos) ≤
    5500000 + 5 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      3 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) pos := by
  have_cw_e cTrivialE_flatCW_le [I', cSFlat, cQFlat]
  auto_ast

private theorem authOutE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT hsT : Ty S_cw⦄ ⦃Γ'⦄
    (L Δ : ℕ) (π : CryptoGames.SM.Engine.Policy)
    (es : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.esTy vpT hsT)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.authOutE L Δ π es) ≤
    5500000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es := by
  have_cw_e_ck optNatLit_flatCW_le
  have_cw_e cAuthOKE_flatCW_le [I', cSFlat, cQFlat]
  auto_ast

private theorem privValidE_flatCW_le
    ⦃ι : Type⦄ ⦃TSpec : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_cw TSpec⦄
    ⦃cSFlat : I'.smp.Samp → Nat⦄ ⦃cQFlat : I'.Tag → Nat⦄ ⦃vpT hsT : Ty S_cw⦄ ⦃Γ'⦄
    (L Δ : ℕ) (π : CryptoGames.SM.Engine.Policy)
    (es : ReductionDsl.Expr OO_cw Γ' (CryptoGames.SM.Engine.esTy vpT hsT)) :
    astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.privValidE L Δ π es) ≤
    3500000 + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es := by
  have_cw_e_ck optNatLit_flatCW_le
  auto_ast

private structure HooksBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cw (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (sp : AstCostSpec S_cw OO_cw I')
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (bSS bSR bFS bFR bCm bRv : ℕ) : Prop where
  startSend : ∀ {Γ'} h ctx p t γ r c,
    astExprM sp h ≤ 20000 → astExprM sp ctx ≤ 30000 → astExprM sp p ≤ 40000 →
    astExprM sp t ≤ 130000 → astExprM sp γ ≤ 100000 → astExprM sp r ≤ 70000 →
    astExprM sp c ≤ 60000 →
    astCompM sp (hk.startSend (Γ' := Γ') h ctx p t γ r c) ≤ bSS
  startRecv : ∀ {Γ'} h ctx p t γ r Tn,
    astExprM sp h ≤ 20000 → astExprM sp ctx ≤ 30000 → astExprM sp p ≤ 40000 →
    astExprM sp t ≤ 80000 → astExprM sp γ ≤ 100000 → astExprM sp r ≤ 70000 →
    astExprM sp Tn ≤ 10000 →
    astCompM sp (hk.startRecv (Γ' := Γ') h ctx p t γ r Tn) ≤ bSR
  fsSend : ∀ {Γ'} h ctx p t v hdr m pair,
    astExprM sp h ≤ 20000 → astExprM sp ctx ≤ 30000 → astExprM sp p ≤ 40000 →
    astExprM sp t ≤ 70000 → astExprM sp v ≤ 10000 → astExprM sp hdr ≤ 160000 →
    astExprM sp m ≤ 60000 → astExprM sp pair ≤ 70000 →
    astCompM sp (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair) ≤ bFS
  fsRecv : ∀ {Γ'} h ctx p t v hdr ct rec_,
    astExprM sp h ≤ 20000 → astExprM sp ctx ≤ 30000 → astExprM sp p ≤ 40000 →
    astExprM sp t ≤ 80000 → astExprM sp v ≤ 10000 → astExprM sp hdr ≤ 70000 →
    astExprM sp ct ≤ 70000 → astExprM sp rec_ ≤ 70000 →
    astCompM sp (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_) ≤ bFR
  commit : ∀ {Γ'} h s p old new_,
    astExprM sp h ≤ 30000 → astExprM sp s ≤ 30000 → astExprM sp p ≤ 40000 →
    astExprM sp old ≤ 50000 → astExprM sp new_ ≤ 50000 →
    astCompM sp (hk.commit (Γ' := Γ') h s p old new_) ≤ bCm
  reveal : ∀ {Γ'} h s p st,
    astExprM sp h ≤ 30000 → astExprM sp s ≤ 30000 → astExprM sp p ≤ 30000 →
    astExprM sp st ≤ 130000 →
    astCompM sp (hk.reveal (Γ' := Γ') h s p st) ≤ bRv

private structure CfgBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cw TSpec} (sp : AstCostSpec S_cw OO_cw I')
    (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw) (bInj bChOk bChMsg : ℕ) : Prop where
  injectFull : ∀ {Γ'} t, astExprM sp t ≤ 60000 → astExprM sp (cfg.injectFullE (Γ' := Γ') t) ≤ bInj
  challOK : ∀ {Γ'} t, astExprM sp t ≤ 160000 → astExprM sp (cfg.challOKE (Γ' := Γ') t) ≤ bChOk
  challMsg : ∀ {Γ'} t b m0 m1,
    astExprM sp t ≤ 160000 → astExprM sp b ≤ 50000 →
    astExprM sp m0 ≤ 50000 → astExprM sp m1 ≤ 60000 →
    astExprM sp (cfg.challMsgE (Γ' := Γ') t b m0 m1) ≤ bChMsg

private theorem vSendStep1C_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ h ctx p s r :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.vSendStep1C hk (Γ' := Γ') h ctx p s r) ≤
    1010000 + bSS + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) h +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) ctx +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) r := by
  unfold CryptoGames.SM.Engine.vSendStep1C
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.startSend _ _ _ _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast)
        (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) ?_
  auto_ast

private theorem vSendC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ h ctx p s m pair r :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.vSendC hk (Γ' := Γ') h ctx p s m pair r) ≤
    3000000 + bSS + bFS + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) h +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) ctx +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) m +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) pair +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) r := by
  have _ := vSendStep1C_flatCW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) hk hHk
  unfold CryptoGames.SM.Engine.vSendC
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.fsSend _ _ _ _ _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
        (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) _) ?_
  auto_ast

private theorem vRecvStep1C_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ h ctx p s c :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.vRecvStep1C hk (Γ' := Γ') h ctx p s c) ≤
    1270000 + bSR + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) h +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) ctx +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) c := by
  unfold CryptoGames.SM.Engine.vRecvStep1C
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.startRecv _ _ _ _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast)
        (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) _) ?_
  auto_ast

private theorem vRecvC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ h ctx p s c rec_ :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.vRecvC hk (Γ' := Γ') h ctx p s c rec_) ≤
    3500000 + bSR + bFR + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) h +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) ctx +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) c +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) rec_ := by
  have_cw vRecvStep1C_flatCW_le [hk, hHk]
  unfold CryptoGames.SM.Engine.vRecvC
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_left
        (hHk.fsRecv _ _ _ _ _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
          (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) _) _) _) ?_
  auto_ast

private theorem commitEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT) (L : ℕ)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ es s p old new_ pos :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.commitEC hk L (Γ' := Γ') es s p old new_ pos) ≤
    7220000 + bCm + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) s +
      2 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) old +
      2 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) new_ +
      2 * astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) pos := by
  have_cw_e cAcceptE_flatCW_le [I', cSFlat, cQFlat]
  unfold CryptoGames.SM.Engine.commitEC
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (hHk.commit _ _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast)
      (by auto_ast) (by auto_ast)) _) _) _) ?_
  auto_ast

private theorem transmitEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep : ℕ) (π : CryptoGames.SM.Engine.Policy) {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.transmitEC hk L Δ qep π (Γ' := Γ') es arg) ≤
    16900000 + bSS + bFS + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  have_cw_e cEpMgmtE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e leakDoomE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cRecordE_flatCW_le [I', cSFlat, cQFlat]
  have_cw vSendC_flatCW_le [hk, hHk]
  auto_ast

private theorem challEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw) (π : CryptoGames.SM.Engine.Policy)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.challEC hk L Δ qep cfg π (Γ' := Γ') es arg) ≤
    17400000 + bSS + bFS + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  rcases cfg with ⟨dw, ifE, chOk, chMsg⟩
  have_cw_e cEpMgmtE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e leakDoomE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cRecordE_flatCW_le [I', cSFlat, cQFlat]
  have_cw vSendC_flatCW_le [hk, hHk]
  let VT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let argT : Ty S_cw := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let tB1 : Ty S_cw := .prod (CryptoGames.SM.Engine.esTy VT hsT) argT
  let tS1 : Ty S_cw := CryptoGames.SM.Engine.cGsTy VT
  let tOpt : Ty S_cw := .prod VT (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)
  let tVS : Ty S_cw := .prod (.opt tOpt) hsT
  have h1 := hCfg.challOK (Γ' := tS1 :: tB1 :: Γ')
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1))) (by auto_ast)
  have h2 := hCfg.challMsg (Γ' := tS1 :: tB1 :: Γ')
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v0) (.fst (.snd .v1)))
    (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v1)))
    (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  have h3 := hCfg.challMsg (Γ' := tOpt :: tVS :: tS1 :: tB1 :: Γ')
    (CryptoGames.SM.pGet (CryptoGames.SM.Engine.cGsEpoch .v2) (.fst (.snd .v3)))
    (CryptoGames.SM.Engine.cGsB (CryptoGames.SM.Engine.esG (.fst .v3)))
    (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
    (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)
  dsimp only at h1 h2 h3
  auto_ast

private theorem deliverEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L maxSkip : ℕ)
    {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃cfg : CryptoGames.SM.Engine.ConfigEC OO_cw⦄ ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.deliverEC hk L maxSkip cfg (Γ' := Γ') es arg) ≤
    28110000 + bSR + bFR + bCm +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  have_cw_e cInTransitE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cMustBeCorrectE_flatCW_le [I', cSFlat, cQFlat]
  have_cw vRecvC_flatCW_le [hk, hHk]
  have_cw commitEC_flatCW_le [hk, L, hHk]
  auto_ast

private theorem injectEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.injectEC hk L Δ qep cfg (Γ' := Γ') es arg) ≤
    22670000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  rcases cfg with ⟨dw, ifE, chOk, chMsg⟩
  have_cw_e cInTransitE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cTrivialE_flatCW_le [I', cSFlat, cQFlat]
  have_cw vRecvC_flatCW_le [hk, hHk]
  have_cw commitEC_flatCW_le [hk, L, hHk]
  let VT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let tB1 : Ty S_cw := .prod (CryptoGames.SM.Engine.esTy VT hsT)
    (.prod .bool (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))
  let tTup : Ty S_cw := .prod VT (.prod .nat (.prod .nat (.base .msg)))
  let tRes : Ty S_cw := .prod (.opt (.opt tTup)) hsT
  have h1 := hCfg.injectFull (Γ' := tTup :: .opt tTup :: tRes :: tB1 :: Γ') (.fst (.snd .v0)) (by auto_ast)
  dsimp only at h1
  auto_ast

private theorem injectECB1_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L qep tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.injectECB1 hk L qep tStar cfg (Γ' := Γ') es arg) ≤
    24490000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  rcases cfg with ⟨dw, ifE, chOk, chMsg⟩
  have_cw_e cInTransitE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cTrivialB1E_flatCW_le [I', cSFlat, cQFlat]
  have_cw vRecvC_flatCW_le [hk, hHk]
  have_cw commitEC_flatCW_le [hk, L, hHk]
  let VT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let tB1 : Ty S_cw := .prod (CryptoGames.SM.Engine.esTy VT hsT)
    (.prod .bool (CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))
  let tTup : Ty S_cw := .prod VT (.prod .nat (.prod .nat (.base .msg)))
  let tRes : Ty S_cw := .prod (.opt (.opt tTup)) hsT
  have h1 := hCfg.injectFull (Γ' := tTup :: .opt tTup :: tRes :: tB1 :: Γ') (.fst (.snd .v0)) (by auto_ast)
  dsimp only at h1
  auto_ast

private theorem injectECGen_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.injectECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) ≤
    24490000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  cases b1
  · exact Nat.le_trans (injectEC_flatCW_le hk L Δ qep cfg hHk hCfg es arg) (by omega)
  · exact injectECB1_flatCW_le hk L qep tStar cfg hHk hCfg es arg

private theorem corrEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L : ℕ) (π : CryptoGames.SM.Engine.Policy) {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ es p :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.corrEC hk L π (Γ' := Γ') es p) ≤
    102250000 + bRv + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  have_cw_e cCorrAllowedE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cAfterCorrE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e leakDoomE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e corrDoomE_flatCW_le [I', cSFlat, cQFlat]
  unfold CryptoGames.SM.Engine.corrEC
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.reveal _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) ?_
  auto_ast

private theorem corrECPaper_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L : ℕ) (π : CryptoGames.SM.Engine.Policy) {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ es p :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.corrECPaper hk L π (Γ' := Γ') es p) ≤
    101250000 + bRv + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  have_cw_e cCorrAllowedPaperE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cAfterCorrE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e leakDoomE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e corrDoomE_flatCW_le [I', cSFlat, cQFlat]
  unfold CryptoGames.SM.Engine.corrECPaper
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.reveal _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) ?_
  auto_ast

private theorem corrECShiftedPaper_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L l : ℕ) (π : CryptoGames.SM.Engine.Policy) {bSS bSR bFS bFR bCm bRv : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    ⦃Γ'⦄ es p :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.corrECShiftedPaper hk L l π (Γ' := Γ') es p) ≤
    120000000 + bRv + astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) p := by
  have_cw_e cCorrAllowedPaperE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cAfterCorrShiftedE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e leakDoomE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e corrDoomE_flatCW_le [I', cSFlat, cQFlat]
  unfold CryptoGames.SM.Engine.corrECShiftedPaper
  dsimp only [astCompM]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left
      (hHk.reveal _ _ _ _ (by auto_ast) (by auto_ast) (by auto_ast) (by auto_ast)) _) _) _) _) _) ?_
  auto_ast

private theorem deliverForgeEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.deliverForgeEC hk L Δ qep cfg (Γ' := Γ') es arg) ≤
    27540000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  rcases cfg with ⟨dw, ifE, chOk, chMsg⟩
  have_cw_e cInTransitE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cTrivialE_flatCW_le [I', cSFlat, cQFlat]
  have_cw vRecvC_flatCW_le [hk, hHk]
  have_cw commitEC_flatCW_le [hk, L, hHk]
  let VT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT : Ty S_cw := CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let tB1 : Ty S_cw := .prod (CryptoGames.SM.Engine.esTy VT hsT) (.prod .bool (.prod hdrCtT hdrCtT))
  let tRec : Ty S_cw := CryptoGames.SM.Engine.cRecTy (KC := KC) (Γ := Γ) (CCoins := CCoins)
    (T := T) (I := I) (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
  let tTup : Ty S_cw := .prod VT (.prod .nat (.prod .nat (.base .msg)))
  let tRes : Ty S_cw := .prod (.opt (.opt tTup)) hsT
  have h1 := hCfg.injectFull (Γ' := tTup :: .opt tTup :: tRes :: tRec :: tB1 :: Γ') (.fst (.snd .v0)) (by auto_ast)
  dsimp only at h1
  auto_ast

private theorem deliverForgeECB1_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L qep tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.deliverForgeECB1 hk L qep tStar cfg (Γ' := Γ') es arg) ≤
    29350000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  rcases cfg with ⟨dw, ifE, chOk, chMsg⟩
  have_cw_e cInTransitE_flatCW_le [I', cSFlat, cQFlat]
  have_cw_e cTrivialB1E_flatCW_le [I', cSFlat, cQFlat]
  have_cw vRecvC_flatCW_le [hk, hHk]
  have_cw commitEC_flatCW_le [hk, L, hHk]
  let VT := @CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT : Ty S_cw := CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let tB1 : Ty S_cw := .prod (CryptoGames.SM.Engine.esTy VT hsT) (.prod .bool (.prod hdrCtT hdrCtT))
  let tRec : Ty S_cw := CryptoGames.SM.Engine.cRecTy (KC := KC) (Γ := Γ) (CCoins := CCoins)
    (T := T) (I := I) (KR := KR) (RSt := RSt) (K := K) (SS := SS) (RS := RS) (M := M) (E := E)
  let tTup : Ty S_cw := .prod VT (.prod .nat (.prod .nat (.base .msg)))
  let tRes : Ty S_cw := .prod (.opt (.opt tTup)) hsT
  have h1 := hCfg.injectFull (Γ' := tTup :: .opt tTup :: tRes :: tRec :: tB1 :: Γ') (.fst (.snd .v0)) (by auto_ast)
  dsimp only at h1
  auto_ast

private theorem deliverForgeECGen_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃Γ'⦄ es arg :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.deliverForgeECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) ≤
    29350000 + bSR + bFR + bCm + bInj +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) arg := by
  cases b1
  · exact Nat.le_trans (deliverForgeEC_flatCW_le hk L Δ qep cfg hHk hCfg es arg) (by omega)
  · exact deliverForgeECB1_flatCW_le hk L qep tStar cfg hHk hCfg es arg

private theorem implEC_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃π : CryptoGames.SM.Engine.Policy⦄ ⦃Γ'⦄ es q :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.implEC hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) ≤
    188000000 + 2 * bSS + 2 * bFS + 2 * bSR + 2 * bFR + 2 * bCm + bRv + bInj + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) q := by
  have_cw transmitEC_flatCW_le [hk, L, Δ, qep, π, hHk]
  have_cw challEC_flatCW_le [hk, L, Δ, qep, cfg, π, hHk, hCfg]
  have_cw deliverEC_flatCW_le [hk, L, maxSkip, hHk]
  have_cw injectEC_flatCW_le [hk, L, Δ, qep, cfg, hHk, hCfg]
  have_cw corrEC_flatCW_le [hk, L, π, hHk]
  auto_ast

private theorem implECPaper_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃π : CryptoGames.SM.Engine.Policy⦄ ⦃Γ'⦄ es q :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.implECPaper hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) ≤
    187000000 + 2 * bSS + 2 * bFS + 2 * bSR + 2 * bFR + 2 * bCm + bRv + bInj + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) q := by
  have_cw transmitEC_flatCW_le [hk, L, Δ, qep, π, hHk]
  have_cw challEC_flatCW_le [hk, L, Δ, qep, cfg, π, hHk, hCfg]
  have_cw deliverEC_flatCW_le [hk, L, maxSkip, hHk]
  have_cw injectEC_flatCW_le [hk, L, Δ, qep, cfg, hHk, hCfg]
  have_cw corrECPaper_flatCW_le [hk, L, π, hHk]
  auto_ast

private theorem implECDFPaper_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃π : CryptoGames.SM.Engine.Policy⦄ ⦃Γ'⦄ es q :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.implECDFPaper hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) ≤
    215000000 + 2 * bSS + 2 * bFS + 3 * bSR + 3 * bFR + 3 * bCm + bRv + 2 * bInj + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) q := by
  have_cw implECPaper_flatCW_le [hk, L, Δ, qep, maxSkip, cfg, hHk, hCfg]
  have_cw deliverForgeEC_flatCW_le [hk, L, Δ, qep, cfg, hHk, hCfg]
  auto_ast

private theorem implECShiftedPaperGen_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃π : CryptoGames.SM.Engine.Policy⦄ ⦃Γ'⦄ es q :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.implECShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π (Γ' := Γ') es q) ≤
    210000000 + 2 * bSS + 2 * bFS + 2 * bSR + 2 * bFR + 2 * bCm + bRv + bInj + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) q := by
  have_cw transmitEC_flatCW_le [hk, L, Δ, qep, π, hHk]
  have_cw challEC_flatCW_le [hk, L, Δ, qep, cfg, π, hHk, hCfg]
  have_cw deliverEC_flatCW_le [hk, L, maxSkip, hHk]
  have_cw injectECGen_flatCW_le [b1, hk, L, Δ, qep, tStar, cfg, hHk, hCfg]
  have_cw corrECShiftedPaper_flatCW_le [hk, L, l, π, hHk]
  auto_ast

private theorem implECDFShiftedPaperGen_flatCW_le
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw (unifSpec + TSpec)}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} {γvT svT ssvT rsvT hsT : Ty S_cw}
    (b1 : Bool) (hk : CryptoGames.SM.Engine.HooksC OO_cw I' γvT svT ssvT rsvT hsT)
    (L l Δ qep maxSkip tStar : ℕ) (cfg : CryptoGames.SM.Engine.ConfigEC OO_cw)
    {bSS bSR bFS bFR bCm bRv bInj bChOk bChMsg : ℕ}
    (hHk : HooksBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) hk bSS bSR bFS bFR bCm bRv)
    (hCfg : CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) cfg bInj bChOk bChMsg)
    ⦃π : CryptoGames.SM.Engine.Policy⦄ ⦃Γ'⦄ es q :
    astCompM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π (Γ' := Γ') es q) ≤
    240000000 + 2 * bSS + 2 * bFS + 3 * bSR + 3 * bFR + 3 * bCm + bRv + 2 * bInj + bChOk + 2 * bChMsg +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) es +
      astExprM (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat) q := by
  have_cw implECShiftedPaperGen_flatCW_le [b1, hk, L, l, Δ, qep, maxSkip, tStar, cfg, hHk, hCfg]
  have_cw deliverForgeECGen_flatCW_le [b1, hk, L, Δ, qep, tStar, cfg, hHk, hCfg]
  auto_ast

private theorem modeCfgEC_flatCW
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw TSpec}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} (mo : CryptoGames.SM.Construction.Mode) :
    CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (CryptoGames.SM.Engine.modeCfgEC OO_cw mo) 80000 180000 330000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ' t ht; cases mo.auth <;> auto_ast
  · intro Γ' t ht; cases mo.auth <;> auto_ast
  · intro Γ' t b m0 m1 ht hb hm0 hm1; auto_ast

private theorem bucketAuthCfgEC_flatCW
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw TSpec}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat} (Δcka : ℕ) (tL : Option ℕ) :
    CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (with_cka_ops CryptoGames.SM.Construction.bucketAuthCfgEC [Δcka, tL]) 350000 10000 330000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ' t ht; have_cw_e_ck optNatLit_flatCW_le; auto_ast
  · intro Γ' t ht; auto_ast
  · intro Γ' t b m0 m1 ht hb hm0 hm1; auto_ast

private theorem bucketParPaperAuthCfgEC_flatCW
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S_cw TSpec}
    {cSFlat : I'.smp.Samp → Nat} {cQFlat : I'.Tag → Nat}
    (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    CfgBound (flatCWeightSpec I' ckaOpCWFlat cSFlat cQFlat)
      (with_cka_ops CryptoGames.SM.Construction.bucketParPaperAuthCfgEC [Δbucket, tL, par]) 500000 10000 330000 := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ' t ht; have_cw_e_ck optNatLit_flatCW_le; auto_ast
  · intro Γ' t ht; auto_ast
  · intro Γ' t b m0 m1 ht hb hm0 hm1; auto_ast

local macro "with_cka_all" fn:ident "[" args:term,* "]" : term =>
  `($fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*)

private theorem hooksCKAC_flatCW (B Δcka : ℕ) (mo : CryptoGames.SM.Construction.Mode) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksCKAC [B, Δcka, mo])
      20000000 15000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksCKAUC_flatCW (B Δcka : ℕ) (tL : Option ℕ) (i : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksCKAUC [B, Δcka, ⟨false, tL, i⟩])
      25000000 20000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksCKAShiftedC_flatCW (B l tStar : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksCKAShiftedC [B, l, tStar])
      25000000 20000000 10000000 15000000 5000000 10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksPRNGC_flatCW (B : ℕ) (mo : CryptoGames.SM.Construction.Mode) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksPRNGC [B, mo])
      20000000 15000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksFSC_uni_flatCW (L B Δcka t : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksFSC [L, B, Δcka, ⟨false, none, t⟩, 0])
      40000000 40000000 22000000 25000000 10000000 25000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t0 γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t0 γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t0 v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t0 v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksCKABucketC_flatCW (B Δcka : ℕ) (tL : Option ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksCKABucketC [B, Δcka, tL])
      20000000 15000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksCKABucketParPaperC_flatCW (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksCKABucketParPaperC [B, Δcka, Δbucket, tL, par])
      20000000 15000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksPRNGBucketAuthForgedHdrC_flatCW (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthForgedHdrC
        [L, B, Δcka, qep, tL, t])
      25000000 20000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t0 γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t0 γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t0 v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t0 v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksPRNGBucketAuthMainC_flatCW (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksPRNGBucketAuthMainC
        [L, B, Δcka, qep, tL, t])
      25000000 20000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t0 γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t0 γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t0 v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t0 v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

private theorem hooksPRNGBucketSplitPaperC_flatCW (L B Δbucket qep : ℕ) (tL : Option ℕ)
    (par gMain : Bool) (t0 : ℕ) :
    HooksBound (flatCWeightSpec _ ckaOpCWFlat ckaSampCWFlat (fun _ => 499100))
      (with_cka_all CryptoGames.SM.Construction.hooksPRNGBucketSplitPaperC
        [L, B, Δbucket, qep, tL, par, gMain, t0])
      25000000 20000000 10000000 15000000 5000000 10000000 := by
  have_cw_e_ck optNatLit_flatCW_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ' h ctx p t γ r c hh hctx hp ht hγ hr hc; auto_ast
  · intro Γ' h ctx p t γ r Tn hh hctx hp ht hγ hr hTn; auto_ast
  · intro Γ' h ctx p t v hdr m pair hh hctx hp ht hv hhdr hm hpair; auto_ast
  · intro Γ' h ctx p t v hdr ct rec_ hh hctx hp ht hv hhdr hct hrec; auto_ast
  · intro Γ' h s p old new_ hh hs hp hold hnew; auto_ast
  · intro Γ' h s p st hh hs hp hst; auto_ast

local macro "mk_shallow_cw_by" nm:ident params:bracketedBinder* " => "
    cap:num "," fn:ident " | " args:ident* " ; " pre:tactic : command =>
  `(command|
    set_option maxRecDepth 4096 in
    theorem $nm $params:bracketedBinder* :
        let P := $fn (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
          (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
          (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
          (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
          (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*
        cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
          cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ $cap := by
      intro P
      rw [cWeight_eq_flat P.init ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
          ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq),
        cWeight_eq_flat P.handle ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
          ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq),
        cWeight_eq_flat P.finish ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
          ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq)]
      dsimp only [P]; have_cw_e_ck optNatLit_flatCW_le; $pre; auto_ast)

local macro "have_cw_all" h:ident "[" args:term,* "]" : tactic =>
  `(tactic| have _ := $h (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) $args*)

mk_shallow_cw_by redCKAAuthBucketProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) =>
  320000000, CryptoGames.SM.Construction.redCKAAuthBucketProg | L B Δcka qep maxSkip tL ;
    (have hHk := with_cka_all hooksCKABucketC_flatCW [B, Δcka, tL]
     have_cw vSendC_flatCW_le [_, hHk]
     have_cw deliverEC_flatCW_le [_, L, maxSkip, hHk]
     have_cw injectEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk, with_cka_ops bucketAuthCfgEC_flatCW [Δcka, tL]]
     have_cw_e_ck cEpMgmtE_flatCW_le
     have_cw_e_ck cRecordE_flatCW_le
     have_cw_e_ck cAfterCorrE_flatCW_le
     have_cw_e_ck cAuthOKE_flatCW_le
     have_cw_e_ck cCorrAllowedE_flatCW_le)

mk_shallow_cw_by redPRNGAuthBucketHybridProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ)
    (t : ℕ) =>
  630000000,
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg |
  L B Δcka qep maxSkip tL t ;
    (have hHk1 := with_cka_all hooksPRNGBucketAuthForgedHdrC_flatCW [L, B, Δcka, qep, tL, t]
     have hHk2 := with_cka_all hooksPRNGBucketAuthMainC_flatCW [L, B, Δcka, qep, tL, t]
     have_cw vSendC_flatCW_le [_, hHk1]
     have_cw deliverEC_flatCW_le [_, L, maxSkip, hHk1]
     have_cw injectEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk1, with_cka_ops bucketAuthCfgEC_flatCW [Δcka, tL]]
     have_cw vSendC_flatCW_le [_, hHk2]
     have_cw deliverEC_flatCW_le [_, L, maxSkip, hHk2]
     have_cw injectEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk2, with_cka_ops bucketAuthCfgEC_flatCW [Δcka, tL]]
     have_cw_e_ck cEpMgmtE_flatCW_le
     have_cw_e_ck cRecordE_flatCW_le
     have_cw_e_ck cAfterCorrE_flatCW_le
     have_cw_e_ck cAuthOKE_flatCW_le
     have_cw_e_ck cCorrAllowedE_flatCW_le)

mk_shallow_cw_by redCKAPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  370000000, CryptoGames.SM.Construction.redCKAPrivProg | L B Δcka qep maxSkip tL t ;
    (have hHk := with_cka_all hooksCKAC_flatCW [B, Δcka, ⟨false, tL, t⟩]
     have_cw implEC_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨false, tL, t⟩]]
     have_cw_e_ck privValidE_flatCW_le)

mk_shallow_cw_by redCKAPrivUProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i : ℕ) =>
  370000000, CryptoGames.SM.Construction.redCKAPrivUProg | L B Δcka qep maxSkip tL i ;
    (have hHk := with_cka_all hooksCKAUC_flatCW [B, Δcka, tL, i]
     have_cw implEC_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨false, tL, i⟩]]
     have_cw_e_ck privValidE_flatCW_le)

mk_shallow_cw_by redPRNGPrivProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  350000000, CryptoGames.SM.Construction.redPRNGPrivProg | L B Δcka qep maxSkip tL t ;
    (have hHk := with_cka_all hooksPRNGC_flatCW [B, ⟨false, tL, t⟩]
     have_cw implEC_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨false, tL, t⟩]]
     have_cw_e_ck privValidE_flatCW_le)

mk_shallow_cw_by redFSPrivUniProg_cw_le (L B Δcka qep maxSkip t : ℕ) =>
  610000000, CryptoGames.SM.Construction.redFSPrivUniProg | L B Δcka qep maxSkip t ;
    (have hHk := with_cka_all hooksFSC_uni_flatCW [L, B, Δcka, t]
     have_cw implEC_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨false, none, t⟩]])

mk_shallow_cw_by redFSPrivUniCoinProg_cw_le (L B Δcka qep maxSkip t : ℕ) =>
  610000000, CryptoGames.SM.Construction.redFSPrivUniCoinProg | L B Δcka qep maxSkip t ;
    (have hHk := with_cka_all hooksFSC_uni_flatCW [L, B, Δcka, t]
     have_cw implEC_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨false, none, t⟩]])

mk_shallow_cw_by redCKAAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  445000000, CryptoGames.SM.Construction.redCKAAuthDFPaperProg | L B Δcka qep maxSkip tL t ;
    (have hHk := with_cka_all hooksCKAC_flatCW [B, Δcka, ⟨true, tL, t⟩]
     have_cw implECDFPaper_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨true, tL, t⟩]]
     have_cw_e_ck authOutE_flatCW_le)

mk_shallow_cw_by redCKAAuthDFShiftedPaperGenProg_cw_le (L B Δcka qep maxSkip l tStarH tStar : ℕ) =>
  515000000, CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperGenProg |
  L B Δcka qep maxSkip l tStarH tStar ;
    (have hHk := with_cka_all hooksCKAShiftedC_flatCW [B, l, tStarH]
     have_cw implECDFShiftedPaperGen_flatCW_le [decide (Δcka = 0), _, L, l, 2 + Δcka, qep, maxSkip, tStar, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨true, some (l - 1), tStar⟩]]
     have_cw_e_ck authOutE_flatCW_le)

mk_shallow_cw_by redPRNGAuthDFPaperProg_cw_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) =>
  415000000, CryptoGames.SM.Construction.redPRNGAuthDFPaperProg | L B Δcka qep maxSkip tL t ;
    (have hHk := with_cka_all hooksPRNGC_flatCW [B, ⟨true, tL, t⟩]
     have_cw implECDFPaper_flatCW_le [_, L, 2 + Δcka, qep, maxSkip, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨true, tL, t⟩]]
     have_cw_e_ck authOutE_flatCW_le)

mk_shallow_cw_by redPRNGAuthDFShiftedPaperGenProg_cw_le
    (L B Δcka qep maxSkip l tStar : ℕ) (authH : Bool) =>
  455000000, CryptoGames.SM.Construction.redPRNGAuthDFShiftedPaperGenProg |
  L B Δcka qep maxSkip l tStar authH ;
    (have hHk := with_cka_all hooksPRNGC_flatCW [B, ⟨authH, some (l - 1), tStar⟩]
     have_cw implECDFShiftedPaperGen_flatCW_le [!authH, _, L, l, 2 + Δcka, qep, maxSkip, tStar, _, hHk, with_cka_ops modeCfgEC_flatCW [⟨true, some (l - 1), tStar⟩]]
     have_cw_e_ck authOutE_flatCW_le)

mk_shallow_cw_by redCKAAuthDFPaperBucketProgGen_cw_le
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) =>
  360000000, CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProgGen |
  L B Δcka Δbucket qep maxSkip tL par ;
    (have hHk := with_cka_all hooksCKABucketParPaperC_flatCW [B, Δcka, Δbucket, tL, par]
     have_cw vSendC_flatCW_le [_, hHk]
     have_cw deliverEC_flatCW_le [_, L, maxSkip, hHk]
     have_cw injectEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk, with_cka_ops bucketParPaperAuthCfgEC_flatCW [Δbucket, tL, par]]
     have_cw deliverForgeEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk, with_cka_ops bucketParPaperAuthCfgEC_flatCW [Δbucket, tL, par]]
     have_cw_e_ck cEpMgmtE_flatCW_le
     have_cw_e_ck cRecordE_flatCW_le
     have_cw_e_ck cAfterCorrE_flatCW_le
     have_cw_e_ck cAuthOKE_flatCW_le
     have_cw_e_ck cCorrAllowedPaperE_flatCW_le)

mk_shallow_cw_by redPRNGAuthDFPaperBucketSplitProgGen_cw_le
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ) =>
  470000000, CryptoGames.SM.Construction.redPRNGAuthDFPaperBucketSplitProgGen |
  L B Δcka Δbucket qep maxSkip tL par gMain t0 ;
    (have hHk := with_cka_all hooksPRNGBucketSplitPaperC_flatCW [L, B, Δbucket, qep, tL, par, gMain, t0]
     have_cw vSendC_flatCW_le [_, hHk]
     have_cw deliverEC_flatCW_le [_, L, maxSkip, hHk]
     have_cw injectEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk, with_cka_ops bucketParPaperAuthCfgEC_flatCW [Δbucket, tL, par]]
     have_cw deliverForgeEC_flatCW_le [_, L, 2 + Δcka, qep, _, hHk, with_cka_ops bucketParPaperAuthCfgEC_flatCW [Δbucket, tL, par]]
     have_cw_e_ck cEpMgmtE_flatCW_le
     have_cw_e_ck cRecordE_flatCW_le
     have_cw_e_ck cAfterCorrE_flatCW_le
     have_cw_e_ck cAuthOKE_flatCW_le
     have_cw_e_ck cCorrAllowedPaperE_flatCW_le)

end ShallowCW

theorem dummyPrngDFShallowProg_cw_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    let P := Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.dummyPrngDFShallowProg
      (Pt := Pt) Dh encPt C ℓ encT idOf lam
    cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.init +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.handle +
      cWeight ckaOpL ckaOpW ckaSampL (fun _ => 1150) P.finish ≤ 600000 := by
  intro P
  rw [cWeight_eq_flat P.init ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
      ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq),
    cWeight_eq_flat P.handle ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
      ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq),
    cWeight_eq_flat P.finish ckaOpL ckaOpW ckaSampL (fun _ => 1150) ckaOpCWFlat ckaSampCWFlat (fun _ => 499100)
      ckaOpCWFlat_eq ckaSampCWFlat_eq (fun _ => ckaQ1150_eq)]
  dsimp only [P]; auto_ast

/-! ## §2. Tight `XS` Bounds for Challenge Simulators -/

private theorem smTOpL_le_smMOpL6 (o : CryptoGames.SM.SMOp) : smTOpL o ≤ smMOpL o + 6 := by
  cases o <;> dsimp only [smTOpL, smMOpL] <;> omega

section SmSimBounds

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "S_sm" => CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C
local notation "OO_sm" =>
  CryptoGames.SM.smOps init send receive eqMsg eqCt blank injOK stOK φ

private theorem mEpMgmtE_sm_qf
    ⦃ι : Type⦄ ⦃T : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_sm T⦄
    ⦃sW : I'.smp.Samp → ℕ⦄ ⦃qW : I'.Tag → ℕ⦄ ⦃Γ'⦄ (Δ qep : ℕ) s p bad :
    let spT := tightLenSpec (O := OO_sm) I' smTOpL (fun x => sW x + 6) (fun g => qW g + 6)
    let spM := macroLenSpec (O := OO_sm) I' (fun o => smMOpL o + 6) (fun x => sW x + 6) (fun g => qW g + 6)
    astExprQF (fun o => !smQOp o) spT spM
      (CryptoGames.SM.mEpMgmtE (O' := OO_sm) (Γ := Γ') Δ qep s p bad) ≤
    8500 + astExprQF (fun o => !smQOp o) spT spM s + astExprQF (fun o => !smQOp o) spT spM p +
      astExprQF (fun o => !smQOp o) spT spM bad := by
  intro spT spM; have _ := smTOpL_le_smMOpL6; auto_ast

private theorem mRecordE_sm_qf
    ⦃ι : Type⦄ ⦃T : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_sm T⦄
    ⦃sW : I'.smp.Samp → ℕ⦄ ⦃qW : I'.Tag → ℕ⦄ ⦃Γ'⦄ (Δ : ℕ) s p r isCh :
    let spT := tightLenSpec (O := OO_sm) I' smTOpL (fun x => sW x + 6) (fun g => qW g + 6)
    let spM := macroLenSpec (O := OO_sm) I' (fun o => smMOpL o + 6) (fun x => sW x + 6) (fun g => qW g + 6)
    astExprQF (fun o => !smQOp o) spT spM
      (CryptoGames.SM.mRecordE (O' := OO_sm) (Γ := Γ') Δ s p r isCh) ≤
    7000 + astExprQF (fun o => !smQOp o) spT spM s + astExprQF (fun o => !smQOp o) spT spM p +
      astExprQF (fun o => !smQOp o) spT spM r + astExprQF (fun o => !smQOp o) spT spM isCh := by
  intro spT spM; have _ := smTOpL_le_smMOpL6; auto_ast

private theorem mAcceptE_sm_qf
    ⦃ι : Type⦄ ⦃T : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_sm T⦄
    ⦃sW : I'.smp.Samp → ℕ⦄ ⦃qW : I'.Tag → ℕ⦄ ⦃Γ'⦄ (K : ℕ) s p pos :
    let spT := tightLenSpec (O := OO_sm) I' smTOpL (fun x => sW x + 6) (fun g => qW g + 6)
    let spM := macroLenSpec (O := OO_sm) I' (fun o => smMOpL o + 6) (fun x => sW x + 6) (fun g => qW g + 6)
    astExprQF (fun o => !smQOp o) spT spM
      (CryptoGames.SM.mAcceptE (O' := OO_sm) (Γ := Γ') K s p pos) ≤
    8500 + astExprQF (fun o => !smQOp o) spT spM s + astExprQF (fun o => !smQOp o) spT spM p +
      2 * astExprQF (fun o => !smQOp o) spT spM pos := by
  intro spT spM; have _ := smTOpL_le_smMOpL6; auto_ast

private theorem mAfterCorrE_sm_qf
    ⦃ι : Type⦄ ⦃T : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_sm T⦄
    ⦃sW : I'.smp.Samp → ℕ⦄ ⦃qW : I'.Tag → ℕ⦄ ⦃Γ'⦄ (K : ℕ) s p :
    let spT := tightLenSpec (O := OO_sm) I' smTOpL (fun x => sW x + 6) (fun g => qW g + 6)
    let spM := macroLenSpec (O := OO_sm) I' (fun o => smMOpL o + 6) (fun x => sW x + 6) (fun g => qW g + 6)
    astExprQF (fun o => !smQOp o) spT spM
      (CryptoGames.SM.mAfterCorrE (O' := OO_sm) (Γ := Γ') K s p) ≤
    39700 + astExprQF (fun o => !smQOp o) spT spM s + astExprQF (fun o => !smQOp o) spT spM p := by
  intro spT spM; have _ := smTOpL_le_smMOpL6; auto_ast

private theorem mInTransitE_sm_qf
    ⦃ι : Type⦄ ⦃T : OracleSpec.{0, 0} ι⦄ ⦃I' : Iface S_sm T⦄
    ⦃sW : I'.smp.Samp → ℕ⦄ ⦃qW : I'.Tag → ℕ⦄ ⦃Γ'⦄ (K : ℕ) s qp c :
    let spT := tightLenSpec (O := OO_sm) I' smTOpL (fun x => sW x + 6) (fun g => qW g + 6)
    let spM := macroLenSpec (O := OO_sm) I' (fun o => smMOpL o + 6) (fun x => sW x + 6) (fun g => qW g + 6)
    astExprQF (fun o => !smQOp o) spT spM
      (CryptoGames.SM.mInTransitE (init := init) (send := send) (receive := receive)
        (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
        (φ := φ) (Γ := Γ') K s qp c) ≤
    8500 + astExprQF (fun o => !smQOp o) spT spM s + astExprQF (fun o => !smQOp o) spT spM qp +
      astExprQF (fun o => !smQOp o) spT spM c := by
  intro spT spM; have _ := smTOpL_le_smMOpL6; auto_ast

private theorem simBase_tight_qf (q qep : ℕ) (realEpoch : Option ℕ) :
    let si := CryptoGames.SM.simInitC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    let sh := CryptoGames.SM.simHandleC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep realEpoch
    qfCompLen smQOp smTOpL smMOpL smSampL smQueryL si +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL sh ≤ 96000 := by
  intro si sh; dsimp only [si, sh]; simp only [qfCompLen_eq_ast]
  have _ := smTOpL_le_smMOpL6
  have _ := mEpMgmtE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mRecordE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mAcceptE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mAfterCorrE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mInTransitE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  auto_ast

private theorem simBase_tight_opW (q qep : ℕ) (realEpoch : Option ℕ) :
    let si := CryptoGames.SM.simInitC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    let sh := CryptoGames.SM.simHandleC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep realEpoch
    compOpW smOpW si + compOpW smOpW sh ≤ 199000 := by
  intro si sh; dsimp only [si, sh]; simp only [compOpW_eq_ast]; auto_ast

private theorem simBase_tight_litW (q qep : ℕ) (realEpoch : Option ℕ)
    (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200)
    (hbr : ∀ i, realEpoch = some i → bits i ≤ 200) :
    let si := CryptoGames.SM.simInitC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
    let sh := CryptoGames.SM.simHandleC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep realEpoch
    compLitW si + compLitW sh ≤ 30000 := by
  intro si sh
  have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
  have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
  dsimp only [si, sh]; simp only [compLitW_eq_ast]
  cases realEpoch with
  | none => auto_ast
  | some i => have _ : bits i ≤ 200 := hbr i rfl; auto_ast

theorem challSimProg_tight (q qep : ℕ) (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) :
    let R := CryptoGames.SM.challSimProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 31000 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · have h1 := simBase_tight_qf (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep none
    have h2 : qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 1000 := by
      dsimp only [R]; rw [qfCompLen_eq_ast]; have _ := smTOpL_le_smMOpL6; auto_ast
    exact Nat.add_le_add h1 h2
  · have h1 := simBase_tight_opW (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep none
    have h2 : compOpW smOpW R.finish ≤ 1000 := by
      dsimp only [R]; rw [compOpW_eq_ast]; auto_ast
    exact Nat.add_le_add h1 h2
  · have h1 := simBase_tight_litW (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep none hbq hbqep (fun _ h => nomatch h)
    have h2 : compLitW R.finish ≤ 1000 := by
      dsimp only [R]; rw [compLitW_eq_ast]; auto_ast
    exact Nat.add_le_add h1 h2

theorem privRedBProg_tight (q qep : ℕ) (i : ℕ)
    (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) (hbi : bits i ≤ 200) :
    let R := CryptoGames.SM.privRedBProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep i
    qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 31000 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · have h1 := simBase_tight_qf (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep (some i)
    have h2 : qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R.finish ≤ 1000 := by
      dsimp only [R]; rw [qfCompLen_eq_ast]; have _ := smTOpL_le_smMOpL6; auto_ast
    exact Nat.add_le_add h1 h2
  · have h1 := simBase_tight_opW (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep (some i)
    have h2 : compOpW smOpW R.finish ≤ 1000 := by
      dsimp only [R]; rw [compOpW_eq_ast]; auto_ast
    exact Nat.add_le_add h1 h2
  · have h1 := simBase_tight_litW (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q qep (some i) hbq hbqep (fun _ h => by cases h; exact hbi)
    have h2 : compLitW R.finish ≤ 1000 := by
      dsimp only [R]; rw [compLitW_eq_ast]; auto_ast
    exact Nat.add_le_add h1 h2

set_option maxRecDepth 4096 in
private theorem challSimDF'PaperProg_tight_qf (q qep : ℕ) :
    let R := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.finish ≤ 97000 := by
  intro R; dsimp only [R]; simp only [qfCompLen_eq_ast]
  have _ := smTOpL_le_smMOpL6
  have _ := mEpMgmtE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mRecordE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mAcceptE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mAfterCorrE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  have _ := mInTransitE_sm_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
    (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
  auto_ast

set_option maxRecDepth 4096 in
private theorem challSimDF'PaperProg_tight_opW (q qep : ℕ) :
    let R := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 := by
  intro R; dsimp only [R]; simp only [compOpW_eq_ast]; auto_ast

set_option maxRecDepth 4096 in
private theorem challSimDF'PaperProg_tight_litW (q qep : ℕ)
    (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) :
    let R := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 36000 := by
  intro R
  have _ : bits (q + 1) ≤ 201 := (bits_succ_le q).trans (by omega)
  have _ : bits (qep + 1) ≤ 201 := (bits_succ_le qep).trans (by omega)
  dsimp only [R]; simp only [compLitW_eq_ast]; auto_ast

theorem challSimDF'PaperProg_tight (q qep : ℕ) (hbq : bits q ≤ 200) (hbqep : bits qep ≤ 200) :
    let R := CryptoGames.SM.challSimDF'PaperProg (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK)
      (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) q 3 qep
    qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.init +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.handle +
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R.finish ≤ 97000 ∧
    compOpW smOpW R.init + compOpW smOpW R.handle + compOpW smOpW R.finish ≤ 200000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 36000 :=
  ⟨challSimDF'PaperProg_tight_qf (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
      (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
      (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) q qep,
    challSimDF'PaperProg_tight_opW (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
      (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
      (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) q qep,
    challSimDF'PaperProg_tight_litW (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
      (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
      (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) q qep hbq hbqep⟩

end SmSimBounds

/-! ## §3. Sharp Multi-FS Source Bounds, DF Router Transfer, and `redFSAuthMultiBucketProg` -/

section MultiFsEngine

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Sharp source-level AST metrics for multi-FS shallow reductions (`OuterDF` Stage 2). -/
structure MultiFsSrcBoundsSharp {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC SQ LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.finish ≤ L
  opW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
      compQWeight routerQLenCapSharpVal R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl : 2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
    compSmallCtrlNodes R₀.finish ≤ SC
  sqCount : 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
    compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
    compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ
  loopCtrl : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle +
    compLoopCtrlNodes R₀.finish ≤ LC

/-- Reusable type alias for multi-FS `Fig8G` shallow reductions. -/
abbrev MultiFsFig8Red (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoVerification.E2E.RAM.Fig8G Pt ℓ)
    (CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

/-- Reusable type alias for multi-FS `Fig8DFG` shallow reductions. -/
abbrev MultiFsDFRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ)
    (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

/-- Unconditional sharp `qFree`-aware transfer for `compileFsMultiDFAtomicExt`. -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_le [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 : ℕ) {L W QL QW V SC SQ LC : ℕ}
    (R₀ : MultiFsDFRed ℓ Pt C Dh encPt encT lam B0)
    (hB : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R :=
  elimDynRed_compileFsMultiDFAtomicExt_sharp_core (K := K) (decT := decT) hℓ stage la j qep qR B0
    R₀ hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.smallCtrl hB.sqCount hB.loopCtrl

private theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, ReductionDsl.Var Γ t → ReductionDsl.Var Δ t)
      {t : Ty S} (c : Comp O I Γ t), compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW r c, compSQWeight_renameM sW qW _ k]
  | _, _, r, _, .ite _ c d | _, _, r, _, .caseOpt _ c d | _, _, r, _, .caseSum _ c d => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ c, compSQWeight_renameM sW qW _ d]
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

/-- Sharp additive `MultiFsSrcBoundsSharp` transfer for `ckaCoinBranchDFRed`. -/
theorem ckaCoinBranchDFRed_multiFsSharp [Zero Pt] (B0 : ℕ)
    {L1 W1 QL1 QW1 V1 SC1 SQ1 LC1 L2 W2 QL2 QW2 V2 SC2 SQ2 LC2 : ℕ}
    (R1 R2 : MultiFsDFRed ℓ Pt C Dh encPt encT lam B0)
    (h1 : MultiFsSrcBoundsSharp B0 L1 W1 QL1 QW1 V1 SC1 SQ1 LC1 R1)
    (h2 : MultiFsSrcBoundsSharp B0 L2 W2 QL2 QW2 V2 SC2 SQ2 LC2 R2) :
    MultiFsSrcBoundsSharp B0 (L1 + L2 + 900) (W1 + W2) (QL1 + QL2) (QW1 + QW2) (V1 + V2 + 20)
      (SC1 + SC2 + 20) (SQ1 + SQ2 + 2) (LC1 + LC2)
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT defaultIdOf lam B0 R1 R2) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed,
    Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL1 := h1.qfLen; have hL2 := h2.qfLen
    simp only [qfCompLen, qfCompLen_renameM, qfExprLen, exprQFree, tightExprLen,
      Bool.and_true, ↓reduceIte, Nat.reduceAdd]; omega
  · have hW1 := h1.opW; have hW2 := h2.opW
    simp only [compOpW, compOpW_renameM, exprOpW]; omega
  · have hQ1 := h1.qLen; have hQ2 := h2.qLen
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hQW1 := h1.qOpW; have hQW2 := h2.qOpW
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hV1 := h1.varC; have hV2 := h2.varC
    simp only [compVarCount, compVarCount_renameM, compOpW, compOpW_renameM,
      compQWeight, compQWeight_renameM, exprVarCount, exprOpW, Nat.reduceAdd]; omega
  · have hSC1 := h1.smallCtrl; have hSC2 := h2.smallCtrl
    simp only [compSmallCtrlNodes, compSmallCtrlNodes_renameM]; omega
  · have hSQ1 := h1.sqCount; have hSQ2 := h2.sqCount
    simp only [compSQWeight, compSQWeight_renameM]; omega
  · have hLC1 := h1.loopCtrl; have hLC2 := h2.loopCtrl
    simp only [compLoopCtrlNodes, compLoopCtrlNodes_renameM]; omega

local macro "mk_fig8_multi_sub" nm:ident ":" pred:term : command =>
  `(command|
    set_option maxRecDepth 4096 in
    private theorem $nm [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
        (tL : Option ℕ) (par : Bool) :
        let _ : Inhabited Pt := ⟨0⟩
        ($pred : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 → Prop)
          (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
            L B Δcka qep maxSkip gMain la tL par) := by
      let _ : Inhabited Pt := ⟨0⟩
      dsimp only
      simp only [compVarOpQ_eq_ast, qfCompLen_eq_ast, compOpW_eq_ast, compQWeight_eq_ast,
        compSmallCtrlNodes_eq_ast, compLoopCtrlNodes_eq_ast]
      have _ := ckaTOpL_le_ckaOpL6
      auto_ast)

mk_fig8_multi_sub fig8Multi_qf_if : fun R₀ =>
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
        R₀.finish ≤ 61000

set_option maxRecDepth 4096 in
private theorem fig8Multi_vRecvC_qf [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ h ctx p s c rec_ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.vRecvC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) (Γ' := Γ') h ctx p s c rec_) ≤
    77100 + astExprQF (fun o => !ckaQOp o) spT spM h + astExprQF (fun o => !ckaQOp o) spT spM ctx +
      astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM s +
      astExprQF (fun o => !ckaQOp o) spT spM c + astExprQF (fun o => !ckaQOp o) spT spM rec_ := by
  intro _ O I spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_commitEC_qf [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ es s p old new_ pos :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.commitEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L (Γ' := Γ') es s p old new_ pos) ≤
    16000 + astExprQF (fun o => !ckaQOp o) spT spM es + astExprQF (fun o => !ckaQOp o) spT spM s +
      2 * astExprQF (fun o => !ckaQOp o) spT spM p + astExprQF (fun o => !ckaQOp o) spT spM old +
      2 * astExprQF (fun o => !ckaQOp o) spT spM new_ + 2 * astExprQF (fun o => !ckaQOp o) spT spM pos := by
  intro _ O I spT spM; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_deliver_qf [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃t1 t2 u Γ'⦄ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L maxSkip
        (CryptoGames.SM.Construction.bucketAuthCfgEC Δcka tL)
        (Γ' := _ :: t1 :: t2 :: .prod _ u :: Γ') (.fst .v3) .v0) ≤ 108020 := by
  intro _ O I spT spM; have _ := ckaTOpL_le_ckaOpL6
  have hVR := fig8Multi_vRecvC_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  have hCm := fig8Multi_commitEC_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hVR hCm; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_inject_qf [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃t1 u Γ'⦄ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let spT := tightLenSpec (O := O) I ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := O) I (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L (2 + Δcka) qep
        (CryptoGames.SM.Construction.bucketAuthCfgEC Δcka tL)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 108020 := by
  intro _ O I spT spM; have _ := ckaTOpL_le_ckaOpL6
  have hVR := fig8Multi_vRecvC_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  have hCm := fig8Multi_commitEC_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hVR hCm; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_qf_h [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    let R₀ : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 :=
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle ≤
      389000 := by
  intro _ R₀
  have hDel := fig8Multi_deliver_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hInj := fig8Multi_inject_qf (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hDel hInj
  rw [qfCompLen_eq_ast]; have _ := ckaTOpL_le_ckaOpL6; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_vRecvC_opW [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ h ctx p s c rec_ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let sp := opWSpec (O := O) I ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) (Γ' := Γ') h ctx p s c rec_) ≤
    61200 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
      astExprM sp c + astExprM sp rec_ := by
  intro _ O I sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_commitEC_opW [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ es s p old new_ pos :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let sp := opWSpec (O := O) I ckaOpW
    astCompM sp
      (CryptoGames.SM.Engine.commitEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L (Γ' := Γ') es s p old new_ pos) ≤
    0 + astExprM sp es + astExprM sp s + 2 * astExprM sp p + astExprM sp old +
      2 * astExprM sp new_ + 2 * astExprM sp pos := by
  intro _ O I sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_opW [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    let R₀ : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 :=
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par
    compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ 200000 := by
  intro _ R₀
  have hVR := fig8Multi_vRecvC_opW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  have hCm := fig8Multi_commitEC_opW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hVR hCm
  simp only [compOpW_eq_ast]; auto_ast

mk_fig8_multi_sub fig8Multi_qLen : fun R₀ =>
    compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle +
      compQWeight routerQLenCap R₀.finish ≤ 927000

mk_fig8_multi_sub fig8Multi_qOpW : fun R₀ =>
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ 2820000

set_option maxRecDepth 4096 in
private theorem fig8Multi_vRecvC_varC [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ h ctx p s c rec_ :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let sp := flatVarOpQSpec (O := O) I ckaVarC (fun _ : FSHdrTag => 1)
    astCompM sp
      (CryptoGames.SM.Engine.vRecvC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) (Γ' := Γ') h ctx p s c rec_) ≤
    950 + astExprM sp h + astExprM sp ctx + astExprM sp p + astExprM sp s +
      astExprM sp c + astExprM sp rec_ := by
  intro _ O I sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_commitEC_varC [Zero Pt] (L B Δcka qep B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) ⦃Γ'⦄ es s p old new_ pos :
    let _ : Inhabited Pt := ⟨0⟩
    let O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0
    let I := fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    let sp := flatVarOpQSpec (O := O) I ckaVarC (fun _ : FSHdrTag => 1)
    astCompM sp
      (CryptoGames.SM.Engine.commitEC
        (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.hooksFSMultiBucketAuthC
          L B Δcka qep gMain tL par la) L (Γ' := Γ') es s p old new_ pos) ≤
    300 + astExprM sp es + astExprM sp s + 2 * astExprM sp p + astExprM sp old +
      2 * astExprM sp new_ + 2 * astExprM sp pos := by
  intro _ O I sp; auto_ast

set_option maxRecDepth 4096 in
private theorem fig8Multi_varC [Zero Pt] (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    let R₀ : MultiFsFig8Red ℓ Pt C Dh encPt encT lam B0 :=
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ 6050 := by
  intro _ R₀
  have hVR := fig8Multi_vRecvC_varC (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  have hCm := fig8Multi_commitEC_varC (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep B0 gMain la tL par
  dsimp only at hVR hCm
  simp only [compVarOpQ_eq_ast, varOpQSpec_eq_flat]; auto_ast

mk_fig8_multi_sub fig8Multi_sc : fun R₀ =>
    compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
      compSmallCtrlNodes R₀.finish ≤ 460

mk_fig8_multi_sub fig8Multi_lc_if : fun R₀ =>
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.finish ≤ 0

mk_fig8_multi_sub fig8Multi_lc_h : fun R₀ =>
    compLoopCtrlNodes R₀.handle ≤ 1

/-- Exported `MultiFsSrcBounds` for `redFSAuthMultiBucketProg` (`fig8.redFSAuth`, closing at `M1`). -/
theorem redFSAuthMultiBucketProg_srcBounds [Zero Pt]
    (L B Δcka qep maxSkip B0 : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let _ : Inhabited Pt := ⟨0⟩
    MultiFsSrcBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B0 450000 200000 927000 2820000 6050 460 1
      (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redFSAuthMultiBucketProg
        L B Δcka qep maxSkip gMain la tL par) := by
  let _ : Inhabited Pt := ⟨0⟩
  have hIF := fig8Multi_qf_if (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hH := fig8Multi_qf_h (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hLC1 := fig8Multi_lc_if (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  have hLC2 := fig8Multi_lc_h (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par
  exact ⟨by omega,
    fig8Multi_opW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_qLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_qOpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_varC (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    fig8Multi_sc (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) L B Δcka qep maxSkip B0 gMain la tL par,
    by omega⟩

end MultiFsEngine

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine
