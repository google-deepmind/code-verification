/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr  -- proof-setup: allow-public-import chained split of SpkDrSimBase; downstream certificates reuse its public SessOK lemmas
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, liftCompCoins, spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, and drReceiveAtomicC appear in public SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import senderKeyPtAtomicE, prepRecvB0StateAtomicE, and receiveSpkAtomicC appear in public SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, Shp, and spkOpCapTight appear in public SessOK theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit

/-!
# `Session/SpkDrSimDrSend` (part 3 of the `SpkDrSimBase` chain)

**Not trusted.** §3A–§3C `DrSessionSim` base witnesses, pure hooks, and send path.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (sendsInE)
open CryptoVerification.E2E (Bytes serializedPartyAddresses)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops PK PlainT
  PtT Sig Ty U32 U8 atomicSessionOps atomicSig drRecvChainT drSenderChainT ghostPartsT signalHdrT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (drop1BE expectedAddrsE findChainWithIdx5E
  getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer
  optBytes32LitE pushEvict5E replaceFirstChain5E sendAddrsE sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftExpr liftTy
  sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp sessSymOp zeroPqxdhPrims)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx ghostJoinPartsShpW spkOpDomSlope
  spkOpQConst)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW envHd_cons
  envTl_cons env_get_succ env_get_succ_eq env_get_zero env_get_zero_eq exprNoOp_liftExpr
  exprTrivFits exprWork_le_zero_of_noOp exprWork_sessPureOp_le fitsW_of_lt64 fw_foldrB fw_scalarPureOp
  isScalarPureOp ite_bool_cases ite_bool_prop ok_bind ok_caseOpt ok_caseOptE
  ok_ghostStateJoin_tight ok_ghostStateSplit_tight ok_iteE ok_letE ok_monoB ok_noOpE ok_noneE
  ok_op_sat ok_pairE ok_postQ ok_pureE ok_scalarOp ok_trivE ok_unitE sat_capShp_of_encode_le
  shpEncCap)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (E2ECompLift ok_spqrSendComp)

namespace Computational.Proofs.WordRAM.Session.SpkDrSimDrSend

/-! ## §3. `DrSessionSim` (`drSendC`, `drReceiveC`, `drSendAtomicC`, `drReceiveAtomicC`) & `receiveSpkAtomicC` -/

section DrSessionSimSOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "eSig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "eOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ePure" => Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp
local notation "eCrypto" => Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp

abbrev lExprDr {Γ : List (Ty eSig)} {t : Ty eSig} (e : Expr eOps Γ t) :
    Expr AOps (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e

/-! ### §3A. Fixed-size base `Sat` witnesses & tabled-op `CtxOK` wrappers -/

@[expose] def drScShp (ℓ : ℕ) (Pt : Type) : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
  (((2, 256), (1, 256)), ((1, 256), (1, 32)))

@[expose] def drRcShp (ℓ : ℕ) (Pt : Type) : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_u8_any (x : BitVec 8) : Sat (aEnc ℓ Pt) U8 (1, 8) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 8; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_u32_any (x : BitVec 32) : Sat (aEnc ℓ Pt) U32 (1, 32) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 32; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_bv128_any (x : BitVec 128) : Sat (aEnc ℓ Pt) BV128 (1, 128) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 128; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_bv256_any (x : BitVec 256) : Sat (aEnc ℓ Pt) BV256 (1, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_optBv256_any (x : Option (BitVec 256)) : Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) x := by
  cases x with | none => exact trivial | some v => exact sat_bv256_any v

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_pk_any (x : PublicKey) : Sat (aEnc ℓ Pt) PK (2, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [pk_len]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_idKey_any (x : IdentityKey) : Sat (aEnc ℓ Pt) IdKey (2, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_identityKey_len]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_optIdKey_any (x : Option IdentityKey) : Sat (aEnc ℓ Pt) (.opt IdKey) (2, 256) x := by
  cases x with | none => exact trivial | some ik => exact sat_idKey_any ik

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_plain_any (x : (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 8 * ℓ; rw [encode_plain_len]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_pt_any (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (x : Pt) :
    Sat (aEnc ℓ Pt) PtT (1, 768) x := ⟨le_rfl, hPt768 x⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_mkPair_any (x : BitVec 256 × BitVec 32) :
    Sat (aEnc ℓ Pt) (.prod BV256 U32) ((1, 256), (1, 32)) x :=
  ⟨sat_bv256_any x.1, sat_u32_any x.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_drSc_any (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) drSenderChainT (drScShp ℓ Pt) sc :=
  ⟨⟨sat_pk_any sc.1.1, sat_bv256_any sc.1.2⟩, sat_mkPair_any sc.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_drRc_of_len (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc :=
  ⟨sat_pk_any rc.1,
   by cases rc.2.1 with | none => exact trivial | some ck => exact sat_mkPair_any ck,
   hlen, fun mk _ => sat_mkPair_any mk⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem caps_drRcShp (hw64 : 64 ≤ w) :
    Caps w (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (drRcShp ℓ Pt) :=
  let hf (k : ℕ) (hk : k < 2 ^ 64) : Fits w k := fitsW_of_lt64 hw64 hk
  ⟨hf 256 (by decide), ⟨hf 256 (by decide), hf 32 (by decide)⟩,
    hf 2000 (by decide), hf 256 (by decide), hf 32 (by decide)⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem caps_mkPair (hw64 : 64 ≤ w) :
    Caps w (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) U32) ((1, 256), (1, 32)) :=
  let hf (k : ℕ) (hk : k < 2 ^ 64) : Fits w k := fitsW_of_lt64 hw64 hk
  ⟨hf 256 (by decide), hf 32 (by decide)⟩

theorem ok_chainStep (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 U32))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSymOp .chainStep ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_chainStep ctx ea ha

theorem ok_deriveMsgKeys (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 (.prod U32 (.opt BV256))))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSymOp .deriveMsgKeys ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_deriveMsgKeys ctx ea ha

theorem ok_sessionKeyPairGen (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ BV256)
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSymOp .sessionKeyPairGen ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_sessionKeyPairGen ctx ea ha

theorem ok_sessionRootCreateChain (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 (.prod PK BV256)))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSymOp .sessionRootCreateChain ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_sessionRootCreateChain ctx ea ha

theorem ok_aes256CbcEnc (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 (.prod BV128 PlainT)))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSymOp .aes256CbcEnc ea))
      (fun _ ct => (aEnc ℓ Pt (.bytes 32) ct).length ≤ 18 * ℓ + 2 ^ 20) (Ba + (8192 * ℓ + 2 ^ 29)) :=
  ok_monoB ctx (SpkHop2LiftKit.ok_aes256CbcEnc ctx ea ha)

theorem ok_signalMsgEncode (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (ea : Expr AOps Γ (.prod signalHdrT (.prod (B 32) (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))))))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ x =>
      (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) x.2.2.1).length ≤ 865 ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) x.2.2.2.1) Ba) :
    CtxOK ctx P (.ret (sessSymOp .signalMsgEncode ea))
      (fun _ wire => (aEnc ℓ Pt (.bytes 32) wire).length ≤ 18 * ℓ + 2 ^ 20) (Ba + (8192 * ℓ + 2 ^ 29)) :=
  ok_op_sat ctx (.inl (.inl (.inl (.inr (.inr .signalMsgEncode))))) (.sym .signalMsgEncode)
    (fun h => nomatch h) rfl rfl
    (((1, 8), ((2, 256), ((1, 32), (1, 32)))), (((18 * ℓ + 2 ^ 20) / 9 + 1, 18 * ℓ + 2 ^ 20),
      ((865 / 9 + 1, 865), ((4, 1153), ((2, 256), ((2, 256), (1, 256))))))) ea
    (ok_postQ ctx ha fun _ x _ ⟨hct, hpq, had⟩ =>
      ⟨⟨sat_u8_any x.1.1, sat_pk_any x.1.2.1, sat_u32_any x.1.2.2.1, sat_u32_any x.1.2.2.2⟩,
       sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl x.2.1 hct,
       sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl x.2.2.1 hpq,
       had, sat_idKey_any x.2.2.2.2.1, sat_idKey_any x.2.2.2.2.2.1, sat_bv256_any x.2.2.2.2.2.2⟩)
    (by dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
          ReductionDsl.atomicSymOps, ReductionDsl.AtomicSymOp.dom, ReductionDsl.Ops.sum, Sum.elim,
          spkOpDomSlope, spkOpQConst, shpEncCap, signalHdrT, U8, PK, U32, B, IdKey, BV256]; omega)
    (fun _ _ _ hlen _ => hlen)

theorem ok_signalMsgVerifyMac (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_c : ℕ} {Γ : List (Ty ASig)} {P : Env Γ → Prop}
    (ea : Expr AOps Γ (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ x =>
      (aEnc ℓ Pt (.bytes 32) x.1).length ≤ W_c ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) x.2.1) Ba) :
    CtxOK ctx P (.ret (sessSymOp .signalMsgVerifyMac ea)) (fun _ _ => True) (Ba + (97 * W_c + 2 ^ 21)) :=
  ok_op_sat ctx (.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac))))) (.sym .signalMsgVerifyMac)
    (fun h => nomatch h) rfl rfl ((W_c / 9 + 1, W_c), ((4, 1153), ((2, 256), ((2, 256), (1, 256))))) ea
    (ok_postQ ctx ha fun _ x _ ⟨hc, had⟩ =>
      ⟨sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl x.1 hc, had,
       sat_idKey_any x.2.2.1, sat_idKey_any x.2.2.2.1, sat_bv256_any x.2.2.2.2⟩)
    (by dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
          ReductionDsl.atomicSymOps, ReductionDsl.AtomicSymOp.dom, ReductionDsl.Ops.sum, Sum.elim,
          spkOpDomSlope, spkOpQConst, shpEncCap, B, IdKey, BV256]; omega)
    (fun _ _ _ _ _ => trivial)

theorem ok_aes256CbcDec (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_c : ℕ} {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 (.prod BV128 (B 32))))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ x => (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ W_c) Ba) :
    CtxOK ctx P (.ret (sessSymOp .aes256CbcDec ea)) (fun _ _ => True) (Ba + (97 * W_c + 4096 * ℓ + 2 ^ 29)) :=
  ok_monoB ctx (SpkHop2LiftKit.ok_aes256CbcDec ctx W_c ea ha)

theorem ok_decEncCheck (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ PK)
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessCurveOp .decEncCheck ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_decEncCheck ctx ea ha

theorem ok_checkRatchetKeyOnCurve (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_c : ℕ} {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (B 32))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ x => (aEnc ℓ Pt (.bytes 32) x).length ≤ W_c) Ba) :
    CtxOK ctx P (.ret (sessCurveOp .checkRatchetKeyOnCurve ea)) (fun _ _ => True) (Ba + (97 * W_c + 2 ^ 21)) :=
  ok_monoB ctx (SpkHop2LiftKit.ok_checkRatchetKeyOnCurve ctx W_c ea ha)

theorem ok_ptDecPk (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ PK)
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessPtDecOp .ptDecPk ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_ptDecPk ctx ea ha

theorem ok_ptIsZero (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ PtT)
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessGroupOp .ptIsZero ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_ptIsZero ctx ea ha

theorem ok_ptDh (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod BV256 PtT))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessGroupOp .ptDh ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_ptDh ctx ea ha

theorem ok_rootExpandPrg (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ BV256)
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessGroupOp .rootExpandPrg ea)) (fun _ _ => True) (Ba + 2 ^ 21) :=
  SpkHop2LiftKit.ok_rootExpandPrg ctx ea ha

theorem ok_spqrV1InitOp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {P : Env Γ → Prop} (ea : Expr AOps Γ (.prod .bool BV256))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessSpqrKemOp .spqrV1InitOp ea))
      (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq) (Ba + 2 ^ 34) :=
  ok_postQ ctx (SpkHop2LiftKit.ok_spqrV1InitOp ctx ea ha) (fun _ pq _ hly => by
    have h9 := aEnc_bytes_length ℓ Pt 32 pq
    dsimp only [Sat, B]
    exact ⟨by show (pq.length + 32 - 1) / 32 ≤ 11000; omega, by omega⟩) (by omega)

/-! ### §3B. Pure `DrSessionSimHooks` combinators -/

private theorem ok_trivT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} {P : Env Γ → Prop} (e : Expr AOps Γ t)
    (h : exprTrivFits e = true := by rfl) :
    CtxOK ctx P (.ret e) (fun _ _ => True) 0 :=
  ok_trivE ctx e h fun _ _ _ => trivial

private theorem ok_emptyFallbackPair (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} {Γ : List (Ty ASig)} {P : Env Γ → Prop} (eg : Expr AOps Γ GhostStT)
    (hg : CtxOK ctx P (.ret eg) (fun _ g => GhostSnapTightW ℓ Pt epMax g) 0) {B : ℕ}
    (hB : 2 ^ 19 ≤ B := by omega) :
    CtxOK ctx P (.ret (.pair eg (sessPureOp (.bytesLit 32 []) .unit)))
      (fun _ y => GhostSnapTightW ℓ Pt (epMax + 1) y.1 ∧ (aEnc ℓ Pt (.bytes 32) y.2).length ≤ 18 * ℓ + 2 ^ 20) B :=
  ok_monoB ctx (ok_pairE ctx eg _
    (ok_postQ ctx hg fun _ _ _ hg0 => hg0.mono (Nat.le_succ epMax))
    (ok_scalarOp ctx (.bytesLit 32 []) rfl .unit (ok_unitE ctx)
      (Q := fun _ b => (aEnc ℓ Pt (.bytes 32) b).length ≤ 18 * ℓ + 2 ^ 20)
      fun _ _ _ _ => by change (aEnc ℓ Pt (.bytes 32) []).length ≤ 18 * ℓ + 2 ^ 20; rw [aEnc_bytes_length]; simp only [List.length_nil]; omega)) hB

theorem ok_optBytes32LitE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (opt : Option Bytes) (hopt : ∀ bs ∈ opt, bs.length ≤ 128) :
    CtxOK ctx P (.ret (lExprDr (Γ := Γ) (optBytes32LitE opt)))
      (fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) v) (2 ^ 19) := by
  cases opt with
  | none => exact ok_monoB ctx (ok_noneE ctx (B := 0) fun _ _ => trivial)
  | some bs =>
      have hbs : bs.length ≤ 128 := hopt bs rfl
      have hsc : isScalarPureOp (.bytesLit 32 bs) = true := by
        dsimp only [isScalarPureOp]; exact decide_eq_true ⟨by decide, hbs⟩
      exact ok_pureE ctx _ rfl rfl fun ρ _ hρ => by
        have h := fw_scalarPureOp ctx (.bytesLit 32 bs) hsc .unit ρ hρ trivial
        refine ⟨h.1, le_trans h.2 (by dsimp only [exprWork]; decide),
          ⟨by show (bs.length + 32 - 1) / 32 ≤ 4; omega, ?_⟩⟩
        change (aEnc ℓ Pt (.bytes 32) bs).length ≤ 1153; rw [aEnc_bytes_length]; omega

theorem ok_sendAddrsE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (isB : Expr eOps Γ .bool) {Bb : ℕ} (hb : CtxOK ctx P (.ret (lExprDr isB)) (fun _ _ => True) Bb) :
    CtxOK ctx P (.ret (lExprDr (sendAddrsE isB)))
      (fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) v) (Bb + 2 ^ 19) :=
  ok_iteE ctx (lExprDr isB) _ _ hb
    (ok_optBytes32LitE ctx _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))
    (ok_optBytes32LitE ctx _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))

theorem ok_expectedAddrsE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (isB : Expr eOps Γ .bool) {Bb : ℕ} (hb : CtxOK ctx P (.ret (lExprDr isB)) (fun _ _ => True) Bb) :
    CtxOK ctx P (.ret (lExprDr (expectedAddrsE isB)))
      (fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) v) (Bb + 2 ^ 19) :=
  ok_iteE ctx (lExprDr isB) _ _ hb
    (ok_optBytes32LitE ctx _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))
    (ok_optBytes32LitE ctx _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))

theorem fw_sessionVersionEffE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} (ver : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hv : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) ver) ρ ∧
      exprWork ctx.W.f (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) ver) ρ ≤ 0) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (sessionVersionEffE ver)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ 3 * 2 ^ 19 := by
  dsimp only [sessionVersionEffE, lExprDr, liftExpr, liftTy, Expr.v0,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let ρ_v := Env.cons (t := U32) ((lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) ver).eval ρ) ρ
  have hρ_v : EnvFitsW w (aEnc ℓ Pt) ρ_v :=
    ⟨fitsW_of_lt64 ctx.hw64 (by change (BitCodec.encode _).length < _; rw [encode_bv_length]; decide), hρ⟩
  have h0 := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ_v hρ_v trivial
  have heq := fw_scalarPureOp ctx .u32Eq rfl (.pair (.var .zero) (sessPureOp (.u32Lit 0#32) .unit)) ρ_v hρ_v ⟨trivial, h0.1⟩
  have h2 := fw_scalarPureOp ctx (.u32Lit 2#32) rfl .unit ρ_v hρ_v trivial
  refine ⟨⟨hv.1, heq.1, ite_bool_prop _ (fun _ => h2.1) (fun _ => trivial)⟩, ?_⟩
  have h0w := h0.2; have heqw := heq.2; have h2w := h2.2; have hvw := hv.2
  dsimp only [exprWork] at h0w heqw h2w
  change exprWork ctx.W.f (lExprDr ver) ρ +
    (exprWork ctx.W.f (sessPureOp .u32Eq (.pair (.var .zero) (sessPureOp (.u32Lit 0#32) .unit))) ρ_v +
      max (exprWork ctx.W.f (sessPureOp (.u32Lit 2#32) .unit) ρ_v) 0) ≤ 3 * 2 ^ 19
  dsimp only [exprWork] at ⊢; omega

theorem ok_sessionVersionEffE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ver : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    {Bv : ℕ} (hv : CtxOK ctx P (.ret (lExprDr ver)) (fun _ _ => True) Bv) :
    CtxOK ctx P (.ret (lExprDr (sessionVersionEffE ver))) (fun _ _ => True) (Bv + 3 * 2 ^ 19) := by
  dsimp only [sessionVersionEffE, lExprDr, liftExpr, Expr.v0,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  exact ok_letE (Bb := 3 * 2 ^ 19) ctx (lExprDr ver) _ hv
    (ok_monoB ctx (ok_iteE ctx _ (sessPureOp (.u32Lit 2#32) .unit) (.var .zero) (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 19)
      (ok_monoB ctx (ok_scalarOp ctx .u32Eq rfl _ (Q := fun _ _ => True)
        (ok_pairE ctx (.var .zero) (sessPureOp (.u32Lit 0#32) .unit) (ok_trivT ctx (.var .zero))
          (ok_scalarOp ctx (.u32Lit 0#32) rfl .unit (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial))
        fun _ _ _ _ => trivial))
      (ok_scalarOp ctx (.u32Lit 2#32) rfl .unit (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial)
      (ok_monoB ctx (ok_trivT ctx (.var .zero)))))

theorem fw_drop1BE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ASig)} {t : Ty ASig} (cap : ℕ) (hcap : cap < 2 ^ 64)
    (xs : Expr AOps Γ (.list t)) (ρ : Env Γ) (Qx : t.denote → Prop) {Bxs : ℕ}
    (hxs : exprFitsW w (aEnc ℓ Pt) xs ρ ∧ exprWork ctx.W.f xs ρ ≤ Bxs ∧ ∀ x ∈ (xs.eval ρ).take cap, Qx x) :
    exprFitsW w (aEnc ℓ Pt) (.snd (.foldrB cap xs (.pair .nil .nil) (.pair (.cons .v0 (.fst .v1)) (.fst .v1)))) ρ ∧
      exprWork ctx.W.f (.snd (.foldrB cap xs (.pair .nil .nil) (.pair (.cons .v0 (.fst .v1)) (.fst .v1)))) ρ ≤ Bxs ∧
      ((Expr.snd (.foldrB cap xs (.pair .nil .nil) (.pair (.cons .v0 (.fst .v1)) (.fst .v1)))).eval ρ).length ≤ cap ∧
      ∀ y ∈ (Expr.snd (.foldrB cap xs (.pair .nil .nil) (.pair (.cons .v0 (.fst .v1)) (.fst .v1)))).eval ρ, Qx y := by
  have hfl := fw_foldrB ctx cap hcap xs (.pair .nil .nil) (.pair (.cons .v0 (.fst .v1)) (.fst .v1)) ρ Qx
    (fun m acc => acc.1.length ≤ m ∧ acc.2.length ≤ m ∧ (∀ y ∈ acc.1, Qx y) ∧ (∀ y ∈ acc.2, Qx y))
    (Bl := Bxs) (Bz := 0) (Bf := 0) hxs
    ⟨⟨trivial, trivial⟩, le_rfl, le_rfl, le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ _ => le_rfl)
    (fun m hm x hx acc ⟨hl1, _, hq1, _⟩ => by
      refine ⟨⟨⟨trivial, trivial, fitsW_of_lt64 ctx.hw64 (by show acc.1.length + 1 < 2 ^ 64; omega)⟩, trivial⟩, ?_⟩
      dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
      exact ⟨Nat.succ_le_succ hl1, hl1.trans (Nat.le_succ m),
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hm0; exact hx; exact hq1 y hm0), hq1⟩)
  exact ⟨hfl.1, by change exprWork ctx.W.f (.foldrB cap _ _ _) ρ ≤ Bxs; have := hfl.2.1; omega,
    hfl.2.2.2.1.trans (List.length_take_le cap (xs.eval ρ)), hfl.2.2.2.2.2⟩

theorem fw_pushEvict5E (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {t : Ty eSig} (xs : Expr eOps Γ (.list t)) (x : Expr eOps Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Qx : (liftTy (Pt := Pt) t).denote → Prop) {Bxs Bx : ℕ}
    (hxs : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr xs) ρ ∧
      exprWork ctx.W.f (lExprDr xs) ρ ≤ Bxs ∧ ∀ z ∈ (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) xs).eval ρ, Qx z)
    (hx : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr x) ρ ∧
      exprWork ctx.W.f (lExprDr x) ρ ≤ Bx ∧ Qx ((lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) x).eval ρ)) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (pushEvict5E xs x)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bxs + Bx ∧ (e.eval ρ).length ≤ 5 ∧ ∀ y ∈ e.eval ρ, Qx y := by
  dsimp only [pushEvict5E, drop1BE, lExprDr, liftExpr, liftTy, Expr.v0, Expr.v1,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf5 := fitsW_of_lt64 ctx.hw64 (by decide : 5 < 2 ^ 64)
  let ρ1 := Env.cons (t := .prod (.list (liftTy (Pt := Pt) t)) (liftTy (Pt := Pt) t))
    ((lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) xs).eval ρ,
     (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) x).eval ρ) ρ
  have hd := fw_drop1BE ctx 5 (by decide) (.fst (.var .zero)) ρ1 Qx (Bxs := 0)
    ⟨trivial, le_rfl, fun z hz => hxs.2.2 z (List.mem_of_mem_take hz)⟩
  refine ⟨⟨⟨hxs.1, hx.1⟩, hf5, ⟨⟨trivial, hf5⟩, ite_bool_prop _ (fun _ => trivial) (fun _ => hd.1)⟩,
    trivial, trivial, hf1⟩,
    le_trans (Nat.add_le_add (Nat.add_le_add hxs.2.1 hx.2.1) (exprWork_le_zero_of_noOp ctx.W.f _ rfl ρ1)) (by omega),
    by dsimp only [Expr.eval, env_get_zero]; exact List.length_take_le 5 _, fun y hy => ?_⟩
  dsimp only [Expr.eval, env_get_zero, env_get_succ] at hy
  rcases List.mem_append.mp (List.mem_of_mem_take hy) with hbase | hsing
  · exact ite_bool_cases _ _ _ (P := fun b : List _ => y ∈ b → Qx y) (fun _ hyb => hxs.2.2 y hyb) (fun _ hyb => hd.2.2.2 y hyb) hbase
  · rcases List.mem_cons.mp hsing with rfl | hnil; exact hx.2.2; exact nomatch hnil

theorem fw_getDZero5E (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} {Γ : List (Ty eSig)} (cEps : Expr eOps Γ (.list .nat)) (idx : Expr eOps Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {Bc Bi : ℕ}
    (hc : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr cEps) ρ ∧ exprWork ctx.W.f (lExprDr cEps) ρ ≤ Bc ∧
      ((lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) cEps).eval ρ).length ≤ 5 ∧
      ∀ e ∈ (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) cEps).eval ρ, e ≤ epMax)
    (hi : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr idx) ρ ∧ exprWork ctx.W.f (lExprDr idx) ρ ≤ Bi) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (getDZero5E cEps idx)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bc + Bi ∧ e.eval ρ ≤ epMax := by
  dsimp only [getDZero5E, lExprDr, liftExpr, liftTy, Expr.v0, Expr.v1,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  let l0v := (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) cEps).eval ρ
  let i0v := (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) idx).eval ρ
  let ρ1 := Env.cons (t := .prod (.list .nat) .nat) (l0v, i0v) ρ
  let fE : Expr AOps (.prod (.list .nat) .nat :: liftCtx (Pt := Pt) Γ) .nat :=
    .snd (.foldrB 5 (.take (.add (.snd (.var .zero)) (.nat 1)) (.fst (.var .zero)))
      (.pair (.bool false) (.nat 0)) (.ite (.fst (.var (.succ .zero))) (.var (.succ .zero)) (.pair (.bool true) (.var .zero))))
  have hbr : i0v < l0v.length → exprFitsW w (aEnc ℓ Pt) fE ρ1 ∧ fE.eval ρ1 ≤ epMax := fun hlt => by
    have hl0 := hc.2.2.1
    have hfl := fw_foldrB ctx 5 (by decide)
      (.take (.add (.snd (.var .zero)) (.nat 1)) (.fst (.var .zero)))
      (.pair (.bool false) (.nat 0))
      (.ite (.fst (.var (.succ .zero))) (.var (.succ .zero)) (.pair (.bool true) (.var .zero)))
      ρ1 (· ≤ epMax) (fun _ acc => acc.2 ≤ epMax) (Bl := 0) (Bz := 0) (Bf := 0)
      ⟨⟨⟨trivial, hf1, fitsW_of_lt64 ctx.hw64 (Nat.lt_trans (Nat.succ_lt_succ (lt_of_lt_of_le hlt hl0)) (by decide))⟩, trivial⟩, le_rfl,
        fun z hz => hc.2.2.2 z (List.mem_of_mem_take (List.mem_of_mem_take hz))⟩
      ⟨⟨trivial, hf0⟩, le_rfl, Nat.zero_le epMax⟩ (fun _ _ => le_rfl)
      (fun _ _ _ hz _ hacc => ⟨⟨trivial, ite_bool_prop _ (fun _ => trivial) (fun _ => ⟨trivial, trivial⟩)⟩,
        by dsimp only [Expr.eval, env_get_zero, env_get_succ]
           exact ite_bool_cases _ _ _ (P := fun p : Bool × ℕ => p.2 ≤ epMax) (fun _ => hacc) (fun _ => hz)⟩)
    exact ⟨hfl.1, hfl.2.2⟩
  refine ⟨⟨⟨hc.1, hi.1⟩, ⟨trivial, trivial⟩, ?_⟩,
    le_trans (Nat.add_le_add (Nat.add_le_add hc.2.1 hi.2) (exprWork_le_zero_of_noOp ctx.W.f _ rfl ρ1)) (by omega), ?_⟩
  · dsimp only [Expr.eval, env_get_zero]; exact ite_bool_prop _ (fun h => (hbr (of_decide_eq_true h)).1) (fun _ => hf0)
  · dsimp only [Expr.eval, env_get_zero, ρ1]; exact ite_bool_cases _ _ _ (P := (· ≤ epMax)) (fun h => (hbr (of_decide_eq_true h)).2) (fun _ => Nat.zero_le epMax)

theorem fw_findChainWithIdx5E (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} (rcs : Expr eOps Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (their : Expr eOps Γ CryptoVerification.E2E.Costed.PK)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Brcs Bth : ℕ}
    (hrcs : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr rcs) ρ ∧ exprWork ctx.W.f (lExprDr rcs) ρ ≤ Brcs ∧
      ∀ rc ∈ (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) rcs).eval ρ, Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc)
    (hth : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr their) ρ ∧ exprWork ctx.W.f (lExprDr their) ρ ≤ Bth) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (findChainWithIdx5E rcs their)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Brcs + Bth + 5 * 2 ^ 19 ∧
      ∀ rc, (e.eval ρ).2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc := by
  dsimp only [findChainWithIdx5E, lExprDr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  let lrcs := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) rcs
  let lth := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) their
  let ρ1 := Env.cons (t := .prod (.list drRecvChainT) PK) (lrcs.eval ρ, lth.eval ρ) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨⟨exprFitsW_val w (aEnc ℓ Pt) lrcs ρ hρ hrcs.1, exprFitsW_val w (aEnc ℓ Pt) lth ρ hρ hth.1⟩, hρ⟩
  have hcaps := caps_drRcShp (ℓ := ℓ) (Pt := Pt) ctx.hw64
  have hfl := fw_foldrB ctx 5 (by decide) (.fst (.var .zero)) (.pair (.nat 0) .none)
    (.ite (sessPureOp .pkEq (.pair (.fst (.var .zero)) (.snd (.var (.succ (.succ .zero))))))
      (.pair (.nat 0) (.some (.var .zero))) (.pair (.add (.fst (.var (.succ .zero))) (.nat 1)) (.snd (.var (.succ .zero)))))
    ρ1 (Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt))
    (fun m acc => (acc.1 : ℕ) ≤ m ∧ ∀ rc, acc.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc)
    (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun rc hrc => hrcs.2.2 rc (List.mem_of_mem_take hrc)⟩
    ⟨⟨hf0, trivial⟩, le_rfl, le_rfl, fun _ h => nomatch h⟩
    (fun x acc => by
      have hw := exprWork_sessPureOp_le ctx .pkEq (.pair (.fst (.var .zero)) (.snd (.var (.succ (.succ .zero))))) (.cons x (.cons acc ρ1))
      have hcost : AtomicPureOp.cost ℓ .pkEq = 2 := rfl
      have hio : (ReductionDsl.atomicPureOps ℓ Pt).ioW .pkEq (x.1, lth.eval ρ) ≤ 8 := by show (1 + 2 + 2) + 1 ≤ 8; decide
      dsimp only [exprWork, sessPureOp, Expr.eval, env_get_zero, env_get_succ, ρ1] at hw ⊢; rw [hcost] at hw; omega)
    (fun m hm x hx acc ⟨hm_le, hacc_rc⟩ => by
      have hvacc2 : ValFitsW w (aEnc ℓ Pt) (.opt drRecvChainT) acc.2 := by
        cases h2 : acc.2 with | none => exact trivial | some rc => exact valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ rc hcaps (hacc_rc rc h2)
      have hρ_step : EnvFitsW w (aEnc ℓ Pt) (.cons x (.cons acc ρ1)) :=
        ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ x hcaps hx,
          ⟨fitsW_of_lt64 ctx.hw64 (Nat.lt_trans (Nat.lt_of_le_of_lt hm_le hm) (by decide)), hvacc2⟩, hρ1⟩
      have hpk := fw_scalarPureOp ctx .pkEq rfl (.pair (.fst (.var .zero)) (.snd (.var (.succ (.succ .zero))))) _ hρ_step ⟨trivial, trivial⟩
      refine ⟨⟨hpk.1, ite_bool_prop _ (fun _ => ⟨hf0, trivial⟩)
        (fun _ => ⟨⟨trivial, hf1, fitsW_of_lt64 ctx.hw64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hm_le hm)) (by decide))⟩, trivial⟩)⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ, ρ1]
      exact ite_bool_cases _ _ _ (P := fun out : ℕ × Option _ => out.1 ≤ m + 1 ∧ ∀ rc, out.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc)
        (fun _ => ⟨Nat.zero_le _, fun rc h => (Option.some.inj h) ▸ hx⟩) (fun _ => ⟨Nat.succ_le_succ hm_le, hacc_rc⟩))
  refine ⟨⟨⟨hrcs.1, hth.1⟩, hfl.1⟩, ?_, hfl.2.2.2⟩
  exact Nat.add_le_add (Nat.add_le_add hrcs.2.1 hth.2) hfl.2.1

theorem fw_replaceFirstChain5E (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} (rcs : Expr eOps Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (their : Expr eOps Γ CryptoVerification.E2E.Costed.PK)
    (newRc : Expr eOps Γ CryptoVerification.E2E.Costed.drRecvChainT)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Brcs Bth Bnew : ℕ}
    (hrcs : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr rcs) ρ ∧ exprWork ctx.W.f (lExprDr rcs) ρ ≤ Brcs ∧
      ∀ rc ∈ (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) rcs).eval ρ, Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc)
    (hth : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr their) ρ ∧ exprWork ctx.W.f (lExprDr their) ρ ≤ Bth)
    (hnew : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr newRc) ρ ∧ exprWork ctx.W.f (lExprDr newRc) ρ ≤ Bnew ∧
      Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) ((lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) newRc).eval ρ)) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (replaceFirstChain5E rcs their newRc)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Brcs + Bth + Bnew + 5 * 2 ^ 19 ∧
      Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShp ℓ Pt) (e.eval ρ) := by
  dsimp only [replaceFirstChain5E, lExprDr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let lrcs := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) rcs
  let lth := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) their
  let lnew := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) newRc
  let ρ1 := Env.cons (t := .prod (.list drRecvChainT) (.prod PK drRecvChainT)) (lrcs.eval ρ, (lth.eval ρ, lnew.eval ρ)) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 :=
    ⟨⟨exprFitsW_val w (aEnc ℓ Pt) lrcs ρ hρ hrcs.1, exprFitsW_val w (aEnc ℓ Pt) lth ρ hρ hth.1, exprFitsW_val w (aEnc ℓ Pt) lnew ρ hρ hnew.1⟩, hρ⟩
  have hcaps := caps_drRcShp (ℓ := ℓ) (Pt := Pt) ctx.hw64
  have hfl := fw_foldrB ctx 5 (by decide) (.fst (.var .zero)) (.pair .nil .nil)
    (.pair (.cons (.var .zero) (.fst (.var (.succ .zero))))
      (.ite (sessPureOp .pkEq (.pair (.fst (.var .zero)) (.fst (.snd (.var (.succ (.succ .zero)))))))
        (.cons (.snd (.snd (.var (.succ (.succ .zero))))) (.fst (.var (.succ .zero))))
        (.cons (.var .zero) (.snd (.var (.succ .zero))))))
    ρ1 (Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt))
    (fun m acc => acc.1.length ≤ m ∧ acc.2.length ≤ m ∧
      (∀ rc ∈ acc.1, Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc) ∧ (∀ rc ∈ acc.2, Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) rc))
    (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun rc hrc => hrcs.2.2 rc (List.mem_of_mem_take hrc)⟩
    ⟨⟨trivial, trivial⟩, le_rfl, le_rfl, le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun x acc => by
      have hw := exprWork_sessPureOp_le ctx .pkEq (.pair (.fst (.var .zero)) (.fst (.snd (.var (.succ (.succ .zero)))))) (.cons x (.cons acc ρ1))
      have hcost : AtomicPureOp.cost ℓ .pkEq = 2 := rfl
      have hio : (ReductionDsl.atomicPureOps ℓ Pt).ioW .pkEq (x.1, lth.eval ρ) ≤ 8 := by show (1 + 2 + 2) + 1 ≤ 8; decide
      dsimp only [exprWork, sessPureOp, Expr.eval, env_get_zero, env_get_succ, ρ1] at hw ⊢; rw [hcost] at hw; omega)
    (fun m hm x hx acc ⟨hl1, hl2, hq1, hq2⟩ => by
      have hρ_step : EnvFitsW w (aEnc ℓ Pt) (.cons x (.cons acc ρ1)) :=
        ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ x hcaps hx,
          ⟨⟨fitsW_of_lt64 ctx.hw64 (by omega), fun c hc => valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ c hcaps (hq1 c hc)⟩,
           ⟨fitsW_of_lt64 ctx.hw64 (by omega), fun c hc => valFitsW_of_sat (enc := aEnc ℓ Pt) w _ _ c hcaps (hq2 c hc)⟩⟩, hρ1⟩
      have hpk := fw_scalarPureOp ctx .pkEq rfl (.pair (.fst (.var .zero)) (.fst (.snd (.var (.succ (.succ .zero)))))) _ hρ_step ⟨trivial, trivial⟩
      have hf1 : Fits w (acc.1.length + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      have hf2 : Fits w (acc.2.length + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      refine ⟨⟨⟨trivial, trivial, hf1⟩, hpk.1, ite_bool_prop _ (fun _ => ⟨trivial, trivial, hf1⟩) (fun _ => ⟨trivial, trivial, hf2⟩)⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ, ρ1]
      refine ⟨Nat.succ_le_succ hl1,
        ite_bool_cases _ _ _ (P := fun l : List _ => l.length ≤ m + 1) (fun _ => Nat.succ_le_succ hl1) (fun _ => Nat.succ_le_succ hl2),
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hm0; exact hx; exact hq1 c hm0),
        ite_bool_cases _ _ _ (P := fun l : List _ => ∀ c ∈ l, Sat (aEnc ℓ Pt) drRecvChainT (drRcShp ℓ Pt) c)
          (fun _ c hc => by rcases List.mem_cons.mp hc with rfl | hm0; exact hnew.2.2; exact hq1 c hm0)
          (fun _ c hc => by rcases List.mem_cons.mp hc with rfl | hm0; exact hx; exact hq2 c hm0)⟩)
  refine ⟨⟨⟨hrcs.1, hth.1, hnew.1⟩, hfl.1⟩, ?_, hfl.2.2.2.1.trans (List.length_take_le 5 _), hfl.2.2.2.2.2⟩
  exact le_trans (Nat.add_le_add (Nat.add_le_add hrcs.2.1 (Nat.add_le_add hth.2 hnew.2.1)) hfl.2.1) (by omega)

private theorem letE2_pair13_fw {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {opX : (o : O.Op) → (O.dom o).denote → ℕ}
    {Γ : List (Ty S)} {t1 t2 a b c : Ty S} (ea : Expr O Γ t1) (eb : Expr O Γ t2)
    (e2 : Expr O (.prod t1 t2 :: Γ) (.prod a (.prod b c))) (ρ : Env Γ) {Ba Bb B2 : ℕ} {Q : c.denote → Prop}
    (ha : exprFitsW w enc ea ρ ∧ exprWork opX ea ρ ≤ Ba) (hb : exprFitsW w enc eb ρ ∧ exprWork opX eb ρ ≤ Bb)
    (h2 : exprFitsW w enc e2 (.cons (ea.eval ρ, eb.eval ρ) ρ) ∧
      exprWork opX e2 (.cons (ea.eval ρ, eb.eval ρ) ρ) ≤ B2 ∧ Q (e2.eval (.cons (ea.eval ρ, eb.eval ρ) ρ)).2.2) :
    exprFitsW w enc (.letE (.pair ea eb) (.letE e2 (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))))) ρ ∧
    exprWork opX (.letE (.pair ea eb) (.letE e2 (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))))) ρ ≤ Ba + Bb + B2 ∧
    Q ((Expr.letE (.pair ea eb) (.letE e2 (.pair (.fst (.var .zero)) (.snd (.snd (.var .zero)))))).eval ρ).2 :=
  ⟨⟨⟨ha.1, hb.1⟩, h2.1, trivial, trivial⟩,
   by dsimp only [exprWork, Expr.eval]; have := ha.2; have := hb.2; have := h2.2.1; omega,
   h2.2.2⟩

theorem fw_takeSkippedFromListE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} (mks : Expr eOps Γ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))
    (targetCtr : Expr eOps Γ CryptoVerification.E2E.Costed.U32)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) {Bmks Bctr : ℕ}
    (hmks : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr mks) ρ ∧ exprWork ctx.W.f (lExprDr mks) ρ ≤ Bmks)
    (hctr : exprFitsW (O := AOps) w (aEnc ℓ Pt) (lExprDr targetCtr) ρ ∧ exprWork ctx.W.f (lExprDr targetCtr) ρ ≤ Bctr) :
    let e := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) (takeSkippedFromListE mks targetCtr)
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork ctx.W.f e ρ ≤ Bmks + Bctr + 2000 * 2 ^ 19 ∧ (e.eval ρ).2.length ≤ 2000 := by
  dsimp only [takeSkippedFromListE, lExprDr, liftExpr, liftTy, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
  let eFold : Expr AOps (.prod (.list (.prod BV256 U32)) U32 :: liftCtx (Pt := Pt) Γ)
      (.prod (.opt (.prod BV256 U32)) (.prod (.list (.prod BV256 U32)) (.list (.prod BV256 U32)))) :=
    .foldrB 2000 (.fst (.var .zero)) (.pair .none (.pair .nil .nil))
      (.ite (sessPureOp .u32Eq (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))))
        (.pair (.some (.var .zero)) (.pair (.cons (.var .zero) (.fst (.snd (.var (.succ .zero))))) (.fst (.snd (.var (.succ .zero))))))
        (.pair (.fst (.var (.succ .zero))) (.pair (.cons (.var .zero) (.fst (.snd (.var (.succ .zero))))) (.cons (.var .zero) (.snd (.snd (.var (.succ .zero))))))))
  refine letE2_pair13_fw (B2 := 2000 * 2 ^ 19) (Q := fun xs => xs.length ≤ 2000) (lExprDr mks) (lExprDr targetCtr) eFold ρ hmks hctr ?_
  let lmks := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) mks
  let lctr := lExprDr (Dh := Dh) (encPt := encPt) (lam := lam) targetCtr
  let ρ1 := Env.cons (t := .prod (.list (.prod BV256 U32)) U32) (lmks.eval ρ, lctr.eval ρ) ρ
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨⟨exprFitsW_val w (aEnc ℓ Pt) lmks ρ hρ hmks.1, exprFitsW_val w (aEnc ℓ Pt) lctr ρ hρ hctr.1⟩, hρ⟩
  have hvmk : ∀ x : BitVec 256 × BitVec 32, ValFitsW w (aEnc ℓ Pt) (.prod BV256 U32) x :=
    fun x => valFitsW_of_sat (enc := aEnc ℓ Pt) w (.prod BV256 U32) _ x (caps_mkPair ctx.hw64) (sat_mkPair_any x)
  have hfl := fw_foldrB ctx 2000 (by decide)
    (.fst (.var .zero))
    (.pair (.none : Expr AOps _ (.opt (.prod BV256 U32))) (.pair (.nil : Expr AOps _ (.list (.prod BV256 U32))) .nil))
    (.ite (sessPureOp .u32Eq (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))))
      (.pair (.some (.var .zero)) (.pair (.cons (.var .zero) (.fst (.snd (.var (.succ .zero))))) (.fst (.snd (.var (.succ .zero))))))
      (.pair (.fst (.var (.succ .zero))) (.pair (.cons (.var .zero) (.fst (.snd (.var (.succ .zero))))) (.cons (.var .zero) (.snd (.snd (.var (.succ .zero))))))))
    ρ1 (fun _ => True)
    (fun m acc => acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m) (Bl := 0) (Bz := 0) (Bf := 2 ^ 19)
    ⟨trivial, le_rfl, fun _ _ => trivial⟩ ⟨⟨trivial, trivial, trivial⟩, le_rfl, le_rfl, le_rfl⟩
    (fun x acc => by
      have hw := exprWork_sessPureOp_le ctx .u32Eq (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))) (.cons x (.cons acc ρ1))
      have hcost : AtomicPureOp.cost ℓ .u32Eq = 1 := rfl
      have hio : (ReductionDsl.atomicPureOps ℓ Pt).ioW .u32Eq (x.2, lctr.eval ρ) ≤ 8 := by show (1 + 1 + 1) + 1 ≤ 8; decide
      dsimp only [exprWork, sessPureOp, Expr.eval, env_get_zero, env_get_succ, ρ1] at hw ⊢; rw [hcost] at hw; omega)
    (fun m hm x _ acc ⟨hl1, hl2⟩ => by
      have hv0 : ValFitsW w (aEnc ℓ Pt) (.opt (.prod BV256 U32)) acc.1 := by cases acc.1 with | none => exact trivial | some z => exact hvmk z
      have hρ_step : EnvFitsW w (aEnc ℓ Pt) (.cons x (.cons acc ρ1)) :=
        ⟨hvmk x, ⟨hv0, ⟨fitsW_of_lt64 ctx.hw64 (by omega), fun z _ => hvmk z⟩, ⟨fitsW_of_lt64 ctx.hw64 (by omega), fun z _ => hvmk z⟩⟩, hρ1⟩
      have heq := fw_scalarPureOp ctx .u32Eq rfl (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ .zero))))) _ hρ_step ⟨trivial, trivial⟩
      have hf1 : Fits w (acc.2.1.length + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      have hf2 : Fits w (acc.2.2.length + 1) := fitsW_of_lt64 ctx.hw64 (by omega)
      refine ⟨⟨heq.1, ite_bool_prop _ (fun _ => ⟨trivial, ⟨trivial, trivial, hf1⟩, trivial⟩) (fun _ => ⟨trivial, ⟨trivial, trivial, hf1⟩, ⟨trivial, trivial, hf2⟩⟩)⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      exact ite_bool_cases _ _ _ (P := fun out : Option _ × (List _ × List _) => out.2.1.length ≤ m + 1 ∧ out.2.2.length ≤ m + 1)
        (fun _ => ⟨Nat.succ_le_succ hl1, hl1.trans (Nat.le_succ m)⟩) (fun _ => ⟨Nat.succ_le_succ hl1, Nat.succ_le_succ hl2⟩))
  exact ⟨hfl.1, by have := hfl.2.1; omega, hfl.2.2.2.trans (List.length_take_le 2000 _)⟩

/-! ### §3C. `DrSessionSimSend` (`ok_drSendPreE`, `ok_drSendPostE`, `ok_drSendC`) -/

theorem ok_drSendPreE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr eOps Γ CryptoVerification.E2E.Costed.GhostStT) {Bg : ℕ}
    (hg : CtxOK ctx P (.ret (lExprDr gE)) (fun _ g => GhostSnapTightW ℓ Pt epMax g) Bg) :
    CtxOK ctx P (.ret (lExprDr (drSendPreE gE)))
      (fun _ y => ∀ v, y = some v → Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) v.1) (Bg + 2 ^ 34) := by
  have hf256 := fitsW_of_lt64 ctx.hw64 (by decide : 256 < 2 ^ 64)
  dsimp only [drSendPreE, gpSc, gpVer, gpRemId]
  change CtxOK ctx P (.ret (.letE (sessPureOp .ghostStateSplit (lExprDr gE))
    (.caseOpt (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero))))))))))) .none
      (.ite (.lt (sessPureOp .u32ToNat (lExprDr (Dh := Dh) (encPt := encPt) (lam := lam)
          (Γ := CryptoVerification.E2E.Costed.drSenderChainT :: CryptoVerification.E2E.Costed.ghostPartsT :: Γ)
          (sessionVersionEffE (.fst (.snd .v1))))) (.nat 256))
        (.caseOpt (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) .none
          (.some (.pair (.var (.succ (.succ .zero))) (.pair (.var (.succ .zero)) (.var .zero))))) .none)))) _ _
  refine ok_letE (Bb := 2 ^ 22) ctx _ _ (ok_ghostStateSplit_tight ctx hepFit hep144 (lExprDr gE) hg) ?_
  let tPre : Ty ASig := .prod ghostPartsT (.prod drSenderChainT IdKey)
  let QPre : Option tPre.denote → Prop :=
    fun y => ∀ v, y = some v → Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) v.1
  refine ok_caseOptE (a := drSenderChainT) ctx _ .none _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 2 ^ 22)
    (ok_trivE ctx _ rfl fun ρ1 _ _ => by cases (Expr.fst _).eval ρ1 <;> trivial)
    (ok_noneE (a := tPre) (Q := fun _ y => QPre y) ctx fun _ _ v h => nomatch h) ?_
  refine ok_monoB ctx (ok_iteE ctx _ _ .none (Bb := 5 * 2 ^ 19) (Bbody := 0)
    (ok_pureE ctx _ rfl rfl fun ρ2 _ hρ2 => by
      have hEff := fw_sessionVersionEffE (Γ := CryptoVerification.E2E.Costed.drSenderChainT :: CryptoVerification.E2E.Costed.ghostPartsT :: Γ)
        ctx (.fst (.snd .v1)) ρ2 hρ2 ⟨trivial, le_rfl⟩
      have hton := fw_scalarPureOp ctx .u32ToNat rfl _ ρ2 hρ2 hEff.1
      exact ⟨⟨hton.1, hf256⟩, le_trans (Nat.add_le_add_right (le_trans hton.2 (Nat.add_le_add_right hEff.2 _)) 0) (by decide), trivial⟩)
    (ok_caseOptE (a := IdKey) ctx _ .none _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
      (ok_trivE ctx _ rfl fun ρ2 _ _ => by cases (Expr.fst _).eval ρ2 <;> trivial)
      (ok_noneE (a := tPre) (Q := fun _ y => QPre y) ctx fun _ _ v h => nomatch h)
      (ok_trivE ctx _ rfl fun ρ3 ⟨⟨⟨_, hp⟩, _⟩, _⟩ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact fun v hv => (Option.some.inj hv) ▸ hp))
    (ok_noneE (a := tPre) (Q := fun _ y => QPre y) ctx fun _ _ v h => nomatch h))

theorem ok_drSendPostE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit1 : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr eOps Γ CryptoVerification.E2E.Costed.GhostStT)
    (mE : Expr eOps Γ CryptoVerification.E2E.Costed.PlainT)
    (partsE : Expr eOps Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr eOps Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr eOps Γ CryptoVerification.E2E.Costed.IdKey)
    (pqOutE : Expr eOps Γ (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
    {Bg Bm Bp Bsc Brem Bpq : ℕ}
    (hg : CtxOK ctx P (.ret (lExprDr gE)) (fun _ g => GhostSnapTightW ℓ Pt epMax g) Bg)
    (hm : CtxOK ctx P (.ret (lExprDr mE)) (fun _ _ => True) Bm)
    (hp : CtxOK ctx P (.ret (lExprDr partsE)) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Bp)
    (hsc : CtxOK ctx P (.ret (lExprDr scE)) (fun _ _ => True) Bsc)
    (hrem : CtxOK ctx P (.ret (lExprDr remIdE)) (fun _ _ => True) Brem)
    (hpq : CtxOK ctx P (.ret (lExprDr pqOutE))
      (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1 ∧ (aEnc ℓ Pt (.bytes 32) pq.2.2).length ≤ 865) Bpq) :
    CtxOK ctx P (.ret (lExprDr (drSendPostE gE mE partsE scE remIdE pqOutE)))
      (fun _ y => GhostSnapTightW ℓ Pt (epMax + 1) y.1 ∧ (aEnc ℓ Pt (.bytes 32) y.2).length ≤ 18 * ℓ + 2 ^ 20)
      (Bg + Bm + Bp + Bsc + Brem + Bpq + 16384 * ℓ + 2 ^ 34) := by
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf2 := fitsW_of_lt64 ctx.hw64 (by decide : 2 < 2 ^ 64)
  unfold drSendPostE; dsimp only [lExprDr, liftExpr]
  refine ok_letE (Bb := 2 ^ 21 + (2 ^ 21 + (16384 * ℓ + 2 ^ 33))) ctx _ _
    (ok_pairE ctx _ _ (ok_pairE ctx _ _ hg hm) (ok_pairE ctx _ _ hp (ok_pairE ctx _ _ hsc (ok_pairE ctx _ _ hrem hpq)))) ?_
  refine ok_caseOptE (a := .prod (.prod BV256 U32) BV256) ctx _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Be := 2 ^ 21) (Bbody := 2 ^ 21 + (16384 * ℓ + 2 ^ 33))
    (ok_postQ ctx (ok_chainStep ctx _ (Ba := 0) (ok_trivT ctx _)) fun _ y _ _ => by cases y <;> trivial)
    (ok_emptyFallbackPair ctx (.fst (.fst (.var .zero)))
      (ok_trivE ctx _ rfl fun ρ1 h1 _ => by simp only [Expr.eval, env_get_zero_eq]; exact h1.1.2.1.1))
    (ok_letE (Bb := 16384 * ℓ + 2 ^ 33) ctx _ _ (ok_deriveMsgKeys ctx _ (Ba := 0) (ok_trivT ctx _)) ?_)
  dsimp only [
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp,
    liftExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCryptoOpExpr]
  refine ok_monoB ctx (B := (0 + 2 ^ 32) + ((8192 * ℓ + 2 ^ 29 + 2 ^ 23) + (8192 * ℓ + 2 ^ 29))) ?_ (by omega)
  refine ok_pairE (a := GhostStT) (b := B 32) ctx _ _
    (Qa := fun _ g => GhostSnapTightW ℓ Pt (epMax + 1) g)
    (Qb := fun _ wire => (aEnc ℓ Pt (.bytes 32) wire).length ≤ 18 * ℓ + 2 ^ 20) ?_ ?_
  · refine ok_ghostStateJoin_tight ctx hep144 _ (Ba := 0) (ok_noOpE ctx _ (exprNoOp_liftExpr _ rfl) fun ρ2 h2 _ => by
      have hparts := h2.1.1.2.2.1; have hpq1 := h2.1.1.2.2.2.2.2.1
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨vout, _⟩⟩⟩
      dsimp only [envHd_cons, envTl_cons] at hparts hpq1
      have hep_le : vout.2.1.2.2.2.2.2.2.2.1 ≤ epMax := hparts.2.2.2.2.2.2.2.1
      have hf_ep1 : Fits w (vout.2.1.2.2.2.2.2.2.2.1 + 1) := lt_of_le_of_lt (Nat.succ_le_succ hep_le) hepFit1
      dsimp only [gpMk, sendsInE, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        liftExpr, Expr.v0, Expr.v1, Expr.v2, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
      refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ite_bool_prop _ (fun _ => ⟨⟨hf2, trivial⟩, hf0⟩) (fun _ => ⟨⟨hf2, trivial⟩, hf1⟩)⟩⟩,
          ite_bool_prop _ (fun _ => trivial) (fun _ => ⟨trivial, hf1, hf_ep1⟩)⟩,
        trivial, ⟨trivial, trivial⟩, trivial, trivial⟩, ?_⟩
      dsimp only [Expr.eval, env_get_zero, env_get_succ]
      exact ⟨hparts.1, hparts.2.1, hparts.2.2.1, hparts.2.2.2.1, hparts.2.2.2.2.1, hparts.2.2.2.2.2.1, hparts.2.2.2.2.2.2.1,
        ite_bool_cases _ _ _ (P := (· ≤ epMax + 1)) (fun _ => hep_le.trans (Nat.le_succ epMax)) (fun _ => Nat.succ_le_succ hep_le),
        ⟨hparts.2.2.2.2.2.2.2.2.1.1, fun e he => (hparts.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩,
        sat_drSc_any _, hparts.2.2.2.2.2.2.2.2.2.2.1, hpq1⟩)
  · refine ok_signalMsgEncode ctx _ (Ba := 8192 * ℓ + 2 ^ 29 + 2 ^ 23) ?_
    refine ok_postQ ctx
      (B := (0 + 3 * 2 ^ 19 + 2 ^ 19 + 2 ^ 19 + 0) + ((0 + (8192 * ℓ + 2 ^ 29)) + (0 + ((0 + (0 + 2 ^ 19)) + 0))))
      (Q := fun _ (y : (Ty.prod signalHdrT (.prod (B 32) (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))))).denote) =>
        True ∧ (aEnc ℓ Pt (.bytes 32) y.2.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) y.2.2.1).length ≤ 865 ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) y.2.2.2.1 ∧ True) ?_
      (fun _ _ _ ⟨_, hct_v, hpq_v, had_v, _⟩ => ⟨hct_v, hpq_v, had_v⟩) (by omega)
    refine ok_pairE (a := signalHdrT) (b := .prod (B 32) (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256))))) ctx _ _
      (Qa := fun _ _ => True)
      (Qb := fun _ y => (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) y.2.1).length ≤ 865 ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) y.2.2.1 ∧ True) ?_ ?_
    · refine ok_postQ ctx (B := (0 + 3 * 2 ^ 19 + 2 ^ 19 + 2 ^ 19) + 0)
        (Q := fun _ _ => True ∧ True) ?_ (fun _ _ _ _ => trivial) le_rfl
      refine ok_pairE ctx _ _ (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_
      · refine ok_scalarOp ctx .u8OfNat rfl _ (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ _ => trivial
        refine ok_scalarOp ctx .u32ToNat rfl _ (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ _ => trivial
        exact ok_sessionVersionEffE (Γ :=
          .prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV128 CryptoVerification.E2E.Costed.U32)) ::
          .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) CryptoVerification.E2E.Costed.BV256 ::
          .prod (.prod CryptoVerification.E2E.Costed.GhostStT CryptoVerification.E2E.Costed.PlainT)
            (.prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT (.prod CryptoVerification.E2E.Costed.IdKey (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)))))) :: Γ)
          ctx (gpVer (.fst (.snd .v2))) (Bv := 0) (ok_trivT ctx _)
      · exact ok_trivT ctx _
    · refine ok_pairE (a := B 32) (b := .prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))) ctx _ _
        (Qa := fun _ ct => (aEnc ℓ Pt (.bytes 32) ct).length ≤ 18 * ℓ + 2 ^ 20)
        (Qb := fun _ y => (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 865 ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) y.2.1 ∧ True) ?_ ?_
      · refine ok_aes256CbcEnc ctx _ (Ba := 0) ?_; exact ok_trivT ctx _
      · refine ok_pairE (a := B 32) (b := .prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256))) ctx _ _
          (Qa := fun _ b => (aEnc ℓ Pt (.bytes 32) b).length ≤ 865)
          (Qb := fun _ y => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) y.1 ∧ True) ?_ ?_
        · refine ok_trivE (t := B 32) ctx _ (Q := fun _ b => (aEnc ℓ Pt (.bytes 32) b).length ≤ 865) ?_ ?_
          · rfl
          · intro ρ2 h2 _
            have hpq2 := h2.1.1.2.2.2.2.2.2; rcases ρ2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hpq2
        · refine ok_pairE (a := .opt (B 32)) (b := .prod IdKey (.prod IdKey BV256)) ctx _ _
            (Qa := fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (4, 1153) v)
            (Qb := fun _ _ => True) ?_ ?_
          · refine ok_iteE ctx _ _ .none ?_ ?_ (ok_noneE ctx (B := 0 + 2 ^ 19) fun _ _ => trivial)
            · exact ok_trivT ctx _
            · exact ok_sendAddrsE (Γ :=
                .prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV256 (.prod CryptoVerification.E2E.Costed.BV128 CryptoVerification.E2E.Costed.U32)) ::
                .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) CryptoVerification.E2E.Costed.BV256 ::
                .prod (.prod CryptoVerification.E2E.Costed.GhostStT CryptoVerification.E2E.Costed.PlainT)
                  (.prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT (.prod CryptoVerification.E2E.Costed.IdKey (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)))))) :: Γ)
                ctx (gpIsB (.fst (.snd .v2))) (Bb := 0) (ok_trivT ctx _)
          · exact ok_trivT ctx _

/-- `ctx.OK` for `drSendC` at `spqrDslHooks` (`≤ Be + 16384 * ℓ + 5 * 2 ^ 36`). -/
theorem ok_drSendC (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {epMax : ℕ} (hepFit1 : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr eOps Γ (.prod CryptoVerification.E2E.Costed.GhostStT (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    {Be : ℕ} (he : ctx.OK P (.ret (liftExpr e)) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) Be) :
    ctx.OK P (L.lift (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) I_e e))
      (fun _ y => GhostSnapTightW ℓ Pt (epMax + 1) y.1 ∧ (aEnc ℓ Pt (.bytes 32) y.2).length ≤ 18 * ℓ + 2 ^ 20)
      (Be + 16384 * ℓ + 5 * 2 ^ 36) := by
  have hepFit : Fits w epMax := lt_of_le_of_lt (Nat.le_succ epMax) hepFit1
  have hep144_0 : epMax ≤ 2 ^ 144 := (Nat.le_succ epMax).trans hep144
  unfold drSendC spqrDslHooks; dsimp only
  rw [L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let tIn : Ty eSig := .prod CryptoVerification.E2E.Costed.GhostStT (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
  refine ok_bind (Bk := 16384 * ℓ + 5 * 2 ^ 36) ctx he ?_
  refine ok_caseOpt (a := .prod ghostPartsT (.prod drSenderChainT IdKey)) ctx
    (lExprDr (Γ := tIn :: Γ) (drSendPreE (.fst .v0))) _ _ (Pn := fun _ => True)
    (Qa := fun _ pre => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) pre.1)
    (Be := 2 ^ 34) (Bbody := 16384 * ℓ + 4 * 2 ^ 36 + 2 ^ 35)
    (ok_postQ ctx (ok_drSendPreE (Γ := tIn :: Γ) ctx hepFit hep144_0 (.fst .v0) (Bg := 0)
        (ok_trivE ctx _ rfl fun ρ1 ⟨_, hg0⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hg0))
      fun _ y _ hy => by cases y with | none => exact trivial | some v => exact hy v rfl)
    (ok_emptyFallbackPair ctx (.fst (.var .zero))
      (ok_trivE ctx _ rfl fun ρ1 h1 _ => by simp only [Expr.eval, env_get_zero_eq]; exact h1.1.2)) ?_
  refine ok_bind (Bk := 16384 * ℓ + 2 ^ 34 + 2 ^ 33) ctx
    (ok_spqrSendComp (Γ := .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey) :: tIn :: Γ)
      ctx L (.pair (gpPqSt (.fst .v0)) (.snd (.snd .v1))) (Be := 0)
      (ok_trivE ctx _ rfl fun ρ2 ⟨_, hparts⟩ _ => by
        rcases ρ2 with _ | ⟨pre, _ | ⟨_, _⟩⟩; dsimp only [envHd_cons, envTl_cons] at hparts
        exact hparts.2.2.2.2.2.2.2.2.2.2.2.2.trans (by dsimp only [ghostJoinPartsShpW]; decide))) ?_
  refine ok_caseOpt (a := .prod (B 32) (.prod (.opt BV256) (B 32))) ctx (.var .zero) _ _ (Pn := fun _ => True)
    (Qa := fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1 ∧ (aEnc ℓ Pt (.bytes 32) pq.2.2).length ≤ 865)
    (Be := 0) (Bbody := 16384 * ℓ + 2 ^ 34 + 2 ^ 33)
    (ok_trivE ctx _ rfl fun ρ3 ⟨_, hpq⟩ _ => by
      rcases ρ3 with _ | ⟨z, _⟩; dsimp only [Expr.eval, env_get_zero, envHd_cons] at *
      cases z with | none => exact trivial | some pq => exact ⟨hpq.1, hpq.2.2.2⟩)
    (ok_emptyFallbackPair ctx (.fst (.var (.succ (.succ .zero))))
      (ok_trivE ctx _ rfl fun ρ3 h3 _ => by simp only [Expr.eval, env_get_succ_eq, env_get_zero_eq]; exact h3.1.1.1.2))
    (ok_monoB ctx (ok_drSendPostE (Γ := .prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)) ::
        .opt (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))) ::
        .prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey) :: tIn :: Γ)
      ctx hepFit1 hep144 (.fst .v3) (.fst (.snd .v3)) (.fst .v2) (.fst (.snd .v2)) (.snd (.snd .v2)) .v0
      (Bg := 0) (Bm := 0) (Bp := 0) (Bsc := 0) (Brem := 0) (Bpq := 0)
      (ok_trivE ctx _ rfl fun ρ4 h4 _ => by simp only [lExprDr, liftExpr, Expr.v3, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, env_get_succ_eq, env_get_zero_eq]; exact h4.1.1.1.2)
      (ok_trivT ctx _)
      (ok_trivE ctx _ rfl fun ρ4 h4 _ => by simp only [lExprDr, liftExpr, Expr.v2, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, env_get_succ_eq, env_get_zero_eq]; exact h4.1.1.2)
      (ok_trivT ctx _) (ok_trivT ctx _)
      (ok_trivE ctx _ rfl fun ρ4 h4 _ => by simp only [lExprDr, liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, env_get_zero_eq]; exact h4.2)))

end DrSessionSimSOK

end Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
