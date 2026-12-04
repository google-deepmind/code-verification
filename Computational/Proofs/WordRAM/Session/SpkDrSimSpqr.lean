/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import chained split of SpkDrSimBase; downstream certificates reuse its public SessOK lemmas
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, liftCompCoins, spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, and drReceiveAtomicC appear in public SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import senderKeyPtAtomicE, prepRecvB0StateAtomicE, and receiveSpkAtomicC appear in public SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, Shp, and spkOpCapTight appear in public SessOK theorems
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `Session/SpkDrSimSpqr` (part 2 of the `SpkDrSimBase` chain)

**Not trusted.** §2 `E2ECompLift` & `SpqrSim` certificates. Split out of `Session/SpkDrSimBase` for elaboration
locality; see that module for the overview.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr Iface Ty U32 U64 U8 atomicSamplers
  atomicSessionOps atomicSig spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT
  spqrStatePartsT spqrVnT)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNextExpr linksClearSendPrefixExpr
  listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC
  spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr
  spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrCatchAccT spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGetExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRunRecvChainComp spqrRecvV1BodyComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  emptyE2EIface liftCompCoins liftCompEmpty liftCtx liftExpr liftTy sessPureOp zeroPqxdhPrims)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx noPtEqE spkCod_adm
  spkOpCapTight spkOpDomSlope spkOpQConst spkPureOnlyE)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK SpqrChainJoinable SpqrChainRaw
  bitCodec_encode_len_le_shpEncCap capShp envHd_cons envTl_cons env_get_succ env_get_succ_eq
  env_get_zero env_get_zero_eq exprFitsW_of_trivFits exprNoOp exprNoOp_liftExpr
  exprTrivFits exprTrivFits_liftExpr fitsW_of_lt64 fw_bytesLen32 fw_linksClearSendPrefixExpr fw_listDropExpr
  fw_listGetExpr fw_listSetExpr fw_scalarPureOp fw_spqrEpochIdxExpr fw_spqrListRevExpr_prevEntry
  fw_spqrPrevGcExpr fw_spqrPrevGetExpr isScalarPureOp ite_bool_cases ite_bool_prop minEncBits
  noPtEqE_of_noOp ok_bind ok_caseOpt ok_caseOptE ok_ite ok_iteE ok_iter_pure ok_letE ok_monoB
  ok_noOpE ok_noneE ok_op_sat ok_pairE ok_postQ ok_pureE ok_scalarOp ok_someE ok_spqrAssembleMsg
  ok_spqrParsePreamble ok_spqrStateJoin ok_spqrStateSplit ok_trivE ok_unitE sat_capShp_of_encode_le
  sat_spqrPrevEntry_any sessOpTagBits_length_le_20 shpEncCap spkDom_noTbl spkPureOnlyE_of_noOp
  spqrChainWorkShp spqrChain_noTbl spqrDirWorkShp spqrLinkWorkShp spqrVnWorkShp)

namespace Computational.Proofs.WordRAM.Session.SpkDrSimSpqr

/-! ## §2. `E2ECompLift` & `SpqrSim` (`spqrSendComp`, `spqrRecvComp`, `spqrSendAtomicC`, `spqrRecvAtomicC`) -/

section SpqrSimSOK

/-- Structural homomorphism interface unifying `liftCompEmpty` (`emptyE2EIface`) and
`liftCompCoins rfl` (`coinE2EIface`) on sample-free, query-free `e2eOps` programs. -/
structure E2ECompLift (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {ι_e : Type} {T_e : OracleSpec ι_e} (I_e : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T_e)
    {ι_a : Type} {T_a : OracleSpec ι_a} (I_a : Iface (atomicSig ℓ Pt) T_a) where
  lift : ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)},
    Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e Γ t →
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I_a
      (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  ret_eq : ∀ {Γ t} (e : Expr _ Γ t),
    lift (.ret e) =
      .ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) e)
  bind_eq : ∀ {Γ a b} (c : Comp _ I_e Γ a) (k : Comp _ I_e (a :: Γ) b),
    lift (.bind c k) = .bind (lift c) (lift k)
  ite_eq : ∀ {Γ t} (b : Expr _ Γ .bool) (c d : Comp _ I_e Γ t),
    lift (.ite b c d) = .ite (liftExpr b) (lift c) (lift d)
  caseOpt_eq : ∀ {Γ a t} (e : Expr _ Γ (.opt a)) (n : Comp _ I_e Γ t) (s : Comp _ I_e (a :: Γ) t),
    lift (.caseOpt e n s) = .caseOpt (liftExpr e) (lift n) (lift s)
  caseSum_eq : ∀ {Γ a b t} (e : Expr _ Γ (.sum a b))
    (l : Comp _ I_e (a :: Γ) t) (r : Comp _ I_e (b :: Γ) t),
    lift (.caseSum e l r) = .caseSum (liftExpr e) (lift l) (lift r)
  iter_eq : ∀ {Γ t} (m : ℕ) (e : Expr _ Γ t) (body : Comp _ I_e (t :: Γ) t),
    lift (.iter m e body) = .iter m (liftExpr e) (lift body)

/-- `E2ECompLift` instance for `liftCompEmpty` on `emptyE2EIface I_a`. -/
@[expose] def emptyE2ECompLift {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι_a : Type} {T_a : OracleSpec ι_a} (I_a : Iface (atomicSig ℓ Pt) T_a) :
    E2ECompLift ℓ Pt C K Dh encPt encT decT lam (emptyE2EIface I_a) I_a where
  lift := liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := I_a)
  ret_eq _ := rfl
  bind_eq _ _ := rfl
  ite_eq _ _ _ := rfl
  caseOpt_eq _ _ _ := rfl
  caseSum_eq _ _ _ := rfl
  iter_eq _ _ _ := rfl

/-- `E2ECompLift` instance for `liftCompCoins` on `coinE2EIface I_a`. -/
@[expose] def coinE2ECompLift {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι_a : Type} {T_a : OracleSpec ι_a} (I_a : Iface (atomicSig ℓ Pt) T_a)
    (hsmp : I_a.smp = atomicSamplers ℓ Pt) :
    E2ECompLift ℓ Pt C K Dh encPt encT decT lam (coinE2EIface I_a) I_a where
  lift := liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hsmp
  ret_eq _ := rfl
  bind_eq _ _ := rfl
  ite_eq _ _ _ := rfl
  caseOpt_eq _ _ _ := rfl
  caseSum_eq _ _ _ := rfl
  iter_eq _ _ _ := rfl

theorem ok_lift_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (h : CtxOK ctx P (.ret (liftExpr e)) Q B) :
    CtxOK ctx P (L.lift (.ret e)) Q B :=
  (L.ret_eq e).symm ▸ h

theorem ok_lift_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e Γ a}
    {k : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e (a :: Γ) b}
    {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) b).denote → Prop} {Bc Bk B : ℕ}
    (hc : CtxOK ctx P (L.lift c) Qa Bc)
    (hk : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (L.lift k)
      (fun ρ' y => Q (envTl ρ') y) Bk)
    (hB : Bc + Bk ≤ B := by omega) :
    CtxOK ctx P (L.lift (.bind c k)) Q B :=
  (L.bind_eq c k).symm ▸ ok_bind ctx hc hk hB

theorem ok_lift_ite {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {P Pt_true Pf_false : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (b : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (c d : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e Γ t)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {Bb Bbody B : ℕ}
    (hb : CtxOK ctx P (.ret (liftExpr b)) (fun ρ v => if v then Pt_true ρ else Pf_false ρ) Bb)
    (hc : CtxOK ctx (fun ρ => P ρ ∧ Pt_true ρ) (L.lift c) Q Bbody)
    (hd : CtxOK ctx (fun ρ => P ρ ∧ Pf_false ρ) (L.lift d) Q Bbody)
    (hB : Bb + Bbody ≤ B := by omega) :
    CtxOK ctx P (L.lift (.ite b c d)) Q B :=
  (L.ite_eq b c d).symm ▸ ok_ite ctx (liftExpr b) (L.lift c) (L.lift d)
    (Pt_true := Pt_true) (Pf_false := Pf_false) (Bb := Bb) (Bbody := Bbody) hb hc hd hB

theorem ok_lift_caseOpt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P Pn : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.opt a))
    (n : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e Γ t)
    (s : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) I_e (a :: Γ) t)
    {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret (liftExpr e)) (fun ρ v => match v with | none => Pn ρ | some x => Qa ρ x) Be)
    (hn : CtxOK ctx (fun ρ => P ρ ∧ Pn ρ) (L.lift n) Q Bbody)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (L.lift s)
      (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (L.lift (.caseOpt e n s)) Q B := by
  rw [L.caseOpt_eq]
  exact ok_caseOpt ctx (liftExpr e) (L.lift n) (L.lift s)
    (Pn := Pn) (Qa := Qa) (Be := Be) (Bbody := Bbody)
    (ok_postQ ctx he fun _ v _ hv => by cases v <;> exact hv) hn hs hB

section SpqrProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ePure" => Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp
local notation "eSig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "eOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "eB" => CryptoVerification.E2E.Costed.B
local notation "eU8" => CryptoVerification.E2E.Costed.U8
local notation "eU32" => CryptoVerification.E2E.Costed.U32
local notation "eU64" => CryptoVerification.E2E.Costed.U64
local notation "eBV256" => CryptoVerification.E2E.Costed.BV256
local notation "eBV512" => CryptoVerification.E2E.Costed.BV512
local notation "eChainT" => CryptoVerification.E2E.Costed.spqrChainT
local notation "eDirT" => CryptoVerification.E2E.Costed.spqrDirT
local notation "eLinkT" => CryptoVerification.E2E.Costed.spqrEpochLinkT
local notation "ePrevT" => CryptoVerification.E2E.Costed.spqrPrevEntryT
local notation "eParamsT" => CryptoVerification.E2E.Costed.spqrParamsT
local notation "ePartsT" => CryptoVerification.E2E.Costed.spqrStatePartsT
local notation "eVnT" => CryptoVerification.E2E.Costed.spqrVnT

private abbrev lExprSp {Γ : List (Ty eSig)} {t : Ty eSig} (e : Expr eOps Γ t) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) e

/-! ### Local SPQR combinators -/

private theorem ok_trivT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) (htriv : exprTrivFits e = true := by rfl) :
    CtxOK ctx P (.ret e) (fun _ _ => True) 0 :=
  ok_trivE ctx e htriv fun _ _ _ => trivial

private theorem ok_scT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (p : AtomicPureOp) (hp : isScalarPureOp p = true := by rfl)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (p.dom ℓ Pt))
    {Ba : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba) :
    CtxOK ctx P (.ret (sessPureOp p ea)) (fun _ _ => True) (Ba + 2 ^ 19) :=
  ok_scalarOp ctx p hp ea ha fun _ _ _ _ => trivial

private theorem ok_scLitT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (p : AtomicPureOp) (hp : isScalarPureOp p = true := by rfl)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (hdom : p.dom ℓ Pt = .unit := by rfl) :
    CtxOK ctx P (.ret (sessPureOp p (hdom ▸ (.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .unit)))) (fun _ _ => True) (2 ^ 19) := by
  have h : ∀ (t : Ty (atomicSig ℓ Pt)) (ht : t = .unit),
      CtxOK ctx P (.ret (ht ▸ (.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .unit))) (fun _ _ => True) 0 := by
    rintro _ rfl; exact ok_unitE ctx
  exact ok_monoB ctx (ok_scT ctx p hp (hdom ▸ (.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .unit)) (h _ hdom))

private theorem ok_pairT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ b)
    {Ba Bb : ℕ} (ha : CtxOK ctx P (.ret ea) (fun _ _ => True) Ba)
    (hb : CtxOK ctx P (.ret eb) (fun _ _ => True) Bb) :
    CtxOK ctx P (.ret (.pair ea eb)) (fun _ _ => True) (Ba + Bb) :=
  ok_postQ ctx (ok_pairE ctx ea eb ha hb) (fun _ _ _ _ => trivial) le_rfl

private theorem ok_iteT (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    {Q : Env Γ → t.denote → Prop} {Bb Bbody B : ℕ}
    (hb : CtxOK ctx P (.ret b) (fun _ _ => True) Bb)
    (hc : CtxOK ctx (fun ρ => P ρ ∧ True) c Q Bbody)
    (hd : CtxOK ctx (fun ρ => P ρ ∧ True) d Q Bbody)
    (hB : Bb + Bbody ≤ B := by omega) :
    CtxOK ctx P (.ite b c d) Q B :=
  ok_ite ctx b c d (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (ok_postQ ctx hb fun _ _ _ _ => ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)) hc hd hB

private theorem ok_caseOpt_none (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) (.opt u))
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → Option u.denote → Prop} {Be Bbody B : ℕ}
    (he : CtxOK ctx P (.ret e) (fun ρ v => match v with | none => True | some x => Qa ρ x) Be)
    (hs : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hQn : ∀ ρ, P ρ → Q ρ none := by first | (intro _ _; exact trivial) | (intro _ _ _ h; exact nomatch h))
    (hB : Be + Bbody ≤ B := by omega) :
    CtxOK ctx P (.caseOpt e (.ret .none) s) Q B :=
  ok_caseOpt ctx e (.ret .none) s (Pn := fun _ => True) he (ok_noneE ctx fun ρ ⟨hp, _⟩ => hQn ρ hp) hs hB

private theorem ok_triv_opt (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    {Qa : Env Γ → a.denote → Prop} (htriv : exprTrivFits e = true := by rfl)
    (hQ : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x) :
    CtxOK ctx P (.ret e) (fun ρ v => match v with | none => True | some x => Qa ρ x) 0 :=
  ok_trivE ctx e htriv fun ρ hp _ => by cases hv : e.eval ρ with | none => exact trivial | some x => exact hQ ρ x hp hv

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_of_opt_some {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {o : Option t.denote} {x : t.denote}
    (h : Sat (aEnc ℓ Pt) (.opt t) s o) (hx : o = some x) : Sat (aEnc ℓ Pt) t s x := by
  rw [hx] at h; exact h

private theorem ok_chainNextKey_sat (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (sB : Shp (B (ℓ := ℓ) (Pt := Pt) 32))
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 32) U32)) {Bq : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => Sat (aEnc ℓ Pt) (.prod (B 32) U32) (sB, (1, 32)) x) 0)
    (hBq : 97 * (21 + (sB.2 + 32)) + 1350000 ≤ Bq := by omega) :
    CtxOK ctx P (.ret (.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inr .spqrChainNextKey) ea))
      (fun _ y => Sat (aEnc ℓ Pt) (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256))))
        (capShp ℓ Pt 2048 (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256))))) y) Bq :=
  ok_monoB ctx (ok_op_sat ctx (.inr .spqrChainNextKey) (.spqr .spqrChainNextKey) (fun h => nomatch h) rfl rfl
    (sB, (1, 32)) ea (Ba := 0) (Bq := Bq) ha
    (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps, ReductionDsl.AtomicSpqrKemOp.dom,
          ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap, B, U32]; omega)
    (fun _ _ _ _ hsat => hsat))

private theorem ok_emptyB32_sat (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {c1 c2 : ℕ} (h1 : 1 ≤ c1 := by decide) (h2 : 1 ≤ c2 := by decide) :
    CtxOK ctx P (.ret (sessPureOp (.bytesLit 32 []) .unit)) (fun _ v => Sat (aEnc ℓ Pt) (B 32) (c1, c2) v) (2 ^ 19) :=
  ok_monoB ctx (ok_scalarOp ctx (.bytesLit 32 []) rfl .unit (ok_unitE ctx)
    fun _ _ _ _ => ⟨by show (0 + 32 - 1) / 32 ≤ c1; omega, by show 1 ≤ c2; omega⟩)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_bv_256 (x : BitVec 256) : Sat (aEnc ℓ Pt) BV256 (1, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_opt_bv256 (x : Option (BitVec 256)) : Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) x := by
  cases x with | none => exact trivial | some s => exact sat_bv_256 s

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem spqrStateSplit_parts_post (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {parts : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp parts) :
    Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) parts.1 ∧
      Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp parts.2.1 ∧
      (∀ ch, parts.2.2 = some ch → SpqrChainRaw ℓ Pt ch) := by
  refine ⟨?_, h.2.1, fun ch hch => ?_⟩
  · cases h1 : parts.1 with
    | none => exact trivial
    | some v1 => have hv1 := sat_of_opt_some h.1 h1; exact ⟨hv1.1.trans (by decide : 2000 ≤ 200000), hv1.2.trans (by decide : 576001 ≤ 2 ^ 20)⟩
  · have h22 := sat_of_opt_some h.2.2 hch
    have henc : (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode ch).length ≤ 2 ^ 23 :=
      (bitCodec_encode_len_le_shpEncCap spqrChainT spqrChain_noTbl spqrStatePartsConstShp.2.2 ch h22).trans
        (by dsimp only [spqrChainT, spqrParamsT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT, B, U8, U32, U64, BV256, spqrStatePartsConstShp, shpEncCap]; decide)
    exact ⟨sat_capShp_of_encode_le hPt768 spqrChainT spqrChain_noTbl rfl ch henc, henc⟩

/-- `ctx.OK` for `spqrResolveChainComp` (`≤ Bvn + Bch + 2 ^ 36 + 2 ^ 20`). -/
theorem ok_spqrResolveChainComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr eOps Γ (.opt eVnT)) (ch? : Expr eOps Γ (.opt eChainT)) {Bvn Bch : ℕ}
    (hvn : ctx.OK P (.ret (liftExpr vn?)) (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp v) Bvn)
    (hch : ctx.OK P (.ret (liftExpr ch?)) (fun _ c => ∀ ch, c = some ch → SpqrChainRaw ℓ Pt ch) Bch) :
    ctx.OK P (L.lift (spqrResolveChainComp I_e vn? ch?))
      (fun _ c => ∀ ch, c = some ch → SpqrChainRaw ℓ Pt ch) (Bvn + Bch + 2 ^ 36 + 2 ^ 20) := by
  unfold spqrResolveChainComp spqrChainFromVnC
  rw [L.caseOpt_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq, L.ret_eq]; change CtxOK ctx _ _ _ _
  refine ok_caseOpt ctx (liftExpr ch?) _ _ (Pn := fun _ => True) (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := Bch) (Bbody := Bvn + (2 ^ 36 + 2 ^ 20))
    (ok_postQ ctx hch fun _ c _ hc => by cases c with | none => exact trivial | some ch => exact hc ch rfl)
    (ok_caseOpt_none ctx (liftExpr vn?) _ (Qa := fun _ vn => Sat (aEnc ℓ Pt) spqrVnT spqrVnWorkShp vn)
      (Be := Bvn) (Bbody := 2 ^ 36 + 2 ^ 20)
      (SessOK.conseq hvn (fun _ h => h.1) (fun _ v _ hv => by cases v with | none => exact trivial | some vn => exact hv) le_rfl)
      (ok_monoB ctx (ok_op_sat ctx (.inr .spqrChainFromVn) (.spqr .spqrChainFromVn) (fun h => nomatch h) rfl rfl
        spqrVnWorkShp (.var .zero) (Ba := 0) (Bq := 2 ^ 36 + 2 ^ 20)
        (ok_trivE ctx (.var .zero) rfl fun ρ' ⟨_, hv⟩ _ => by cases ρ'; exact hv)
        (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps, ReductionDsl.AtomicSpqrKemOp.dom,
              ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap, spqrVnWorkShp, spqrVnT, B, U32]; omega)
        (fun _ y _ hly hsat ch hch_eq => by
          subst hch_eq; refine ⟨hsat, ?_⟩
          change (true :: ((spqrChainT.bitCodec spqrChain_noTbl).encode ch)).length ≤ 2 ^ 23 at hly
          simp only [List.length_cons] at hly; omega))))
    (ok_trivE ctx (.some (.var .zero)) rfl fun ρ' ⟨_, hraw⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact fun _ h => (Option.some.inj h) ▸ hraw)

/-- `ctx.OK` for `spqrAddEpochOptComp` (`≤ Bch + Bep + 2 ^ 36 + 2 ^ 35 + 2 ^ 30`). -/
theorem ok_spqrAddEpochOptComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr eOps Γ eChainT) (epSec? : Expr eOps Γ (.opt (.prod eU64 eBV256))) {Bch Bep : ℕ}
    (hch : ctx.OK P (.ret (liftExpr ch)) (fun _ c => SpqrChainRaw ℓ Pt c) Bch)
    (hep : ctx.OK P (.ret (liftExpr epSec?)) (fun _ _ => True) Bep) :
    ctx.OK P (L.lift (spqrAddEpochOptComp I_e ch epSec?))
      (fun _ c => ∀ ch', c = some ch' → SpqrChainRaw ℓ Pt ch') (Bch + Bep + 2 ^ 36 + 2 ^ 35 + 2 ^ 30) := by
  unfold spqrAddEpochOptComp spqrChainAddEpochC
  rw [L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.ret_eq, L.ret_eq]; change CtxOK ctx _ _ _ _
  refine ok_bind (Bk := 2 ^ 36 + 2 ^ 35 + 2 ^ 30) ctx (ok_pairE ctx (liftExpr ch) (liftExpr epSec?) hch hep) ?_
  refine ok_caseOpt ctx (.snd (.var .zero)) _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 30)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun _ _ _ _ => trivial)
    (ok_trivE ctx (.some (.fst (.var .zero))) rfl fun ρ' ⟨⟨_, hraw, _⟩, _⟩ _ => by
      rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact fun _ h => (Option.some.inj h) ▸ hraw) ?_
  refine ok_bind (Bk := 0) ctx
    (ctx.ok_op (.inr .spqrChainAddEpoch) (.spqr .spqrChainAddEpoch) (fun h => nomatch h) rfl
      (.pair (.fst (.var (.succ .zero))) (.var .zero))
      (Qa := fun _ x => (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode x.1).length ≤ 2 ^ 23)
      (Q := fun _ (y : Bool × Option (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) => ∀ ch', y.2 = some ch' → SpqrChainRaw ℓ Pt ch')
      (Ba := 0) (Bq := 2 ^ 36 + 2 ^ 35 + 2 ^ 30)
      (ok_trivE ctx (.pair (.fst (.var (.succ .zero))) (.var .zero)) rfl fun ρ'' ⟨⟨_, hraw, _⟩, _⟩ _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hraw.2)
      (fun _ x _ hx => by
        let hntDom := spkDom_noTbl (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (.inr .spqrChainAddEpoch) (.spqr .spqrChainAddEpoch) rfl
        have htag := sessOpTagBits_length_le_20 (.spqr .spqrChainAddEpoch) (fun _ h => nomatch h)
        have hdom : ((((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom (.inr .spqrChainAddEpoch)).bitCodec hntDom).encode x).length ≤ 2 ^ 23 + 320 := by
          have hc1 : (BitCodec.encode x.2.1).length = 64 := encode_bv_length _
          have hc2 : (BitCodec.encode x.2.2).length = 256 := encode_bv_length _
          change (((spqrChainT (ℓ := ℓ) (Pt := Pt)).bitCodec spqrChain_noTbl).encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)).length ≤ _
          simp only [List.length_append, hc1, hc2]; omega
        have hmul := Nat.mul_le_mul_left (spkOpDomSlope (.spqr .spqrChainAddEpoch)) (Nat.add_le_add (Nat.add_le_add_left htag 1) hdom)
        dsimp only [spkOpDomSlope, spkOpQConst] at hmul ⊢; omega)
      (fun _ _ y _ _ hly => by
        let hadmCod := adm_noTbl _ (spkCod_adm (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (.inr .spqrChainAddEpoch) (.spqr .spqrChainAddEpoch) rfl)
        rw [(sLayPt_layEnc_eq_sLay _ hadmCod y).trans (sLay_layEnc _ hadmCod y)] at hly
        dsimp only [spkOpCapTight] at hly
        intro ch' hch'
        have hsat := (sat_capShp_of_encode_le ctx.hPt768 (.prod .bool (.opt (spqrChainT (ℓ := ℓ) (Pt := Pt)))) ⟨trivial, spqrChain_noTbl⟩ rfl y hly).2
        rw [hch'] at hsat; refine ⟨hsat, ?_⟩
        change (BitCodec.encode y.1 ++ (((Ty.opt spqrChainT).bitCodec spqrChain_noTbl).encode y.2)).length ≤ 2 ^ 23 at hly
        rw [List.length_append, hch'] at hly
        change _ + (true :: ((spqrChainT.bitCodec spqrChain_noTbl).encode ch')).length ≤ 2 ^ 23 at hly
        simp only [List.length_cons] at hly; omega))
    (ok_trivE ctx (.snd (.var .zero)) rfl fun ρ''' ⟨_, hq⟩ _ => by rcases ρ''' with _ | ⟨_, _⟩; exact hq)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem noPtEqE_linksClear {Γ : List (Ty eSig)} (n : Expr eOps Γ .nat) (links : Expr eOps Γ (.list eLinkT))
    (hn : noPtEqE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) n) = true)
    (hl : noPtEqE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) links) = true) :
    noPtEqE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (linksClearSendPrefixExpr n links)) = true := by
  dsimp only [linksClearSendPrefixExpr, lExprSp, liftExpr]
  change ((noPtEqE (liftExpr n) && noPtEqE (liftExpr links)) && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hn, hl⟩, rfl⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem spkPureOnlyE_linksClear {Γ : List (Ty eSig)} (n : Expr eOps Γ .nat) (links : Expr eOps Γ (.list eLinkT))
    (hn : spkPureOnlyE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) n) = true)
    (hl : spkPureOnlyE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) links) = true) :
    spkPureOnlyE (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (linksClearSendPrefixExpr n links)) = true := by
  dsimp only [linksClearSendPrefixExpr, lExprSp, liftExpr]
  change ((spkPureOnlyE (liftExpr n) && spkPureOnlyE (liftExpr links)) && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hn, hl⟩, rfl⟩

/-- Prep branch of `ok_spqrChainSendKeyComp` (split out so each decl stays within budget). -/
private theorem ok_spqrChainSendKeyComp_prep (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop} :
    CtxOK ctx (Γ := liftCtx (Pt := Pt) (.nat :: .prod eChainT eU64 :: Γ))
      (fun ρ' => ((P (envTl (envTl ρ')) ∧ SpqrChainRaw ℓ Pt (envHd (envTl ρ')).1 ∧ True) ∧ True) ∧ envHd ρ' ≤ 2 ^ 23 / 3)
      (Comp.ret (liftExpr (Γ := .nat :: .prod eChainT eU64 :: Γ)
        (Expr.ite (ePure .u64Eq (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.snd .v1)))
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.pair (.fst (.snd (.snd (.fst .v1)))) .v0))
          (.letE (.sub .v0 (.nat 1)) (.letE (.sub .v1 .v0)
            (.pair (.snd .v3) (.pair (linksClearSendPrefixExpr .v0 (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3)))))) .v0)))))))
      (fun _ (pv : (Ty.prod U64 (.prod (.list spqrEpochLinkT) .nat) : Ty (atomicSig ℓ Pt)).denote) =>
        ∀ x ∈ pv.2.1, Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) x)
      (2 ^ 19 + 2 ^ 22) := by
  let t0Csk : Ty eSig := .prod eChainT eU64
  let Γ4 : List (Ty eSig) := .nat :: .nat :: .nat :: t0Csk :: Γ
  let eDrop : Expr eOps Γ4 (.list eLinkT) := listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3))))
  dsimp only [liftExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr,
    Expr.v0, Expr.v1, Expr.v3, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine ok_iteE ctx _ _ _ (Bb := 2 ^ 19) (Bbody := 2 ^ 22) (ok_scT ctx .u64Eq rfl _ (ok_trivT ctx _))
    (ok_trivE ctx _ rfl fun ρ2 h2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact h2.1.1.2.1.1.2.2.1.2)
    (ok_letE (Qa := fun _ d1 => d1 ≤ 2 ^ 23 / 3) (Ba := 0) (Bb := 2 ^ 22) ctx _ _
      (ok_trivE ctx _ rfl fun ρ2 ⟨_, hidx⟩ _ => by rcases ρ2 with _ | ⟨idx, _⟩; exact (Nat.sub_le idx 1).trans hidx)
      (ok_letE (Qa := fun _ _ => True) (Ba := 0) (Bb := 2 ^ 22) ctx _ _ (ok_trivT ctx _)
        (ok_pureE ctx (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.pair (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (linksClearSendPrefixExpr .v0 eDrop)) (.var .zero)))
          (by have hd : exprNoOp (lExprSp (Γ := Γ4) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eDrop) = true := exprNoOp_liftExpr eDrop rfl
              exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨noPtEqE_linksClear .v0 eDrop rfl (noPtEqE_of_noOp _ hd), rfl⟩⟩)
          (by have hd : exprNoOp (lExprSp (Γ := Γ4) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eDrop) = true := exprNoOp_liftExpr eDrop rfl
              exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨spkPureOnlyE_linksClear .v0 eDrop rfl (spkPureOnlyE_of_noOp _ hd), rfl⟩⟩)
          fun ρ4 h4 hρ4 => by
            have hraw : SpqrChainRaw ℓ Pt (envHd (envTl (envTl (envTl ρ4)))).1 := h4.1.1.1.1.2.1
            have hdrop := fw_listDropExpr (Γ := Γ4) ctx 4 (by decide) .v1 (.fst (.snd (.snd (.fst .v3)))) ρ4
              (Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt)) (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩
              ⟨trivial, le_rfl, by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hraw.1.2.2.1.2⟩
            have hclr := fw_linksClearSendPrefixExpr (Γ := Γ4) ctx .v0 eDrop ρ4 hρ4 (Bn := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨hdrop.1, hdrop.2.1, hdrop.2.2.2.2⟩
            exact ⟨⟨trivial, hclr.1, trivial⟩, le_trans (Nat.add_le_add_left (Nat.add_le_add_right hclr.2.1 0) 0) (by omega), hclr.2.2.2⟩)))

/-- `ctx.OK` for `spqrChainSendKeyComp` (`≤ Bch + Bep + 2 ^ 31`). -/
theorem ok_spqrChainSendKeyComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr eOps Γ eChainT) (epoch : Expr eOps Γ eU64) {Bch Bep : ℕ}
    (hch : ctx.OK P (.ret (liftExpr ch)) (fun _ c => SpqrChainRaw ℓ Pt c) Bch)
    (hep : ctx.OK P (.ret (liftExpr epoch)) (fun _ _ => True) Bep) :
    ctx.OK P (L.lift (spqrChainSendKeyComp I_e ch epoch))
      (fun _ y => ∀ p, y = some p → SpqrChainJoinable ℓ Pt p.1) (Bch + Bep + 2 ^ 31) := by
  unfold spqrChainSendKeyComp spqrChainNextKeyC
  rw [L.bind_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.ret_eq,
    L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Csk : Ty eSig := .prod eChainT eU64
  refine ok_bind (Bk := 2 ^ 19 + (2 ^ 30 + 2 ^ 24)) ctx (ok_pairE ctx (liftExpr ch) (liftExpr epoch) hch hep) ?_
  refine ok_iteT ctx (lExprSp (Γ := t0Csk :: Γ) (ePure .u64Lt (.pair (.snd .v0) (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))))))
    (.ret .none) _ (Bb := 2 ^ 19) (Bbody := 2 ^ 30 + 2 ^ 24) (ok_scT ctx .u64Lt rfl _ (ok_trivT ctx _))
    (ok_noneE ctx fun _ _ p hp => nomatch hp) ?_
  let eIdx := lExprSp (Γ := t0Csk :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (spqrEpochIdxExpr (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.snd .v0))
  have hlks_cap : 2 ^ 23 / (1 + minEncBits (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) = 2 ^ 23 / 3 := by dsimp only [spqrEpochLinkT, minEncBits]
  refine ok_caseOpt_none (a := .nat) ctx eIdx _ (Qa := fun _ idx => idx ≤ 2 ^ 23 / 3)
    (Be := 2 ^ 21) (Bbody := 2 ^ 30 + 2 ^ 23)
    (ok_pureE ctx eIdx rfl rfl fun ρ1 ⟨⟨_, hraw, _⟩, _⟩ hρ1 => by
      rcases ρ1 with _ | ⟨⟨c0, e0⟩, _⟩
      have hf := fw_spqrEpochIdxExpr ctx (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.snd .v0) _ hρ1
        (Bc := 0) (Bl := 0) (Be := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      refine ⟨hf.1, by have := hf.2.1; omega, ?_⟩
      cases hev : eIdx.eval (.cons (c0, e0) _) with
      | none => exact trivial
      | some idx => exact (hf.2.2 idx hev).trans (hlks_cap ▸ hraw.1.2.2.1.1)) ?_
  let prepT : Ty (atomicSig ℓ Pt) := .prod U64 (.prod (.list spqrEpochLinkT) .nat)
  refine ok_bind (Qa := fun _ (pv : prepT.denote) => ∀ x ∈ pv.2.1, Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) x)
    (Bc := 2 ^ 19 + 2 ^ 22) (Bk := 2 ^ 30 + 2 ^ 20) ctx (ok_spqrChainSendKeyComp_prep ctx) ?_
  dsimp only [prepT]
  let Γ3 : List (Ty eSig) := .prod eU64 (.prod (.list eLinkT) .nat) :: .nat :: t0Csk :: Γ
  let eGet := lExprSp (Γ := Γ3) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (listGetExpr 4 (.snd (.snd .v0)) (.fst (.snd .v0)))
  change CtxOK ctx (P := (_ : Env (liftCtx (Pt := Pt) Γ3) → Prop)) _ _ _
  refine ok_caseOpt_none (a := liftTy (Pt := Pt) eLinkT) ctx eGet _
    (Qa := fun _ lk => Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk) (Be := 0) (Bbody := 2 ^ 30 + 2 ^ 20)
    (ok_noOpE (B := 0) ctx eGet (exprNoOp_liftExpr (Γ := Γ3) (listGetExpr 4 (.snd (.snd .v0)) (.fst (.snd .v0))) rfl)
      fun ρ3 ⟨_, hprep⟩ _ => by
        have hg := fw_listGetExpr (Γ := Γ3) ctx 4 (by decide) (.snd (.snd .v0)) (.fst (.snd .v0)) ρ3
          (Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt)) (Bi := 0) (Bl := 0) ⟨trivial, le_rfl⟩
          ⟨trivial, le_rfl, by dsimp only [Γ3, liftCtx, liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]; simp only [env_get_zero_eq]; exact hprep⟩
        exact ⟨hg.1, by cases hget : eGet.eval ρ3 with | none => exact trivial | some lk => exact hg.2.2 lk hget⟩) ?_
  refine ok_caseOpt_none (a := spqrDirT) ctx (.fst (.var .zero)) _
    (Qa := fun _ sd => Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) sd) (Be := 0) (Bbody := 2 ^ 30 + 2 ^ 20)
    (ok_triv_opt ctx (.fst (.var .zero)) rfl fun ρ4 sd ⟨_, hlk⟩ h1 => by rcases ρ4 with _ | ⟨lk, _⟩; exact sat_of_opt_some hlk.1 h1) ?_
  let nkOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U32 BV256)
  let nkOutShp : Shp nkOutT := capShp ℓ Pt 2048 nkOutT
  refine ok_bind (Bk := 0) ctx
    (ok_chainNextKey_sat ctx (2 ^ 23 / 9 + 1, 2 ^ 23) (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero))) (Bq := 2 ^ 30)
      (ok_trivE ctx _ rfl fun ρ5 ⟨_, hsd⟩ _ => by rcases ρ5 with _ | ⟨_, _⟩; exact ⟨hsd.2.1, hsd.1⟩)) ?_
  let Γ7 : List (Ty eSig) := .prod (eB 32) (.prod eU32 eBV256) :: .prod .bool (.opt (.prod (eB 32) (.prod eU32 eBV256))) :: eDirT :: eLinkT :: Γ3
  let eFin0 : Expr eOps Γ7 (.prod eChainT (.prod eU32 eBV256)) :=
    .pair (.pair (.fst (.fst .v6)) (.pair (.fst (.snd (.fst .v6)))
      (.pair (listSetExpr 4 (.snd (.snd .v4)) (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3)) (.fst (.snd .v4)))
        (.pair (.fst (.snd (.snd (.snd (.fst .v6))))) (.pair (.fst .v4) (.snd (.snd (.snd (.snd (.snd (.fst .v6))))))))))) (.snd .v0)
  refine ok_caseOpt_none ctx (.snd (.var .zero)) (.ret (.some (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eFin0)))
    (Qa := fun _ nk => Sat (aEnc ℓ Pt) nkOutT nkOutShp nk) (Be := 0) (Bbody := 0)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ6 nk ⟨_, hnk⟩ h2 => by rcases ρ6 with _ | ⟨_, _⟩; exact sat_of_opt_some hnk.2 h2) ?_
  dsimp only [nkOutT]; change CtxOK ctx (P := (_ : Env (liftCtx (Pt := Pt) Γ7) → Prop)) _ _ _
  refine ok_postQ (B := 0) (B' := 0) ctx
    (ok_someE (Qa := fun _ p => SpqrChainJoinable ℓ Pt p.1) ctx (lExprSp eFin0)
      (ok_noOpE (B := 0) ctx (lExprSp eFin0) (exprNoOp_liftExpr (Γ := Γ7) eFin0 rfl)
        fun ρ7 ⟨⟨⟨⟨⟨⟨⟨⟨_, hraw, _⟩, _⟩, _⟩, hprep⟩, hlk⟩, hsd⟩, _⟩, hnk⟩ _ => by
          let nk := envHd ρ7; let sd := envHd (envTl (envTl ρ7)); let lk := envHd (envTl (envTl (envTl ρ7)))
          let pv := envHd (envTl (envTl (envTl (envTl ρ7))))
          have hsd' : Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) (nk.2.1, (nk.1, sd.2.2)) :=
            ⟨hnk.2.1, ⟨hnk.1.1.trans (by dsimp only [nkOutShp, nkOutT, spqrDirWorkShp, spqrDirT, capShp, minEncBits, B]; decide),
              hnk.1.2.trans (by dsimp only [nkOutShp, nkOutT, spqrDirWorkShp, spqrDirT, capShp, minEncBits, B]; decide)⟩, hsd.2.2⟩
          have hset := fw_listSetExpr (Γ := Γ7) ctx 4 (by decide) (.snd (.snd .v4))
            (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3)) (.fst (.snd .v4)) ρ7
            (Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt)) (Bi := 0) (Bv := 0) (Bl := 0) ⟨trivial, le_rfl⟩
            ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, le_rfl, by dsimp only [Γ7, Γ3, liftCtx, liftExpr, Expr.v0, Expr.v2, Expr.v3, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]; simp only [env_get_succ_eq, env_get_zero_eq]; exact ⟨hsd', hlk.2⟩⟩
            ⟨trivial, le_rfl, by dsimp only [Γ7, Γ3, liftCtx, liftExpr, Expr.v4, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]; simp only [env_get_succ_eq, env_get_zero_eq]; exact hprep⟩
          refine ⟨⟨⟨trivial, trivial, hset.1, trivial, trivial, trivial⟩, trivial⟩, ?_⟩
          dsimp only [Γ7, Γ3, liftCtx, eFin0, lExprSp, liftExpr, Expr.v0, Expr.v4, Expr.v6, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]
          simp only [env_get_succ_eq, env_get_zero_eq]
          exact ⟨⟨hraw.1.1, hraw.1.2.1, ⟨hset.2.2.1.trans (by dsimp only [spqrChainWorkShp, spqrEpochLinkT, capShp, minEncBits]; decide), hset.2.2.2.2⟩,
            hraw.1.2.2.2.1, ⟨le_rfl, by change (BitCodec.encode pv.1).length ≤ 64; rw [encode_bv_length]⟩, hraw.1.2.2.2.2.2⟩, Or.inl hset.2.2.1⟩))
    (fun _ _ _ ⟨_, hv, hq⟩ p hp => by rw [hv] at hp; exact (Option.some.inj hp) ▸ hq)

/-- `ctx.OK` for `spqrRunSendChainComp` (`≤ Bvn + Bch + Bep + Bm + 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32`). -/
theorem ok_spqrRunSendChainComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr eOps Γ (.opt eVnT)) (ch? : Expr eOps Γ (.opt eChainT))
    (epSec? : Expr eOps Γ (.opt (.prod eU64 eBV256))) (msgEpoch : Expr eOps Γ eU64) {Bvn Bch Bep Bm : ℕ}
    (hvn : ctx.OK P (.ret (liftExpr vn?)) (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp v) Bvn)
    (hch : ctx.OK P (.ret (liftExpr ch?)) (fun _ c => ∀ ch, c = some ch → SpqrChainRaw ℓ Pt ch) Bch)
    (hep : ctx.OK P (.ret (liftExpr epSec?)) (fun _ _ => True) Bep)
    (hm : ctx.OK P (.ret (liftExpr msgEpoch)) (fun _ _ => True) Bm) :
    ctx.OK P (L.lift (spqrRunSendChainComp I_e vn? ch? epSec? msgEpoch))
      (fun _ y => ∀ p, y = some p → SpqrChainJoinable ℓ Pt p.1) (Bvn + Bch + Bep + Bm + 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32) := by
  unfold spqrRunSendChainComp
  rw [L.bind_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ite_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Send : Ty eSig := .prod (.prod (.opt eVnT) (.opt eChainT)) (.prod (.opt (.prod eU64 eBV256)) eU64)
  refine ok_bind (Bk := 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 32) ctx (ok_pairE ctx _ _ (ok_pairE ctx _ _ hvn hch) (ok_pairE ctx _ _ hep hm)) ?_
  refine ok_bind (Bk := 2 ^ 36 + 2 ^ 35 + 2 ^ 31 + 2 ^ 30 + 2 ^ 24) ctx
    (ok_spqrResolveChainComp (Γ := t0Send :: Γ) ctx L (.fst (.fst .v0)) (.snd (.fst .v0)) (Bvn := 0) (Bch := 0)
      (ok_trivE ctx _ rfl fun ρ1 ⟨_, ⟨hv, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hv)
      (ok_trivE ctx _ rfl fun ρ1 ⟨_, ⟨_, hc⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hc)) ?_
  refine ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 31 + 2 ^ 30 + 2 ^ 24)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ2 ch ⟨_, hc⟩ h => by rcases ρ2 with _ | ⟨_, _⟩; exact hc ch h) ?_
  refine ok_bind (Bk := 2 ^ 31 + 2 ^ 24) ctx
    (ok_spqrAddEpochOptComp (Γ := eChainT :: .opt eChainT :: t0Send :: Γ) ctx L .v0 (.fst (.snd .v2)) (Bch := 0) (Bep := 0)
      (ok_trivE ctx (.var .zero) rfl fun ρ3 ⟨_, hraw⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hraw) (ok_trivT ctx _)) ?_
  refine ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := 0) (Bbody := 2 ^ 31 + 2 ^ 24)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ4 ch ⟨_, hc⟩ h => by rcases ρ4 with _ | ⟨_, _⟩; exact hc ch h) ?_
  let Γ5 : List (Ty eSig) := eChainT :: .opt eChainT :: eChainT :: .opt eChainT :: t0Send :: Γ
  refine ok_iteT ctx (lExprSp (Γ := Γ5) (ePure .u64Eq (.pair (.snd (.snd .v4)) (ePure (.u64Lit 0#64) .unit))))
    (.ret .none) _ (Bb := 2 ^ 20) (Bbody := 2 ^ 31 + 2 ^ 20)
    (ok_monoB ctx (ok_scT ctx .u64Eq rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u64Lit 0#64)))))
    (ok_noneE ctx fun _ _ p hp => nomatch hp)
    (ok_monoB ctx (ok_spqrChainSendKeyComp (Γ := Γ5) ctx L .v0 (ePure .u64Sub (.pair (.snd (.snd .v4)) (ePure (.u64Lit 1#64) .unit)))
      (Bch := 0) (Bep := 2 * 2 ^ 19)
      (ok_trivE ctx (.var .zero) rfl fun ρ5 ⟨⟨_, hraw⟩, _⟩ _ => by rcases ρ5 with _ | ⟨_, _⟩; exact hraw)
      (ok_monoB ctx (ok_scT ctx .u64Sub rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u64Lit 1#64)))))))

/-- `ctx.OK` for `spqrSendComp` (`≤ Be + 3 * 2 ^ 36 + 2 ^ 35`), delivering
`pq'` `≤ 9 * 352000 + 1` bits and `pqMsg` `≤ 865` bits (`≤ 96` bytes). -/
theorem ok_spqrSendComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr eOps Γ (.prod (eB 32) eBV512)) {Be : ℕ}
    (he : ctx.OK P (.ret (liftExpr e)) (fun _ x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 2 ^ 25) Be) :
    ctx.OK P (L.lift (spqrSendComp I_e e))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.prod (.opt BV256) (B 32)))) ((11000, 9 * 352000 + 1), ((1, 256), (3, 865))) y)
      (Be + 3 * 2 ^ 36 + 2 ^ 35) := by
  unfold spqrSendComp spqrBraidSendC
  rw [L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq,
    L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq, L.ret_eq]; change CtxOK ctx _ _ _ _
  refine ok_bind (Bk := 2 ^ 30 + (2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 34 + 2 ^ 33)) ctx he ?_
  refine ok_caseOpt_none ctx (sessPureOp .spqrStateSplit (.fst (.var .zero))) _
    (Qa := fun _ parts => Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp parts)
    (Be := 2 ^ 30) (Bbody := 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 34 + 2 ^ 33)
    (ok_postQ ctx (ok_spqrStateSplit ctx (.fst (.var .zero)) (Ba := 0)
        (ok_trivE ctx (.fst (.var .zero)) rfl fun ρ1 ⟨_, h1⟩ _ => by rcases ρ1 with _ | ⟨_, _⟩; exact h1))
      fun _ y _ hy => by cases y with | none => exact trivial | some _ => exact hy) ?_
  refine ok_caseOpt (a := B 32) ctx (.fst (.var .zero))
    (.ret (.some (.pair (sessPureOp (.bytesLit 32 []) .unit) (.pair .none (sessPureOp (.bytesLit 32 []) .unit))))) _
    (Pn := fun _ => True) (Qa := fun _ v1 => Sat (aEnc ℓ Pt) (B 32) (2000, 576001) v1)
    (Be := 0) (Bbody := 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 34 + 2 ^ 33)
    (ok_triv_opt ctx (.fst (.var .zero)) rfl fun ρ2 v1 ⟨_, hp⟩ h1 => by rcases ρ2 with _ | ⟨_, _⟩; exact sat_of_opt_some hp.1 h1)
    (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _ (ok_emptyB32_sat (c1 := 11000) (c2 := 9 * 352000 + 1) ctx) (ok_pairE ctx _ _
      (ok_noneE ctx (Q := fun _ v => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) v) (B := 0) fun _ _ => trivial) (ok_emptyB32_sat (c1 := 3) (c2 := 865) ctx))))
      fun _ _ _ ⟨_, hv, h1, h2, h3⟩ => by subst hv; exact ⟨h1, h2, h3⟩) ?_
  let braidOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U64 (.prod (.opt (.prod U64 BV256)) (B 64)))
  let braidOutShp : Shp braidOutT := capShp ℓ Pt (2 ^ 20) braidOutT
  refine ok_bind (Bk := 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 33) ctx
    (ok_op_sat ctx (.inr .spqrBraidSend) (.spqr .spqrBraidSend) (fun h => nomatch h) rfl rfl ((2000, 576001), (2, 512))
      (.pair (.var .zero) (.snd (.var (.succ (.succ .zero))))) (Ba := 0) (Bq := 2 ^ 34)
      (ok_trivE ctx _ rfl fun ρ3 ⟨_, hv1⟩ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩
        exact ⟨hv1, le_rfl, by change (BitCodec.encode inp.2).length ≤ 512; rw [encode_bv_length]⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps, ReductionDsl.AtomicSpqrKemOp.dom, ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap, B, BV512]; omega)
      (fun _ _ _ _ hsat => hsat)) ?_
  refine ok_caseOpt_none ctx (.snd (.var .zero)) _ (Qa := fun _ bo => Sat (aEnc ℓ Pt) braidOutT braidOutShp bo)
    (Be := 0) (Bbody := 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 33)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ4 bo ⟨_, hbo⟩ h2 => by rcases ρ4 with _ | ⟨_, _⟩; exact sat_of_opt_some hbo.2 h2) ?_
  let Γ5 : List (Ty eSig) := .prod (eB 32) (.prod eU64 (.prod (.opt (.prod eU64 eBV256)) (eB 64))) ::
    .prod .bool (.opt (.prod (eB 32) (.prod eU64 (.prod (.opt (.prod eU64 eBV256)) (eB 64))))) :: eB 32 :: ePartsT :: .prod (eB 32) eBV512 :: Γ
  refine ok_bind (Bk := 2 ^ 35 + 2 ^ 24) ctx
    (ok_spqrRunSendChainComp (Γ := Γ5) ctx L (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0)
      (ok_trivE ctx _ rfl fun ρ5 ⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩ _ => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact (spqrStateSplit_parts_post ctx.hPt768 hp).2.1)
      (ok_trivE ctx _ rfl fun ρ5 ⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩ _ => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact (spqrStateSplit_parts_post ctx.hPt768 hp).2.2)
      (ok_trivT ctx _) (ok_trivT ctx _)) ?_
  refine ok_caseOpt_none (a := .prod spqrChainT (.prod U32 BV256)) ctx (.var .zero) _
    (Qa := fun _ sk => SpqrChainJoinable ℓ Pt sk.1) (Be := 0) (Bbody := 2 ^ 35 + 2 ^ 24)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ6 sk ⟨_, hsk⟩ h => by rcases ρ6 with _ | ⟨_, _⟩; exact hsk sk h)
    (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _
      (ok_spqrStateJoin ctx _ (Ba := 0)
        (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, hbo⟩, _⟩, hsk⟩ _ => by
          rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
          exact ⟨⟨hbo.1.1.trans (by dsimp only [braidOutShp, braidOutT, capShp, minEncBits, B]; decide), hbo.1.2⟩,
            hp.2.1, fun _ hch => (Option.some.inj hch) ▸ hsk⟩))
      (ok_pairE ctx _ _
        (ok_trivE ctx (.some (.snd (.snd (.var .zero)))) (Q := fun _ (s? : Option (BitVec 256)) => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) s?) (B := 0)
          rfl fun ρ7 _ _ => by rcases ρ7 with _ | ⟨sk, _⟩; exact sat_bv_256 sk.2.2)
        (ok_spqrAssembleMsg ctx _ (Ba := 0) (ok_trivE ctx _ rfl fun ρ7 ⟨⟨⟨_, hbo⟩, _⟩, _⟩ _ => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hbo.2.2.2.2)))))
      fun _ _ _ ⟨_, hv, h1, h2⟩ => by subst hv; exact ⟨h1, h2⟩)

private theorem ite_true_and_imp {b1 b2 : Bool} {P : Prop} (h : b1 = true → P) :
    (if (b1 && b2) = true then P else True) := by cases b1 <;> cases b2 <;> simp_all

/-- `ctx.OK` for `spqrKeyAdvanceComp` (`≤ Bc + Bn + Be + Ba + Bm + 2 ^ 36`). -/
theorem ok_spqrKeyAdvanceComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr eOps Γ eU32) (next0 : Expr eOps Γ (eB 32)) (entries0 : Expr eOps Γ (.list ePrevT))
    (atIdx maxOoo : Expr eOps Γ eU32) {Bc Bn Be Ba Bm : ℕ}
    (hc : ctx.OK P (.ret (liftExpr ctr0)) (fun _ _ => True) Bc)
    (hn : ctx.OK P (.ret (liftExpr next0)) (fun _ nx => Sat (aEnc ℓ Pt) (B 32) (2 ^ 23 / 9 + 1, 2 ^ 23) nx) Bn)
    (he : ctx.OK P (.ret (liftExpr entries0)) (fun _ es => Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (29026, ((1, 32), (1, 256))) es) Be)
    (ha : ctx.OK P (.ret (liftExpr atIdx)) (fun _ _ => True) Ba)
    (hm : ctx.OK P (.ret (liftExpr maxOoo)) (fun _ _ => True) Bm) :
    ctx.OK P (L.lift (spqrKeyAdvanceComp I_e ctr0 next0 entries0 atIdx maxOoo))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod U32 (.prod (B 32) (.list spqrPrevEntryT))))
        ((1, 32), ((2 ^ 23 / 9 + 1, 2 ^ 23), (29026, ((1, 32), (1, 256))))) y)
      (Bc + Bn + Be + Ba + Bm + 2 ^ 36) := by
  unfold spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrChainNextKeyC
  rw [L.bind_eq, L.ret_eq, L.bind_eq, L.ret_eq, L.ite_eq, L.ite_eq, L.bind_eq, L.iter_eq,
    L.ite_eq, L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq, L.ret_eq, L.ret_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  have hf0 := fitsW_of_lt64 ctx.hw64 (by decide : 0 < 2 ^ 64)
  have hf1 := fitsW_of_lt64 ctx.hw64 (by decide : 1 < 2 ^ 64)
  have hf32 := fitsW_of_lt64 ctx.hw64 (by decide : 32 < 2 ^ 64)
  have hf4201 := fitsW_of_lt64 ctx.hw64 (by decide : 4201 < 2 ^ 64)
  let t0Adv : Ty eSig := .prod (.prod eU32 (eB 32)) (.prod (.list ePrevT) (.prod eU32 eU32))
  refine ok_bind (Bk := 3 * 2 ^ 19 + (25000 * 2 ^ 21 + 2 ^ 33 + 2 ^ 32)) ctx
    (ok_pairE ctx _ _ (ok_pairE ctx _ _ hc hn) (ok_pairE ctx _ _ he (ok_pairE ctx _ _ ha hm))) ?_
  let eBounds := lExprSp (Γ := t0Adv :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.pair (.sub (.sub (ePure .u32ToNat (.fst (.snd (.snd .v0)))) (ePure .u32ToNat (.fst (.fst .v0)))) (.nat 1))
      (ePure .u32ToNat (.snd (.snd (.snd .v0)))))
  refine ok_bind (Bk := 25000 * 2 ^ 21 + 2 ^ 33 + 2 ^ 32) ctx
    (ok_pureE ctx eBounds (Q := fun _ _ => True) (B := 3 * 2 ^ 19) rfl rfl fun ρ1 _ hρ1 => by
      have h1 := fw_scalarPureOp ctx .u32ToNat rfl (.fst (.snd (.snd (.var .zero)))) ρ1 hρ1 trivial
      have h2 := fw_scalarPureOp ctx .u32ToNat rfl (.fst (.fst (.var .zero))) ρ1 hρ1 trivial
      have h3 := fw_scalarPureOp ctx .u32ToNat rfl (.snd (.snd (.snd (.var .zero)))) ρ1 hρ1 trivial
      dsimp only [eBounds, lExprSp, liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
      exact ⟨⟨⟨⟨h1.1, h2.1⟩, hf1⟩, h3.1⟩, le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1.2 h2.2) (Nat.zero_le 0)) h3.2) (by dsimp only [exprWork]; decide), trivial⟩) ?_
  refine ok_iteT ctx (.lt (.nat 0) (.fst (.var .zero))) _
    (.ret (lExprSp (Γ := .prod .nat .nat :: t0Adv :: Γ) (.some (.pair (.fst (.fst .v1)) (.pair (.snd (.fst .v1)) (.fst (.snd .v1)))))))
    (Bb := 0) (Bbody := 25000 * 2 ^ 21 + 2 ^ 33 + 2 ^ 32) (ok_trivT ctx _) ?_
    (ok_trivE ctx _ rfl fun ρ2 ⟨⟨⟨_, ⟨_, hnx⟩, hes, _⟩, _⟩, _⟩ _ => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨c, _⟩, _, _, _⟩, _⟩⟩
      exact ⟨⟨le_rfl, by change (BitCodec.encode c).length ≤ 32; rw [encode_bv_length]⟩, hnx, hes⟩)
  let eGuard := lExprSp (Γ := .prod .nat .nat :: t0Adv :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.and (.eqN (ePure (.bytesLen 32) (.snd (.fst .v1))) (.nat 32))
      (.not (ePure .u32Lt (.pair (ePure .u32Sub (.pair (ePure (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd .v1)))))
        (ePure .u32Sub (.pair (.fst (.snd (.snd .v1))) (ePure (.u32Lit 1#32) .unit)))))))
  refine ok_ite ctx eGuard _ (.ret .none) (Pt_true := fun ρ2 => ((envHd (envTl ρ2)).1.2).length = 32)
    (Pf_false := fun _ => True) (Bb := 2 ^ 33) (Bbody := 25000 * 2 ^ 21 + 2 ^ 32)
    (ok_pureE ctx eGuard rfl rfl fun ρ2 ⟨⟨⟨_, ⟨_, hnx⟩, _⟩, _⟩, _⟩ hρ2 => by
      rcases ρ2 with _ | ⟨bv, _ | ⟨⟨⟨c, nx⟩, ⟨es, ⟨ai, mo⟩⟩⟩, ρ0⟩⟩
      let ρ_cur : Env (liftCtx (Pt := Pt) (.prod .nat .nat :: t0Adv :: Γ)) := Env.cons bv (Env.cons ((c, nx), (es, (ai, mo))) ρ0)
      have hnx_len : nx.length ≤ 2 ^ 25 := by have := aEnc_bytes_length ℓ Pt 32 nx; have : (aEnc ℓ Pt (.bytes 32) nx).length ≤ 2 ^ 23 := hnx.2; omega
      have hbl := fw_bytesLen32 ctx (.snd (.fst (.var (.succ .zero)))) ρ_cur trivial hnx_len
      have hlit_max := fw_scalarPureOp ctx (.u32Lit 0xffffffff#32) rfl .unit ρ_cur hρ2 trivial
      have hlit_1 := fw_scalarPureOp ctx (.u32Lit 1#32) rfl .unit ρ_cur hρ2 trivial
      have hsub1 := fw_scalarPureOp ctx .u32Sub rfl (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var (.succ .zero)))))) ρ_cur hρ2 ⟨hlit_max.1, trivial⟩
      have hsub2 := fw_scalarPureOp ctx .u32Sub rfl (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (sessPureOp (.u32Lit 1#32) .unit)) ρ_cur hρ2 ⟨trivial, hlit_1.1⟩
      have hlt := fw_scalarPureOp ctx .u32Lt rfl
        (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var (.succ .zero)))))))
          (sessPureOp .u32Sub (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (sessPureOp (.u32Lit 1#32) .unit))))
        ρ_cur hρ2 ⟨hsub1.1, hsub2.1⟩
      dsimp only [eGuard, lExprSp, liftExpr, Expr.v1, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
      refine ⟨⟨⟨hbl.1, hf32⟩, hlt.1⟩, ?_, ite_true_and_imp fun h1 => of_decide_eq_true h1⟩
      have hsub1_w : exprWork ctx.W.f (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var (.succ .zero))))))) ρ_cur ≤ 2 * 2 ^ 19 :=
        hsub1.2.trans (Nat.add_le_add_right (Nat.add_le_add_right (hlit_max.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 19; decide)) 0) _)
      have hsub2_w : exprWork ctx.W.f (sessPureOp .u32Sub (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (sessPureOp (.u32Lit 1#32) .unit))) ρ_cur ≤ 2 * 2 ^ 19 :=
        hsub2.2.trans (Nat.add_le_add_right (Nat.add_le_add_left (hlit_1.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 19; decide)) 0) _)
      have hlt_w : exprWork ctx.W.f (sessPureOp .u32Lt
          (.pair (sessPureOp .u32Sub (.pair (sessPureOp (.u32Lit 0xffffffff#32) .unit) (.snd (.snd (.snd (.var (.succ .zero)))))))
            (sessPureOp .u32Sub (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (sessPureOp (.u32Lit 1#32) .unit))))) ρ_cur ≤ 5 * 2 ^ 19 :=
        hlt.2.trans (by dsimp only [exprWork]; exact Nat.add_le_add_right (Nat.add_le_add hsub1_w hsub2_w) _)
      have hbl_w : exprWork ctx.W.f (sessPureOp (.bytesLen 32) (.snd (.fst (.var (.succ .zero))))) ρ_cur ≤ 2 ^ 32 :=
        hbl.2.trans (by change 0 + 2 ^ 32 ≤ 2 ^ 32; decide)
      exact (Nat.add_le_add (Nat.add_le_add_right hbl_w 0) hlt_w).trans (by decide))
    ?_ (ok_noneE ctx fun _ _ => trivial)
  let accShpNext : Shp (B (ℓ := ℓ) (Pt := Pt) 32) := (228, 2048)
  refine ok_bind (Bk := 2 ^ 32) ctx
    (ok_iter_pure ctx 25000
      (lExprSp (Γ := .prod .nat .nat :: t0Adv :: Γ) (.pair (.fst .v0) (.pair .nil (.pair (.snd (.fst .v1)) (.fst (.fst .v1)))))) _
      (fun _ j acc => acc.2.1.length ≤ j ∧ Sat (aEnc ℓ Pt) (B 32) accShpNext acc.2.2.1) (Be := 0) (Bb := 2 ^ 21) (by decide) rfl
      (ok_trivE ctx _ rfl fun ρ2 ⟨_, hnx32⟩ _ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, nx⟩, _⟩, _⟩⟩
        change nx.length = 32 at hnx32
        exact ⟨Nat.zero_le 0, ⟨by show (nx.length + 32 - 1) / 32 ≤ 228; omega, by change (aEnc ℓ Pt (.bytes 32) nx).length ≤ 2048; rw [aEnc_bytes_length, hnx32]; decide⟩⟩)
      (fun j hj => by
        refine ok_iteT ctx (.lt (.nat 0) (.fst (.var .zero))) _ (.ret (.var .zero)) (Bb := 0) (Bbody := 2 ^ 21) (ok_trivT ctx _) ?_
          (ok_trivE ctx (.var .zero) rfl fun ρ3 ⟨⟨_, hj_len, hnx⟩, _⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact ⟨hj_len.trans (Nat.le_succ j), hnx⟩)
        let nkOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U32 BV256)
        let nkOutShp : Shp nkOutT := capShp ℓ Pt 2048 nkOutT
        refine ok_bind (Bk := 0) ctx
          (ok_chainNextKey_sat ctx accShpNext (.snd (.snd (.var .zero))) (Bq := 2 ^ 21)
            (ok_trivE ctx _ rfl fun ρ3 ⟨⟨_, _, hnx⟩, _⟩ _ => by
              rcases ρ3 with _ | ⟨acc, _⟩; exact ⟨hnx, le_rfl, by change (BitCodec.encode acc.2.2.2).length ≤ 32; rw [encode_bv_length]⟩)
            (hBq := by dsimp only [accShpNext]; omega)) ?_
        let eStepFin := lExprSp (Γ := .prod (eB 32) (.prod eU32 eBV256) :: .prod .bool (.opt (.prod (eB 32) (.prod eU32 eBV256))) :: spqrCatchAccT ℓ :: .prod .nat .nat :: t0Adv :: Γ)
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          (.letE (.sub (.fst .v2) (.nat 1)) (.pair .v0 (.pair (.ite (.lt .v0 (.snd .v4)) (.cons (.snd .v1) (.fst (.snd .v3))) (.fst (.snd .v3))) (.pair (.fst .v1) (.fst (.snd .v1))))))
        refine ok_caseOpt ctx (.snd (.var .zero)) (.ret (.var (.succ .zero))) (.ret eStepFin)
          (Pn := fun _ => True) (Qa := fun _ nk => Sat (aEnc ℓ Pt) nkOutT nkOutShp nk) (Be := 0) (Bbody := 0)
          (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ4 nk ⟨_, hnk⟩ h2 => by rcases ρ4 with _ | ⟨_, _⟩; exact sat_of_opt_some hnk.2 h2)
          (ok_trivE ctx (.var (.succ .zero)) rfl fun ρ4 ⟨⟨⟨⟨_, hj_len, hnx⟩, _⟩, _⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hj_len.trans (Nat.le_succ j), hnx⟩)
          (ok_pureE ctx eStepFin rfl rfl fun ρ5 ⟨⟨⟨⟨_, hj_len, _⟩, _⟩, _⟩, hnk⟩ _ => by
            rcases ρ5 with _ | ⟨nk, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
            change acc.2.1.length ≤ j at hj_len
            refine ⟨⟨⟨trivial, hf1⟩, trivial, ⟨⟨trivial, trivial⟩, ite_bool_prop _ (fun _ => ⟨trivial, trivial, fitsW_of_lt64 ctx.hw64 (show acc.2.1.length + 1 < 2 ^ 64 by omega)⟩) (fun _ => trivial)⟩, trivial, trivial⟩, le_rfl, ?_,
              ⟨hnk.1.1.trans (by dsimp only [nkOutShp, nkOutT, accShpNext, capShp, minEncBits, B]; decide),
               hnk.1.2.trans (by dsimp only [nkOutShp, nkOutT, accShpNext, capShp, minEncBits, B]; decide)⟩⟩
            dsimp only [eStepFin, lExprSp, liftExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
              Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, env_get_zero, env_get_succ]
            exact ite_bool_cases _ _ _ (P := fun l : List _ => l.length ≤ j + 1) (fun _ => Nat.succ_le_succ hj_len) (fun _ => hj_len.trans (Nat.le_succ j))))) ?_
  let ΓEnd : List (Ty eSig) := spqrCatchAccT ℓ :: .prod .nat .nat :: t0Adv :: Γ
  let eAdvEnd := lExprSp (Γ := ΓEnd) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.some (.pair (.snd (.snd (.snd .v0))) (.pair (.fst (.snd (.snd .v0)))
      (.appendL 4201 (.fst (.snd .v2)) (spqrListRevExpr 2000 (.pair (ePure (.u32Lit 0#32) .unit) (ePure (.bv256Lit 0#256) .unit)) (.fst (.snd .v0)))))))
  exact ok_pureE ctx eAdvEnd rfl rfl fun ρ3 ⟨⟨_, _⟩, _, hnx_fin⟩ hρ3 => by
    rcases ρ3 with _ | ⟨accFin, _ | ⟨bv, _ | ⟨⟨⟨c, nx⟩, ⟨es, ⟨ai, mo⟩⟩⟩, ρ0⟩⟩⟩
    change Sat (aEnc ℓ Pt) (B 32) accShpNext accFin.2.2.1 at hnx_fin
    let ρ_end : Env (liftCtx (Pt := Pt) ΓEnd) := Env.cons accFin (Env.cons bv (Env.cons ((c, nx), (es, (ai, mo))) ρ0))
    have hu := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ_end hρ3 trivial
    have hb := fw_scalarPureOp ctx (.bv256Lit 0#256) rfl .unit ρ_end hρ3 trivial
    have hrev := fw_spqrListRevExpr_prevEntry (Γ := ΓEnd) ctx (.pair (ePure (.u32Lit 0#32) .unit) (ePure (.bv256Lit 0#256) .unit))
      (.fst (.snd .v0)) ρ_end (Bd := 2 * 2 ^ 19) (Bl := 0)
      ⟨⟨hu.1, hb.1⟩, le_trans (Nat.add_le_add hu.2 hb.2) (by dsimp only [exprWork]; decide)⟩
      ⟨trivial, le_rfl⟩
    refine ⟨⟨trivial, trivial, hf4201, trivial, hrev.1⟩, by have := hrev.2.1; change 0 + (0 + (0 + exprWork _ _ ρ_end)) ≤ 2 ^ 32; omega,
      ⟨le_rfl, by change (BitCodec.encode accFin.2.2.2).length ≤ 32; rw [encode_bv_length]⟩,
      ⟨hnx_fin.1.trans (by dsimp only [accShpNext]; decide), hnx_fin.2.trans (by dsimp only [accShpNext]; decide)⟩,
      ⟨by change (List.take 4201 _).length ≤ 29026; rw [List.length_take]; omega, fun x _ => sat_spqrPrevEntry_any x⟩⟩

/-- `ctx.OK` for `spqrDirKeyFwdComp` (`≤ Bc + Bn + Be + Ba + Bm + Bt + 2 ^ 36 + 2 ^ 34`). -/
theorem ok_spqrDirKeyFwdComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ctr0 : Expr eOps Γ eU32) (next0 : Expr eOps Γ (eB 32)) (entriesInit : Expr eOps Γ (.list ePrevT))
    (atIdx maxOoo : Expr eOps Γ eU32) (trimSize : Expr eOps Γ .nat) {Bc Bn Be Ba Bm Bt : ℕ}
    (hc : ctx.OK P (.ret (liftExpr ctr0)) (fun _ _ => True) Bc)
    (hn : ctx.OK P (.ret (liftExpr next0)) (fun _ nx => Sat (aEnc ℓ Pt) (B 32) (2 ^ 23 / 9 + 1, 2 ^ 23) nx) Bn)
    (he : ctx.OK P (.ret (liftExpr entriesInit)) (fun _ es => Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (29026, ((1, 32), (1, 256))) es) Be)
    (ha : ctx.OK P (.ret (liftExpr atIdx)) (fun _ _ => True) Ba)
    (hm : ctx.OK P (.ret (liftExpr maxOoo)) (fun _ _ => True) Bm)
    (ht : ctx.OK P (.ret (liftExpr trimSize)) (fun _ _ => True) Bt) :
    ctx.OK P (L.lift (spqrDirKeyFwdComp I_e ctr0 next0 entriesInit atIdx maxOoo trimSize))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod spqrDirT BV256)) (spqrDirWorkShp ℓ Pt, (1, 256)) y)
      (Bc + Bn + Be + Ba + Bm + Bt + 2 ^ 36 + 2 ^ 34) := by
  unfold spqrDirKeyFwdComp spqrChainNextKeyC
  rw [L.bind_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Fwd : Ty eSig := .prod (.prod eU32 (eB 32)) (.prod (.list ePrevT) (.prod eU32 (.prod eU32 .nat)))
  refine ok_bind (Bk := 2 ^ 36 + 2 ^ 33 + 2 ^ 31) ctx
    (ok_pairE ctx _ _ (ok_pairE ctx _ _ hc hn) (ok_pairE ctx _ _ he (ok_pairE ctx _ _ ha (ok_pairE ctx _ _ hm ht)))) ?_
  let advOutT : Ty (atomicSig ℓ Pt) := .prod U32 (.prod (B 32) (.list spqrPrevEntryT))
  let advOutShp : Shp advOutT := ((1, 32), ((2 ^ 23 / 9 + 1, 2 ^ 23), (29026, ((1, 32), (1, 256)))))
  refine ok_bind (Bk := 2 ^ 33 + 2 ^ 31) ctx
    (ok_spqrKeyAdvanceComp (Γ := t0Fwd :: Γ) ctx L (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) (Bc := 0) (Bn := 0) (Be := 0) (Ba := 0) (Bm := 0)
      (ok_trivT ctx _) (ok_trivE ctx _ rfl fun ρ1 ⟨_, ⟨_, hnx⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hnx)
      (ok_trivE ctx _ rfl fun ρ1 ⟨_, _, hes, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact hes) (ok_trivT ctx _) (ok_trivT ctx _)) ?_
  refine ok_caseOpt_none (a := advOutT) ctx (.var .zero) _ (Qa := fun _ adv => Sat (aEnc ℓ Pt) advOutT advOutShp adv)
    (Be := 0) (Bbody := 2 ^ 33 + 2 ^ 31)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ2 adv ⟨_, hadv⟩ h => by rcases ρ2 with _ | ⟨_, _⟩; exact sat_of_opt_some hadv h) ?_
  let eAdvT : Ty eSig := .prod eU32 (.prod (eB 32) (.list ePrevT))
  let eGc := lExprSp (Γ := eAdvT :: .opt eAdvT :: t0Fwd :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (spqrPrevGcExpr (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2)))))
  refine ok_caseOpt_none ctx eGc _ (Qa := fun _ esGc => Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (4201, ((1, 32), (1, 256))) esGc)
    (Be := 2 ^ 33) (Bbody := 2 ^ 31)
    (ok_pureE ctx eGc rfl rfl fun ρ3 _ hρ3 => by
      have hgc := fw_spqrPrevGcExpr ctx (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
        ρ3 hρ3 (Be := 0) (Bc := 0) (Bm := 0) (Bt := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨hgc.1, by have := hgc.2.1; omega, by cases hgv : eGc.eval ρ3 with | none => exact trivial | some _ => exact sat_of_opt_some hgc.2.2 hgv⟩) ?_
  let nkOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (.prod U32 BV256)
  let nkOutShp : Shp nkOutT := capShp ℓ Pt 2048 nkOutT
  refine ok_bind (Bk := 2 ^ 20) ctx
    (ok_chainNextKey_sat ctx (2 ^ 23 / 9 + 1, 2 ^ 23) (.pair (.fst (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero)))) (Bq := 2 ^ 30)
      (ok_trivE ctx _ rfl fun ρ4 ⟨⟨_, hadv⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hadv.2.1, hadv.1⟩)) ?_
  let eFwdFin := lExprSp (Γ := .prod (eB 32) (.prod eU32 eBV256) :: .prod .bool (.opt (.prod (eB 32) (.prod eU32 eBV256))) :: .list ePrevT :: eAdvT :: .opt eAdvT :: t0Fwd :: Γ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.some (.pair (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.pair .v2 (ePure (.bytesLit 35 []) .unit)))) (.snd (.snd .v0))))
  exact ok_caseOpt_none ctx (.snd (.var .zero)) (.ret eFwdFin) (Qa := fun _ nk => Sat (aEnc ℓ Pt) nkOutT nkOutShp nk) (Be := 0) (Bbody := 2 ^ 20)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ5 nk ⟨_, hnk⟩ h2 => by rcases ρ5 with _ | ⟨_, _⟩; exact sat_of_opt_some hnk.2 h2)
    (ok_pureE ctx eFwdFin rfl rfl fun ρ6 ⟨⟨⟨_, hgc⟩, _⟩, hnk⟩ hρ6 => by
      have hlit35 := fw_scalarPureOp ctx (.bytesLit 35 []) rfl .unit ρ6 hρ6 trivial
      rcases ρ6 with _ | ⟨nk, _ | ⟨_, _ | ⟨esGc, _⟩⟩⟩
      change Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (4201, ((1, 32), (1, 256))) esGc at hgc
      change Sat (aEnc ℓ Pt) nkOutT nkOutShp nk at hnk
      refine ⟨⟨⟨trivial, trivial, trivial, hlit35.1⟩, trivial⟩, ?_,
        ⟨⟨hnk.2.1, ⟨hnk.1.1.trans (by dsimp only [nkOutShp, nkOutT, spqrDirWorkShp, spqrDirT, capShp, minEncBits, B]; decide),
          hnk.1.2.trans (by dsimp only [nkOutShp, nkOutT, spqrDirWorkShp, spqrDirT, capShp, minEncBits, B]; decide)⟩,
          ⟨hgc.1.trans (by dsimp only [spqrDirWorkShp, spqrDirT, spqrPrevEntryT, capShp, minEncBits, U32, BV256]; decide), hgc.2⟩,
          ⟨by show (0 + 35 - 1) / 35 ≤ _; dsimp only [spqrDirWorkShp, spqrDirT, capShp, minEncBits]; decide, by show 1 ≤ 2 ^ 23; decide⟩⟩, hnk.2.2⟩⟩
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (hlit35.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 20; decide)) 0) 0) 0) 0))

/-- `ctx.OK` for `spqrDirKeyComp` (`≤ Bd + Ba + Bj + Bm + Bt + 2 ^ 36 + 2 ^ 35`). -/
theorem ok_spqrDirKeyComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (recvDir : Expr eOps Γ eDirT) (atIdx maxJump maxOoo : Expr eOps Γ eU32) (trimSize : Expr eOps Γ .nat) {Bd Ba Bj Bm Bt : ℕ}
    (hd : ctx.OK P (.ret (liftExpr recvDir)) (fun _ d => Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) d) Bd)
    (ha : ctx.OK P (.ret (liftExpr atIdx)) (fun _ _ => True) Ba)
    (hj : ctx.OK P (.ret (liftExpr maxJump)) (fun _ _ => True) Bj)
    (hm : ctx.OK P (.ret (liftExpr maxOoo)) (fun _ _ => True) Bm)
    (ht : ctx.OK P (.ret (liftExpr trimSize)) (fun _ _ => True) Bt) :
    ctx.OK P (L.lift (spqrDirKeyComp I_e recvDir atIdx maxJump maxOoo trimSize))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod spqrDirT BV256)) (spqrDirWorkShp ℓ Pt, (1, 256)) y)
      (Bd + Ba + Bj + Bm + Bt + 2 ^ 36 + 2 ^ 35) := by
  unfold spqrDirKeyComp
  rw [L.bind_eq, L.ret_eq, L.ite_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.ite_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Dir : Ty eSig := .prod eDirT (.prod eU32 (.prod eU32 (.prod eU32 .nat)))
  refine ok_bind (Bk := 2 ^ 19 + (2 ^ 36 + 2 ^ 34 + 2 ^ 24)) ctx
    (ok_pairE ctx _ _ hd (ok_pairE ctx _ _ ha (ok_pairE ctx _ _ hj (ok_pairE ctx _ _ hm ht)))) ?_
  refine ok_iteT ctx (lExprSp (Γ := t0Dir :: Γ) (ePure .u32Lt (.pair (.fst (.snd .v0)) (.fst (.fst .v0))))) _ _
    (Bb := 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 24) (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_trivT ctx _))) ?_ ?_
  · let eGet := lExprSp (Γ := t0Dir :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (spqrPrevGetExpr (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0)))) (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))))
    let ePrevFin := lExprSp (Γ := .prod (.list ePrevT) eBV256 :: t0Dir :: Γ)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (.some (.pair (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.fst .v1))) (.pair (.fst .v0) (ePure (.bytesLit 35 []) .unit)))) (.snd .v0)))
    exact ok_caseOpt_none ctx eGet (.ret ePrevFin)
      (Qa := fun _ pg => Sat (aEnc ℓ Pt) (.prod (.list spqrPrevEntryT) BV256) ((2201, ((1, 32), (1, 256))), (1, 256)) pg)
      (Be := 2 ^ 34) (Bbody := 2 ^ 20)
      (ok_pureE ctx eGet rfl rfl fun ρ1 ⟨⟨_, hd0_in, _⟩, _⟩ hρ1 => by
        rcases ρ1 with _ | ⟨⟨d0, r0⟩, ρ0⟩
        let ρ1_cur : Env (liftCtx (Pt := Pt) (t0Dir :: Γ)) := Env.cons (d0, r0) ρ0
        have hd0 : Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) d0 := hd0_in
        have htl_len : d0.2.2.2.length ≤ 2 ^ 25 := by have := aEnc_bytes_length ℓ Pt 35 d0.2.2.2; have : (aEnc ℓ Pt (.bytes 35) d0.2.2.2).length ≤ 2 ^ 23 := hd0.2.2.2.2; omega
        have hpg := fw_spqrPrevGetExpr (Γ := t0Dir :: Γ) ctx (.fst (.snd (.snd (.fst .v0)))) (.snd (.snd (.snd (.fst .v0))))
          (.fst (.snd .v0)) (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ1_cur hρ1 (Be := 0) (Bt := 0) (Ba := 0) (Bc := 0) (Bm := 0)
          ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, htl_len⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
        exact ⟨hpg.1, by have := hpg.2.1; omega, by cases hgv : eGet.eval ρ1_cur with | none => exact trivial | some _ => exact sat_of_opt_some hpg.2.2 hgv⟩)
      (ok_pureE ctx ePrevFin rfl rfl fun ρ2 ⟨⟨⟨_, hd0_in, _⟩, _⟩, hpg⟩ hρ2 => by
        have hlit35 := fw_scalarPureOp ctx (.bytesLit 35 []) rfl .unit ρ2 hρ2 trivial
        rcases ρ2 with _ | ⟨pg, _ | ⟨⟨d0, _⟩, _⟩⟩
        change Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) d0 at hd0_in
        change Sat (aEnc ℓ Pt) (.prod (.list spqrPrevEntryT) BV256) ((2201, ((1, 32), (1, 256))), (1, 256)) pg at hpg
        refine ⟨⟨⟨trivial, trivial, trivial, hlit35.1⟩, trivial⟩, ?_,
          ⟨⟨hd0_in.1, hd0_in.2.1, ⟨hpg.1.1.trans (by dsimp only [spqrDirWorkShp, spqrDirT, spqrPrevEntryT, capShp, minEncBits, U32, BV256]; decide), hpg.1.2⟩,
            ⟨by show (0 + 35 - 1) / 35 ≤ _; dsimp only [spqrDirWorkShp, spqrDirT, capShp, minEncBits]; decide, by show 1 ≤ 2 ^ 23; decide⟩⟩, hpg.2⟩⟩
        exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (hlit35.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 20; decide)) 0) 0) 0) 0))
  · refine ok_iteT ctx (lExprSp (Γ := t0Dir :: Γ) (ePure .u32Eq (.pair (.fst (.snd .v0)) (.fst (.fst .v0))))) (.ret .none) _
      (Bb := 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 23) (ok_monoB ctx (ok_scT ctx .u32Eq rfl _ (ok_trivT ctx _))) (ok_noneE ctx fun _ _ => trivial) ?_
    refine ok_iteT ctx (lExprSp (Γ := t0Dir :: Γ) (ePure .u32Lt (.pair (.fst (.snd (.snd .v0))) (ePure .u32Sub (.pair (.fst (.snd .v0)) (.fst (.fst .v0)))))))
      (.ret .none) _ (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 22)
      (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scT ctx .u32Sub rfl _ (ok_trivT ctx _))))) (ok_noneE ctx fun _ _ => trivial) ?_
    refine ok_iteT ctx (lExprSp (Γ := t0Dir :: Γ) (ePure .u32Lt (.pair (ePure .u32Sub (.pair (ePure (.u32Lit 0xffffffff#32) .unit) (.fst (.snd (.snd (.snd .v0)))))) (.fst (.fst .v0)))))
      (.ret .none) _ (Bb := 3 * 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 21)
      (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_pairT ctx _ _ (ok_scT ctx .u32Sub rfl _ (ok_pairT ctx _ _ (ok_scLitT ctx (.u32Lit 0xffffffff#32)) (ok_trivT ctx _))) (ok_trivT ctx _))))
      (ok_noneE ctx fun _ _ => trivial)
      (ok_monoB ctx (ok_spqrDirKeyFwdComp (Γ := t0Dir :: Γ) ctx L (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))
        (.ite (ePure .u32Lt (.pair (ePure .u32Add (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd .v0)))) .nil (.fst (.snd (.snd (.fst .v0)))))
        (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
        (Bc := 0) (Bn := 0) (Be := 2 * 2 ^ 19) (Ba := 0) (Bm := 0) (Bt := 0)
        (ok_trivT ctx _) (ok_trivE ctx _ rfl fun ρ1 ⟨⟨⟨⟨⟨_, hd0, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hd0.2.1)
        (ok_monoB ctx (ok_iteE ctx (lExprSp (Γ := t0Dir :: Γ) (ePure .u32Lt (.pair (ePure .u32Add (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd .v0)))))
          .nil (.fst (.snd (.snd (.fst (.var .zero))))) (Q := fun _ es => Sat (aEnc ℓ Pt) (.list spqrPrevEntryT) (29026, ((1, 32), (1, 256))) es)
          (Bb := 2 * 2 ^ 19) (Bbody := 0)
          (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_pairT ctx _ _ (ok_scT ctx .u32Add rfl _ (ok_trivT ctx _)) (ok_trivT ctx _))))
          (ok_trivE ctx .nil rfl fun _ _ _ => ⟨Nat.zero_le 29026, fun _ h => nomatch h⟩)
          (ok_trivE ctx _ rfl fun ρ1 ⟨⟨⟨⟨⟨_, hd0, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
            rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨by dsimp only [spqrDirWorkShp, spqrDirT, spqrPrevEntryT, capShp, minEncBits, U32, BV256] at hd0; exact hd0.2.2.1.1, hd0.2.2.1.2⟩)))
        (ok_trivT ctx _) (ok_trivT ctx _) (ok_trivT ctx _)))

/-- `ctx.OK` for `spqrChainRecvKeyComp` (`≤ Bch + Bep + Bi + 2 ^ 36 + 2 ^ 35 + 2 ^ 26`). -/
theorem ok_spqrChainRecvKeyComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ch : Expr eOps Γ eChainT) (epoch : Expr eOps Γ eU64) (index : Expr eOps Γ eU32) {Bch Bep Bi : ℕ}
    (hch : ctx.OK P (.ret (liftExpr ch)) (fun _ c => SpqrChainRaw ℓ Pt c) Bch)
    (hep : ctx.OK P (.ret (liftExpr epoch)) (fun _ _ => True) Bep)
    (hi : ctx.OK P (.ret (liftExpr index)) (fun _ _ => True) Bi) :
    ctx.OK P (L.lift (spqrChainRecvKeyComp I_e ch epoch index))
      (fun _ y => ∀ p, y = some p → SpqrChainJoinable ℓ Pt p.1) (Bch + Bep + Bi + 2 ^ 36 + 2 ^ 35 + 2 ^ 26) := by
  unfold spqrChainRecvKeyComp
  rw [L.bind_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq,
    L.caseOpt_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Crk : Ty eSig := .prod eChainT (.prod eU64 eU32)
  refine ok_bind (Bk := 2 ^ 22 + (2 ^ 36 + 2 ^ 35 + 2 ^ 25)) ctx (ok_pairE ctx _ _ hch (ok_pairE ctx _ _ hep hi)) ?_
  let eZeroCrk := lExprSp (Γ := t0Crk :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.and (ePure .u64Eq (.pair (.fst (.snd .v0)) (ePure (.u64Lit 0#64) .unit)))
      (ePure .u32Eq (.pair (.snd (.snd .v0)) (ePure (.u32Lit 0#32) .unit))))
  refine ok_iteT ctx eZeroCrk (.ret (.some (.pair (.fst (.var .zero)) .none))) _ (Bb := 2 ^ 22) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 25)
    (ok_pureE ctx eZeroCrk rfl rfl fun ρ1 _ hρ1 => by
      have h1 := fw_scalarPureOp ctx (.u64Lit 0#64) rfl .unit ρ1 hρ1 trivial
      have h2 := fw_scalarPureOp ctx .u64Eq rfl (.pair (.fst (.snd (.var .zero))) (sessPureOp (.u64Lit 0#64) .unit)) ρ1 hρ1 ⟨trivial, h1.1⟩
      have h3 := fw_scalarPureOp ctx (.u32Lit 0#32) rfl .unit ρ1 hρ1 trivial
      have h4 := fw_scalarPureOp ctx .u32Eq rfl (.pair (.snd (.snd (.var .zero))) (sessPureOp (.u32Lit 0#32) .unit)) ρ1 hρ1 ⟨trivial, h3.1⟩
      dsimp only [eZeroCrk, lExprSp, liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
      have hw2 : exprWork ctx.W.f (sessPureOp .u64Eq (.pair (.fst (.snd (.var .zero))) (sessPureOp (.u64Lit 0#64) .unit))) ρ1 ≤ 2 * 2 ^ 19 :=
        h2.2.trans (Nat.add_le_add_right (Nat.add_le_add_left (h1.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 19; decide)) 0) _)
      have hw4 : exprWork ctx.W.f (sessPureOp .u32Eq (.pair (.snd (.snd (.var .zero))) (sessPureOp (.u32Lit 0#32) .unit))) ρ1 ≤ 2 * 2 ^ 19 :=
        h4.2.trans (Nat.add_le_add_right (Nat.add_le_add_left (h3.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 19; decide)) 0) _)
      exact ⟨⟨h2.1, h4.1⟩, (Nat.add_le_add hw2 hw4).trans (by decide), trivial⟩)
    (ok_trivE ctx _ rfl fun ρ1 ⟨⟨_, hraw, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact fun _ hp => (Option.some.inj hp) ▸ hraw.toJoinable) ?_
  let eIdx := lExprSp (Γ := t0Crk :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (spqrEpochIdxExpr (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd .v0)))
  refine ok_caseOpt_none ctx eIdx _ (Qa := fun _ _ => True) (Be := 2 ^ 21) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 24)
    (ok_pureE ctx eIdx rfl rfl fun ρ1 _ hρ1 => by
      have hf := fw_spqrEpochIdxExpr ctx (.fst (.snd (.fst .v0))) (.len (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))
        ρ1 hρ1 (Bc := 0) (Bl := 0) (Be := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl⟩
      exact ⟨hf.1, by have := hf.2.1; omega, by cases eIdx.eval ρ1 <;> trivial⟩) ?_
  let eGet := lExprSp (Γ := .nat :: t0Crk :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (listGetExpr 4 .v0 (.fst (.snd (.snd (.fst .v1)))))
  refine ok_caseOpt_none (a := spqrEpochLinkT) ctx eGet _ (Qa := fun _ lk => Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) lk)
    (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 24)
    (ok_pureE ctx eGet rfl rfl fun ρ2 ⟨⟨⟨_, hraw_in, _⟩, _⟩, _⟩ _ => by
      rcases ρ2 with _ | ⟨idx, _ | ⟨⟨c0, r0⟩, ρ0⟩⟩
      let ρ2_cur : Env (liftCtx (Pt := Pt) (.nat :: t0Crk :: Γ)) := Env.cons idx (Env.cons (c0, r0) ρ0)
      have hraw : SpqrChainRaw ℓ Pt c0 := hraw_in
      have hg := fw_listGetExpr (Γ := .nat :: t0Crk :: Γ) ctx 4 (by decide) .v0 (.fst (.snd (.snd (.fst .v1)))) ρ2_cur
        (Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt)) (Bi := 0) (Bl := 0) ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, hraw.1.2.2.1.2⟩
      exact ⟨hg.1, hg.2.1, by cases hgv : eGet.eval ρ2_cur with | none => exact trivial | some lk => exact hg.2.2 lk hgv⟩) ?_
  refine ok_caseOpt_none (a := spqrDirT) ctx (.snd (.var .zero)) _
    (Qa := fun _ rd => Sat (aEnc ℓ Pt) spqrDirT (spqrDirWorkShp ℓ Pt) rd) (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 24)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ3 rd ⟨_, hlk⟩ h2 => by rcases ρ3 with _ | ⟨_, _⟩; exact sat_of_opt_some hlk.2 h2) ?_
  refine ok_caseOpt_none (a := spqrParamsT) ctx (.snd (.snd (.snd (.snd (.snd (.fst (.var (.succ (.succ (.succ .zero)))))))))) _
    (Qa := fun _ _ => True) (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 24) (ok_triv_opt ctx _ rfl fun _ _ _ _ => trivial) ?_
  refine ok_bind (Qa := fun _ _ => True) (Bc := 2 ^ 23) (Bk := 2 ^ 36 + 2 ^ 35) ctx ?_ ?_
  · dsimp only [liftExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr, Expr.v0, Expr.v1,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
    refine ok_letE (Qa := fun _ _ => True) (Ba := 3 * 2 ^ 19) (Bb := 5 * 2 ^ 19) ctx _ _
      (ok_monoB ctx (ok_iteE ctx _ _ _ (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 19)
        (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_pairT ctx _ _ (ok_scLitT ctx (.u32Lit 0#32)) (ok_trivT ctx _))))
        (ok_monoB ctx (ok_trivT ctx _)) (ok_scLitT ctx (.u32Lit 2000#32))))
      (ok_monoB ctx (ok_pairT ctx _ _
        (ok_monoB (B' := 3 * 2 ^ 19) ctx (ok_iteE ctx _ _ _ (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 19)
          (ok_monoB ctx (ok_scT ctx .u32Lt rfl _ (ok_pairT ctx _ _ (ok_scLitT ctx (.u32Lit 0#32)) (ok_trivT ctx _))))
          (ok_monoB ctx (ok_trivT ctx _)) (ok_scLitT ctx (.u32Lit 25000#32))))
        (ok_pairT ctx _ _ (ok_trivT ctx _)
          (ok_pureE ctx (.add (.divK 10 (.mulK 11 (sessPureOp .u32ToNat (.var .zero)))) (.nat 1)) (Q := fun _ _ => True) (B := 2 * 2 ^ 19) rfl rfl fun ρ_m _ hρ_m => by
            rcases ρ_m with _ | ⟨mo, ρ5'⟩
            have hton := fw_scalarPureOp ctx .u32ToNat rfl (.var .zero) (Env.cons (t := U32) mo ρ5') hρ_m trivial
            have := mo.isLt
            exact ⟨⟨⟨fitsW_of_lt64 ctx.hw64 (by decide), fitsW_of_lt64 ctx.hw64 (by decide), hton.1,
                fitsW_of_lt64 ctx.hw64 (show 11 * mo.toNat < 2 ^ 64 by omega)⟩,
              fitsW_of_lt64 ctx.hw64 (by decide),
              fitsW_of_lt64 ctx.hw64 (show 11 * mo.toNat / 10 + 1 < 2 ^ 64 by omega)⟩,
              le_trans (Nat.add_le_add_right hton.2 0) (by dsimp only [exprWork]; decide), trivial⟩))))
  let Γ6 : List (Ty eSig) := .prod eU32 (.prod eU32 .nat) :: eParamsT :: eDirT :: eLinkT :: .nat :: t0Crk :: Γ
  refine ok_bind (Bk := 0) ctx
    (ok_spqrDirKeyComp (Γ := Γ6) ctx L .v2 (.snd (.snd .v5)) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (Bd := 0) (Ba := 0) (Bj := 0) (Bm := 0) (Bt := 0)
      (ok_trivE ctx _ rfl fun ρ6 ⟨⟨⟨_, hrd⟩, _⟩, _⟩ _ => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hrd)
      (ok_trivT ctx _) (ok_trivT ctx _) (ok_trivT ctx _) (ok_trivT ctx _)) ?_
  let Γ8 : List (Ty eSig) := .prod eDirT eBV256 :: .opt (.prod eDirT eBV256) :: Γ6
  let eCrkFin0 : Expr eOps Γ8 (.prod eChainT (.opt eBV256)) :=
    .pair (.pair (.fst (.fst .v7)) (.pair (.fst (.snd (.fst .v7)))
      (.pair (listSetExpr 4 .v6 (.pair (.fst .v5) (.some (.fst .v0))) (.fst (.snd (.snd (.fst .v7))))) (.snd (.snd (.snd (.fst .v7))))))) (.some (.snd .v0))
  refine ok_caseOpt_none (a := .prod spqrDirT BV256) ctx (.var .zero)
    (.ret (.some (lExprSp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) eCrkFin0)))
    (Qa := fun _ dk => Sat (aEnc ℓ Pt) (.prod spqrDirT BV256) (spqrDirWorkShp ℓ Pt, (1, 256)) dk) (Be := 0) (Bbody := 0)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ7 dk ⟨_, hdk⟩ h => by rcases ρ7 with _ | ⟨_, _⟩; exact sat_of_opt_some hdk h) ?_
  change CtxOK ctx (P := (_ : Env (liftCtx (Pt := Pt) Γ8) → Prop)) _ _ _
  exact ok_postQ (B := 0) (B' := 0) ctx
    (ok_someE (Qa := fun _ (p : (Ty.prod spqrChainT (.opt BV256)).denote) => SpqrChainJoinable ℓ Pt p.1) ctx (lExprSp eCrkFin0)
      (ok_noOpE (B := 0) ctx (lExprSp eCrkFin0) (exprNoOp_liftExpr (Γ := Γ8) eCrkFin0 rfl)
        fun ρ8 ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hraw_in, _⟩, _⟩, _⟩, hlk_in⟩, _⟩, _⟩, _⟩, _⟩, hdk_in⟩ _ => by
          have hraw : SpqrChainRaw ℓ Pt (envHd (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ8)))))))).1 := hraw_in
          have hlk : Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt) (envHd (envTl (envTl (envTl (envTl (envTl ρ8)))))) := hlk_in
          have hdk : Sat (aEnc ℓ Pt) (.prod spqrDirT BV256) (spqrDirWorkShp ℓ Pt, (1, 256)) (envHd ρ8) := hdk_in
          have hset := fw_listSetExpr (Γ := Γ8) ctx 4 (by decide) .v6 (.pair (.fst .v5) (.some (.fst .v0))) (.fst (.snd (.snd (.fst .v7)))) ρ8
            (Sat (aEnc ℓ Pt) spqrEpochLinkT (spqrLinkWorkShp ℓ Pt)) (Bi := 0) (Bv := 0) (Bl := 0) ⟨trivial, le_rfl⟩
            ⟨⟨trivial, trivial⟩, le_rfl, by dsimp only [Γ8, Γ6, liftCtx, liftExpr, Expr.v0, Expr.v5, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]; simp only [env_get_succ_eq, env_get_zero_eq]; exact ⟨hlk.1, hdk.1⟩⟩
            ⟨trivial, le_rfl, by dsimp only [Γ8, Γ6, liftCtx, liftExpr, Expr.v7, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]; simp only [env_get_succ_eq, env_get_zero_eq]; exact hraw.1.2.2.1.2⟩
          refine ⟨⟨⟨trivial, trivial, hset.1, trivial⟩, trivial⟩, ?_⟩
          dsimp only [Γ8, Γ6, liftCtx, eCrkFin0, lExprSp, liftExpr, Expr.v0, Expr.v7, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval]
          simp only [env_get_succ_eq, env_get_zero_eq]
          exact ⟨⟨hraw.1.1, hraw.1.2.1, ⟨hset.2.2.1.trans (by dsimp only [spqrChainWorkShp, spqrEpochLinkT, capShp, minEncBits]; decide), hset.2.2.2.2⟩, hraw.1.2.2.2⟩, Or.inl hset.2.2.1⟩))
    (fun _ _ _ ⟨_, hv, hq⟩ p hp => by rw [hv] at hp; exact (Option.some.inj hp) ▸ hq)

/-- `ctx.OK` for `spqrRecvGreaterComp` (`≤ Bp + Bm + 2 * 2 ^ 36 + 2 ^ 35 + 2 ^ 35 + 2 ^ 27`). -/
theorem ok_spqrRecvGreaterComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr eOps Γ ePartsT) (msgIdx : Expr eOps Γ eU32) {Bp Bm : ℕ}
    (hp : ctx.OK P (.ret (liftExpr parts))
      (fun _ p => Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) p.1 ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp p.2.1 ∧
        (∀ ch, p.2.2 = some ch → SpqrChainRaw ℓ Pt ch)) Bp)
    (hm : ctx.OK P (.ret (liftExpr msgIdx)) (fun _ _ => True) Bm) :
    ctx.OK P (L.lift (spqrRecvGreaterComp I_e parts msgIdx))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Bm + 2 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 27) := by
  unfold spqrRecvGreaterComp
  rw [L.bind_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]; change CtxOK ctx _ _ _ _
  let t0Gtr : Ty eSig := .prod ePartsT eU32
  refine ok_bind (Bk := 2 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 27) ctx (ok_pairE ctx _ _ hp hm) ?_
  refine ok_bind (Bk := 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 26 + 2 ^ 24) ctx
    (ok_spqrResolveChainComp (Γ := t0Gtr :: Γ) ctx L (.fst (.snd (.fst .v0))) (.snd (.snd (.fst .v0))) (Bvn := 0) (Bch := 0)
      (ok_trivE ctx _ rfl fun ρ1 ⟨_, hp0, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp0.2.1)
      (ok_trivE ctx _ rfl fun ρ1 ⟨_, hp0, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp0.2.2)) ?_
  refine ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := 0) (Bbody := 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 26 + 2 ^ 24)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ2 ch ⟨_, hc⟩ h => by rcases ρ2 with _ | ⟨_, _⟩; exact hc ch h) ?_
  refine ok_bind (Bk := 2 ^ 35 + 2 ^ 20) ctx
    (ok_spqrChainRecvKeyComp (Γ := eChainT :: .opt eChainT :: t0Gtr :: Γ) ctx L .v0 (ePure (.u64Lit 0#64) .unit) (.snd .v2)
      (Bch := 0) (Bep := 2 ^ 19) (Bi := 0)
      (ok_trivE ctx (.var .zero) rfl fun ρ3 ⟨_, hraw⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hraw)
      (ok_scLitT ctx (.u64Lit 0#64)) (ok_trivT ctx _)) ?_
  exact ok_caseOpt_none (a := .prod spqrChainT (.opt BV256)) ctx (.var .zero) _
    (Qa := fun _ rk => SpqrChainJoinable ℓ Pt rk.1) (Be := 0) (Bbody := 2 ^ 35 + 2 ^ 20)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ4 rk ⟨_, hrk⟩ h => by rcases ρ4 with _ | ⟨_, _⟩; exact hrk rk h)
    (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _
      (ok_spqrStateJoin ctx _ (Ba := 0)
        (ok_trivE ctx _ rfl fun ρ5 ⟨⟨⟨⟨⟨_, hp0, _⟩, _⟩, _⟩, _⟩, hrk⟩ _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
          exact ⟨hp0.1, hp0.2.1, fun _ hch' => (Option.some.inj hch') ▸ hrk⟩))
      (ok_trivE ctx (.snd (.var .zero)) (Q := fun _ (s? : Option (BitVec 256)) => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) s?) (B := 0)
        rfl fun ρ5 _ _ => by rcases ρ5 with _ | ⟨rk, _⟩; exact sat_opt_bv256 rk.2)))
      fun _ _ _ ⟨_, hv, h1, h2⟩ => by subst hv; exact ⟨h1, h2⟩)

/-- `ctx.OK` for `spqrRecvPrepStateComp` (`≤ Bp + Bmv + Bcv + Bsn + 2 ^ 36 + 2 ^ 34 + 2 ^ 24`). -/
theorem ok_spqrRecvPrepStateComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (parts : Expr eOps Γ ePartsT) (msgVer curVer : Expr eOps Γ eU8) (stillNeg : Expr eOps Γ .bool) {Bp Bmv Bcv Bsn : ℕ}
    (hp : ctx.OK P (.ret (liftExpr parts)) (fun _ p => Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp p) Bp)
    (hmv : ctx.OK P (.ret (liftExpr msgVer)) (fun _ _ => True) Bmv)
    (hcv : ctx.OK P (.ret (liftExpr curVer)) (fun _ _ => True) Bcv)
    (hsn : ctx.OK P (.ret (liftExpr stillNeg)) (fun _ _ => True) Bsn) :
    ctx.OK P (L.lift (spqrRecvPrepStateComp I_e parts msgVer curVer stillNeg))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) p.1 ∧
        Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp p.2.1 ∧ (∀ ch, p.2.2 = some ch → SpqrChainRaw ℓ Pt ch))
      (Bp + Bmv + Bcv + Bsn + 2 ^ 36 + 2 ^ 34 + 2 ^ 24) := by
  unfold spqrRecvPrepStateComp spqrNegotiateInitC
  rw [L.bind_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq,
    L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]; change CtxOK ctx _ _ _ _
  let t0Prep : Ty eSig := .prod ePartsT (.prod eU8 (.prod eU8 .bool))
  refine ok_bind (Bk := 2 ^ 19 + (2 ^ 36 + 2 ^ 34 + 2 ^ 23)) ctx (ok_pairE ctx _ _ hp (ok_pairE ctx _ _ hmv (ok_pairE ctx _ _ hcv hsn))) ?_
  refine ok_iteT ctx (lExprSp (Γ := t0Prep :: Γ) (ePure .u8Eq (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
    (.ret (.some (.fst (.var .zero)))) _ (Bb := 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 23)
    (ok_monoB ctx (ok_scT ctx .u8Eq rfl _ (ok_trivT ctx _)))
    (ok_trivE ctx _ rfl fun ρ1 ⟨⟨_, hp0, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact fun _ hp' => (Option.some.inj hp') ▸ spqrStateSplit_parts_post ctx.hPt768 hp0) ?_
  let eNegCond := lExprSp (Γ := t0Prep :: Γ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (.not (.and (ePure .u8Lt (.pair (ePure (.u8Lit 0#8) .unit) (.fst (.snd (.snd .v0))))) (.snd (.snd (.snd .v0)))))
  refine ok_iteT ctx eNegCond (.ret .none) _ (Bb := 2 * 2 ^ 19) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 22)
    (ok_pureE ctx eNegCond rfl rfl fun ρ1 _ hρ1 => by
      have h1 := fw_scalarPureOp ctx (.u8Lit 0#8) rfl .unit ρ1 hρ1 trivial
      have h2 := fw_scalarPureOp ctx .u8Lt rfl (.pair (sessPureOp (.u8Lit 0#8) .unit) (.fst (.snd (.snd (.var .zero))))) ρ1 hρ1 ⟨h1.1, trivial⟩
      dsimp only [eNegCond, lExprSp, liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr]
      have hw2 : exprWork ctx.W.f (sessPureOp .u8Lt (.pair (sessPureOp (.u8Lit 0#8) .unit) (.fst (.snd (.snd (.var .zero)))))) ρ1 ≤ 2 * 2 ^ 19 :=
        h2.2.trans (by simp only [exprWork, Nat.add_zero]; exact Nat.add_le_add_right (h1.2.trans (by change 0 + 2 ^ 19 ≤ 2 ^ 19; decide)) _)
      exact ⟨⟨h2.1, trivial⟩, (Nat.add_le_add_right hw2 0).trans (by decide), trivial⟩)
    (ok_noneE ctx fun _ _ p hp => nomatch hp) ?_
  refine ok_caseOpt_none (a := spqrVnT) ctx (.fst (.snd (.fst (.var .zero)))) _
    (Qa := fun _ vn => Sat (aEnc ℓ Pt) spqrVnT spqrVnWorkShp vn) (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 34 + 2 ^ 22)
    (ok_triv_opt ctx _ rfl fun ρ1 vn ⟨⟨⟨_, hp0, _⟩, _⟩, _⟩ h => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact sat_of_opt_some hp0.2.1 h) ?_
  let negOutT : Ty (atomicSig ℓ Pt) := .opt (B 32)
  let negOutShp : Shp negOutT := capShp ℓ Pt (2 ^ 20) negOutT
  refine ok_bind (Bk := 2 ^ 36 + 2 ^ 21) ctx
    (ok_op_sat ctx (.inr .spqrNegotiateInit) (.spqr .spqrNegotiateInit) (fun h => nomatch h) rfl rfl ((1, 8), ((1, 32), (2, 577)))
      (.pair (.fst (.snd (.var (.succ .zero)))) (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero)))) (Ba := 0) (Bq := 2 ^ 34)
      (ok_trivE ctx _ rfl fun ρ2 ⟨_, hvn⟩ _ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, mv, _⟩, _⟩⟩
        exact ⟨⟨le_rfl, by change (BitCodec.encode mv).length ≤ 8; rw [encode_bv_length]⟩, hvn.2.1, hvn.1⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps, ReductionDsl.AtomicSpqrKemOp.dom, ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap, B, U8, U32]; omega)
      (fun _ _ _ _ hsat => hsat)) ?_
  refine ok_caseOpt_none ctx (.snd (.var .zero)) _ (Qa := fun _ v1? => Sat (aEnc ℓ Pt) negOutT negOutShp v1?)
    (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 21)
    (ok_triv_opt ctx (.snd (.var .zero)) rfl fun ρ3 v1? ⟨_, hnegOut⟩ h2 => by rcases ρ3 with _ | ⟨_, _⟩; exact sat_of_opt_some hnegOut.2 h2) ?_
  refine ok_bind (Bk := 0) ctx
    (ok_spqrResolveChainComp (Γ := .opt (eB 32) :: .prod .bool (.opt (.opt (eB 32))) :: eVnT :: t0Prep :: Γ)
      ctx L (.some .v2) (.snd (.snd (.fst .v3))) (Bvn := 0) (Bch := 0)
      (ok_trivE ctx _ rfl fun ρ4 ⟨⟨⟨_, hvn⟩, _⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hvn)
      (ok_trivE ctx _ rfl fun ρ4 ⟨⟨⟨⟨⟨⟨_, hp0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact (spqrStateSplit_parts_post ctx.hPt768 hp0).2.2)) ?_
  exact ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch) (Be := 0) (Bbody := 0)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ5 ch ⟨_, hc⟩ h => by rcases ρ5 with _ | ⟨_, _⟩; exact hc ch h)
    (ok_trivE ctx _ rfl fun ρ6 ⟨⟨⟨_, hv1⟩, _⟩, hch⟩ _ => by
      rcases ρ6 with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _⟩⟩⟩
      intro p hp'; have h' := Option.some.inj hp'; subst h'
      exact ⟨by cases v1? with | none => exact trivial | some _ => exact ⟨hv1.1.trans (by dsimp only [negOutShp, negOutT, capShp, minEncBits, B]; decide), hv1.2⟩,
        trivial, fun _ hch' => (Option.some.inj hch') ▸ hch⟩)

/-- `ctx.OK` for `spqrRunRecvChainComp` (`≤ Bvn + Bch + Bep + Bm + Bi + 3 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 31`). -/
theorem ok_spqrRunRecvChainComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (vn? : Expr eOps Γ (.opt eVnT)) (ch? : Expr eOps Γ (.opt eChainT))
    (epSec? : Expr eOps Γ (.opt (.prod eU64 eBV256))) (msgEpoch : Expr eOps Γ eU64) (msgIdx : Expr eOps Γ eU32)
    {Bvn Bch Bep Bm Bi : ℕ}
    (hvn : ctx.OK P (.ret (liftExpr vn?)) (fun _ v => Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp v) Bvn)
    (hch : ctx.OK P (.ret (liftExpr ch?)) (fun _ c => ∀ ch, c = some ch → SpqrChainRaw ℓ Pt ch) Bch)
    (hep : ctx.OK P (.ret (liftExpr epSec?)) (fun _ _ => True) Bep)
    (hm : ctx.OK P (.ret (liftExpr msgEpoch)) (fun _ _ => True) Bm)
    (hi : ctx.OK P (.ret (liftExpr msgIdx)) (fun _ _ => True) Bi) :
    ctx.OK P (L.lift (spqrRunRecvChainComp I_e vn? ch? epSec? msgEpoch msgIdx))
      (fun _ y => ∀ p, y = some p → SpqrChainJoinable ℓ Pt p.1) (Bvn + Bch + Bep + Bm + Bi + 3 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 31) := by
  unfold spqrRunRecvChainComp
  rw [L.bind_eq, L.ret_eq, L.ite_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0Rrc : Ty eSig := .prod (.prod (.opt eVnT) (.opt eChainT)) (.prod (.opt (.prod eU64 eBV256)) (.prod eU64 eU32))
  refine ok_bind (Bk := 2 * 2 ^ 19 + (3 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 30 + 2 ^ 28)) ctx
    (ok_pairE ctx _ _ (ok_pairE ctx _ _ hvn hch) (ok_pairE ctx _ _ hep (ok_pairE ctx _ _ hm hi))) ?_
  refine ok_iteT ctx (lExprSp (Γ := t0Rrc :: Γ) (ePure .u64Eq (.pair (.fst (.snd (.snd .v0))) (ePure (.u64Lit 0#64) .unit))))
    (.ret .none) _ (Bb := 2 * 2 ^ 19) (Bbody := 3 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 30 + 2 ^ 28)
    (ok_monoB ctx (ok_scT ctx .u64Eq rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u64Lit 0#64)))))
    (ok_noneE ctx fun _ _ p hp => nomatch hp) ?_
  refine ok_bind (Bk := 2 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 30 + 2 ^ 27) ctx
    (ok_spqrResolveChainComp (Γ := t0Rrc :: Γ) ctx L (.fst (.fst .v0)) (.snd (.fst .v0)) (Bvn := 0) (Bch := 0)
      (ok_trivE ctx _ rfl fun ρ1 ⟨⟨_, ⟨hv, _⟩, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hv)
      (ok_trivE ctx _ rfl fun ρ1 ⟨⟨_, ⟨_, hc⟩, _⟩, _⟩ _ => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hc)) ?_
  refine ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := 0) (Bbody := 2 * 2 ^ 36 + 2 * 2 ^ 35 + 2 ^ 30 + 2 ^ 27)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ2 ch ⟨_, hc⟩ h => by rcases ρ2 with _ | ⟨_, _⟩; exact hc ch h) ?_
  refine ok_bind (Bk := 2 ^ 36 + 2 ^ 35 + 2 ^ 27) ctx
    (ok_spqrAddEpochOptComp (Γ := eChainT :: .opt eChainT :: t0Rrc :: Γ) ctx L .v0 (.fst (.snd .v2)) (Bch := 0) (Bep := 0)
      (ok_trivE ctx (.var .zero) rfl fun ρ3 ⟨_, hraw⟩ _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hraw) (ok_trivT ctx _)) ?_
  exact ok_caseOpt_none (a := spqrChainT) ctx (.var .zero) _ (Qa := fun _ ch => SpqrChainRaw ℓ Pt ch)
    (Be := 0) (Bbody := 2 ^ 36 + 2 ^ 35 + 2 ^ 27)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ4 ch ⟨_, hc⟩ h => by rcases ρ4 with _ | ⟨_, _⟩; exact hc ch h)
    (ok_monoB ctx (ok_spqrChainRecvKeyComp (Γ := eChainT :: .opt eChainT :: eChainT :: .opt eChainT :: t0Rrc :: Γ) ctx L .v0
      (ePure .u64Sub (.pair (.fst (.snd (.snd .v4))) (ePure (.u64Lit 1#64) .unit))) (.snd (.snd (.snd .v4)))
      (Bch := 0) (Bep := 2 * 2 ^ 19) (Bi := 0)
      (ok_trivE ctx (.var .zero) rfl fun ρ5 ⟨_, hraw⟩ _ => by rcases ρ5 with _ | ⟨_, _⟩; exact hraw)
      (ok_monoB ctx (ok_scT ctx .u64Sub rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u64Lit 1#64))))) (ok_trivT ctx _)))

/-- `ctx.OK` for `spqrRecvV1BodyComp` (`≤ Bp + Be + Bi + Br + 97 * W_rem + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32`). -/
theorem ok_spqrRecvV1BodyComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_rem : ℕ} {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (stateParts : Expr eOps Γ ePartsT) (msgEp : Expr eOps Γ eU64) (msgIdx : Expr eOps Γ eU32) (msgRem : Expr eOps Γ (eB 32))
    {Bp Be Bi Br : ℕ}
    (hp : ctx.OK P (.ret (liftExpr stateParts))
      (fun _ p => Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) p.1 ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp p.2.1 ∧
        (∀ ch, p.2.2 = some ch → SpqrChainRaw ℓ Pt ch)) Bp)
    (he : ctx.OK P (.ret (liftExpr msgEp)) (fun _ _ => True) Be)
    (hi : ctx.OK P (.ret (liftExpr msgIdx)) (fun _ _ => True) Bi)
    (hr : ctx.OK P (.ret (liftExpr msgRem)) (fun _ rem => (aEnc ℓ Pt (.bytes 32) rem).length ≤ W_rem) Br) :
    ctx.OK P (L.lift (spqrRecvV1BodyComp I_e stateParts msgEp msgIdx msgRem))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Bp + Be + Bi + Br + 97 * W_rem + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32) := by
  unfold spqrRecvV1BodyComp spqrBraidRecvC
  rw [L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.ret_eq, L.caseOpt_eq, L.ret_eq, L.bind_eq, L.caseOpt_eq, L.ret_eq, L.ret_eq]
  change CtxOK ctx _ _ _ _
  let t0V1 : Ty eSig := .prod ePartsT (.prod eU64 (.prod eU32 (eB 32)))
  refine ok_bind (Bk := 97 * W_rem + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32) ctx
    (ok_pairE ctx _ _ hp (ok_pairE ctx _ _ he (ok_pairE ctx _ _ hi hr))) ?_
  refine ok_caseOpt (a := B 32) ctx (.fst (.fst (.var .zero))) (.ret (.some (.pair (sessPureOp (.bytesLit 32 []) .unit) .none))) _
    (Pn := fun _ => True) (Qa := fun _ v1 => Sat (aEnc ℓ Pt) (B 32) (200000, 2 ^ 20) v1)
    (Be := 0) (Bbody := 97 * W_rem + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32)
    (ok_triv_opt ctx _ rfl fun ρ1 v1 ⟨_, hp0, _⟩ h1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact sat_of_opt_some hp0.1 h1)
    (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _ (ok_emptyB32_sat (c1 := 11000) (c2 := 9 * 352000 + 1) ctx)
      (ok_noneE ctx (Q := fun _ v => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) v) (B := 0) fun _ _ => trivial)))
      fun _ _ _ ⟨_, hv, h1, h2⟩ => by subst hv; exact ⟨h1, h2⟩) ?_
  let braidRecvOutT : Ty (atomicSig ℓ Pt) := .prod (.opt (.prod U64 BV256)) (B 32)
  let braidRecvOutShp : Shp braidRecvOutT := capShp ℓ Pt (2 ^ 20) braidRecvOutT
  refine ok_bind (Bk := 3 * 2 ^ 36 + 3 * 2 ^ 35 + 2 ^ 32) ctx
    (ok_op_sat ctx (.inr .spqrBraidRecv) (.spqr .spqrBraidRecv) (fun h => nomatch h) rfl rfl
      ((200000, 2 ^ 20), ((1, 64), (W_rem / 9 + 1, W_rem)))
      (.pair (.var .zero) (.pair (.fst (.snd (.var (.succ .zero)))) (.snd (.snd (.snd (.var (.succ .zero)))))))
      (Ba := 0) (Bq := 97 * W_rem + 2 ^ 34)
      (ok_trivE ctx _ rfl fun ρ2 ⟨⟨_, _, _, _, hrem⟩, hv1⟩ _ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, me, _, rem⟩, _⟩⟩
        exact ⟨hv1, ⟨le_rfl, by change (BitCodec.encode me).length ≤ 64; rw [encode_bv_length]⟩,
          sat_capShp_of_encode_le ctx.hPt768 (B 32) trivial rfl rem hrem⟩)
      (by dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps, ReductionDsl.AtomicSpqrKemOp.dom, ReductionDsl.Ops.sum, Sum.elim, spkOpDomSlope, spkOpQConst, shpEncCap, B, U64]; omega)
      (fun _ _ _ _ hsat => hsat)) ?_
  refine ok_caseOpt_none ctx (.snd (.snd (.var .zero))) _ (Qa := fun _ bo => Sat (aEnc ℓ Pt) braidRecvOutT braidRecvOutShp bo)
    (Be := 0) (Bbody := 3 * 2 ^ 36 + 3 * 2 ^ 35 + 2 ^ 32)
    (ok_triv_opt ctx _ rfl fun ρ3 bo ⟨_, hbo⟩ h2 => by rcases ρ3 with _ | ⟨_, _⟩; exact sat_of_opt_some hbo.2.2 h2) ?_
  let Γ4 : List (Ty eSig) := .prod (.opt (.prod eU64 eBV256)) (eB 32) :: .prod .bool (.prod .bool (.opt (.prod (.opt (.prod eU64 eBV256)) (eB 32)))) :: eB 32 :: t0V1 :: Γ
  refine ok_bind (Bk := 2 ^ 35 + 2 ^ 20) ctx
    (ok_spqrRunRecvChainComp (Γ := Γ4) ctx L (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
      (Bvn := 0) (Bch := 0) (Bep := 0) (Bm := 0) (Bi := 0)
      (ok_trivE ctx _ rfl fun ρ4 ⟨⟨⟨⟨_, hp0, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp0.2.1)
      (ok_trivE ctx _ rfl fun ρ4 ⟨⟨⟨⟨_, hp0, _⟩, _⟩, _⟩, _⟩ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp0.2.2)
      (ok_trivT ctx _) (ok_trivT ctx _) (ok_trivT ctx _)) ?_
  exact ok_caseOpt_none (a := .prod spqrChainT (.opt BV256)) ctx (.var .zero) _
    (Qa := fun _ rk => SpqrChainJoinable ℓ Pt rk.1) (Be := 0) (Bbody := 2 ^ 35 + 2 ^ 20)
    (ok_triv_opt ctx (.var .zero) rfl fun ρ5 rk ⟨_, hrk⟩ h => by rcases ρ5 with _ | ⟨_, _⟩; exact hrk rk h)
    (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _
      (ok_spqrStateJoin ctx _ (Ba := 0)
        (ok_trivE ctx _ rfl fun ρ6 ⟨⟨⟨_, hbo⟩, _⟩, hrk⟩ _ => by
          rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨⟨hbo.2.1.trans (by dsimp only [braidRecvOutShp, braidRecvOutT, capShp, minEncBits, B]; decide), hbo.2.2⟩,
            trivial, fun _ hch' => (Option.some.inj hch') ▸ hrk⟩))
      (ok_trivE ctx (.snd (.var .zero)) (Q := fun _ (s? : Option (BitVec 256)) => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) s?) (B := 0)
        rfl fun ρ6 _ _ => by rcases ρ6 with _ | ⟨rk, _⟩; exact sat_opt_bv256 rk.2)))
      fun _ _ _ ⟨_, hv, h1, h2⟩ => by subst hv; exact ⟨h1, h2⟩)

private theorem ok_spqrRecvAfterHdr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_msg : ℕ} {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)}
    {P4 : Env (liftCtx (Pt := Pt) (.prod eU8 (.prod eU8 .bool) :: ePartsT :: spqrPreambleT (ℓ := ℓ) :: .prod (eB 32) (eB 32) :: Γ)) → Prop}
    (hp4 : ∀ ρ4, P4 ρ4 →
      Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp (envHd (envTl ρ4)) ∧
      (aEnc ℓ Pt (.bytes 32) (envHd (envTl (envTl ρ4))).2.2.2).length ≤ W_msg) :
    CtxOK ctx P4
      (L.lift (.ite (ePure .u8Lt (.pair (.fst .v2) (.fst (.snd .v0)))) (.ret .none)
        (.ite (.and (.not (ePure .u8Eq (.pair (.fst .v2) (.fst .v0)))) (.not (.snd (.snd .v0)))) (.ret .none)
          (.ite (ePure .u8Eq (.pair (.fst .v0) (ePure (.u8Lit 0#8) .unit)))
            (.ret (.some (.pair (ePure (.bytesLit 32 []) .unit) .none)))
            (.ite (ePure .u8Lt (.pair (.fst .v0) (.fst .v2)))
              (spqrRecvGreaterComp I_e .v1 (.fst (.snd (.snd .v2))))
              (.bind (spqrRecvPrepStateComp I_e .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0)))
                (.caseOpt .v0 (.ret .none) (spqrRecvV1BodyComp I_e .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))))))))))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (2 ^ 19 + (97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 30)) := by
  refine ok_lift_ite ctx L _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 19) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 30)
    (ok_postQ ctx (ok_scT ctx .u8Lt rfl _ (ok_trivT ctx _)) fun _ _ _ _ => ite_bool_prop _ (fun _ => trivial) (fun _ => trivial))
    (by rw [L.ret_eq]; exact ok_noneE ctx fun _ _ => trivial) ?_
  refine ok_lift_ite ctx L _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 19) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 29)
    (ok_pureE ctx _ rfl rfl fun ρ4 _ hρ4 => by
      have h1 := fw_scalarPureOp ctx .u8Eq rfl (.pair (.fst (.var (.succ (.succ .zero)))) (.fst (.var .zero))) ρ4 hρ4 (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρ4)
      exact ⟨⟨h1.1, exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) _ rfl ρ4⟩,
        by change exprWork ctx.W.f (sessPureOp .u8Eq _) ρ4 + 0 ≤ 2 ^ 19; exact le_trans (Nat.add_le_add_right h1.2 0) (by dsimp only [exprWork]; omega),
        ite_bool_prop _ (fun _ => trivial) (fun _ => trivial)⟩)
    (by rw [L.ret_eq]; exact ok_noneE ctx fun _ _ => trivial) ?_
  refine ok_lift_ite ctx L _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 * 2 ^ 19) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 28)
    (ok_postQ ctx (ok_scT ctx .u8Eq rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u8Lit 0#8))))
      fun _ _ _ _ => ite_bool_prop _ (fun _ => trivial) (fun _ => trivial))
    (ok_lift_ret ctx L _ (ok_postQ ctx (ok_someE ctx _ (ok_pairE ctx _ _ (ok_emptyB32_sat (c1 := 11000) (c2 := 9 * 352000 + 1) ctx)
      (ok_noneE ctx (Q := fun _ v => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) v) (B := 0) fun _ _ => trivial)))
      fun _ _ _ ⟨_, hv, h1, h2⟩ => by subst hv; exact ⟨h1, h2⟩)) ?_
  let Γ4 : List (Ty eSig) := .prod eU8 (.prod eU8 .bool) :: ePartsT :: spqrPreambleT (ℓ := ℓ) :: .prod (eB 32) (eB 32) :: Γ
  refine ok_lift_ite ctx L _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 2 ^ 19) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 27)
    (ok_postQ ctx (ok_scT ctx .u8Lt rfl _ (ok_trivT ctx _)) fun _ _ _ _ => ite_bool_prop _ (fun _ => trivial) (fun _ => trivial))
    (ok_monoB ctx (ok_spqrRecvGreaterComp (Γ := Γ4) ctx L .v1 (.fst (.snd (.snd .v2))) (Bp := 0) (Bm := 0)
      (ok_trivE ctx (liftExpr (Γ := Γ4) .v1) (exprTrivFits_liftExpr _ rfl) fun ρ4 ⟨⟨⟨⟨hp4_0, _⟩, _⟩, _⟩, _⟩ _ => by
        have hp0 := (hp4 ρ4 hp4_0).1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact spqrStateSplit_parts_post ctx.hPt768 hp0)
      (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)))) ?_
  refine ok_lift_bind (Bk := 97 * W_msg + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32) ctx L
    (ok_spqrRecvPrepStateComp (Γ := Γ4) ctx L .v1 (.fst .v2) (.fst .v0) (.snd (.snd .v0)) (Bp := 0) (Bmv := 0) (Bcv := 0) (Bsn := 0)
      (ok_trivE ctx (liftExpr (Γ := Γ4) .v1) (exprTrivFits_liftExpr _ rfl) fun ρ4 ⟨⟨⟨⟨hp4_0, _⟩, _⟩, _⟩, _⟩ _ => by
        have hp0 := (hp4 ρ4 hp4_0).1; rcases ρ4 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp0)
      (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)) (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)) (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl))) ?_
  refine ok_lift_caseOpt (a := ePartsT) ctx L .v0 (.ret .none) _ (Pn := fun _ => True)
    (Qa := fun _ p => Sat (aEnc ℓ Pt) (.opt (B 32)) (200000, 2 ^ 20) p.1 ∧ Sat (aEnc ℓ Pt) (.opt spqrVnT) spqrVnWorkShp p.2.1 ∧
      (∀ ch, p.2.2 = some ch → SpqrChainRaw ℓ Pt ch))
    (Be := 0) (Bbody := 97 * W_msg + 4 * 2 ^ 36 + 2 ^ 35 + 2 ^ 34 + 2 ^ 32)
    ?_
    (by rw [L.ret_eq]; exact ok_noneE ctx fun _ _ => trivial)
    (ok_monoB ctx (ok_spqrRecvV1BodyComp (Γ := ePartsT :: .opt ePartsT :: Γ4) ctx L .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
      (Bp := 0) (Be := 0) (Bi := 0) (Br := 0)
      (ok_trivE ctx (liftExpr (Γ := ePartsT :: .opt ePartsT :: Γ4) .v0) (exprTrivFits_liftExpr _ rfl) fun ρ6 ⟨_, hp1⟩ _ => by rcases ρ6 with _ | ⟨_, _⟩; exact hp1)
      (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl)) (ok_trivT ctx _ (exprTrivFits_liftExpr _ rfl))
      (ok_trivE ctx (liftExpr (Γ := ePartsT :: .opt ePartsT :: Γ4) (.snd (.snd (.snd .v4)))) (exprTrivFits_liftExpr _ rfl) fun ρ6 ⟨⟨⟨⟨⟨⟨hp4_0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
        rcases ρ6 with _ | ⟨_, _ | ⟨_, ρ4⟩⟩; have hrem := (hp4 ρ4 hp4_0).2; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hrem)))
  refine ok_trivE ctx (liftExpr (Γ := .opt ePartsT :: Γ4) .v0) (exprTrivFits_liftExpr _ rfl) ?_
  intro ρ5 hp _
  rcases ρ5 with _ | ⟨x, _⟩
  cases x with
  | none => exact trivial
  | some p => exact hp.2 p rfl

private theorem ok_spqrRecvHdrE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty eSig)} {P3 : Env (liftCtx (Pt := Pt) (ePartsT :: spqrPreambleT (ℓ := ℓ) :: .prod (eB 32) (eB 32) :: Γ)) → Prop} :
    CtxOK ctx P3
      (.ret (liftExpr (Γ := ePartsT :: spqrPreambleT (ℓ := ℓ) :: .prod (eB 32) (eB 32) :: Γ) (t := .prod eU8 (.prod eU8 .bool))
        (.letE (.caseOpt (.fst .v0) (ePure (.u8Lit 0#8) .unit) (ePure (.u8Lit 1#8) .unit))
          (.pair .v0 (.caseOpt (.fst (.snd .v1))
            (.pair .v0 (ePure .u8Eq (.pair .v0 (ePure (.u8Lit 0#8) .unit))))
            (.pair (ePure .u8OfNat (ePure .u32ToNat (.fst (.snd (.snd .v0))))) (.bool true)))))))
      (fun _ _ => True) (2 ^ 22) := by
  dsimp only [liftExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftOpExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftPureOpExpr, Expr.v0, Expr.v1,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  exact ok_letE (Qa := fun _ _ => True) (Ba := 2 ^ 19) (Bb := 2 * 2 ^ 19) ctx _ _
    (ok_monoB ctx (ok_caseOptE (a := B 32) ctx (.fst (.var .zero)) _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
      (Be := 0) (Bbody := 2 ^ 19) (ok_triv_opt ctx _ rfl fun _ _ _ _ => trivial)
      (ok_scLitT ctx (.u8Lit 0#8)) (ok_scLitT ctx (.u8Lit 1#8))))
    (ok_monoB ctx (ok_pairT ctx _ _ (ok_trivT ctx _)
      (ok_monoB (B' := 2 * 2 ^ 19) ctx (ok_caseOptE (a := spqrVnT) ctx (.fst (.snd (.var (.succ .zero)))) _ _ (Pn := fun _ => True) (Qa := fun _ _ => True)
        (Be := 0) (Bbody := 2 * 2 ^ 19) (ok_triv_opt ctx _ rfl fun _ _ _ _ => trivial)
        (ok_monoB ctx (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scT ctx .u8Eq rfl _ (ok_pairT ctx _ _ (ok_trivT ctx _) (ok_scLitT ctx (.u8Lit 0#8))))))
        (ok_monoB ctx (ok_pairT ctx _ _ (ok_scT ctx .u8OfNat rfl _ (ok_scT ctx .u32ToNat rfl _ (ok_trivT ctx _))) (ok_trivT ctx _)))))))

/-- `ctx.OK` for `spqrRecvComp` (`≤ Be + 110 * W_msg + 6 * 2 ^ 36 + 2 ^ 34`), delivering
`pq'` `≤ 9 * 352000 + 1` bits and optional `BV256` salt! -/
theorem ok_spqrRecvComp (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {W_msg : ℕ} (hWFit : Fits w (16 * w * (W_msg + 64)))
    {ι_e : Type} {T_e : OracleSpec ι_e} {I_e : Iface eSig T_e}
    (L : E2ECompLift ℓ Pt C K Dh encPt encT decT lam I_e (withAtomicSmp ctx.I₀))
    {Γ : List (Ty eSig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr eOps Γ (.prod (eB 32) (eB 32))) {Be : ℕ}
    (he : ctx.OK P (.ret (liftExpr e)) (fun _ x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ 2 ^ 25 ∧ (aEnc ℓ Pt (.bytes 32) x.2).length ≤ W_msg) Be) :
    ctx.OK P (L.lift (spqrRecvComp I_e e))
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (.prod (B 32) (.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Be + 110 * W_msg + 6 * 2 ^ 36 + 2 ^ 34) := by
  unfold spqrRecvComp; change CtxOK ctx _ _ _ _
  let preT : Ty (atomicSig ℓ Pt) := .prod U8 (.prod U64 (.prod U32 (B 32)))
  let preShp : Shp preT := ((1, 8), ((1, 64), ((1, 32), (W_msg / 9 + 1, W_msg))))
  refine ok_lift_bind (Bk := 110 * W_msg + 6 * 2 ^ 36 + 2 ^ 34) ctx L (ok_lift_ret ctx L e he) ?_
  refine ok_lift_caseOpt (a := spqrPreambleT (ℓ := ℓ)) ctx L (ePure .spqrParsePreamble (.snd .v0)) (.ret .none) _
    (Pn := fun _ => True) (Qa := fun _ pr => Sat (aEnc ℓ Pt) preT preShp pr)
    (Be := 13 * W_msg + 2 ^ 17) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 33)
    (ok_postQ (B' := 13 * W_msg + 2 ^ 17) ctx
      (ok_spqrParsePreamble ctx hWFit (.snd (.var .zero)) (Ba := 0)
        (ok_trivE ctx (.snd (.var .zero)) rfl fun ρ1 ⟨_, _, h2⟩ _ => by rcases ρ1 with _ | ⟨_, _⟩; exact h2))
      fun _ y _ hy => by cases y with | none => exact trivial | some _ => exact hy)
    (by rw [L.ret_eq]; exact ok_noneE ctx fun _ _ => trivial) ?_
  exact ok_lift_caseOpt (a := ePartsT) ctx L (ePure .spqrStateSplit (.fst .v1)) (.ret .none) _
    (Pn := fun _ => True) (Qa := fun _ parts => Sat (aEnc ℓ Pt) spqrStatePartsT spqrStatePartsConstShp parts)
    (Be := 2 ^ 30) (Bbody := 97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 31)
    (ok_postQ (B' := 2 ^ 30) ctx
      (ok_spqrStateSplit ctx (.fst (.var (.succ .zero))) (Ba := 0)
        (ok_trivE ctx _ rfl fun ρ2 ⟨⟨_, h1, _⟩, _⟩ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h1))
      fun _ y _ hy => by cases y with | none => exact trivial | some _ => exact hy)
    (by rw [L.ret_eq]; exact ok_noneE ctx fun _ _ => trivial)
    (ok_lift_bind (Bk := 2 ^ 19 + (97 * W_msg + 5 * 2 ^ 36 + 2 ^ 35 + 2 * 2 ^ 34 + 2 ^ 32 + 2 ^ 30)) ctx L
      (ok_lift_ret ctx L _ (ok_spqrRecvHdrE ctx))
      (ok_spqrRecvAfterHdr ctx L fun ρ4 ⟨⟨⟨_, hpr⟩, hp0⟩, _⟩ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp0, hpr.2.2.2.2⟩))

end SpqrProofs

end SpqrSimSOK

end Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
