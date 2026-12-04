/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DrSendKCOK`, `drSendWct` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
-- proof-setup: allow-public-import (`hwFour` in exported `drSendKCOK_17_true` signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindSpqr
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Closed `DrSendKCOK` Proof (`HaltedKindDrSendKCOKProof`, #67)

Untrusted, proofs only (`0` `sorry`, `0` raises). Proves `drSendKCOK_17_true` at
`drSendBds ℓ := 9000 * ℓ + 43,000,000,000` and `drSendWct ℓ` by composing `PureBnd` combinators,
`AutoCompHaltedKindDrRecv` (`SymQryOK`, `KEOK.symTabledD`, `toQ_sym_le`, `pureBnd_optBytes32Lit`),
`AutoCompHaltedKindSpqr.spqrSend_kcok_of`, and one shared no-nat `compKindQueryCode17` sharp
bound helper.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open _root_.CryptoGames.SM (sendsInE)
open CryptoVerification.E2E (Bytes serializedPartyAddresses)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr
  GhostStT IdKey Ops PK PlainT Sig Ty U8 U32 U64 atomicE2EOps atomicPureOps atomicSig drSenderChainT
  ghostPartsT signalHdrT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer sendAddrsE sessionVersionEffE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW numRegs)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv (KEOK.symTabledD
  SymQryOK eval_optBytes32Lit_le pureBnd_optBytes32Lit symAOp symAOp_tabled symKTag toQ_sym_le)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (PureBnd)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindSpqr (spqrSend_kcok_of)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindAnsPred
  compKindQueryCode e2eOpCod_adm e2eOpCod_dyn_layK_le e2eOpGuardCap e2eOpRawExt e2eOpSer
  e2eOpSer_bits e2eOpSer_stk_le flatTimeConst_le_B isNonHmacSessOp isPow8E2EOp layKB layK_sLay_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drHooks drIe drOO
  liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK drSendWct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_ghost drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.conseq
  KCOK.ret KEOK.conseq KEOK.ghostStateJoin KEOK.ghostStateSplit castExprTy_eq_self)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct
  isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KEOK
  KEOK.caseOpt KEOK.letE KEOK.pair compKindQueryCode17 xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (KindOK.post_and)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSpqrSharp (xq17_chainStep_sharp_1024
  xq17_spqrChainAddEpoch_sharp_6p1M xq17_spqrChainFromVn_sharp_6p1M xq17_spqrChainNextKey_sharp_6p1M)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer
  regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat sessOpFlat tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinPartsShpW
  ghostSnapPartsShpW)

/-- Closed dynamic step budget for `drSendC` (`9000 * ℓ + 43,000,000,000`). -/
@[expose] def drSendBds (ℓ : ℕ) : ℕ := 9000 * ℓ + 43000000000

@[reducible] private def drSenderChainShpK (ℓ : ℕ) (Pt : Type) :
    Computational.Proofs.WordRAM.Compile.NatRange.Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
  (((2, 256), (1, 256)), ((1, 256), (1, 32)))

/-! ## §1. Query wire-length bounds & pure stage `KEOK` certificates -/

private theorem toQ_chainStep_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .chainStep) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .chainStep rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 := x
    change (BitCodec.encode x0.1 ++ BitCodec.encode x0.2).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; decide)

private theorem toQ_deriveMsgKeys_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .deriveMsgKeys) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .deriveMsgKeys rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 × BitVec 32 × Option (BitVec 256) := x
    have hopt : (((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2).length ≤ 257 := by
      cases x0.2.2 with
      | none => change ([false] : List Bool).length ≤ 257; simp
      | some k => change (true :: BitCodec.encode k).length ≤ 257; rw [List.length_cons, encode_bv_length]
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++
      ((Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt))).bitCodec trivial).encode x0.2.2)).length + 22 ≤ 1024
    simp only [List.length_append, encode_bv_length]; omega)

private theorem toQ_aes256CbcEnc_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .aes256CbcEnc) x)).length ≤ 8 * ℓ + 512 :=
  toQ_sym_le S ℓ w Pt MP hWin .aes256CbcEnc rfl rfl rfl (8 * ℓ + 512) x (by
    rcases x with ⟨k, iv, pt⟩
    have hk : (BitCodec.encode k).length = 256 := encode_bv_length k
    have hiv : (BitCodec.encode iv).length = 128 := encode_bv_length iv
    have hpt : (aEnc ℓ Pt .plain pt).length = 8 * ℓ := encode_plain_length (x := pt)
    change (BitCodec.encode k ++ (BitCodec.encode iv ++ aEnc ℓ Pt .plain pt)).length + 22 ≤ 8 * ℓ + 512
    simp only [List.length_append]; omega)

private theorem toQ_signalMsgEncode_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x)
    (hct : bLen ℓ Pt x.2.1 ≤ 9 * ℓ + 1024) (hpq : bLen ℓ Pt x.2.2.1 ≤ 865)
    (haddr : ∀ a, x.2.2.2.1 = some a → bLen ℓ Pt a ≤ 1153) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .signalMsgEncode) x)).length ≤ 9 * ℓ + 8192 :=
  toQ_sym_le S ℓ w Pt MP hWin .signalMsgEncode rfl rfl rfl (9 * ℓ + 8192) x (by
    rcases x with ⟨⟨ver, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩
    dsimp only at hct hpq haddr
    have hver : (aEnc ℓ Pt .u8 ver).length = 8 := encode_bv_length _
    have hrk : (aEnc ℓ Pt .pk rk).length = 256 := encode_publicKey_length rk
    have hctr : (aEnc ℓ Pt .u32 ctr).length = 32 := encode_bv_length _
    have hprev : (aEnc ℓ Pt .u32 prevCtr).length = 32 := encode_bv_length _
    have hidS : (aEnc ℓ Pt .idKey idS).length = 256 := encode_identityKey_len idS
    have hidR : (aEnc ℓ Pt .idKey idR).length = 256 := encode_identityKey_len idR
    have hmac : (aEnc ℓ Pt .bv256 macKey).length = 256 := encode_bv_length _
    have had : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode addr?).length ≤ 1154 := by
      cases addr? with
      | none => change ([false] : List Bool).length ≤ 1154; simp
      | some a =>
          have ha := haddr a rfl; unfold bLen at ha
          change (true :: aEnc ℓ Pt (.bytes 32) a).length ≤ 1154; rw [List.length_cons]; omega
    unfold bLen at hct hpq
    change ((aEnc ℓ Pt .u8 ver ++ (aEnc ℓ Pt .pk rk ++ (aEnc ℓ Pt .u32 ctr ++ aEnc ℓ Pt .u32 prevCtr))) ++
      (aEnc ℓ Pt (.bytes 32) ct ++ (aEnc ℓ Pt (.bytes 32) pqMsg ++
        (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode addr? ++
          (aEnc ℓ Pt .idKey idS ++ (aEnc ℓ Pt .idKey idR ++ aEnc ℓ Pt .bv256 macKey)))))).length + 22 ≤
      9 * ℓ + 8192
    simp only [List.length_append]
    omega)

private theorem keok_failPair {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (hg : PureBnd ℓ w Pt MP (liftE2EExpr gE) P 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (.pair gE (e2ePureOp (.bytesLit 32 []) .unit))) (fun _ _ => True) 300000 :=
  ((PureBnd.pair hg
    (PureBnd.atomicOp hWin (Bo := 60000) (.bytesLit 32 []) .unit (PureBnd.ofStatic hWin _ rfl)
      (fun _ _ => fits_of_lt64 hWin (by
        change (aEnc ℓ Pt (.bytes 32) []).length < 2 ^ 64; rw [aEnc_bytes_length]; decide))
      (fun _ _ => by simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval,
        List.length_nil]; omega)
      (fun _ _ => (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.rkPureOpW_le_1600
        ℓ Pt w _ _).trans (by
          simp only [Computational.Proofs.WordRAM.Compile.CompMFTable.compSz, Ops.ioW, Ty.io,
            _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost, AtomicPureOp.eval,
            PNat.val_ofNat, List.length_nil]; omega)))).mono (by omega)).toKEOK_post fun _ _ => trivial

private theorem drSendPreE_keok {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (hgS : HaltedKindKiQueryOkKEOKRo.isStruct (liftE2EExpr (Pt := Pt) gE) = true)
    {Ba : ℕ} (hg : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr gE)
      (fun _ g => GhostSnapWFW epMax g) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drSendPreE gE))
      (fun _ o => ∀ v, o = some v →
        Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
          Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) v.2.1)
      (Ba + 6800250000) := by
  unfold drSendPreE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Bb := 250000)
      (KEOK.ghostStateSplit hWin ((Nat.le_succ epMax).trans hEp)
        (lt_of_le_of_lt (Nat.le_succ epMax) hFep)
        (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ hgS)) hg)
      ((PureBnd.ofStatic hWin _ rfl).mono (by decide) |>.toKEOK_post fun (.cons parts _) h v hv => by
        have hsc? := h.2.2.2.2.2.2.2.2.2.2.1
        simp only [gpSc, gpRemId, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval,
          Env.get, envHd] at hv hsc?
        cases hsc : parts.2.2.2.2.2.2.2.2.2.1 with
        | none => rw [hsc] at hv; cases hv
        | some sc =>
            rw [hsc] at hv hsc?; dsimp only at hv; split_ifs at hv
            cases hrem : parts.2.2.2.1 with
            | none => rw [hrem] at hv; cases hv
            | some remId => rw [hrem] at hv; cases hv; exact ⟨h.2, hsc?⟩))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

private theorem drSendPostE_keok {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqStep BqMk BqEnc BqMsg : ℕ}
    (hStep : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqStep)
    (hMk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqMk)
    (hEnc : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcEnc (8 * ℓ + 512) BqEnc)
    (hMsg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgEncode (9 * ℓ + 8192) BqMsg)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (mE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32)
        (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
    (hTopS : HaltedKindKiQueryOkKEOKRo.isStruct (liftE2EExpr (Pt := Pt)
      (.pair (.pair gE mE) (.pair partsE (.pair scE (.pair remIdE pqOutE))))) = true)
    (hInv : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) ((liftE2EExpr partsE).eval ρ) ∧
      Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) ((liftE2EExpr scE).eval ρ) ∧
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) ((liftE2EExpr pqOutE).eval ρ).1 ∧
      bLen ℓ Pt ((liftE2EExpr pqOutE).eval ρ).2.2 ≤ 865) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ _ => True) (1701000000 + BqStep + BqMk + BqEnc + BqMsg) := by
  let topT : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
    .prod (.prod CryptoVerification.E2E.Costed.GhostStT CryptoVerification.E2E.Costed.PlainT)
      (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT
          (.prod CryptoVerification.E2E.Costed.IdKey
            (.prod (CryptoVerification.E2E.Costed.B 32)
              (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))))
  unfold drSendPostE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (B := 0 + ((0 + BqStep) + max 300000 ((0 + BqMk) + ((0 + 1700000000) + ((100000 + ((0 + BqEnc) + 600000)) + BqMsg)))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KEOK.letE (a := liftTy (Pt := Pt) topT) (Qa := fun _ t0 =>
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) t0.2.1 ∧
      Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) t0.2.2.1 ∧
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) t0.2.2.2.2.1 ∧
      bLen ℓ Pt t0.2.2.2.2.2.2 ≤ 865)
    (KEOK.struct _ hTopS fun ρ hP => hInv ρ hP) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.symTabledD hWin hℓ hcap .chainStep rfl hStep _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (fun _ x _ _ => toQ_chainStep_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ _ => trivial))
    (KEOK.conseq (keok_failPair hWin (.fst (.fst .v0)) (PureBnd.ofStatic hWin _ rfl))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_left _ _)) ?_
  refine KEOK.conseq
    (B := (0 + BqMk) + ((0 + 1700000000) + ((100000 + ((0 + BqEnc) + 600000)) + BqMsg)))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _)
  refine KEOK.letE (Qa := fun _ _ => True)
    (KEOK.symTabledD hWin hℓ hcap .deriveMsgKeys rfl hMk _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (fun _ x _ _ => toQ_deriveMsgKeys_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ _ => trivial)) ?_
  refine KEOK.conseq (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Ba := 0 + 1700000000) (Bb := (100000 + ((0 + BqEnc) + 600000)) + BqMsg) ?hJoin ?hWire)
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl
  case hJoin =>
    have hLiftJoin : ∀ {Γ₀ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
        (a : Expr (drOO ℓ MP) Γ₀ CryptoVerification.E2E.Costed.ghostPartsT),
        liftE2EExpr (Pt := Pt) (e2ePureOp .ghostStateJoin a) =
          Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.inl (.inl .ghostStateJoin)) (liftE2EExpr (Pt := Pt) a) := fun a =>
      (castExprTy_eq_self _ _).trans
        (congrArg (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.inl (.inl .ghostStateJoin))) (castExprTy_eq_self _ _))
    rw [hLiftJoin]
    refine KEOK.conseq (KEOK.ghostStateJoin hWin hEp ?hPure (PureBnd.toKEOK_post ?hPb ?hPost))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl
    case hPure =>
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        sendsInE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2]
      simp [Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps]
    case hPb =>
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        sendsInE, liftE2EExpr]
      refine (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair
              (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) ?_))
              (PureBnd.ofStatic hWin _ rfl))))))))).mono (by decide)
      intro ρ h
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨t0, _⟩⟩⟩
      exact lt_of_le_of_lt (Nat.add_le_add_right (h.1.1.2.1.2.2.2.2.2.2.2.1 : t0.2.1.2.2.2.2.2.2.2.1 ≤ epMax) 1) hFep
    case hPost =>
      intro ρ h
      rcases ρ with _ | ⟨_, _ | ⟨step, _ | ⟨t0, _⟩⟩⟩
      obtain ⟨hs, hsc, hpq, _⟩ := h.1.1.2
      dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs,
        Expr.v1, Expr.v2, liftE2EExpr, liftVar, Expr.eval, ghostJoinPartsShpW, ghostSnapPartsShpW] at hs ⊢
      simp only [Env.get]
      refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        (by split_ifs; exact Nat.le_succ_of_le hs.2.2.2.2.2.2.2.1; exact Nat.succ_le_succ hs.2.2.2.2.2.2.2.1),
        ⟨hs.2.2.2.2.2.2.2.2.1.1, fun e he => (hs.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax)⟩,
        ⟨hsc.1, ⟨le_rfl, (encode_bv_length _).le⟩, ⟨le_rfl, (encode_bv_length _).le⟩⟩,
        hs.2.2.2.2.2.2.2.2.2.2.1, hpq⟩
  case hWire =>
    have hLiftMsg : ∀ {Γ₀ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
        (a : Expr (drOO ℓ MP) Γ₀ (CryptoVerification.E2E.Costed.E2ECryptoOp.dom ℓ .signalMsgEncode)),
        liftE2EExpr (Pt := Pt) (e2eCryptoOp .signalMsgEncode a) =
          Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (symAOp ℓ MP .signalMsgEncode) (liftE2EExpr (Pt := Pt) a) := fun a =>
      (castExprTy_eq_self _ _).trans
        (congrArg (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (symAOp ℓ MP .signalMsgEncode)) (castExprTy_eq_self _ _))
    rw [hLiftMsg]
    refine KEOK.symTabledD hWin hℓ hcap .signalMsgEncode rfl hMsg _
      (Qa := fun _ x => bLen ℓ Pt x.2.1 ≤ 9 * ℓ + 1024 ∧ (bLen ℓ Pt x.2.2.1 ≤ 865 ∧
        ∀ a, x.2.2.2.1 = some a → bLen ℓ Pt a ≤ 1153))
      (Ba := 100000 + ((0 + BqEnc) + 600000)) ?hArg
      (fun _ x _ ⟨hct, hpq, had⟩ => toQ_signalMsgEncode_le S ℓ w Pt MP hWin x hct hpq had)
      (fun _ _ _ _ _ _ => trivial)
    case hArg =>
      refine KEOK.conseq (KEOK.pair (a := signalHdrT)
        (b := .prod (B 32) (.prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256)))))
        (Qa := fun _ _ => True)
        (Qb := fun _ y => bLen ℓ Pt y.1 ≤ 9 * ℓ + 1024 ∧ (bLen ℓ Pt y.2.1 ≤ 865 ∧
          ∀ a, y.2.2.1 = some a → bLen ℓ Pt a ≤ 1153))
        (Ba := 100000) (Bb := (0 + BqEnc) + 600000) ?hHdr
        (KEOK.pair (a := B 32)
          (b := .prod (B 32) (.prod (.opt (B 32)) (.prod IdKey (.prod IdKey BV256))))
          (Qa := fun _ x => bLen ℓ Pt x ≤ 9 * ℓ + 1024)
          (Qb := fun _ y => bLen ℓ Pt y.1 ≤ 865 ∧ ∀ a, y.2.1 = some a → bLen ℓ Pt a ≤ 1153)
          (Ba := 0 + BqEnc) (Bb := 600000) ?hCt ?hTail))
        (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl
      case hHdr =>
        exact (PureBnd.pair (PureBnd.u8OfNat hWin (PureBnd.ofStatic hWin _ rfl)
            (fun _ _ => lt_trans (BitVec.isLt _) (by norm_num)))
          (PureBnd.ofStatic hWin _ rfl)).mono (by decide) |>.toKEOK_post fun _ _ => trivial
      case hCt =>
        exact KEOK.symTabledD hWin hℓ hcap .aes256CbcEnc rfl hEnc _ (Qa := fun _ _ => True) (Ba := 0)
          (KEOK.struct _ rfl fun _ _ => trivial)
          (fun _ x _ _ => toQ_aes256CbcEnc_le S ℓ w Pt MP hWin x) (fun _ _ _ _ _ hsy => hsy.2)
      case hTail =>
        refine PureBnd.toKEOK_post ?_ fun ρ h => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨t0, _⟩⟩⟩
          refine ⟨h.1.1.2.2.2.2, fun a ha => ?_⟩
          dsimp only [sendAddrsE, gpPend, gpIsB, Expr.v2, liftE2EExpr, liftVar, Expr.eval] at ha
          simp only [Env.get] at ha
          cases hpend : t0.2.1.2.2.2.2.2.2.1 <;> simp only [hpend, Bool.false_eq_true, ↓reduceIte] at ha
          · cases ha
          · cases hisb : t0.2.1.1 <;> simp only [hisb, Bool.false_eq_true, ↓reduceIte] at ha
            · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B) _ a ha
            · exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A) _ a ha
        dsimp only [sendAddrsE, liftE2EExpr]
        exact (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair
            (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
              (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
                (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A))
                (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B)))
              (PureBnd.ofStatic hWin _ rfl))
            (PureBnd.ofStatic hWin _ rfl))).mono (by omega)

/-! ## §2. Parametric `drSendKCOK_of` -/

private theorem drSendC_kcok {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqBraid BqFromVn BqAdd BqNk BqStep BqMk BqEnc BqMsg : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend 1050000 BqBraid)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    (hStep : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqStep)
    (hMk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqMk)
    (hEnc : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcEnc (8 * ℓ + 512) BqEnc)
    (hMsg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgEncode (9 * ℓ + 8192) BqMsg)
    {Bds : ℕ → ℕ}
    (hBds : 19205000000 + BqBraid + BqFromVn + BqAdd + BqNk + BqStep + BqMk + BqEnc + BqMsg ≤ Bds ℓ)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    {Be : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e)
      (fun _ x => GhostSnapWFW epMax x.1) Be) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ _ => True) (Be + Bds ℓ) := by
  unfold drSendC; dsimp only [liftDrC, Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp]
  refine KCOK.conseq (Q := fun _ _ => True)
    (B := Be + ((0 + 6800250000) + ((0 + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) +
      (0 + (1701000000 + BqStep + BqMk + BqEnc + BqMsg)))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
  refine KCOK.bind
    (a := liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    (Qa := fun _ x => GhostSnapWFW epMax x.1) (KCOK.ret he) ?_
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.ghostPartsT
      (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey)))
    (Qe := fun _ o => ∀ v, o = some v →
      Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        Sat (aEnc ℓ Pt) drSenderChainT (drSenderChainShpK ℓ Pt) v.2.1)
    (Bbody := (0 + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) +
      (0 + (1701000000 + BqStep + BqMk + BqEnc + BqMsg)))
    (drSendPreE_keok hWin hFep hEp (.fst .v0) rfl (KEOK.struct _ rfl fun ρ h => by cases ρ; exact h.2))
    (KCOK.conseq (KCOK.ret (keok_failPair hWin (.fst .v0) (PureBnd.ofStatic hWin _ rfl)))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)) ?_
  refine KCOK.bind
    (a := liftTy (Pt := Pt) (.opt (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32)))))
    (Qa := fun _ y => ∀ v, y = some v →
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
    (spqrSend_kcok_of hWin hℓ hcap hPt hBraid hFromVn hAdd hNk
      (.pair (gpPqSt (.fst .v0)) (.snd (.snd .v1)))
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨pre, _ | ⟨_, _⟩⟩; exact (h.2 pre rfl).1.2.2.2.2.2.2.2.2.2.2.2.2)) ?_
  refine KCOK.caseOpt
    (a := liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
    (Qe := fun _ y => ∀ v, y = some v →
      Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
    (Bbody := 1701000000 + BqStep + BqMk + BqEnc + BqMsg)
    (KEOK.struct _ rfl fun ρ h => by cases ρ; exact h.2)
    (KCOK.conseq (KCOK.ret (keok_failPair hWin (.fst .v2) (PureBnd.ofStatic hWin _ rfl)))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)) ?_
  exact KCOK.ret (drSendPostE_keok hWin hℓ hcap hFep hEp hStep hMk hEnc hMsg
    (.fst .v3) (.fst (.snd .v3)) (.fst .v2) (.fst (.snd .v2)) (.snd (.snd .v2)) .v0 rfl
    fun ρ h => by
      rcases ρ with _ | ⟨pq, _ | ⟨_, _ | ⟨pre, _ | ⟨_, _⟩⟩⟩⟩
      exact ⟨(h.1.1.2 pre rfl).1, (h.1.1.2 pre rfl).2, (h.2 pq rfl).1, (h.2 pq rfl).2⟩)

private theorem drSendKCOK_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BqBraid BqFromVn BqAdd BqNk BqStep BqMk BqEnc BqMsg : ℕ}
    (hBraid : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidSend 1050000 BqBraid)
    (hFromVn : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNk)
    (hStep : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqStep)
    (hMk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqMk)
    (hEnc : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcEnc (8 * ℓ + 512) BqEnc)
    (hMsg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgEncode (9 * ℓ + 8192) BqMsg)
    {Bds : ℕ → ℕ}
    (hBds : 19205000000 + BqBraid + BqFromVn + BqAdd + BqNk + BqStep + BqMk + BqEnc + BqMsg ≤ Bds ℓ) :
    DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds drSendWct := by
  intro epMax hFep hEp Γ P e Be he
  have hBase := drSendC_kcok hWin hℓ hcap hPt hFep hEp hBraid hFromVn hAdd hNk hStep hMk hEnc hMsg hBds e he
  let P' : Env (liftCtx (Pt := Pt) Γ) → Prop := fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
  have heNF : HaltedKindKSupp.KESuppNF S ℓ MP w (hwPos hWin)
      (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P' (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1) := fun ρ ⟨hp, hρ⟩ x hx => he.sok.post ρ hp hρ x hx
  have hGhost := drSend_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) hEp e heNF
  have hWire := drSend_wire (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (cap := cap) (P := P') hWin e
  exact KCOK.conseq
    (KindOK.post_and hBase (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ drSendWct ℓ)
      fun ρ hp hρ y hy => by
        refine ⟨hGhost ρ ⟨hp, hρ⟩ y hy, ?_⟩
        have hw := hWire ρ ⟨hp, hρ⟩ y hy
        unfold bLen drSendWct; rw [aEnc_bytes_length ℓ Pt 32 y.2]; omega)
    (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl

/-! ## §3. Shared no-nat sharp `compKindQueryCode17` helper & closed `drSendKCOK_17_true` -/

private def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

private theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, _, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, _, _ => by simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, _, none => by simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega

private theorem xq17_noNat_sharp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (so : SessOp) (hflat : sessOpFlat so = true) (hnn : tyFlatNoNat (sessDomTy ℓ Pt so) = true)
    (hser : ∀ x, (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits x).length +
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB (sessDomTy ℓ Pt so) 0)
    {Cconst Kmul Rlin Rconst Bq N : ℕ}
    (hCconst : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB (sessDomTy ℓ Pt so) 0 ≤ Cconst)
    (hMul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤ Kmul)
    (hraw : ∀ n, e2eOpRawExt ℓ o n ≤ Rlin * n + Rconst)
    (hArith : Kmul + 49 * N + 2 * Cconst + 2 * (Rlin * N + Rconst) + 260 ≤ Bq)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq := by
  let _ := hflat; let _ := hnn
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have ht24 := hser x
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  rw [hb] at ht24
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hr := hraw (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
  have hrm := hr.trans (Nat.add_le_add_right (Nat.mul_le_mul_left Rlin hq) Rconst)
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
  unfold ndesTD
  dsimp only [compKindBij] at ht24 hst hMul hq hr hrm ⊢
  omega

private theorem ser_noNat_of_sess {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (so : SessOp)
    (hflat : sessOpFlat so = true) (hnn : tyFlatNoNat (sessDomTy ℓ Pt so) = true) (x) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hflat).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hflat).bits x).length +
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB (sessDomTy ℓ Pt so) 0 := by
  have ht := flatSer_noNat_time_le (w := w) regQ_ge13 (sessDomTy ℓ Pt so) (sessDom_tyFlat so hflat) hnn [] x
  have hc := flatTimeConst_le_B (sessDomTy ℓ Pt so) []
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc ⊢
  omega

/-- Unconditional `Q_dom := fun _ _ => True` closed `DrSendKCOK` at `compKindQueryCode17` and
`drSendBds ℓ = 9000 * ℓ + 43,000,000,000`. -/
theorem drSendKCOK_17_true {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    DrSendKCOK S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) drSendBds drSendWct := by
  refine drSendKCOK_of hWin hℓ hcap hPt
    (BqBraid := 1010000000) (BqFromVn := 351960000) (BqAdd := 19081100000) (BqNk := 330222000)
    (BqStep := 839296) (BqMk := 1300000) (BqEnc := 2200 * ℓ + 1000000) (BqMsg := 3900 * ℓ + 3000000)
    ?hBraid
    (fun x hx => ⟨xq17_spqrChainFromVn_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_spqrChainAddEpoch_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_spqrChainNextKey_sharp_6p1M S ℓ w Pt MP hWin (spqrAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    (fun x hx => ⟨xq17_chainStep_sharp_1024 S ℓ w Pt MP hWin (symAOp_tabled S ℓ Pt MP _) x hx, trivial⟩)
    ?hMk ?hEnc ?hMsg (by unfold drSendBds; omega)
  · intro x hx
    refine ⟨xq17_noNat_sharp_le S ℓ w Pt MP hWin (spqrAOp ℓ MP .spqrBraidSend) (spqrAOp_tabled S ℓ Pt MP _)
      rfl rfl (.spqr .spqrBraidSend) rfl rfl (ser_noNat_of_sess (.spqr .spqrBraidSend) rfl rfl)
      (Cconst := 900) (Kmul := 901 * 1048577) (Rlin := 0) (Rconst := 2 ^ 20)
      (by dsimp only [sessDomTy, AtomicSpqrKemOp.dom, B, U8, U32, U64, BV256,
            _root_.ReductionDsl.spqrParamsT, _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
            _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
            _root_.ReductionDsl.spqrChainT,
            Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
      ?_ (fun _ => by change 2 ^ 20 ≤ _; omega) (by decide) x hx, trivial⟩
    refine Nat.mul_le_mul_right _ (Nat.add_le_add_right ((layK_sLay_le ℓ Pt _ _).trans ?_) 1)
    dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, B, U64, BV256, layKB]; omega
  · intro x hx
    refine ⟨xq17_noNat_sharp_le S ℓ w Pt MP hWin (symAOp ℓ MP .deriveMsgKeys) (symAOp_tabled S ℓ Pt MP _)
      rfl rfl (.sym .deriveMsgKeys) rfl rfl (ser_noNat_of_sess (.sym .deriveMsgKeys) rfl rfl)
      (Cconst := 900) (Kmul := 901 * 1025) (Rlin := 0) (Rconst := 2 ^ 17)
      (by dsimp only [sessDomTy, AtomicSymOp.dom, U32, BV256,
            Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
      ?_ (fun _ => by change 2 ^ 17 ≤ _; omega) (by decide) x hx, trivial⟩
    refine Nat.mul_le_mul_right _ (Nat.add_le_add_right ((layK_sLay_le ℓ Pt _ _).trans ?_) 1)
    dsimp only [symAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSymOp.cod, BV256, BV128, U32, layKB]; omega
  · intro x hx
    refine ⟨xq17_noNat_sharp_le S ℓ w Pt MP hWin (symAOp ℓ MP .aes256CbcEnc) (symAOp_tabled S ℓ Pt MP _)
      rfl rfl (.sym .aes256CbcEnc) rfl rfl (ser_noNat_of_sess (.sym .aes256CbcEnc) rfl rfl)
      (Cconst := 900) (Kmul := 186 * (9 * ℓ + 1025)) (Rlin := 1) (Rconst := 18 * ℓ + 2 ^ 18)
      (by dsimp only [sessDomTy, AtomicSymOp.dom, BV256, BV128, PlainT,
            Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
      ?_ (fun n => by change n + 18 * ℓ + 2 ^ 18 ≤ _; omega) (by omega) x hx, trivial⟩
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) _ _ rfl) 1)
  · intro x hx
    refine ⟨xq17_noNat_sharp_le S ℓ w Pt MP hWin (symAOp ℓ MP .signalMsgEncode) (symAOp_tabled S ℓ Pt MP _)
      rfl rfl (.sym .signalMsgEncode) rfl rfl (ser_noNat_of_sess (.sym .signalMsgEncode) rfl rfl)
      (Cconst := 900) (Kmul := 186 * (18 * ℓ + 8193)) (Rlin := 1) (Rconst := 18 * ℓ + 2 ^ 18)
      (by dsimp only [sessDomTy, AtomicSymOp.dom, signalHdrT, U8, PK, U32, B, IdKey, BV256,
            Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.noTblConstB]; omega)
      ?_ (fun n => by change n + 18 * ℓ + 2 ^ 18 ≤ _; omega) (by omega) x hx, trivial⟩
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) _ _ rfl) 1)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof
