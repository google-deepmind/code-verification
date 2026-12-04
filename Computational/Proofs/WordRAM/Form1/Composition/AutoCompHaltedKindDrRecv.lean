/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`drIe`, `drOO`, `liftDrC`, `bLen` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`drRatchetMidT` in exported `DrMidWFK`)
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
-- proof-setup: allow-public-import (`e2eOpGuardCap` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`ofCapAndNat` in exported `KEOK.symTabledD`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`GhostSnapWFW`, `ghostSnapPartsShpW` in exported signatures)
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib
-- proof-setup: allow-public-import (`PureBnd` in exported hook lemmas)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKSome
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Consolidated `drReceiveC` Symmetric, Hook, and Stage `KEOK` / `KCOK` Engine (`AutoCompHaltedKindDrRecv`)

Untrusted, proofs only (`std3`, `0` option raises). Consolidates symmetric tabled-op premises
(`SymQryOK`, `DrSymQry`, `KEOK.symTabledD`, query-length bounds), `PureBnd` certificates for
`DrSessionSimHooks` combinators, and all four stage certificates (`drRecvPre_keok`,
`drRecvChainSetup_keok`, `drRecvConsume_kcok`, `drRecvFinish_keok`) of `drReceiveC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open _root_.ReductionDsl (AtomicPureOp AtomicSymOp B BV128 BV256 Env Expr Ops PK Ty U8 U32
  atomicE2EOps atomicPureOps atomicSig drRecvChainT drSenderChainT ghostPartsT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC drop1BE expectedAddrsE
  findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpRcs gpRemId gpVer optBytes32LitE
  pushEvict5E replaceFirstChain5E sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drRecvAfterAdvE
  drRecvChainSetupE drRecvConsumeC drRecvDhStepE drRecvFinishE drRecvPreE drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2ECoinComp liftE2EExpr
  liftE2EOp liftPureOp)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (KEOK.ofStatic_true
  PureBnd foldr_inv_len)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drIe drOO liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.conseq
  KCOK.iter_pure KCOK.ret KEOK.conseq KEOK.ghostStateJoin KEOK.ghostStateSplit KEOK.ite
  KEOK.signalMsgParse atomicPureOpE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKSome (KEOK.some)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct
  isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.tabledOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinPartsShpW
  ghostSnapPartsShpW)

/-! ## §1. Symmetric Op Tags, Query Premises, Shapes & Wire-Length Bounds -/

abbrev symAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSymOp) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inl op))

theorem symAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSymOp) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP (symAOp ℓ MP op)).isSome = true := rfl

abbrev symKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSymOp) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨symAOp ℓ MP op, symAOp_tabled S ℓ Pt MP op⟩)

section QueryPremises

variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

@[expose] def SymQryOK (op : AtomicSymOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (symKTag S ℓ Pt MP w hWin op)).denote,
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (symKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (symKTag S ℓ Pt MP w hWin op) x

@[expose] def DrSymQry (BqRoot BqKpg BqCs BqDmk : ℕ) (BqMac BqDec : ℕ → ℕ) : Prop :=
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs ∧
  SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqDmk ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgVerifyMac (W + 4096) (BqMac W)) ∧
  (∀ W : ℕ, SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcDec (W + 1024) (BqDec W))

end QueryPremises

@[expose, reducible] def drRcShpK (ℓ : ℕ) (Pt : Type) :
    Shp (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

@[expose, reducible] def drScShpK (ℓ : ℕ) (Pt : Type) :
    Shp (_root_.ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
  (((2, 256), (1, 256)), ((1, 256), (1, 32)))

@[expose] def DrMidWFK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list _root_.ReductionDsl.drRecvChainT) (5, drRcShpK ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧
  mid.2.2.2.2.2.1 ≤ epMax1 ∧
  Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

theorem sat_bv256_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 256) :
    Sat (aEnc ℓ Pt) BV256 (1, 256) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_bv_length]⟩

theorem sat_u32_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : BitVec 32) :
    Sat (aEnc ℓ Pt) U32 (1, 32) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩

theorem sat_pk_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : PublicKey) :
    Sat (aEnc ℓ Pt) PK (2, 256) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_publicKey_length]⟩

theorem sat_drSc_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) drSenderChainT (drScShpK ℓ Pt) sc :=
  ⟨⟨sat_pk_any sc.1.1, sat_bv256_any sc.1.2⟩, ⟨sat_bv256_any sc.2.1, sat_u32_any sc.2.2⟩⟩

theorem sat_drRc_of_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) (hlen : rc.2.2.length ≤ 2000) :
    Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc := by
  refine ⟨sat_pk_any rc.1, ?_, hlen, fun mk _ => ⟨sat_bv256_any mk.1, sat_u32_any mk.2⟩⟩
  cases rc.2.1 with
  | none => exact trivial
  | some ck => exact ⟨sat_bv256_any ck.1, sat_u32_any ck.2⟩

theorem KEOK.symTabledD {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSymOp) (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true)
    {N Bq Ba : ℕ}
    (hQry : SymQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (symAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (symAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (symAOp ℓ MP op)).denote → Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (symKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (symAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (symAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.conseq
    (KEOK.tabledOp hWin hℓ hcap (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op) hnh a
      (Ba := Ba) (Bq := Bq) (Bpost := 0) ha
      (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
      (fun ρ x y hP _ hx _ _ hsy => ⟨trivial, hQ ρ x y hP hx hsy, le_rfl⟩))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

/-- Generic wire-length bound for any non-HMAC `AtomicSymOp` query. -/
theorem toQ_sym_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSymOp)
    (hnh : isNonHmacE2EOp (symAOp ℓ MP op) = true)
    (hnhS : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.isNonHmacSessOp (.sym op) = true)
    (hflat : tyFlat (sessDomTy ℓ Pt (.sym op)) = true) (N : ℕ)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (symKTag S ℓ Pt MP w hWin op)).denote)
    (hdom : (((sessDomTy ℓ Pt (.sym op)).bitCodec (sessDom_noTbl (.sym op))).encode x).length + 22 ≤ N) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (symAOp ℓ MP op) (symAOp_tabled S ℓ Pt MP op) hnh x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (symKTag S ℓ Pt MP w hWin op) x)).length ≤ N
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.sym op)) (sessDomTy ℓ Pt (.sym op)) hflat x))).trans ?_
  rw [List.length_append]
  have hpre : (([false, true] ++ sessOpTagBits (.sym op))).length ≤ 22 := by
    have ht := sessOpTagBits_len_le (.sym op) hnhS
    rw [List.length_append]; show 2 + _ ≤ 22; omega
  omega

private theorem toQ_sessionRootCreateChain_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .sessionRootCreateChain) x)).length ≤ 2048 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionRootCreateChain rfl rfl rfl 2048 x (by
    let x0 : BitVec 256 × PublicKey × BitVec 256 := x
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++ BitCodec.encode x0.2.2)).length + 22 ≤ 2048
    simp only [List.length_append, encode_bv_length, encode_publicKey_length]; decide)

private theorem toQ_sessionKeyPairGen_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .sessionKeyPairGen) x)).length ≤ 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .sessionKeyPairGen rfl rfl rfl 1024 x (by
    let x0 : BitVec 256 := x
    change (BitCodec.encode x0).length + 22 ≤ 1024
    rw [encode_bv_length]; decide)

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

private theorem toQ_signalMsgVerifyMac_le (S : Setup) (ℓ w W : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x)
    (hc : bLen ℓ Pt x.1 ≤ W) (had : ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .signalMsgVerifyMac) x)).length ≤ W + 4096 :=
  toQ_sym_le S ℓ w Pt MP hWin .signalMsgVerifyMac rfl rfl rfl (W + 4096) x (by
    let x0 : Bytes × Option Bytes × IdentityKey × IdentityKey × BitVec 256 := x
    have hopt : (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x0.2.1).length ≤ 1154 := by
      cases h21 : x0.2.1 with
      | none => change ([false] : List Bool).length ≤ 1154; simp
      | some bs =>
          have hbs := had bs h21
          change (true :: aEnc ℓ Pt (.bytes 32) bs).length ≤ 1154
          simp only [List.length_cons]; exact Nat.succ_le_succ hbs
    change (aEnc ℓ Pt (.bytes 32) x0.1 ++ (((Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).bitCodec trivial).encode x0.2.1 ++
      (BitCodec.encode x0.2.2.1 ++ (BitCodec.encode x0.2.2.2.1 ++ BitCodec.encode x0.2.2.2.2)))).length + 22 ≤ W + 4096
    simp only [List.length_append, encode_identityKey_len, encode_bv_length]
    change bLen ℓ Pt x0.1 ≤ W at hc; dsimp only [bLen] at hc; omega)

private theorem toQ_aes256CbcDec_le (S : Setup) (ℓ w W : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x) (hct : bLen ℓ Pt x.2.2 ≤ W) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (symKTag S ℓ Pt MP w hWin .aes256CbcDec) x)).length ≤ W + 1024 :=
  toQ_sym_le S ℓ w Pt MP hWin .aes256CbcDec rfl rfl rfl (W + 1024) x (by
    let x0 : BitVec 256 × BitVec 128 × Bytes := x
    change (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++ aEnc ℓ Pt (.bytes 32) x0.2.2)).length + 22 ≤ W + 1024
    simp only [List.length_append, encode_bv_length]
    change bLen ℓ Pt x0.2.2 ≤ W at hct; dsimp only [bLen] at hct; omega)

/-! ## §2. `PureBnd` Certificates & Eval Invariants for `DrSessionSimHooks` -/

section Hooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

theorem pureBnd_optBytes32Lit (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (opt : Option Bytes) (hopt : ∀ bs ∈ opt, bs.length ≤ 128) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (Γ := Γ) (optBytes32LitE opt)) P 300000 := by
  cases opt with
  | none =>
      unfold optBytes32LitE; dsimp only [liftE2EExpr]
      exact (PureBnd.ofStatic hWin _ rfl).mono (by decide)
  | some bs =>
      have hbs := hopt bs rfl
      unfold optBytes32LitE; dsimp only [e2ePureOp, liftE2EExpr, castExprTy]
      refine PureBnd.some ((PureBnd.atomicOp hWin (Bo := 300000) (.bytesLit 32 bs) _
        (PureBnd.ofStatic hWin _ rfl)
        (fun _ _ => fits_of_lt64 hWin (by
          change (aEnc ℓ Pt (.bytes 32) bs).length < 2 ^ 64
          rw [aEnc_bytes_length]; omega))
        (fun _ _ => by
          change 1 + ((bs.length + 31) / 32 + 1) ≤ 2 ^ 40; omega)
        (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
          change 1600 * (32 + bs.length) + 1600 * (1 + ((bs.length + 31) / 32 + 1)) ≤ 300000
          omega))).mono (by omega))

theorem eval_optBytes32Lit_le {Γ : List (Ty (e2eSig ℓ))} (opt : Option Bytes)
    (hopt : ∀ bs ∈ opt, bs.length ≤ 128) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ∀ bs, (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (Γ := Γ) (optBytes32LitE opt)).eval ρ = some bs → bLen ℓ Pt bs ≤ 1153 := by
  cases opt with
  | none => intro _ h; cases h
  | some bs0 =>
      intro bs h
      dsimp only [optBytes32LitE, e2ePureOp, liftE2EExpr, liftE2EOp, liftPureOp, castExprTy,
        Expr.eval, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, Ops.sum, Sum.elim,
        atomicPureOps, AtomicPureOp.eval] at h
      cases h
      have hbs := hopt bs0 rfl
      dsimp only [bLen]; rw [aEnc_bytes_length]; omega

private theorem foldr_mem_inv {α β : Type} (f : α → β → β) (z : β) (Q : α → Prop)
    (Inv : ℕ → β → Prop) (hz : Inv 0 z)
    (hstep : ∀ x m acc, Q x → Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, (∀ x ∈ xs, Q x) → Inv xs.length (xs.foldr f z)
  | [], _ => hz
  | x :: xs, hq =>
      hstep x xs.length (xs.foldr f z) (hq x List.mem_cons_self)
        (foldr_mem_inv f z Q Inv hz hstep xs fun y hy => hq y (List.mem_cons_of_mem x hy))

private theorem pureBnd_drop1B5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {xs : Expr (drOO ℓ MP) Γ (.list t)} {Bxs : ℕ}
    (hxs : PureBnd ℓ w Pt MP (liftE2EExpr xs) P Bxs) :
    PureBnd ℓ w Pt MP (liftE2EExpr (drop1BE 5 xs)) P Bxs := by
  unfold drop1BE; dsimp only [liftE2EExpr]
  refine (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
    (Inv := fun _ m (acc : List (liftTy (Pt := Pt) t).denote × List (liftTy (Pt := Pt) t).denote) =>
      acc.1.length ≤ m ∧ acc.2.length ≤ m)
    hxs (PureBnd.ofStatic hWin _ rfl) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun _ _ m acc _ _ ⟨h1, _⟩ => ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩)
    (PureBnd.pair
      (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (fun ρ h => by
          obtain ⟨m, hm, _, h1, _⟩ := h
          rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
          simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h1 ⊢
          exact fits_of_lt64 hWin (by omega)))
      (PureBnd.ofStatic hWin _ rfl)))).mono (by omega)

private theorem pureBnd_pushEvict5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {xs : Expr (drOO ℓ MP) Γ (.list t)} {x : Expr (drOO ℓ MP) Γ t} {Bxs Bx : ℕ}
    (hxs : PureBnd ℓ w Pt MP (liftE2EExpr xs) P Bxs)
    (hx : PureBnd ℓ w Pt MP (liftE2EExpr x) P Bx) :
    PureBnd ℓ w Pt MP (liftE2EExpr (pushEvict5E xs x)) P (Bxs + Bx) := by
  unfold pushEvict5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hxs hx)
    (PureBnd.appendL 5 (fits_of_lt64 hWin (by decide))
      (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (pureBnd_drop1B5 hWin (PureBnd.ofStatic hWin _ rfl)))
      (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (fun _ _ => fits_of_lt64 hWin (by change 0 + 1 < 2 ^ 64; decide))))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_pushEvict5_inv {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (xs : Expr (drOO ℓ MP) Γ (.list t)) (x : Expr (drOO ℓ MP) Γ t)
    (Q : (liftTy (Pt := Pt) t).denote → Prop) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hxs : ∀ z ∈ (liftE2EExpr xs).eval ρ, Q z) (hx : Q ((liftE2EExpr x).eval ρ)) :
    ((liftE2EExpr (pushEvict5E xs x)).eval ρ).length ≤ 5 ∧
    ∀ y ∈ (liftE2EExpr (pushEvict5E xs x)).eval ρ, Q y := by
  simp only [pushEvict5E, drop1BE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  refine ⟨List.length_take_le 5 _, fun y hy => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hy) with h1 | h2
  · split at h1
    · exact hxs y h1
    · have hf := foldr_mem_inv (fun a (acc : List _ × List _) => (a :: acc.1, acc.1)) ([], []) Q
        (fun _ acc => (∀ z ∈ acc.1, Q z) ∧ (∀ z ∈ acc.2, Q z))
        ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        (fun a _ acc ha ⟨h1, _⟩ => ⟨fun z hz => by rcases List.mem_cons.1 hz with rfl | hz'; exact ha; exact h1 z hz', h1⟩)
        (((liftE2EExpr xs).eval ρ).take 5) (fun z hz => hxs z (List.mem_of_mem_take hz))
      exact hf.2 y h1
  · rcases List.mem_cons.1 h2 with rfl | h2'; exact hx; exact nomatch h2'

private theorem pureBnd_getDZero5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {cEps : Expr (drOO ℓ MP) Γ (.list .nat)} {idx : Expr (drOO ℓ MP) Γ .nat} {Bc Bi : ℕ}
    (hc : PureBnd ℓ w Pt MP (liftE2EExpr cEps) P Bc)
    (hi : PureBnd ℓ w Pt MP (liftE2EExpr idx) P Bi)
    (hi5 : ∀ ρ, P ρ → (liftE2EExpr idx).eval ρ ≤ 5) :
    PureBnd ℓ w Pt MP (liftE2EExpr (getDZero5E cEps idx)) P (Bc + Bi) := by
  unfold getDZero5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hc hi)
    (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide)) (Inv := fun _ _ _ => True)
        (PureBnd.take
          (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
            (fun ρ ⟨hP, hEq⟩ => by
              have h5 := hi5 _ hP
              rcases ρ with _ | ⟨⟨_, i⟩, ρ0⟩
              simp only [Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h5 hEq ⊢
              have hi_eq : i = (liftE2EExpr idx).eval ρ0 := congrArg Prod.snd hEq
              have hi5' : i ≤ 5 := hi_eq ▸ h5
              exact fits_of_lt64 hWin (lt_of_le_of_lt (Nat.add_le_add_right hi5' 1) (by omega))))
          (PureBnd.ofStatic hWin _ rfl))
        (PureBnd.ofStatic hWin _ rfl) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
        (PureBnd.ofStatic hWin _ rfl)))
      (PureBnd.ofStatic hWin _ rfl))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_getDZero5_le {epMax : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (cEps : Expr (drOO ℓ MP) Γ (.list .nat)) (idx : Expr (drOO ℓ MP) Γ .nat)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hc : ∀ e ∈ (liftE2EExpr cEps).eval ρ, e ≤ epMax) :
    (liftE2EExpr (getDZero5E cEps idx)).eval ρ ≤ epMax := by
  simp only [getDZero5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, Env.get]
  split
  · exact foldr_mem_inv (fun x (acc : Bool × ℕ) => if acc.1 then acc else (true, x)) (false, 0)
      (fun e => e ≤ epMax) (fun _ acc => acc.2 ≤ epMax) (Nat.zero_le _)
      (fun x _ acc hx hacc => by split; exact hacc; exact hx)
      (((liftE2EExpr cEps).eval ρ).take ((liftE2EExpr idx).eval ρ + 1) |>.take 5)
      (fun e he => hc e (List.mem_of_mem_take (List.mem_of_mem_take he)))
  · exact Nat.zero_le _

private theorem pureBnd_findChainWithIdx5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {rcs : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)}
    {their : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK} {Brcs Bth : ℕ}
    (hrcs : PureBnd ℓ w Pt MP (liftE2EExpr rcs) P Brcs)
    (hth : PureBnd ℓ w Pt MP (liftE2EExpr their) P Bth) :
    PureBnd ℓ w Pt MP (liftE2EExpr (findChainWithIdx5E rcs their)) P (Brcs + Bth + 100000) := by
  unfold findChainWithIdx5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hrcs hth)
    (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) => acc.1 ≤ m)
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (fun _ _ => le_rfl)
      (fun _ _ m acc _ _ hacc => by
        dsimp only [Expr.eval, Env.get]; split
        · exact Nat.zero_le _
        · exact Nat.succ_le_succ hacc)
      (PureBnd.ite (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair
          (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
            (fun ρ h => by
              obtain ⟨m, hm, _, hacc⟩ := h
              rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
              simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hacc ⊢
              exact fits_of_lt64 hWin (by omega)))
          (PureBnd.ofStatic hWin _ rfl))))).mono (by omega)

private theorem eval_findChainWithIdx5_inv {Γ : List (Ty (e2eSig ℓ))}
    (rcs : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (their : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs).eval ρ)) :
    ((liftE2EExpr (findChainWithIdx5E rcs their)).eval ρ).1 ≤ 5 ∧
    ∀ rc, ((liftE2EExpr (findChainWithIdx5E rcs their)).eval ρ).2 = some rc →
      Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc := by
  dsimp only [findChainWithIdx5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv
    (fun x (acc : ℕ × Option (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      if (x.1 == (liftE2EExpr their).eval ρ) = true then (0, some x) else (acc.1 + 1, acc.2))
    (0, none)
    (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1 ≤ m ∧ ∀ rc, acc.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    ⟨le_rfl, fun _ h => by cases h⟩
    (fun x m acc hx ⟨hm, hrc⟩ => by
      split
      · exact ⟨Nat.zero_le _, fun rc h => by cases h; exact hx⟩
      · exact ⟨Nat.succ_le_succ hm, hrc⟩)
    (((liftE2EExpr rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.1.trans (List.length_take_le 5 _), hf.2⟩

private theorem pureBnd_replaceFirstChain5 (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {rcs : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT)}
    {their : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK}
    {newRc : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drRecvChainT}
    {Brcs Bth Bnew : ℕ}
    (hrcs : PureBnd ℓ w Pt MP (liftE2EExpr rcs) P Brcs)
    (hth : PureBnd ℓ w Pt MP (liftE2EExpr their) P Bth)
    (hnew : PureBnd ℓ w Pt MP (liftE2EExpr newRc) P Bnew) :
    PureBnd ℓ w Pt MP (liftE2EExpr (replaceFirstChain5E rcs their newRc)) P
      (Brcs + Bth + Bnew + 100000) := by
  unfold replaceFirstChain5E; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hrcs (PureBnd.pair hth hnew))
    (PureBnd.snd (PureBnd.foldrB_inv 5 (fits_of_lt64 hWin (by decide))
      (Inv := fun _ m (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
          List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        acc.1.length ≤ m ∧ acc.2.length ≤ m)
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      (fun _ _ => ⟨le_rfl, le_rfl⟩)
      (fun _ _ m acc _ _ ⟨h1, h2⟩ => by
        dsimp only [Expr.eval, Env.get]
        refine ⟨Nat.succ_le_succ h1, ?_⟩
        split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2)
      (PureBnd.pair
        (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
          (fun ρ h => by
            obtain ⟨m, hm, _, h1, _⟩ := h
            rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
            simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h1 ⊢
            exact fits_of_lt64 hWin (by omega)))
        (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
            (fun ρ h => by
              obtain ⟨m, hm, _, h1, _⟩ := h
              rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
              simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h1 ⊢
              exact fits_of_lt64 hWin (by omega)))
          (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
            (fun ρ h => by
              obtain ⟨m, hm, _, _, h2⟩ := h
              rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
              simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h2 ⊢
              exact fits_of_lt64 hWin (by omega)))))))).mono (by omega)

private theorem eval_replaceFirstChain5_sat {Γ : List (Ty (e2eSig ℓ))}
    (rcs : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (their : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (newRc : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drRecvChainT)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs).eval ρ))
    (hnew : Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) ((liftE2EExpr newRc).eval ρ)) :
    Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt)
      ((liftE2EExpr (replaceFirstChain5E rcs their newRc)).eval ρ) := by
  dsimp only [replaceFirstChain5E, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_mem_inv
    (fun x (acc : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote ×
        List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) =>
      (x :: acc.1,
       if (x.1 == (liftE2EExpr their).eval ρ) = true then (liftE2EExpr newRc).eval ρ :: acc.1
       else x :: acc.2))
    ([], [])
    (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (fun m acc => acc.1.length ≤ m ∧ acc.2.length ≤ m ∧
      (∀ rc ∈ acc.1, Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc) ∧
      (∀ rc ∈ acc.2, Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc))
    ⟨le_rfl, le_rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun x m acc hx ⟨h1, h2, hq1, hq2⟩ => by
      refine ⟨Nat.succ_le_succ h1, ?_,
        (fun c hc => by rcases List.mem_cons.1 hc with rfl | hc'; exact hx; exact hq1 c hc'), ?_⟩
      · split; exact Nat.succ_le_succ h1; exact Nat.succ_le_succ h2
      · split
        · intro c hc; rcases List.mem_cons.1 hc with rfl | hc'; exact hnew; exact hq1 c hc'
        · intro c hc; rcases List.mem_cons.1 hc with rfl | hc'; exact hx; exact hq2 c hc')
    (((liftE2EExpr rcs).eval ρ).take 5) (fun rc hrc => hrcs.2 rc (List.mem_of_mem_take hrc))
  exact ⟨hf.2.1.trans (List.length_take_le 5 _), hf.2.2.2⟩

private theorem pureBnd_takeSkippedFromList (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {mks : Expr (drOO ℓ MP) Γ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))}
    {targetCtr : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32} {Bmks Bctr : ℕ}
    (hmks : PureBnd ℓ w Pt MP (liftE2EExpr mks) P Bmks)
    (hctr : PureBnd ℓ w Pt MP (liftE2EExpr targetCtr) P Bctr) :
    PureBnd ℓ w Pt MP (liftE2EExpr (takeSkippedFromListE mks targetCtr)) P
      (Bmks + Bctr + 40000000) := by
  unfold takeSkippedFromListE; dsimp only [liftE2EExpr]
  refine (PureBnd.letE (PureBnd.pair hmks hctr)
    (PureBnd.letE
      (PureBnd.foldrB_inv 2000 (fits_of_lt64 hWin (by decide))
        (Inv := fun _ m (acc : Option (BitVec 256 × BitVec 32) ×
            List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
          acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m)
        (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
        (fun _ _ => ⟨le_rfl, le_rfl⟩)
        (fun _ _ m acc _ _ ⟨h1, h2⟩ => by
          dsimp only [Expr.eval, Env.get]; split
          · exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩
          · exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
        (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair
              (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                (fun ρ h => by
                  obtain ⟨m, hm, _, h1, _⟩ := h
                  rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
                  simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h1 ⊢
                  exact fits_of_lt64 hWin (by omega)))
              (PureBnd.ofStatic hWin _ rfl)))
          (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair
              (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                (fun ρ h => by
                  obtain ⟨m, hm, _, h1, _⟩ := h
                  rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
                  simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h1 ⊢
                  exact fits_of_lt64 hWin (by omega)))
              (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                (fun ρ h => by
                  obtain ⟨m, hm, _, _, h2⟩ := h
                  rcases ρ with _ | ⟨_, _ | ⟨acc, _⟩⟩
                  simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h2 ⊢
                  exact fits_of_lt64 hWin (by omega)))))))
      (PureBnd.ofStatic hWin _ rfl))).mono (by omega)

omit [BitCodec Pt] in
private theorem eval_takeSkippedFromList_len {Γ : List (Ty (e2eSig ℓ))}
    (mks : Expr (drOO ℓ MP) Γ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))
    (targetCtr : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((liftE2EExpr (takeSkippedFromListE mks targetCtr)).eval ρ).2.length ≤ 2000 := by
  dsimp only [takeSkippedFromListE, liftE2EExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  have hf := foldr_inv_len
    (fun (x : BitVec 256 × BitVec 32)
        (acc : Option (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32) × List (BitVec 256 × BitVec 32)) =>
      if (x.2 == (liftE2EExpr targetCtr).eval ρ) = true then (some x, x :: acc.2.1, acc.2.1)
      else (acc.1, x :: acc.2.1, x :: acc.2.2))
    (none, [], [])
    (fun m acc => acc.2.1.length ≤ m ∧ acc.2.2.length ≤ m)
    ⟨le_rfl, le_rfl⟩
    (fun _ m acc ⟨h1, h2⟩ => by
      split
      · exact ⟨Nat.succ_le_succ h1, h1.trans (Nat.le_succ m)⟩
      · exact ⟨Nat.succ_le_succ h1, Nat.succ_le_succ h2⟩)
    (((liftE2EExpr mks).eval ρ).take 2000)
  exact hf.2.trans (List.length_take_le 2000 _)

end Hooks

/-! ## §3. Stage `KEOK` / `KCOK` Certificates for `drReceiveC` -/

@[expose] def drGlueSlope : ℕ := 23
@[expose] def drGhostSplitK : ℕ := 6800000000
@[expose] def drGhostJoinK : ℕ := 1700000000
@[expose] def drPrePureK : ℕ := 1000000
@[expose] def drSetupPureK : ℕ := 10000000
@[expose] def drConsumePureK : ℕ := 2000000000
@[expose] def drFinishPureK : ℕ := 2000000

@[expose] def drGlueConstK : ℕ :=
  drGhostSplitK + drGhostJoinK + drPrePureK + drSetupPureK + drConsumePureK + drFinishPureK

section StageProofs

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- **(1) Pre (`drRecvPreE`)**: `KEOK.signalMsgParse` + `KEOK.ghostStateSplit` + version check. -/
theorem drRecvPre_keok {epMax W_c : ℕ}
    (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    (hWFit : Fits w (16 * w * (W_c + 64)))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32)) {Bg Bc : ℕ}
    (hg : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) Bg)
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) Bc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v →
        Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)
      (Bg + Bc + (drGlueSlope * W_c + 64 * ℓ + drGhostSplitK + drPrePureK)) := by
  have hWFit32 : Fits w (16 * w * (W_c + 32)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hWFit
  unfold drRecvPreE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Ba := Bg + Bc) (Bb := (23 * W_c + 64 * ℓ + 100000) + (6800000000 + 130000))
      (KEOK.pair hg hc) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold drGlueSlope drGhostSplitK drPrePureK; omega)
  refine KEOK.caseOpt
    (a := liftTy (Pt := Pt) CryptoVerification.E2E.Costed.signalParsedT)
    (Qe := fun _ y => ∀ p, y = some p → bLen ℓ Pt p.2.1 ≤ W_c ∧ bLen ℓ Pt p.2.2.1 ≤ W_c)
    (Be := 23 * W_c + 64 * ℓ + 100000) (Bbody := 6800000000 + 130000)
    (KEOK.conseq
      (KEOK.signalMsgParse hWin hWFit32 (Lbit := W_c) (Ba := 0) (by repeat (first | exact trivial | constructor))
        (KEOK.struct _ rfl fun (.cons ⟨_, _⟩ _) h => h.2.2))
      (fun _ h _ => h) (fun _ _ _ _ hy p hp => ⟨(hy p hp).2.1, (hy p hp).2.2.1⟩) (by omega))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  refine KEOK.letE
    (Qa := fun _ parts => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) parts)
    (Ba := 6800000000) (Bb := 130000)
    (KEOK.conseq
      (KEOK.ghostStateSplit hWin hep144 hepFit (Ba := 0) (by repeat (first | exact trivial | constructor))
        (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.2.1))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KEOK.ite (Bc := 130000) (Bbody := 0)
    (by dsimp only [sessionVersionEffE, gpVer, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide))
    (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := 0)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (KEOK.struct _ rfl fun _ _ _ h => by cases h)
      (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons parsed _))) h v hv => by
        obtain ⟨⟨⟨_, hp0⟩, hparts⟩, _⟩ := h
        have hp' := hp0 parsed rfl; cases hv; exact ⟨hparts, hp'.1, hp'.2⟩))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h)
    (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)

/-- **(2a) DH ratchet step (`drRecvDhStepE`)**. -/
private theorem drRecvDhStep_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax BqRoot BqKpg : ℕ} (hepFit1 : Fits w (epMax + 1))
    (hRoot : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot)
    (hKpg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.BV256)
    {Bp Bth Brc : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcCoinsE) (fun _ _ => True) Brc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvDhStepE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (Bp + Bth + Brc + (2 * BqRoot + BqKpg + 5000000)) := by
  unfold drRecvDhStepE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Ba := Bp + (Bth + Brc)) (Bb := 0 + (BqRoot + (BqKpg + (BqRoot + 100000))))
      (KEOK.pair hp (KEOK.pair hth hrc)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := BqRoot + (BqKpg + (BqRoot + 100000)))
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqRoot) (Bbody := BqKpg + (BqRoot + 100000))
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .sessionRootCreateChain rfl hRoot _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_sessionRootCreateChain_le S ℓ w Pt MP hWin x)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  refine KEOK.letE (Qa := fun _ _ => True) (Ba := BqKpg) (Bb := BqRoot + 100000)
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .sessionKeyPairGen rfl hKpg _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_sessionKeyPairGen_le S ℓ w Pt MP hWin x)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqRoot) (Bbody := 100000)
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .sessionRootCreateChain rfl hRoot _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_sessionRootCreateChain_le S ℓ w Pt MP hWin x)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  let Γ5 : List (Ty (e2eSig ℓ)) :=
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256 ::
    .prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256 ::
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256 ::
    CryptoVerification.E2E.Costed.drSenderChainT ::
    .prod CryptoVerification.E2E.Costed.ghostPartsT
      (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256) :: Γ
  let topE : Expr (drOO ℓ MP) Γ5 _ := .var (.succ (.succ (.succ (.succ .zero))))
  let zeroE : Expr (drOO ℓ MP) Γ5 _ := e2ePureOp (.u32Lit 0#32) .unit
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    refine (PureBnd.some (PureBnd.pair
      (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair
              (pureBnd_pushEvict5 hWin (Γ := Γ5)
                (xs := gpRcs (.fst topE)) (x := .pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
                (by dsimp only [gpRcs, topE, liftE2EExpr, liftVar]; exact PureBnd.ofStatic hWin _ rfl)
                (by dsimp only [topE, zeroE, e2ePureOp, liftE2EExpr, liftVar, castExprTy]; exact PureBnd.ofStatic hWin _ rfl))
              (PureBnd.pair
                (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (by
                  intro ρ5 h; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
                  exact lt_of_le_of_lt (Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax)) hepFit1))
                (PureBnd.pair
                  (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (by
                    intro ρ5 h; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
                    exact lt_of_le_of_lt (Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax)) hepFit1))
                  (pureBnd_pushEvict5 hWin (Γ := Γ5)
                    (xs := gpCEps (.fst topE)) (x := .add (gpEp (.fst topE)) (.nat 1))
                    (by dsimp only [gpCEps, topE, liftE2EExpr, liftVar]; exact PureBnd.ofStatic hWin _ rfl)
                    (by
                      dsimp only [gpEp, topE, liftE2EExpr, liftVar]
                      exact PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (by
                        intro ρ5 h; rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
                        exact lt_of_le_of_lt (Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax)) hepFit1)))))))))
      (PureBnd.ofStatic hWin _ rfl))).mono (by omega)
  case hpost =>
    intro ρ5 h v hv
    dsimp only [Expr.eval] at hv; cases hv
    dsimp only [DrMidWFK]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpRcs (.fst topE))
        (.pair (.fst (.snd topE)) (.pair (.some (.pair (.snd .v2) zeroE)) .nil))
        (fun rc => Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc) ρ5
        (by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩; exact h.1.1.1.1.2.1.2.2.2.2.2.2.2.2.2.2.1.2)
        (sat_drRc_of_len _ (by simp [liftE2EExpr, Expr.eval]))
    · rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
      simp only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax)
    · rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
      simp only [gpEp, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax)
    · exact eval_pushEvict5_inv (MP := MP) (Γ := Γ5) (gpCEps (.fst topE))
        (.add (gpEp (.fst topE)) (.nat 1)) (fun e => e ≤ epMax + 1) ρ5
        (by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
            intro e he; exact (h.1.1.1.1.2.1.2.2.2.2.2.2.2.2.1.2 e he).trans (Nat.le_succ epMax))
        (by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩⟩
            simp only [gpEp, topE, liftE2EExpr, liftVar, Expr.eval, Env.get]
            exact Nat.succ_le_succ (h.1.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax))
    · exact Nat.zero_le 2000

/-- **(2b) Chain setup (`drRecvChainSetupE`)**. -/
theorem drRecvChainSetup_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax BqRoot BqKpg : ℕ} (hepFit1 : Fits w (epMax + 1))
    (hRoot : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionRootCreateChain 2048 BqRoot)
    (hKpg : SymQryOK S ℓ w Pt MP hWin qc Q_dom .sessionKeyPairGen 1024 BqKpg)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.BV256)
    {Bp Bth Brc : ℕ}
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcCoinsE) (fun _ _ => True) Brc) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)
      (Bp + Bth + Brc + (2 * BqRoot + BqKpg + drSetupPureK)) := by
  unfold drRecvChainSetupE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Ba := Bp + (Bth + Brc)) (Bb := 100000 + (0 + (0 + (2 * BqRoot + BqKpg + 5000000))))
      (KEOK.pair hp (KEOK.pair hth hrc)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold drSetupPureK; omega)
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod CryptoVerification.E2E.Costed.ghostPartsT
      (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256) :: Γ
  refine KEOK.letE
    (a := liftTy (Pt := Pt) (.prod .nat (.opt CryptoVerification.E2E.Costed.drRecvChainT)))
    (Qa := fun _ found => found.1 ≤ 5 ∧
      ∀ rc, found.2 = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (Ba := 100000) (Bb := 0 + (0 + (2 * BqRoot + BqKpg + 5000000)))
    ((pureBnd_findChainWithIdx5 hWin (Γ := Γ1) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.ofStatic hWin _ rfl)).mono (by omega) |>.toKEOK_post fun (.cons ⟨parts, _⟩ _) h =>
      eval_findChainWithIdx5_inv (MP := MP) (Γ := Γ1) (gpRcs (.fst .v0)) (.fst (.snd .v0)) _
        h.2.1.2.2.2.2.2.2.2.2.2.2.1) ?_
  refine KEOK.caseOpt
    (a := liftTy (Pt := Pt) CryptoVerification.E2E.Costed.drRecvChainT)
    (Qe := fun _ y => ∀ rc, y = some rc → Sat (aEnc ℓ Pt) drRecvChainT (drRcShpK ℓ Pt) rc)
    (Be := 0) (Bbody := 0 + (2 * BqRoot + BqKpg + 5000000))
    (KEOK.struct _ rfl fun (.cons _ _) h => h.2.2)
    (KEOK.conseq
      (drRecvDhStep_keok hℓ hcap hepFit1 hRoot hKpg (Γ := .prod .nat (.opt CryptoVerification.E2E.Costed.drRecvChainT) :: Γ1)
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) (Bp := 0) (Bth := 0) (Brc := 0)
        (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, _⟩ _)) h => h.1.1.2.1)
        (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := 2 * BqRoot + BqKpg + 5000000)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  let Γ4 : List (Ty (e2eSig ℓ)) :=
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32 ::
    CryptoVerification.E2E.Costed.drRecvChainT ::
    .prod .nat (.opt CryptoVerification.E2E.Costed.drRecvChainT) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    refine (PureBnd.some (PureBnd.pair
      (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
              (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
                (PureBnd.pair
                  (pureBnd_getDZero5 hWin (Γ := Γ4) (cEps := gpCEps (.fst .v3)) (idx := .fst .v2)
                    (by dsimp only [gpCEps, Expr.v3, liftE2EExpr, liftVar]; exact PureBnd.ofStatic hWin _ rfl)
                    (by dsimp only [Expr.v2, liftE2EExpr, liftVar]; exact PureBnd.ofStatic hWin _ rfl)
                    (by intro ρ4 h; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨found, _⟩⟩⟩; exact h.1.1.2.1))
                  (PureBnd.ofStatic hWin _ rfl)))))))
      (PureBnd.ofStatic hWin _ rfl))).mono (by omega)
  case hpost =>
    intro ρ4 h v hv
    dsimp only [Expr.eval] at hv; cases hv
    dsimp only [DrMidWFK]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpRcs, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.2.2.1
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpEp, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact (h.1.1.1.2.1.2.2.2.2.2.2.2.1 : parts.2.2.2.2.2.2.2.1 ≤ epMax).trans (Nat.le_succ epMax)
    · exact (eval_getDZero5_le (MP := MP) (Γ := Γ4) (gpCEps (.fst .v3)) (.fst .v2) ρ4
        (by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.1.2.2.2.2.2.2.2.2.1.2)).trans
        (Nat.le_succ epMax)
    · rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨parts, _⟩, _⟩⟩⟩⟩
      simp only [gpCEps, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get]
      have hc0 := h.1.1.1.2.1.2.2.2.2.2.2.2.2.1
      exact ⟨hc0.1, fun e he => (hc0.2 e he).trans (Nat.le_succ epMax)⟩
    · rcases ρ4 with _ | ⟨_, _ | ⟨rc, _ | ⟨_, _⟩⟩⟩
      simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get]
      exact (h.1.2 rc rfl).2.2.1

/-- **(3a) Skipped-key lookup (`drRecvTakeSkippedE`)**. -/
private theorem drRecvTakeSkipped_keok {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)) :
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) ((liftE2EExpr rcs1E).eval ρ)) →
    PureBnd ℓ w Pt MP (liftE2EExpr theirE) P 0 → PureBnd ℓ w Pt MP (liftE2EExpr msgCtrE) P 0 →
    PureBnd ℓ w Pt MP (liftE2EExpr rcs1E) P 0 → PureBnd ℓ w Pt MP (liftE2EExpr activeE) P 0 →
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvTakeSkippedE theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      50000000 := by
  intro hP hth hctr hrcs hact
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32)
      (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  let Γ3 : List (Ty (e2eSig ℓ)) :=
    .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32 ::
    .prod (.opt (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))
      (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)) :: Γ1
  refine PureBnd.toKEOK_post ?hpb ?hpost
  case hpb =>
    unfold drRecvTakeSkippedE; dsimp only [liftE2EExpr]
    refine (PureBnd.letE (PureBnd.pair (PureBnd.pair hth hctr) (PureBnd.pair hrcs hact))
      (PureBnd.letE
        (pureBnd_takeSkippedFromList hWin (Γ := Γ1) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))
        (PureBnd.caseOpt (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.some (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
            (pureBnd_replaceFirstChain5 hWin (Γ := Γ3)
              (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl))))))).mono (by omega)
  case hpost =>
    intro ρ hPρ p hp
    unfold drRecvTakeSkippedE at hp
    simp only [liftE2EExpr, liftVar, Expr.v0, Expr.eval, Env.get] at hp
    let ρ1 : Env (liftCtx (Pt := Pt) Γ1) :=
      .cons (((liftE2EExpr theirE).eval ρ, (liftE2EExpr msgCtrE).eval ρ),
        ((liftE2EExpr rcs1E).eval ρ, (liftE2EExpr activeE).eval ρ)) ρ
    let sk := (liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1
    have hsk_len : sk.2.length ≤ 2000 :=
      eval_takeSkippedFromList_len (MP := MP) (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)) ρ1
    have hsk_eq : ((liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (takeSkippedFromListE (Γ := Γ1) (.snd (.snd (.snd .v0))) (.snd (.fst .v0)))).eval ρ1) = sk := rfl
    dsimp only [Expr.v0, ρ1] at hsk_eq
    rw [hsk_eq] at hp
    cases hsk1 : sk.1 with
    | none => simp only [hsk1] at hp; cases hp
    | some k =>
        simp only [hsk1] at hp; cases hp
        exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ3) (.fst (.snd .v2)) (.fst (.fst .v2))
          (.pair (.fst (.fst .v2)) (.pair (.some (.fst (.snd (.snd .v2)))) (.snd .v1)))
          (.cons k (.cons sk ρ1)) (hP ρ hPρ) (sat_drRc_of_len _ hsk_len)

/-- **(3b) Bounded single-chain advance (`advanceSingleChainC`)**. -/
private theorem advanceSingleChain_kcok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ckInit : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32))
    (mksInit : Expr (drOO ℓ MP) Γ (.list (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)))
    (targetCtr : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (hck : PureBnd ℓ w Pt MP (liftE2EExpr ckInit) P 0)
    (hmks : PureBnd ℓ w Pt MP (liftE2EExpr mksInit) P 0)
    (hctr : PureBnd ℓ w Pt MP (liftE2EExpr targetCtr) P 0)
    (hmks_len : ∀ ρ, P ρ → ((liftE2EExpr mksInit).eval ρ).length ≤ 2000) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (advanceSingleChainC (drIe ℓ) ckInit mksInit targetCtr))
      (fun _ y => ∀ p, y = some p → p.2.length ≤ 2000)
      (25000 * (BqCs + 20000)) := by
  dsimp only [advanceSingleChainC, liftDrC, liftE2ECoinComp, liftE2EExpr]
  refine KCOK.conseq
    (KCOK.bind
      (a := liftTy (Pt := Pt) (.prod .nat (.prod CryptoVerification.E2E.Costed.U32 (.opt (drChainActiveT ℓ)))))
      (Qa := fun _ x => x.1 = 2000 ∧ ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote),
        x.2.2 = some p → p.2.length ≤ 2000)
      (Bc := 0) (Bk := 0 + 25000 * (BqCs + 20000))
      (KCOK.ret ((PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
        (PureBnd.pair hctr (PureBnd.some (PureBnd.pair hck hmks)))).mono (by omega) |>.toKEOK_post
          fun ρ hP => ⟨rfl, fun p hp => by cases hp; exact hmks_len ρ hP⟩)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  let tInit := Ty.prod .nat (.prod (CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)) (.opt (drChainActiveT ℓ)))
  let initE := liftE2EExpr (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
    (encT := MP.sp.encT) (Γ := tInit :: Γ) (.snd (.snd .v0))
  refine KCOK.iter_pure 25000 (e := initE) (hpe := by repeat (first | exact trivial | constructor))
    (Inv := fun _ _ acc => ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote), acc = some p → p.2.length ≤ 2000)
    (Be := 0) (Bb := BqCs + 20000) (fits_of_lt64 hWin (by decide))
    (KEOK.struct initE rfl fun (.cons _ _) h => h.2.2)
    (fun _ _ => KCOK.ret (KEOK.conseq
      (KEOK.caseOpt (a := liftTy (Pt := Pt) (drChainActiveT ℓ))
        (Qe := fun _ acc => ∀ p, acc = some p → p.2.length ≤ 2000) (Be := 0) (Bbody := 20000 + BqCs)
        (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
        (KEOK.struct _ rfl fun _ _ _ h => by cases h)
        (KEOK.ite (Bc := 20000) (Bbody := BqCs)
          (KEOK.ofStatic_true hWin _ rfl (by decide))
          (KEOK.conseq (KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqCs) (Bbody := 0)
            (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .chainStep rfl hCs _ (Qa := fun _ _ => True) (Ba := 0)
              (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_chainStep_le S ℓ w Pt MP hWin x)
              (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
            (KEOK.struct _ rfl fun _ _ _ h => by cases h)
            (by
              refine PureBnd.toKEOK_post ?hpb_adv ?hpost_adv
              case hpb_adv =>
                refine (PureBnd.some (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
                  (PureBnd.take (PureBnd.ofStatic hWin _ rfl)
                    (PureBnd.cons (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
                      (fun ρ4 h => by
                        rcases ρ4 with _ | ⟨_, _ | ⟨p0, _⟩⟩
                        simp only [Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
                        exact fits_of_lt64 hWin (by have := h.1.2 p0 rfl; omega)))))).mono (by omega)
              case hpost_adv =>
                intro ρ4 h p hp
                rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x0, _⟩⟩⟩⟩
                cases hp
                simp only [Expr.v0, Expr.v1, Expr.v3, liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at h ⊢
                rw [h.1.1.1.2.1]; exact List.length_take_le 2000 _))
            (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
          (KEOK.struct _ rfl fun (.cons p0 _) h p hp => by cases hp; exact h.2 p0 rfl)
          (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)))

/-- **(3c) Post-advance step (`drRecvAfterAdvE`)**. -/
private theorem drRecvAfterAdv_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (advPairE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ))
    {Bth Brcs Badv : ℕ}
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hrcs : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) Brcs)
    (hadv : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr advPairE) (fun _ p => p.2.length ≤ 2000) Badv) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (drRecvAfterAdvE theirE rcs1E advPairE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (Bth + Brcs + Badv + (BqCs + 200000)) := by
  unfold drRecvAfterAdvE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Ba := Bth + (Brcs + Badv)) (Bb := BqCs + 100000)
      (KEOK.pair hth (KEOK.pair hrcs hadv)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqCs) (Bbody := 100000)
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .chainStep rfl hCs _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_chainStep_le S ℓ w Pt MP hWin x)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  let Γ2 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32) CryptoVerification.E2E.Costed.BV256 ::
    .prod CryptoVerification.E2E.Costed.PK
      (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  exact (PureBnd.some (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
    (pureBnd_replaceFirstChain5 hWin (Γ := Γ2)
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)))).mono (by omega)
    |>.toKEOK_post fun (.cons _ (.cons ⟨_, rcs, act⟩ _)) h p hp => by
      cases hp
      exact eval_replaceFirstChain5_sat (MP := MP) (Γ := Γ2) (.fst (.snd .v1)) (.fst .v1)
        (.pair (.fst .v1) (.pair (.some (.fst .v0)) (.snd (.snd (.snd .v1))))) _
        h.1.2.2.1 (sat_drRc_of_len _ h.1.2.2.2)

/-- **(3d) Consume (`drRecvConsumeC`)**. -/
theorem drRecvConsume_kcok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {BqCs : ℕ} (hCs : SymQryOK S ℓ w Pt MP hWin qc Q_dom .chainStep 1024 BqCs)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (theirE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PK)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list CryptoVerification.E2E.Costed.drRecvChainT))
    (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ))
    {Bth Bctr Brcs Bact : ℕ}
    (hth : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr theirE) (fun _ _ => True) Bth)
    (hctr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtrE) (fun _ _ => True) Bctr)
    (hrcs : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr rcs1E)
      (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) Brcs)
    (hact : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr activeE) (fun _ act => act.2.length ≤ 2000) Bact) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)
      (Bth + Bctr + Brcs + Bact + (25001 * BqCs + drConsumePureK)) := by
  dsimp only [drRecvConsumeC, liftDrC, liftE2ECoinComp]
  let Γ1 : List (Ty (e2eSig ℓ)) :=
    .prod (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.U32)
      (.prod (.list CryptoVerification.E2E.Costed.drRecvChainT) (drChainActiveT ℓ)) :: Γ
  refine KCOK.conseq
    (KCOK.bind (Bc := (Bth + Bctr) + (Brcs + Bact))
      (Bk := 20000 + (80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))))
      (KCOK.ret (KEOK.pair (KEOK.pair hth hctr) (KEOK.pair hrcs hact))) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold drConsumePureK; omega)
  refine KCOK.ite (Qb := fun _ _ => True) (Bb := 20000)
    (Bbody := 80000 + (25000 * (BqCs + 20000) + (0 + (BqCs + 50000000))))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.conseq (KCOK.ret (drRecvTakeSkipped_keok (Γ := Γ1)
      (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0))
      (fun (.cons ⟨_, rcs, _⟩ _) h => h.1.2.2.1)
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (Bb := 80000) (Bbody := 25000 * (BqCs + 20000) + (0 + (BqCs + 50000000)))
    (by dsimp only [e2ePureOp, liftE2EExpr]; exact KEOK.ofStatic_true hWin _ rfl (by decide))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h)) ?_
  refine KCOK.bind (a := liftTy (Pt := Pt) (.opt (drChainActiveT ℓ)))
    (Qa := fun _ y => ∀ (p : (liftTy (Pt := Pt) (drChainActiveT ℓ)).denote), y = some p → p.2.length ≤ 2000)
    (Bc := 25000 * (BqCs + 20000)) (Bk := 0 + (BqCs + 50000000))
    (advanceSingleChain_kcok hℓ hcap hCs (Γ := Γ1)
      (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) (.snd (.fst .v0))
      (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl)
      fun (.cons ⟨_, _, act⟩ _) h => h.1.1.2.2.2)
    (KCOK.caseOpt (a := liftTy (Pt := Pt) (drChainActiveT ℓ))
      (Qe := fun _ y => ∀ p, y = some p → p.2.length ≤ 2000) (Be := 0) (Bbody := BqCs + 50000000)
      (KEOK.struct _ rfl fun (.cons _ _) h => h.2)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => by cases h))
      (KCOK.conseq (KCOK.ret (drRecvAfterAdv_keok hℓ hcap hCs
        (Γ := drChainActiveT ℓ :: .opt (drChainActiveT ℓ) :: Γ1)
        (.fst (.fst .v2)) (.fst (.snd .v2)) .v0 (Bth := 0) (Brcs := 0) (Badv := 0)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons ⟨_, rcs, _⟩ _))) h => h.1.1.1.1.2.2.1)
        (KEOK.struct _ rfl fun (.cons adv _) h => h.2 adv rfl)))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)))

private theorem sat_join_of_parts {epMax : ℕ}
    (p : (_root_.ReductionDsl.ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (m : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote)
    (rcs : List (_root_.ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hp : Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p)
    (hm : DrMidWFK ℓ Pt (epMax + 1) m)
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (hpq : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq) :
    Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW (epMax + 1))
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, m.1, m.2.1, false,
       m.2.2.2.2.1, m.2.2.2.2.2.2, m.2.2.1, rcs, pq) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_any _, sat_u32_any _, trivial,
    hm.2.1, hm.2.2.2, ?_, hrcs, hpq⟩
  cases m.2.2.1 with
  | none => exact trivial
  | some sc => exact sat_drSc_any sc

/-- **(4) Finish (`drRecvFinishE`)**: `deriveMsgKeys` + `signalMsgVerifyMac` + `aes256CbcDec` + `KEOK.ghostStateJoin`. -/
theorem drRecvFinish_keok [Inhabited Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {epMax W_c BqDmk : ℕ} {BqMac BqDec : ℕ → ℕ}
    (hep144 : epMax + 1 ≤ 2 ^ 144)
    (hDmk : SymQryOK S ℓ w Pt MP hWin qc Q_dom .deriveMsgKeys 1024 BqDmk)
    (hMac : SymQryOK S ℓ w Pt MP hWin qc Q_dom .signalMsgVerifyMac (W_c + 4096) (BqMac W_c))
    (hDec : SymQryOK S ℓ w Pt MP hWin qc Q_dom .aes256CbcDec (W_c + 1024) (BqDec W_c))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (cE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (msgCtrE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.U32)
    (msgCtE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ
      (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.U32)
        (.list CryptoVerification.E2E.Costed.drRecvChainT)))
    (pqOutE : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (.opt CryptoVerification.E2E.Costed.BV256)))
    {Bc Bp Brem Bctr Bct Bmid Bcons Bpq : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) Bc)
    (hp : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr partsE)
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) Bp)
    (hrem : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr remIdE) (fun _ _ => True) Brem)
    (hctr : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtrE) (fun _ _ => True) Bctr)
    (hct : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) Bct)
    (hmid : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) Bmid)
    (hcons : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr consOutE)
      (fun _ co => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) co.2) Bcons)
    (hpq : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr pqOutE)
      (fun _ pq => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) pq.1) Bpq) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc + Bp + Brem + Bctr + Bct + Bmid + Bcons + Bpq +
        (BqDmk + BqMac W_c + BqDec W_c + drGhostJoinK + drFinishPureK)) := by
  unfold drRecvFinishE; dsimp only [liftE2EExpr]
  refine KEOK.conseq
    (KEOK.letE (Ba := (Bc + Bp) + ((Brem + (Bctr + Bct)) + (Bmid + (Bcons + Bpq))))
      (Bb := BqDmk + ((300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000))))
      (KEOK.pair (KEOK.pair hc hp)
        (KEOK.pair (KEOK.pair hrem (KEOK.pair hctr hct)) (KEOK.pair hmid (KEOK.pair hcons hpq)))) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold drGhostJoinK drFinishPureK; omega)
  refine KEOK.letE (Qa := fun _ _ => True) (Ba := BqDmk)
    (Bb := (300000 + BqMac W_c) + (BqDec W_c + (1700000000 + 60000)))
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .deriveMsgKeys rfl hDmk _ (Qa := fun _ _ => True) (Ba := 0)
      (KEOK.struct _ rfl fun _ _ => trivial) (fun _ x _ _ => toQ_deriveMsgKeys_le S ℓ w Pt MP hWin x)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)) ?_
  refine KEOK.ite (Bc := 300000 + BqMac W_c) (Bbody := BqDec W_c + (1700000000 + 60000))
    (KEOK.symTabledD hWin hℓ hcap .signalMsgVerifyMac rfl hMac _
      (Qa := fun _ x => bLen ℓ Pt x.1 ≤ W_c ∧ ∀ bs, x.2.1 = some bs → bLen ℓ Pt bs ≤ 1153) (Ba := 300000)
      (PureBnd.toKEOK_post (by
        dsimp only [expectedAddrsE, liftE2EExpr]
        refine (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.pair
            (PureBnd.ite (PureBnd.ofStatic hWin _ rfl)
              (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B))
              (pureBnd_optBytes32Lit hWin _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A)))
            (PureBnd.ofStatic hWin _ rfl))).mono (by omega))
        fun (.cons mks0 (.cons ⟨⟨c0, parts0⟩, rest0⟩ ρ0)) h => by
          refine ⟨h.1.2.1.1, fun bs hbs => ?_⟩
          dsimp only [expectedAddrsE, gpIsB, Expr.v1, liftE2EExpr, liftVar, castExprTy, Expr.eval] at hbs
          simp only [Env.get] at hbs
          cases hb : parts0.1
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbs
            exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .B .A) _ bs hbs
          · simp only [hb, ↓reduceIte] at hbs
            exact eval_optBytes32Lit_le (MP := MP) _ (serializedPartyAddresses_length_le_128 uuidTryParse .A .B) _ bs hbs)
      (fun _ x _ ⟨hc0, had0⟩ => toQ_signalMsgVerifyMac_le S ℓ w W_c Pt MP hWin x hc0 had0)
      (fun _ _ _ _ _ _ => trivial)) ?_
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) (fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩)
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Be := BqDec W_c) (Bbody := 1700000000 + 60000)
    (KEOK.conseq (KEOK.symTabledD hWin hℓ hcap .aes256CbcDec rfl hDec _
      (Qa := fun _ x => bLen ℓ Pt x.2.2 ≤ W_c) (Ba := 0)
      (KEOK.struct _ rfl fun (.cons _ (.cons ⟨_, ⟨_, _, ct0⟩, _⟩ _)) h => h.1.2.2.1.2.2)
      (fun _ x _ hct0 => toQ_aes256CbcDec_le S ℓ w W_c Pt MP hWin x hct0)
      (fun _ _ _ _ _ _ => trivial)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
    (KEOK.struct _ rfl fun _ _ _ h => by cases h) ?_
  refine KEOK.conseq
    (KEOK.some (KEOK.pair
      (Qa := fun _ g => GhostSnapWFW (epMax + 1) g)
      (Qb := fun _ (y : ℕ × ℕ × (_root_.ReductionDsl.PlainT (ℓ := ℓ) (Pt := Pt)).denote) =>
        y.1 ≤ epMax + 1 ∧ y.2.1 ≤ 2 ^ 32)
      (Ba := 1700000000) (Bb := 60000) ?hJoin ?hTail))
    (fun _ h _ => h) (fun _ _ _ _ hy v hv => by
      obtain ⟨p, hEq, hp⟩ := hy; rw [hEq] at hv; cases hv; exact ⟨hp.1, hp.2.1, hp.2.2⟩) (by omega)
  case hJoin =>
    exact KEOK.conseq (KEOK.ghostStateJoin hWin hep144
      (Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
      (Ba := 0) (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons vtop _))) h => by
        obtain ⟨⟨_, hparts0⟩, _, hmid0, hcons0, hpq0⟩ := h.1.1.2
        dsimp only [gpMk, gpIsB, gpVer, gpLocId, gpRemId, Expr.v2, liftE2EExpr, liftVar, Expr.eval, Env.get]
        exact sat_join_of_parts vtop.1.2 vtop.2.2.1 vtop.2.2.2.1.2 vtop.2.2.2.2.1 hparts0 hmid0 hcons0 hpq0))
      (fun _ h _ => h) (fun _ _ _ _ hg => hg.1) (by omega)
  case hTail =>
    refine PureBnd.toKEOK_post ?_ fun (.cons _ (.cons _ (.cons vtop _))) h =>
      ⟨h.1.1.2.2.2.1.2.2.1, vtop.2.1.2.1.isLt⟩
    refine (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.pair
        (PureBnd.add (PureBnd.ofStatic hWin _ rfl) (PureBnd.ofStatic hWin _ rfl) ?_)
        (PureBnd.ofStatic hWin _ rfl))).mono (by decide)
    intro (.cons _ (.cons _ (.cons vtop _))) _
    exact fits_of_lt64 hWin (by
      change vtop.2.1.2.1.toNat + 1 < 2 ^ 64
      have hlt : vtop.2.1.2.1.toNat < 2 ^ 32 := vtop.2.1.2.1.isLt; omega)

end StageProofs

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindDrRecv
