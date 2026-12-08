/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signature
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import aeadDecExpr/fsRecvExpr helpers, optPtBitsLe, and SessOK appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE

/-!
# Parametric `liftReE` `SessOK` Certificates for `aeadDecExpr` & `fsRecvExpr` (`Fig8CkaFsRecvLift`)

**Not trusted.** Completes the parametric `ckaOpMacro` `SessOK` suite started in
`Fig8CkaOpLift.lean` (15/16 `CKAOp`s) by certifying **`aeadDecExpr`** and **`fsRecvExpr B0 B`**
(`CKAOp.fsReceive B`).

Key sharpness feature (`sessOK_by_env`): inside `aeadDecExpr`'s `signalMsgParse` `some` branch,
the parsed fields `(hdr, ct, pq, ad?)` satisfy the conservation law
`ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8` (`Fig8ProtoLen.signalMsgParse_eval_sum_le`).
Instantiating the inner `SessOK` per environment `ρ₀` charges the **joint** sum of
`signalMsgVerifyMac`, `bytesEq (pq, pub.pq)`, `optBytesEq (ad?, pub.ad?)`, and `aes256CbcDec`
at exact byte lengths `(ct.length, pq.length, optBytesLen ad?)` rather than `3 × wLen`,
preserving the exact `≤ 489 * n` slope (`Fig8ProtoLen.fsRecv_n_slope_exact`) under the ruled
`fig8XS = 600 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`.

All certificates are parameterized over arbitrary target interface `I`, answer predicate `A`, and
weight table `Wd : SiteD`, feeding CKA (`#42/#44/#45`), PRNG (`#43/#46`), and FS (`#48/#49`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPtEncOp AtomicPureOp AtomicSymOp B BV128 BV256 Comp Env Expr
  IdKey Iface Ops PK PlainT PtT Sig Ty U8 U32 U64 Var atomicFig8Ops atomicSessionOps atomicSig
  ckaStT fig8HdrT fsRecvStT fsSendStT lctT lpubT signalHdrT signalParsedT toLEBytes wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr appAux chainGenExpr fsRecvExpr
  lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr pkLitExpr toLEBytes8_length unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_cons liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst liftReE_ite
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree
  liftReE_ite_u liftReE_op_atomicPure liftReE_op_sym liftReE_pair liftReE_snd liftReE_some liftReE_sub
  liftReE_take liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (chainGenExpr_sessOK fits_opIo_small
  fits_u32OfNat_ioW lPubOfExpr_sessOK liftReE_appAux optPtBitsLe optPtPred ptEncTag pureOpSite
  srkExpr_sessOK srkExpr_sessOK_gen symTag unitsPowExpr_sessOK valFitsW_bv128 valFitsW_bv256
  valFitsW_bytes_of_le valFitsW_opt_plain valFitsW_pk valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_foldrB_notQFree_len)

/-- Pointwise environment-splitting rule for `SessOK`: allows the proof of a bound `B` to fix the
concrete runtime environment `ρ₀` and combine query bounds under a single joint conservation
inequality (e.g. `ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8`). -/
theorem sessOK_by_env {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Γ, P ρ₀ → SessOK w enc A Wd (fun ρ => P ρ ∧ ρ = ρ₀) cm Q B) :
    SessOK w enc A Wd P cm Q B :=
  ⟨fun ρ hP hρ => (h ρ hP).fits ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).post ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).dyn ρ ⟨hP, rfl⟩ hρ⟩

section FsRecv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Parametric core **`aeadDecExpr`** certificate (arbitrary `PtPre` & `IdxPre`) using
`sessOK_by_env` so that inside the `signalMsgParse` `some` branch the dynamic costs of
`signalMsgVerifyMac`, `bytesEq (pq, pub.pq)`, `optBytesEq (ad?, pub.ad?)`, and `aes256CbcDec` are
summed **jointly** via `signalMsgParse_eval_sum_le`. -/
theorem aeadDecExpr_core (hw : 64 ≤ w)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {wLen pqCap adCap : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((pqCap + 31) / 32 + 1) + 1 + 1)))
    (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((adCap + 31) / 32 + 1) + 1 + 1)))
    {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ i : ℕ, Fits w (i - 1) → IdxPre i →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1) ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT),
          .prod IdKey IdKey] =>
        let (_, (((i, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ IdxPre i ∧ optPtPred PtPre T? ∧
        pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
        2 * bU32Eq + bU32OfNat + bJoint) := by
  dsimp only [aeadDecExpr, opSym, opPure]
  let argT : Ty (atomicSig ℓ Pt) :=
    .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let P0 : Env [argT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (_, (((i, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
    ser.length ≤ wLen ∧ IdxPre i ∧ optPtPred PtPre T? ∧
    pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap
  have hcond : SessOK w (aEnc ℓ Pt) A Wd P0
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bv256Eq))
          (.pair (.snd (.snd (.snd (.var .zero))))
            (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))))
      (fun _ _ => True) bBvEq :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial,
        fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨a, _⟩
        change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) _ ≤ bBvEq
        rw [Nat.zero_add]; exact hBvEq _)
  let P0t : Env [argT, .prod IdKey IdKey] → Prop := fun ρ => P0 ρ ∧ True
  have hlit8 : SessOK w (aEnc ℓ Pt) A Wd P0t
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit))
      (fun _ bs => bs = List.replicate 8 0#8) bLit8 :=
    (liftReE_op_atomicPure (.bytesLit 8 (List.replicate 8 0#8)) (liftReE_unit P0t) (Bo := bLit8)
      (fun _ x _ _ _ => by
        cases x
        exact ⟨valFitsW_bytes_of_le (M := 8) (lt_of_lt_of_le (by norm_num : 9 * 8 + 1 < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) hw))
          (show (List.replicate 8 (0#8 : BitVec 8)).length ≤ 8 by simp),
          fits_opIo_small hw (by decide : 1 + ((8 + 31) / 32 + 1) ≤ 10000), hLit8, rfl⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hser0 : SessOK w (aEnc ℓ Pt) A Wd P0t
      (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.fst (.snd (.snd (.var .zero))))))
      (fun ρ s => s = (envHd ρ).2.2.1.1) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)
  have happ0 : SessOK w (aEnc ℓ Pt) A Wd P0t
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl .bytesAppend8))
          (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
            (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit))))
      (fun ρ bs => bs = (envHd ρ).2.2.1.1 ++ List.replicate 8 0#8) (bLit8 + bApp0) :=
    (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser0 hlit8) (Bo := bApp0)
      (fun ρ p hP hp _ => by
        rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
        have hpe : p = (ser, List.replicate 8 0#8) := Prod.ext hp.1 hp.2; subst hpe
        have htake : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by simp
        have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, List.replicate 8 0#8) =
            ser ++ List.replicate 8 0#8 := by
          change ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8 = _; rw [htake]
        have hserLe : ser.length ≤ wLen := hP.1.1
        have hblen : (ser ++ List.replicate 8 (0#8 : BitVec 8)).length = ser.length + 8 := by
          rw [List.length_append, List.length_replicate]
        have ha := Nat.div_le_div_right (c := 32) (by omega : ser.length + 31 ≤ wLen + 8 + 31)
        have hb := Nat.div_le_div_right (c := 32)
          (by omega : (ser ++ List.replicate 8 0#8).length + 31 ≤ wLen + 8 + 31)
        have hio : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
            (Sum.inl (Sum.inl .bytesAppend8)) (ser, List.replicate 8 0#8) + 1)) := by
          refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
          change (1 + ((ser.length + 31) / 32 + 1) + ((8 + 31) / 32 + 1)) +
            (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, List.replicate 8 0#8)).length + 31) / 32 + 1) + 1 ≤ _
          rw [hres]; omega
        refine ⟨?_, hio, hApp0 ser hserLe, hres⟩
        rw [hres]; exact valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hparse : SessOK w (aEnc ℓ Pt) A Wd P0t
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inl .signalMsgParse))
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (Sum.inl (Sum.inl .bytesAppend8))
            (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                (Sum.inl (Sum.inl (.bytesLit 8 (List.replicate 8 0#8)))) .unit)))))
      (fun ρ (res : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).denote) =>
        ∀ hdr ct pq ad?, res = some (hdr, (ct, (pq, ad?))) →
          ct.length + pq.length + optBytesLen ad? ≤ (envHd ρ).2.2.1.1.length + 8)
      (bLit8 + bApp0 + bParse) := by
    refine (liftReE_op_atomicPure .signalMsgParse happ0 (Bo := bParse)
      (fun ρ body hP hbody _ => by
        rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
        have hbEq : body = ser ++ List.replicate 8 0#8 := hbody
        have hserLe : ser.length ≤ wLen := hP.1.1
        have hblen : body.length = ser.length + 8 := by
          rw [hbEq, List.length_append, List.length_replicate]
        have hsum_all : ∀ hdr ct pq ad?,
            AtomicPureOp.eval ℓ Pt .signalMsgParse body = some (hdr, (ct, (pq, ad?))) →
            ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8 := fun hdr ct pq ad? hm => by
          have := signalMsgParse_eval_sum_le ℓ Pt body hm; omega
        have hfit : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT)
            (AtomicPureOp.eval ℓ Pt .signalMsgParse body) := by
          generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
          cases parsed with
          | none => trivial
          | some v' =>
              rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
              have hs := hsum_all _ _ _ _ hpm
              have hctLe : ct.length ≤ wLen + 8 := by omega
              have hpqLe : pq.length ≤ wLen + 8 := by omega
              refine ⟨⟨valFitsW_u8 hw v8, valFitsW_pk hw pk, valFitsW_u32 hw u1,
                valFitsW_u32 hw u2⟩,
                valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hctLe,
                valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hpqLe, ?_⟩
              cases ad? with
              | none => trivial
              | some a =>
                  have haLe : a.length ≤ wLen + 8 := by simp [optBytesLen] at hs; omega
                  exact valFitsW_bytes_of_le (M := wLen + 8) hWLenFit haLe
        have hio : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
            (Sum.inl (Sum.inl .signalMsgParse)) body + 1)) := by
          have hbin : (body.length + 31) / 32 ≤ (wLen + 8 + 31) / 32 :=
            Nat.div_le_div_right (by omega)
          refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoParse
          change ((body.length + 31) / 32 + 1) +
            ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) + 1 ≤ _
          generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
          cases parsed with
          | none => change _ + 1 + 1 ≤ _; omega
          | some v' =>
              rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
              have hs := hsum_all _ _ _ _ hpm
              have hct := Nat.div_le_div_right (c := 32) (by omega : ct.length + 31 ≤ wLen + 8 + 31)
              have hpq := Nat.div_le_div_right (c := 32) (by omega : pq.length + 31 ≤ wLen + 8 + 31)
              cases ad? with
              | none =>
                  have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, none)) =
                      1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                        (1 + ((pq.length + 31) / 32 + 1) + 1))) := rfl
                  rw [this]; omega
              | some a =>
                  have had := Nat.div_le_div_right (c := 32)
                    (by simp [optBytesLen] at hs; omega : a.length + 31 ≤ wLen + 8 + 31)
                  have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, some a)) =
                      1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
                        (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1))))) := rfl
                  rw [this]; omega
        exact ⟨hfit, hio, hbEq ▸ hParse ser hserLe, hsum_all⟩))
  let P1 : Env (signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0t (envTl ρ') ∧
    ((envHd ρ').2.1.length + (envHd ρ').2.2.1.length +
      optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8)
  have hmU32Lit : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit))
      (fun _ _ => True) bU32Lit :=
    (liftReE_op_atomicPure (.u32Lit 0#32) (liftReE_unit P1) (Q := fun _ _ => True) (Bo := bU32Lit)
      (fun _ u _ _ _ => by
        cases u
        exact ⟨valFitsW_u32 hw 0#32, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000), hU32Lit, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hmMks : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (Sum.inl (Sum.inr (Sum.inr .deriveMsgKeys)))
          (.pair (.fst (.var (.succ .zero)))
            (.pair (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (Sum.inl (Sum.inl (.u32Lit 0#32))) .unit)
              (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))))))
      (fun _ _ => True) (bU32Lit + bDerive) := by
    have hv := liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P1
      (.succ .zero : Var (signalParsedT :: [argT, .prod IdKey IdKey]) argT)
    have hseed := liftReE_fst hv
    have hsalt := liftReE_some (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd
      (liftReE_fst (liftReE_snd hv))))))
    exact (liftReE_op_sym .deriveMsgKeys
      (liftReE_pair hseed (liftReE_pair hmU32Lit hsalt)) (Bq := bDerive)
      (Q := fun _ _ => True)
      (fun _ x _ _ _ => hDerive x)
      (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1,
        valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let Binner : ℕ := bU64Le + bAppTag + bU8Eq + bU8Lit + bPkEq +
    max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint
  have hinner : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) =>
      P1 (envTl ρ'') ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.ite
          (.and
            (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (Sum.inl (Sum.inr (Sum.inr .signalMsgVerifyMac)))
              (.pair
                (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bytesAppend8))
                  (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
                    (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u64LeBytes))
                      (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
                (.pair (.snd (.snd (.snd (.var (.succ .zero)))))
                  (.pair
                    (.fst (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                      (.var (.succ (.succ (.succ .zero))))
                      (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                    (.pair
                      (.snd (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                        (.var (.succ (.succ (.succ .zero))))
                        (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                      (.fst (.snd (.var .zero))))))))
            (.and
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u8Eq))
                (.pair (.fst (.fst (.var (.succ .zero))))
                  (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit)))
              (.and
                (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .pkEq))
                  (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                    (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                      (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                      (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
                (.and
                  (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
                    (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
                      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32OfNat))
                        (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
                  (.and
                    (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
                      (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
                        (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
                    (.and
                      (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.bytesEq 32 32)))
                        (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
                          (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
                      (optBytesEqExpr ℓ Pt C Dh encPt encT lam
                        (.snd (.snd (.snd (.var (.succ .zero)))))
                        (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec)))
            (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero))))
                (.fst (.snd (.var (.succ .zero)))))))
          .none))
      (fun _ _ => True) Binner := by
    refine sessOK_by_env fun ρ₀ hρ₀ => ?_
    rcases ρ₀ with _ | ⟨⟨encKey, macKey, iv, u0⟩, _ | ⟨⟨hdr, ct, pqP, adP?⟩,
      _ | ⟨⟨seed, ⟨⟨⟨i, t, T?⟩, ⟨pn, pqPub, aSalt, adPub?⟩⟩, ⟨⟨ser, tag⟩, cSalt⟩⟩⟩,
        _ | ⟨⟨idA, idB⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
    let idsPair := if t % 2 = 1 then (idA, idB) else (idB, idA)
    let idS := idsPair.1
    let idR := idsPair.2
    let P2 : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
      (P1 (envTl ρ'') ∧ True) ∧
        ρ'' = .cons (encKey, macKey, iv, u0) (.cons (hdr, ct, pqP, adP?)
          (.cons (seed, (((i, (t, T?)), (pn, pqPub, aSalt, adPub?)), ((ser, tag), cSalt)))
            (.cons (idA, idB) .nil)))
    have hserLe : ser.length ≤ wLen := hρ₀.1.1.1.1
    have hsumLe : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 := hρ₀.1.2
    have hpqPubLe : pqPub.length ≤ pqCap := hρ₀.1.1.1.2.2.2.1
    have hadPubLe : optBytesLen adPub? ≤ adCap := hρ₀.1.1.1.2.2.2.2
    let wMac : ℕ := Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
      (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey))))
    let wPq : ℕ := Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub)
    let wAd : ℕ := Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)
    let wDec : ℕ := Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct))
    have hJt : wMac + wPq + wAd + wDec ≤ bJoint :=
      hJoint ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv
        hserLe hsumLe hpqPubLe hadPubLe
    have hfullWire : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .bytesAppend8))
            (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u64LeBytes))
                (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ bs => bs = ser ++ toLEBytes 8 tag) (bU64Le + bAppTag) := by
      have hu64 : SessOK w (aEnc ℓ Pt) A Wd P2
          (liftReE C K Dh encPt encT decT lam I hw0
            (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u64LeBytes))
              (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (fun _ bs => bs = toLEBytes 8 tag) bU64Le :=
        liftReE_of_qFree _ rfl
          (fun ρ'' hP _ => by
            rcases hP with ⟨_, rfl⟩
            refine ⟨trivial,
              valFitsW_bytes_of_le (M := 8)
                (lt_of_lt_of_le (by norm_num : 9 * 8 + 1 < 2 ^ 64)
                  (Nat.pow_le_pow_right (by omega) hw))
                (show (toLEBytes 8 tag).length ≤ 8 by rw [toLEBytes8_length]),
              fits_opIo_small hw (by
                change 1 + ((toLEBytes 8 tag).length + 31) / 32 + 1 ≤ 10000
                rw [toLEBytes8_length]; decide)⟩)
          (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl)
          (fun ρ'' hP _ => by
            rcases hP with ⟨_, rfl⟩
            change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le
            have := hU64Le tag; omega)
      have hser2 : SessOK w (aEnc ℓ Pt) A Wd P2
          (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
          (fun _ bs => bs = ser) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
          (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser2 hu64) (Bo := bAppTag)
        (fun _ p _ hp _ => by
          have hpe : p = (ser, toLEBytes 8 tag) := Prod.ext hp.1 hp.2; subst hpe
          have htlen : (toLEBytes 8 tag).length = 8 := toLEBytes8_length tag
          have htake : (toLEBytes 8 tag).take 8 = toLEBytes 8 tag :=
            List.take_of_length_le (by omega)
          have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, toLEBytes 8 tag) =
              ser ++ toLEBytes 8 tag := by
            change ser ++ (toLEBytes 8 tag).take 8 = _; rw [htake]
          have hlen : (ser ++ toLEBytes 8 tag).length = ser.length + 8 := by
            rw [List.length_append, htlen]
          have ha := Nat.div_le_div_right (c := 32) (by omega : ser.length + 31 ≤ wLen + 8 + 31)
          have hb := Nat.div_le_div_right (c := 32)
            (by omega : (ser ++ toLEBytes 8 tag).length + 31 ≤ wLen + 8 + 31)
          have hio : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
              (Sum.inl (Sum.inl .bytesAppend8)) (ser, toLEBytes 8 tag) + 1)) := by
            refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
            change (1 + ((ser.length + 31) / 32 + 1) + (((toLEBytes 8 tag).length + 31) / 32 + 1)) +
              (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, toLEBytes 8 tag)).length + 31) / 32 + 1) + 1 ≤ _
            rw [htlen, hres]; omega
          exact ⟨hres ▸ valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by omega),
            hio, hAppTag ser tag hserLe, hres⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hids : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
            (.var (.succ (.succ (.succ .zero))))
            (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
        (fun _ p => p = idsPair) 0 := by
      refine liftReE_of_qFree _ rfl ?_ ?_ (fun _ _ _ => le_rfl)
      · intro ρ'' hP _
        rcases hP with ⟨_, rfl⟩
        have h2 : Fits w 2 := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) hw)
        have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
          (Nat.pow_le_pow_right (by omega) hw)
        refine ⟨⟨⟨h2, trivial⟩, h1⟩, ?_⟩
        by_cases he : t % 2 = 1 <;>
          (change (if decide (t % 2 = 1) = true then True else True ∧ True); simp [he])
      · intro ρ'' hP _
        rcases hP with ⟨_, rfl⟩
        change (if decide (t % 2 = 1) = true then (idA, idB) else (idB, idA)) = idsPair
        by_cases he : t % 2 = 1 <;> simp [idsPair, he]
    have hmk : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.snd (.var .zero))))
        (fun _ k => k = macKey) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hadP : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.var (.succ .zero))))))
        (fun _ a => a = adP?) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hmacOk := (liftReE_op_sym .signalMsgVerifyMac
      (liftReE_pair hfullWire (liftReE_pair hadP
        (liftReE_pair (liftReE_fst hids) (liftReE_pair (liftReE_snd hids) hmk))))
      (Bq := wMac) (Q := fun _ _ => True)
      (fun _ x _ hx _ => by
        have h1 : x.1 = ser ++ toLEBytes 8 tag := hx.1
        have h2 : x.2.1 = adP? := hx.2.1
        have h3 : x.2.2.1 = idS := by
          obtain ⟨p, hp, hfst⟩ := hx.2.2.1; rw [hfst, hp]
        have h4 : x.2.2.2.1 = idR := by
          obtain ⟨p, hp, hsnd⟩ := hx.2.2.2.1; rw [hsnd, hp]
        have h5 : x.2.2.2.2 = macKey := hx.2.2.2.2
        have hxe : x = (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) :=
          Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))
        rw [hxe])
      (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial)
      (by show (bU64Le + bAppTag + (0 + (0 + (0 + 0)))) + wMac ≤ (bU64Le + bAppTag) + wMac; omega)
    have hsrk : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
            (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
            (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
        (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc) := by
      have hopt : SessOK w (aEnc ℓ Pt) A Wd P2
          (liftReE C K Dh encPt encT decT lam I hw0
            (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))))
          (fun _ op => optPtPred PtPre op) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
          (fun ρ'' hP _ => by rcases hP with ⟨_, rfl⟩; exact hρ₀.1.1.1.2.2.1) (fun _ _ _ => le_rfl)
      exact (srkExpr_sessOK_gen hw _ hopt hPkLit hPkOf hPtEnc).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hu8Eq : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u8Eq))
            (.pair (.fst (.fst (.var (.succ .zero))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.u8Lit currentVersion))) .unit))))
        (fun _ _ => True) (bU8Lit + bU8Eq) :=
      liftReE_of_qFree _ rfl
        (fun _ _ _ => ⟨⟨trivial, ⟨trivial, valFitsW_u8 hw currentVersion,
          fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩,
          trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
        (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) ())) +
            Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) (hdr.1, currentVersion) ≤ _
          have := hU8Eq (hdr.1, currentVersion); omega)
    have hpkEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .pkEq))
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))))
        (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc + bPkEq) :=
      (liftReE_op_atomicPure .pkEq
        (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_fst
          (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2 (.succ .zero))))) hsrk)
        (Q := fun _ _ => True) (Bo := bPkEq)
        (fun _ p _ _ _ => ⟨trivial,
          fits_opIo_small hw (by decide : (1 + 2 + 2) + 1 ≤ 10000), hPkEq p, trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hu32Eq1 : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
            (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
              (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32OfNat))
                (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))))
        (fun _ _ => True) (bU32OfNat + bU32Eq) := by
      have h1 : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
        (Nat.pow_le_pow_right (by omega) hw)
      refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
      · intro ρ'' hP hfit
        rcases hP with ⟨_, rfl⟩
        have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
        exact ⟨⟨trivial, ⟨⟨trivial, h1⟩, valFitsW_u32 hw _, fits_u32OfNat_ioW hw hiFit⟩⟩,
          trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩
      · intro ρ'' hP hfit
        rcases hP with ⟨_, rfl⟩
        have hiFit : Fits w (i - 1) := lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1
        change (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) _ ≤ _
        exact Nat.add_le_add
          (by rw [Nat.zero_add, Nat.zero_add]; exact hU32OfNat i hiFit hρ₀.1.1.1.2.1)
          (hU32Eq _)
    have hu32Eq2 : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl .u32Eq))
            (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
              (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
        (fun _ _ => True) bU32Eq :=
      liftReE_of_qFree _ rfl
        (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial,
          fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
        (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          change 0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) (hdr.2.2.2, pn) ≤ _
          have := hU32Eq (hdr.2.2.2, pn); omega)
    have hpqEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inl (.bytesEq 32 32)))
            (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
              (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ _ => True) wPq :=
      liftReE_of_qFree _ rfl
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
          refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoPqEq
          change (1 + ((pqP.length + 31) / 32 + 1) + ((pqPub.length + 31) / 32 + 1)) + 1 + 1 ≤ _
          have h1 := Nat.div_le_div_right (c := 32) (by omega : pqP.length + 31 ≤ wLen + 8 + 31)
          have h2 := Nat.div_le_div_right (c := 32) (by omega : pqPub.length + 31 ≤ pqCap + 31)
          omega)
        (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          change 0 + wPq ≤ wPq; omega)
    have hadEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (liftReE C K Dh encPt encT decT lam I hw0
          (optBytesEqExpr ℓ Pt C Dh encPt encT lam
            (.snd (.snd (.snd (.var (.succ .zero)))))
            (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ _ => True) wAd :=
      liftReE_of_qFree _ rfl
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          cases adP? with
          | none => cases adPub? <;> exact ⟨trivial, trivial, trivial⟩
          | some a =>
              cases adPub? with
              | none => exact ⟨trivial, trivial, trivial⟩
              | some b =>
                  refine ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
                  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoAdEq
                  change (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1 ≤ _
                  have ha : a.length ≤ wLen + 8 := by simp [optBytesLen] at hsumLe; omega
                  have hb : b.length ≤ adCap := by simp [optBytesLen] at hadPubLe; exact hadPubLe
                  have h1 := Nat.div_le_div_right (c := 32) (by omega : a.length + 31 ≤ wLen + 8 + 31)
                  have h2 := Nat.div_le_div_right (c := 32) (by omega : b.length + 31 ≤ adCap + 31)
                  omega)
        (fun _ _ _ => trivial)
        (fun ρ'' hP _ => by
          rcases hP with ⟨_, rfl⟩
          cases adP? with
          | none => cases adPub? <;> exact Nat.zero_le _
          | some a =>
              cases adPub? with
              | none => exact Nat.zero_le _
              | some b =>
                  change 0 + (0 + (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam
                    (.bytesEq 32 32)) (a, b))) ≤ _
                  simp only [Nat.zero_add]; exact le_rfl)
    have hhdrOk := liftReE_and hu8Eq (liftReE_and hpkEq (liftReE_and hu32Eq1
      (liftReE_and hu32Eq2 (liftReE_and hpqEq hadEq))))
    have hguard := liftReE_and hmacOk hhdrOk
    have hdec : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' => P2 ρ'' ∧ True)
        (liftReE C K Dh encPt encT decT lam I hw0
          (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (Sum.inl (Sum.inr (Sum.inr .aes256CbcDec)))
            (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero))))
                (.fst (.snd (.var (.succ .zero))))))))
        (fun _ _ => True) wDec := by
      have ha : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' => P2 ρ'' ∧ True)
          (liftReE C K Dh encPt encT decT lam I hw0
            (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
          (fun _ x => x = (encKey, (iv, ct))) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ'' hP _ => by rcases hP with ⟨⟨_, rfl⟩, _⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_op_sym .aes256CbcDec ha (Bq := wDec) (Q := fun _ _ => True)
        (fun _ x _ hx _ => by rw [hx])
        (fun _ _ om _ _ _ _ => ⟨valFitsW_opt_plain hℓ om, trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hnone := (liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (t := PlainT) P2).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le wDec)
    exact (liftReE_ite_u
      (hguard.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (hdec.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
      hnone).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
      (by
        show (((bU64Le + bAppTag) + wMac) + ((bU8Lit + bU8Eq) + ((max (bPkLit + bPkOf) bPtEnc + bPkEq) +
          ((bU32OfNat + bU32Eq) + (bU32Eq + (wPq + wAd)))))) + wDec ≤ Binner
        dsimp only [Binner]; omega)
  have hletMks := liftReE_letE (Qb := fun _ _ => True) hmMks hinner
  have hcase := liftReE_caseOpt (Qa := fun (ρ : Env [argT, .prod IdKey IdKey])
        (x : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.2.1.length + x.2.2.1.length + optBytesLen x.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
    hparse
    (fun ρ x _ hx => by rcases x with ⟨hdr, ct, pq, ad?⟩; exact hx hdr ct pq ad? rfl)
    ((liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (t := PlainT) _).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
    hletMks
  exact (liftReE_ite_u hcond
    (hcase.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (t := PlainT) P0).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`aeadDecExpr`:** tight `SessOK` certificate using `sessOK_by_env` so that inside the
`signalMsgParse` `some` branch the dynamic costs of `signalMsgVerifyMac`, `bytesEq (pq, pub.pq)`,
`optBytesEq (ad?, pub.ad?)`, and `aes256CbcDec` are summed **jointly** via the single conservation
law `ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8` (`signalMsgParse_eval_sum_le`). -/
theorem aeadDecExpr_fits (hw : 64 ≤ w)
    {ptCap wLen pqCap adCap : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((pqCap + 31) / 32 + 1) + 1 + 1)))
    (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((adCap + 31) / 32 + 1) + 1 + 1)))
    {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT),
          .prod IdKey IdKey] =>
        let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧
        pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
        2 * bU32Eq + bU32OfNat + bJoint) :=
  (aeadDecExpr_core hw (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap)
    (IdxPre := fun _ => True) hℓ hWLenFit hIoApp hIoParse hIoPqEq hIoAdEq
    hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
    hU8Lit hU8Eq hPkEq hU32Eq (fun i hi _ => hU32OfNat (i - 1) hi) hJoint).conseq
    (fun ρ h => ⟨h.1, trivial,
      by have h1 := h.2.1; revert h1; cases (envHd ρ).2.1.1.2.2 <;> exact id, h.2.2.1, h.2.2.2⟩)
    (fun _ _ _ h => h) le_rfl

/-- Parametric core **`fsRecvExpr B0 B`** certificate (arbitrary `PtPre` & `IdxPre`), outputting
exact skipped-key index provenance (`p ∈ sk ∨ p.1 < idx`) and index monotonicity (`i' ≤ idx`)
so `Fig8CkaFsRecvLift`, `OuterDFPrngOpsRecv`, and `RedFSAuthFsRecvLift` share a single proof. -/
theorem fsRecvExpr_core (hw : 64 ≤ w) (B0 B : ℕ) (hB : Fits w B)
    {PtPre : Pt → Prop} {IdxPre : ℕ → Prop} {wLen : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, PtPre p → Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ i : ℕ, Fits w (i - 1) → IdxPre i →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) (i - 1) ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (idx, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ IdxPre idx ∧ optPtPred PtPre hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ max (envHd ρ).1.2.1 (envHd ρ).2.2.1 ∧
        (∀ p ∈ rs'.2.2, p ∈ (envHd ρ).1.2.2 ∨ p.1 < (envHd ρ).2.2.1) ∧
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧ i' ≤ (envHd ρ).2.2.1 ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) +
        (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) := by
  dsimp only [fsRecvExpr]
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let P0 : Env [inT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (rs, hdr, (idx, wsc)) := envHd ρ
    Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
    wsc.1.1.length ≤ wLen ∧ IdxPre idx ∧ optPtPred PtPre hdr.2
  have hwsc : SessOK w (aEnc ℓ Pt) A Wd P0
      (liftReE C K Dh encPt encT decT lam I hw0 (.snd (.snd (.snd (.var .zero)))))
      (fun ρ x => x = (envHd ρ).2.2.2 ∧ x.1.1.length ≤ wLen) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
      (fun ρ hP _ => by rcases ρ with _ | ⟨⟨rs, hdr, i, wsc⟩, _⟩; exact ⟨rfl, hP.2.2.1⟩)
      (fun _ _ _ => le_rfl)
  have hlpub := lPubOfExpr_sessOK (I := I) (A := A) (Wd := Wd) hw
    hWLenFit hIoApp hIoParse (.snd (.snd (.snd (.var .zero))))
    (fun ρ => (envHd ρ).2.2.2) hwsc hLit8 hApp0 hParse
  let P1 : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0 (envTl ρ') ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
  have hfound : SessOK w (aEnc ℓ Pt) A Wd P1
      (liftReE C K Dh encPt encT decT lam I hw0
        (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
          (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ _ => True) 0 :=
    liftReE_of_qFree _ rfl
      (fun _ hP _ => ⟨lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hP.1.2.1,
        trivial, fun _ _ => ⟨trivial, trivial⟩⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by
        dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
          Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
        simp [List.map_const'])
  let postKey : Env (lpubT :: [inT, .prod IdKey IdKey]) →
      Option (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → Prop :=
    fun ρ' res => ∀ mk rs', res = some (mk, rs') →
      rs'.2.1 ≤ max (envHd (envTl ρ')).1.2.1 (envHd (envTl ρ')).2.2.1 ∧
      (∀ p ∈ rs'.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1) ∧
      rs'.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps
  have hsomeFound : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ'' : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) =>
        P1 (envTl ρ'') ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.some (.pair (.snd (.var .zero))
          (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
            (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero))))))
              (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
                (.ite (.eqN (.fst (.var .zero))
                    (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
                  (.var (.succ .zero))
                  (.cons (.var .zero) (.var (.succ .zero))))))))))
      (fun ρ'' res => postKey (envTl ρ'') res) 0 := by
    let P2s : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) → Prop :=
      fun ρ'' => P1 (envTl ρ'') ∧ True
    have hfilt : SessOK w (aEnc ℓ Pt) A Wd P2s
        (liftReE C K Dh encPt encT decT lam I hw0
          (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
            (.ite (.eqN (.fst (.var .zero))
                (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
              (.var (.succ .zero))
              (.cons (.var .zero) (.var (.succ .zero))))))
        (fun ρ'' (ys : List (ℕ × BitVec 256)) =>
          ys.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length ∧
          ∀ p ∈ ys, p ∈ (envHd (envTl (envTl ρ''))).1.2.2) 0 := by
      have hfl : ∀ (k : ℕ) (xs : List (ℕ × BitVec 256)),
          let ys := xs.foldr (fun (e : ℕ × BitVec 256) (acc : List (ℕ × BitVec 256)) =>
            if decide (e.1 = k) = true then acc else e :: acc) []
          ys.length ≤ xs.length ∧ ∀ p ∈ ys, p ∈ xs := by
        intro k xs; induction xs with
        | nil => exact ⟨le_rfl, fun _ h => h⟩
        | cons x xs ih =>
            dsimp only [List.foldr_cons]
            by_cases h : x.1 = k
            · have ht : decide (x.1 = k) = true := decide_eq_true h
              rw [ht]; simp only [↓reduceIte, List.length_cons]
              exact ⟨le_trans ih.1 (Nat.le_succ _), fun p hp => List.mem_cons_of_mem x (ih.2 p hp)⟩
            · have hf : decide (x.1 = k) = false := decide_eq_false h
              rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              refine ⟨Nat.add_le_add_right ih.1 1, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem x (ih.2 p hp)
      refine liftReE_of_qFree _ rfl ?_ ?_ ?_
      · intro ρ'' hP _
        have hB0MFJ : Fits w (B0 + maxForwardJumps) := hP.1.1.2.1
        have hB0 : Fits w B0 := lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hB0MFJ
        have hB01 : Fits w (B0 + 1) :=
          lt_of_le_of_lt (by unfold maxForwardJumps; omega) hB0MFJ
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        refine ⟨hB0, trivial, trivial, fun j x _ => ?_⟩
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        by_cases h : x.1 = idx
        · change (if decide (x.1 = idx) = true then True else _)
          simp [h]
        · change (if decide (x.1 = idx) = true then True else True ∧ True ∧ Fits w (_ + 1))
          simp only [decide_eq_true_eq, h, ↓reduceIte]
          have hsub : ((sk.take B0).drop (j + 1)).length ≤ B0 := by
            rw [List.length_drop, List.length_take]; omega
          have hlen := (hfl idx ((sk.take B0).drop (j + 1))).1
          have hfit : Fits w ((((sk.take B0).drop (j + 1)).foldr (fun e acc =>
              if decide (e.1 = idx) = true then acc else e :: acc) []).length + 1) :=
            lt_of_le_of_lt (Nat.add_le_add_right (le_trans hlen hsub) 1) hB01
          exact ⟨trivial, trivial, hfit⟩
      · intro ρ'' _ _
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        have h1 := hfl idx (sk.take B0)
        refine ⟨?_, fun p hp => List.mem_of_mem_take (h1.2 p hp)⟩
        change ((sk.take B0).foldr (fun e acc => if decide (e.1 = idx) = true then acc else e :: acc) []).length ≤
          min B0 sk.length
        have hl := h1.1; rw [List.length_take] at hl; exact hl
      · intro ρ'' _ _
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, Env.get,
          Nat.zero_add, Nat.add_zero]
        have hz0 : ∀ (l acc : List (ℕ × BitVec 256)),
            Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
              (fun (e : ℕ × BitVec 256) (a : List (ℕ × BitVec 256)) =>
                if decide (e.1 = idx) = true then a else e :: a)
              (fun _ _ => max (0 : ℕ) 0) l acc = 0 := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons e es ih =>
              intro _
              simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, ih]
              rfl
        exact le_of_eq (hz0 (sk.take B0) [])
    have hlastE : SessOK w (aEnc ℓ Pt) A Wd P2s
        (liftReE C K Dh encPt encT decT lam I hw0 (.fst (.snd (.fst (.var (.succ (.succ .zero)))))))
        (fun ρ'' l => l = (envHd (envTl (envTl ρ''))).1.2.1) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial)
        (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl) (fun _ _ _ => le_rfl)
    exact (liftReE_some (liftReE_pair
      (liftReE_snd (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s .zero))
      (liftReE_pair
        (liftReE_fst (liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s (.succ (.succ .zero)))))
        (liftReE_pair hlastE hfilt)))).conseq (fun _ h => h)
      (fun ρ'' res _ hres mk rs' hEq => by
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨ck, last, sk⟩, _, idx, _⟩, _⟩⟩⟩
        obtain ⟨x, hx, hsome⟩ := hres
        have h1 : x = (mk, rs') := Option.some.inj (hsome.symm.trans hEq)
        subst h1
        have hlast : rs'.2.1 = last := hx.2.2.1
        have hskLe : rs'.2.2.length ≤ min B0 sk.length := hx.2.2.2.1
        have hskMem : ∀ p ∈ rs'.2.2, p ∈ sk := hx.2.2.2.2
        exact ⟨le_trans (le_of_eq hlast) (Nat.le_max_left last idx),
          fun p hp => Or.inl (hskMem p hp),
          le_trans (le_of_eq hlast)
            (le_trans (Nat.le_add_right _ maxForwardJumps) (Nat.le_succ _)),
          le_trans hskLe (Nat.le_add_right _ _)⟩)
      (by omega)
  have hMFJ : Fits w maxForwardJumps :=
    lt_of_lt_of_le (by norm_num [maxForwardJumps] : maxForwardJumps < 2 ^ 64)
      (Nat.pow_le_pow_right (by omega) hw)
  let P1c : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P1 ρ' ∧
    (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
    ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
  have hcond1 : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => P1 ρ' ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
          (.not (.lt (.nat maxForwardJumps)
            (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))))))
      (fun ρ' b => b = true →
        (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
        ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)) 0 :=
    liftReE_of_qFree _ rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, hMFJ, ⟨⟨trivial, trivial⟩,
        lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw)⟩⟩)
      (fun ρ' _ _ hb => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩
        change (decide (last < idx) && !decide (maxForwardJumps < idx - last - 1)) = true at hb
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hb
        exact hb)
      (fun _ _ _ => le_rfl)
  have hskipFold : SessOK w (aEnc ℓ Pt) A Wd P1c
      (liftReE C K Dh encPt encT decT lam I hw0
        (.foldrB maxForwardJumps
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
          (.pair (.fst (.fst (.var (.succ .zero))))
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))))
      (fun ρ' st =>
        st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps ∧
        ∀ p ∈ st.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1)
      (maxForwardJumps * (bLitC + bLitM + 2 * bHmac)) := by
    let Inv : Env (lpubT :: [inT, .prod IdKey IdKey]) → ℕ → (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
      fun ρ' j st => st.2.1 = (envHd (envTl ρ')).1.2.1 + j ∧
        st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + j ∧
        ∀ p ∈ st.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 ≤ (envHd (envTl ρ')).1.2.1 + j
    have hunits := unitsPowExpr_sessOK (I := I) (A := A) (Wd := Wd) (P := P1c) 15
      (lt_of_lt_of_le (by norm_num : 2 ^ 15 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw))
    have hl : SessOK w (aEnc ℓ Pt) A Wd P1c
        (liftReE C K Dh encPt encT decT lam I hw0
          (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
            (unitsPowExpr ℓ Pt C Dh encPt encT lam 15)))
        (fun ρ' xs =>
          min maxForwardJumps xs.length ≤ (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1 ∧
          ∀ x ∈ xs.take maxForwardJumps, True) 0 := by
      have hlen : SessOK w (aEnc ℓ Pt) A Wd P1c
          (liftReE C K Dh encPt encT decT lam I hw0
            (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)))
          (fun ρ' n => n = (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1) 0 :=
        liftReE_of_qFree _ rfl
          (fun _ _ _ => ⟨⟨trivial, trivial⟩, lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
            (Nat.pow_le_pow_right (by omega) hw)⟩)
          (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_take hlen hunits).conseq (fun _ h => h)
        (fun ρ' xs _ ⟨n, l, hn, _, hxs⟩ => ⟨by
          rw [hxs, hn, List.length_take]
          exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _),
          fun _ _ => trivial⟩) (by omega)
    have hz : SessOK w (aEnc ℓ Pt) A Wd P1c
        (liftReE C K Dh encPt encT decT lam I hw0
          (.pair (.fst (.fst (.var (.succ .zero))))
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero)))))))))
        (fun ρ' st => Inv ρ' 0 st) 0 :=
      liftReE_of_qFree _ rfl
        (fun _ hP _ => ⟨trivial, trivial,
          lt_of_le_of_lt (Nat.le_add_right B0 maxForwardJumps) hP.1.1.2.1, trivial⟩)
        (fun ρ' _ _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩
          refine ⟨rfl, ?_, fun p hp => Or.inl (List.mem_of_mem_take hp)⟩
          change (sk.take B0).length ≤ min B0 sk.length + 0
          rw [List.length_take]; exact le_rfl)
        (fun _ _ _ => le_rfl)
    have hstep : ∀ j < maxForwardJumps, SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ4 : Env (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) =>
          P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4)))
        (liftReE C K Dh encPt encT decT lam I hw0
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero))))))))))
        (fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y)
        (bLitC + bLitM + 2 * bHmac) := by
      intro j hj
      let Ps : Env (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop :=
        fun ρ4 => P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4))
      have hcg := chainGenExpr_sessOK hw (.fst (.var (.succ .zero)))
        ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) Ps
          (.succ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        hLitC hLitM hHmac
      have hbody : SessOK w (aEnc ℓ Pt) A Wd
          (fun ρ5 : Env (.prod BV256 BV256 :: .unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) =>
            Ps (envTl ρ5) ∧ True)
          (liftReE C K Dh encPt encT decT lam I hw0
            (.pair (.fst (.var .zero))
              (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                  (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (fun ρ5 y => Inv (envTl (envTl (envTl ρ5))) (j + 1) y) 0 := by
        refine liftReE_of_qFree _ rfl ?_ ?_ (fun _ _ _ => le_rfl)
        · intro ρ5 hP _
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          have h1Fit : Fits w 1 := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 64)
            (Nat.pow_le_pow_right (by omega) hw)
          have hlastEq : stLast = last + j := hP.1.2.2.1
          have hskLe : stSk.length ≤ min B0 sk.length + j := hP.1.2.2.2.1
          have hlastFit : Fits w (stLast + 1) :=
            lt_of_le_of_lt (show stLast + 1 ≤ last + maxForwardJumps + 1 by
              have : j + 1 ≤ maxForwardJumps := hj
              rw [hlastEq]; exact Nat.add_le_add_left (Nat.le_succ_of_le this) last) hP.1.1.1.1.1
          have hlenFit : Fits w (stSk.length + 1) :=
            lt_of_le_of_lt (show stSk.length + 1 ≤ B0 + maxForwardJumps by
              have hmin : min B0 sk.length ≤ B0 := Nat.min_le_left B0 sk.length
              have h1 : stSk.length + 1 ≤ (min B0 sk.length + j) + 1 := Nat.add_le_add_right hskLe 1
              rw [Nat.add_assoc] at h1
              exact le_trans h1 (Nat.add_le_add hmin hj)) hP.1.1.1.1.2.1
          exact ⟨trivial, ⟨trivial, h1Fit, hlastFit⟩, ⟨⟨trivial, h1Fit, hlastFit⟩, trivial⟩,
            trivial, hlenFit⟩
        · intro ρ5 hP _
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          have h1 : stLast = last + j := hP.1.2.2.1
          have h2 : stSk.length ≤ min B0 sk.length + j := hP.1.2.2.2.1
          have h3 : ∀ p ∈ stSk, p ∈ sk ∨ p.1 ≤ last + j := hP.1.2.2.2.2
          refine ⟨by show stLast + 1 = last + (j + 1); rw [h1, Nat.add_assoc],
            by show stSk.length + 1 ≤ min B0 sk.length + (j + 1)
               exact Nat.add_le_add_right h2 1,
            fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr (by show stLast + 1 ≤ last + (j + 1); rw [h1, Nat.add_assoc])
          · rcases h3 p hp with hm | hb
            · exact Or.inl hm
            · exact Or.inr (le_trans hb (Nat.add_le_add_left (Nat.le_succ j) last))
      exact (liftReE_letE (Qb := fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y) hcg hbody).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam
          ((.foldrB maxForwardJumps
            (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
              (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
            (.pair (.fst (.fst (.var (.succ .zero))))
              (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
            (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
              (.pair (.fst (.var .zero))
                (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                  (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                    (.snd (.snd (.var (.succ (.succ .zero)))))))))) :
            Expr _ (lpubT :: [inT, .prod IdKey IdKey]) fsRecvStT)) = false := by
      have hcgQ : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam
            ((chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero)))) :
              Expr _ (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) (.prod BV256 BV256))) = false := rfl
      change (_ && _ && (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) _ && _)) = false
      rw [hcgQ, Bool.false_and, Bool.and_false]
    exact (liftReE_foldrB_notQFree_len (hw0 := hw0) maxForwardJumps
      (lenCap := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) =>
        (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
      (ElemOK := fun _ _ => True) (Inv := Inv) hnq
      hMFJ
      (fun j hj => lt_of_le_of_lt hj hMFJ) hl hz hstep).conseq
      (fun _ h => h)
      (fun ρ' st hP ⟨n, hnMFJ, hnCap, hInv⟩ => by
        refine ⟨le_trans hInv.2.1 (Nat.add_le_add_left hnMFJ _), fun p hp => ?_⟩
        rcases hInv.2.2 p hp with hm | hle
        · exact Or.inl hm
        · have hlt : (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 := hP.2.1
          have hsub : (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 ≥ 1 := Nat.sub_pos_of_lt hlt
          have hstep : (envHd (envTl ρ')).1.2.1 + n < (envHd (envTl ρ')).2.2.1 :=
            lt_of_le_of_lt (Nat.add_le_add_left hnCap _)
              (lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.sub_lt hsub Nat.zero_lt_one) _)
                (Nat.add_sub_cancel' (le_of_lt hlt)))
          exact Or.inr (lt_of_le_of_lt hle hstep))
      (by omega)
  have hnoneFound : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => P1 ρ' ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.ite
          (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
            (.not (.lt (.nat maxForwardJumps)
              (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)))))
          (.letE
            (.foldrB maxForwardJumps
              (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
                (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
              (.pair (.fst (.fst (.var (.succ .zero))))
                (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                  (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
              (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
                (.pair (.fst (.var .zero))
                  (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                    (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero)))
                      (.snd (.snd (.var (.succ (.succ .zero))))))))))
            (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
              (.some (.pair (.snd (.var .zero))
                (.pair (.fst (.var .zero))
                  (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                    (.snd (.snd (.var (.succ .zero))))))))))
          .none))
      postKey ((maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac)) := by
    let Psk : Env (fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
      P1c (envTl ρ'') ∧
      (envHd ρ'').2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + maxForwardJumps ∧
      ∀ p ∈ (envHd ρ'').2.2, p ∈ (envHd (envTl (envTl ρ''))).1.2.2 ∨ p.1 < (envHd (envTl (envTl ρ''))).2.2.1
    have hcgLast := chainGenExpr_sessOK hw (.fst (.var .zero))
      ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
        Psk .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      hLitC hLitM hHmac
    have hpack : SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ3 : Env (.prod BV256 BV256 :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) =>
          Psk (envTl ρ3) ∧ True)
        (liftReE C K Dh encPt encT decT lam I hw0
          (.some (.pair (.snd (.var .zero))
            (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.snd (.var (.succ .zero)))))))))
        (fun ρ3 res => postKey (envTl (envTl ρ3)) res) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun ρ3 hP _ mk rs' hEq => by
          rcases ρ3 with _ | ⟨⟨ckN, mkN⟩, _ | ⟨⟨_, _, skN⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _, idx, _⟩, _⟩⟩⟩⟩
          change some (mkN, (ckN, (idx, skN))) = some (mk, rs') at hEq
          have hpair := Option.some.inj hEq
          have hrs : (ckN, (idx, skN)) = rs' := congrArg Prod.snd hpair
          rw [← hrs]
          have hskip : ¬ (maxForwardJumps < idx - last - 1) := hP.1.1.2.2
          exact ⟨Nat.le_max_right last idx, hP.1.2.2,
            show idx ≤ last + maxForwardJumps + 1 by
              have h1 : idx - last - 1 ≤ maxForwardJumps := Nat.le_of_not_lt hskip
              have h2 : idx - last ≤ maxForwardJumps + 1 := Nat.sub_le_iff_le_add.mp h1
              exact Nat.sub_le_iff_le_add.mp h2 |>.trans (by rw [Nat.add_comm, Nat.add_assoc]),
            hP.1.2.1⟩)
        (fun _ _ _ => le_rfl)
    have hinnerCG : SessOK w (aEnc ℓ Pt) A Wd Psk
        (liftReE C K Dh encPt encT decT lam I hw0
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
            (.some (.pair (.snd (.var .zero))
              (.pair (.fst (.var .zero))
                (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                  (.snd (.snd (.var (.succ .zero))))))))))
        (fun ρ'' res => postKey (envTl ρ'') res)
        (0 + bLitC + bLitM + 2 * bHmac + 0) :=
      liftReE_letE hcgLast hpack
    have hthen := liftReE_letE (Qb := postKey) hskipFold
      (hinnerCG.conseq (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) (fun _ _ _ h => h) le_rfl)
    have helse := (liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod BV256 fsRecvStT) (fun ρ' : Env (lpubT :: [inT, .prod IdKey IdKey]) =>
        (P1 ρ' ∧ True) ∧ True)).conseq (Q' := postKey) (fun _ h => h)
      (fun _ _ _ hr mk rs' hEq => by cases hr.symm.trans hEq)
      (Nat.zero_le (maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (0 + bLitC + bLitM + 2 * bHmac + 0)))
    exact (liftReE_ite hcond1
      (hthen.conseq (fun _ ⟨h1, h2⟩ => ⟨h1.1, h2 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (helse.conseq (fun _ ⟨h1, _⟩ => ⟨h1, trivial⟩) (fun _ _ _ h => h) le_rfl)
      (fun hq _ _ _ => by cases hq)
      (fun hq _ _ _ => by cases hq)).conseq
      (fun _ h => h) (fun _ _ _ h => h)
      (by have : maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (bLitC + bLitM + 2 * bHmac) =
            (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) := by ring
          omega)
  have hkeyOpt := liftReE_caseOpt (Qa := fun _ _ => True) hfound (fun _ _ _ _ => trivial)
    hnoneFound (hsomeFound.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
  let P2 : Env (.prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
    P1 (envTl ρ'') ∧
    (envHd ρ'').2.2.1 ≤ max (envHd (envTl (envTl ρ''))).1.2.1 (envHd (envTl (envTl ρ''))).2.2.1 ∧
    (∀ p ∈ (envHd ρ'').2.2.2,
      p ∈ (envHd (envTl (envTl ρ''))).1.2.2 ∨ p.1 < (envHd (envTl (envTl ρ''))).2.2.1) ∧
    (envHd ρ'').2.2.1 ≤ (envHd (envTl (envTl ρ''))).1.2.1 + maxForwardJumps + 1 ∧
    (envHd ρ'').2.2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + maxForwardJumps
  have hdecArg : SessOK w (aEnc ℓ Pt) A Wd P2
      (liftReE C K Dh encPt encT decT lam I hw0
        (.pair (.fst (.var .zero))
          (.pair (.pair (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero))))))
            (.fst (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero)))
            (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ a =>
        a.2.2.1.1.length ≤ wLen ∧ IdxPre a.2.1.1.1 ∧ optPtPred PtPre a.2.1.1.2.2 ∧
        a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun ρ'' hP _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨pub, _ | ⟨⟨_, hdr, idx, wsc⟩, _⟩⟩⟩
        have hlen : pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8 := hP.1.2.2
        change wsc.1.1.length ≤ wLen ∧ IdxPre idx ∧ optPtPred PtPre hdr.2 ∧
          pub.2.1.length ≤ wLen + 8 ∧ optBytesLen pub.2.2.2 ≤ wLen + 8
        exact ⟨hP.1.1.2.2.1, hP.1.1.2.2.2.1, hP.1.1.2.2.2.2, by omega, by omega⟩)
      (fun _ _ _ => le_rfl)
  have hdecApp := liftReE_appAux
    (a := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT))
    (b := .opt PlainT)
    (Paux := fun a _ =>
      a.2.2.1.1.length ≤ wLen ∧ IdxPre a.2.1.1.1 ∧ optPtPred PtPre a.2.1.1.2.2 ∧
      a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8)
    (Qaux := fun _ _ _ => True)
    (aeadDecExpr ℓ Pt C Dh encPt encT lam) _ (.succ (.succ (.succ .zero)))
    hdecArg
    (aeadDecExpr_core (I := I) (A := A) (Wd := Wd) (PtPre := PtPre) (IdxPre := IdxPre)
      (pqCap := wLen + 8) (adCap := wLen + 8)
      hw hℓ hWLenFit hIoApp hIoParse hIoBytesEq hIoBytesEq
      hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
      hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat hJoint)
    (fun _ x _ hx => hx) (fun _ _ _ _ _ _ => trivial)
  let postOut : Env [inT, .prod IdKey IdKey] →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) →
      Prop :=
    fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ max (envHd ρ).1.2.1 (envHd ρ).2.2.1 ∧
      (∀ p ∈ rs'.2.2, p ∈ (envHd ρ).1.2.2 ∨ p.1 < (envHd ρ).2.2.1) ∧
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
      i' ≤ B ∧ i' ≤ (envHd ρ).2.2.1 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8
  have hretSome : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ3 : Env (PlainT :: .prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) =>
        P2 (envTl ρ3) ∧ True)
      (liftReE C K Dh encPt encT decT lam I hw0
        (.some (.pair (.snd (.var (.succ .zero)))
          (.pair (.ite (.lt (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
            (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
            (.pair (.var (.succ (.succ .zero))) (.var .zero))))))
      (fun ρ3 res => postOut (envTl (envTl (envTl ρ3))) res) 0 :=
    liftReE_of_qFree _ rfl
      (fun ρ3 _ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, idx, _⟩, _⟩⟩⟩⟩
        refine ⟨trivial, ⟨⟨trivial, hB⟩, ?_⟩, trivial, trivial⟩
        by_cases h : idx < B <;>
          [exact (by change (if decide (idx < B) = true then True else Fits w B); simp [h]);
           exact (by change (if decide (idx < B) = true then True else Fits w B); simp [h, hB])])
      (fun ρ3 hP _ rs' i' pub m hEq => by
        rcases ρ3 with _ | ⟨m0, _ | ⟨⟨_, rs0⟩, _ | ⟨pub0, _ | ⟨⟨_, _, idx, wsc⟩, _⟩⟩⟩⟩
        change some (rs0, (if decide (idx < B) = true then idx else B, (pub0, m0))) =
          some (rs', (i', (pub, m))) at hEq
        have hp := Option.some.inj hEq
        have hrs : rs0 = rs' := congrArg Prod.fst hp
        have hi : (if decide (idx < B) = true then idx else B) = i' :=
          congrArg (fun z => z.2.1) hp
        have hpub : pub0 = pub := congrArg (fun z => z.2.2.1) hp
        subst hrs hpub
        refine ⟨hP.1.2.1, hP.1.2.2.1, hP.1.2.2.2.1, hP.1.2.2.2.2, ?_, ?_, hP.1.1.2.1⟩
        · by_cases h : idx < B
          · simp only [decide_eq_true h, ↓reduceIte] at hi; exact hi ▸ Nat.le_of_lt h
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte] at hi; exact le_of_eq hi.symm
        · by_cases h : idx < B
          · simp only [decide_eq_true h, ↓reduceIte] at hi; exact le_of_eq hi.symm
          · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte] at hi; exact hi ▸ Nat.le_of_not_lt h)
      (fun _ _ _ => le_rfl)
  have hdecCase := liftReE_caseOpt
    (Q := fun (ρ'' : Env (.prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey])) res =>
      postOut (envTl (envTl ρ'')) res)
    (Qa := fun _ _ => True) hdecApp (fun _ _ _ _ => trivial)
    ((liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) le_rfl)
    hretSome
  have hkeyCase := liftReE_caseOpt
    (Q := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) res => postOut (envTl ρ') res)
    (Qa := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey]))
        (kr : BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      kr.2.2.1 ≤ max (envHd (envTl ρ')).1.2.1 (envHd (envTl ρ')).2.2.1 ∧
      (∀ p ∈ kr.2.2.2, p ∈ (envHd (envTl ρ')).1.2.2 ∨ p.1 < (envHd (envTl ρ')).2.2.1) ∧
      kr.2.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧
      kr.2.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps)
    hkeyOpt (fun _ kr _ h => h kr.1 kr.2 rfl)
    ((liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) (Nat.zero_le _))
    hdecCase
  exact (liftReE_caseOpt
    (Q := postOut)
    (Qa := fun (ρ : Env [inT, .prod IdKey IdKey]) (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8)
    hlpub (fun _ pub _ h => let h' := h pub rfl; ⟨h'.1, h'.2.1⟩)
    ((liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
      (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h)
      (fun _ _ _ hr _ _ _ _ hEq => by cases hr.symm.trans hEq) (Nat.zero_le _))
    hkeyCase).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

-- Full `fsReceive B` macro (`lPubOfExpr`, `findB`/`foldrB`, `maxForwardJumps` chain steps, `aeadDecExpr`).
theorem fsRecvExpr_fits (hw : 64 ≤ w) (B0 B : ℕ)
    (_hB0 : Fits w B0) (_hB01 : Fits w (B0 + 1)) (hB : Fits w B)
    {ptCap wLen : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Fits w n →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) +
        (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) :=
  (fsRecvExpr_core hw B0 B hB (PtPre := fun p => (BitCodec.encode p).length ≤ ptCap)
    (IdxPre := fun _ => True) hℓ hWLenFit hIoApp hIoParse hIoBytesEq
    hLitC hLitM hHmac hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc
    hU8Lit hU8Eq hPkEq hU32Eq (fun i hi _ => hU32OfNat (i - 1) hi) hJoint).conseq
    (fun ρ h => ⟨h.1, h.2.1, h.2.2.1, trivial,
      by have h1 := h.2.2.2; revert h1; cases (envHd ρ).2.1.2 <;> exact id⟩)
    (fun _ _ _ h rs' i' pub m hEq =>
      let r := h rs' i' pub m hEq
      ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2⟩)
    le_rfl


theorem aeadDecExpr_sessOK (hw : 64 ≤ w)
    {ptCap wLen pqCap adCap : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((pqCap + 31) / 32 + 1) + 1 + 1)))
    (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((adCap + 31) / 32 + 1) + 1 + 1)))
    {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT),
          .prod IdKey IdKey] =>
        let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧
        pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (liftReE C K Dh encPt encT decT lam I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
        2 * bU32Eq + bU32OfNat + bJoint) :=
  aeadDecExpr_fits hw hℓ hWLenFit hIoApp hIoParse hIoPqEq hIoAdEq hBvEq hLit8 hApp0 hParse
    hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc hU8Lit hU8Eq hPkEq hU32Eq
    (fun n _ => hU32OfNat n) hJoint

theorem fsRecvExpr_sessOK (hw : 64 ≤ w) (B0 B : ℕ)
    (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) (hB : Fits w B)
    {ptCap wLen : ℕ}
    (hℓ : Fits w (8 * ℓ))
    (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) +
      ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 →
      Wd.q (symTag C K Dh encPt encT decT lam I (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .signalMsgParse)
        (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (symTag C K Dh encPt encT decT lam I .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam .bytesAppend8)
        (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (pureOpSite C K Dh encPt encT decT lam .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap →
      Wd.q (ptEncTag C K Dh encPt encT decT lam I) p ≤ bPtEnc)
    (hU8Lit : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen →
        ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac)
            (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) +
          Wd.q (symTag C K Dh encPt encT decT lam I .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) +
        (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc +
          2 * bU32Eq + bU32OfNat + bJoint)) :=
  fsRecvExpr_fits hw B0 B hB0 hB01 hB hℓ hWLenFit hIoApp hIoParse hIoBytesEq hLitC hLitM hHmac
    hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc hU8Lit hU8Eq
    hPkEq hU32Eq (fun n _ => hU32OfNat n) hJoint

/-- Asymmetric **`eqEExpr`** (`sLen₁` for the honest in-transit `r0.ct.ser`, `sLen₂` for the
adversarial query `c0.ct.ser`): preserves `n`-independence inside `cInTransitE` (`findB L`) via
`CompMFTable`'s `min x.length y.length / w + 1` blob-equality cost. -/
theorem eqEExpr_sessOK_asym (hw : 64 ≤ w) {sLen₁ sLen₂ : ℕ}
    (hs : Fits w (opFitsK * w * (1 + ((sLen₁ + 31) / 32 + 1) + ((sLen₂ + 31) / 32 + 1) + 2)))
    {bSer bU64 bBv : ℕ}
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ sLen₁ → y.length ≤ sLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] =>
        (envHd ρ).1.2.1.1.length ≤ sLen₁ ∧ (envHd ρ).2.2.1.1.length ≤ sLen₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (bSer + bU64 + bBv) := by
  refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, ⟨ser1, _⟩, _⟩, ⟨_, ⟨ser2, _⟩, _⟩⟩, _ | ⟨_, _⟩⟩
    have h1 := Nat.div_le_div_right (c := 32) (show ser1.length + 31 ≤ sLen₁ + 31 by
      have : ser1.length ≤ sLen₁ := hP.1; exact Nat.add_le_add_right this 31)
    have h2 := Nat.div_le_div_right (c := 32) (show ser2.length + 31 ≤ sLen₂ + 31 by
      have : ser2.length ≤ sLen₂ := hP.2; exact Nat.add_le_add_right this 31)
    have hserFit : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (Sum.inl (Sum.inl (.bytesEq 32 32))) (ser1, ser2) + 1)) := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hs
      change (1 + ((ser1.length + 31) / 32 + 1) + ((ser2.length + 31) / 32 + 1)) + 1 + 1 ≤ _
      omega
    exact ⟨⟨trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, trivial, hserFit⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨_, ⟨ser1, t1⟩, s1⟩, ⟨_, ⟨ser2, t2⟩, s2⟩⟩, _ | ⟨_, _⟩⟩
    have h1 := hSer ser1 ser2 hP.1 hP.2
    have h2 := hU64 (t1, t2)
    have h3 := hBv (s1, s2)
    change 0 + ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (ser1, ser2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) (t1, t2)) +
       (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) (s1, s2)))) ≤ _
    omega

/-- Asymmetric **`eqMExpr`** (`mLen₁` for decrypted `m'`, `mLen₂` for honest in-transit `r1.msg`). -/
theorem eqMExpr_sessOK_asym (hw : 64 ≤ w) {mLen₁ mLen₂ : ℕ}
    (hℓ : Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)))
    (hm : Fits w (opFitsK * w * (1 + ((mLen₁ + 31) / 32 + 1) + ((mLen₂ + 31) / 32 + 1) + 2)))
    {bU32 bPq bBv bAd bPl : ℕ}
    (hU32 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ bU32)
    (hPq : ∀ (x y : List (BitVec 8)), x.length ≤ mLen₁ → y.length ≤ mLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bPq)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hAd : ∀ (x y : List (BitVec 8)), x.length ≤ mLen₁ → y.length ≤ mLen₂ →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bAd)
    (hPl : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ bPl) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
        let (m1, m2) := envHd ρ
        m1.1.2.1.length ≤ mLen₁ ∧ optBytesLen m1.1.2.2.2 ≤ mLen₁ ∧
        m2.1.2.1.length ≤ mLen₂ ∧ optBytesLen m2.1.2.2.2 ≤ mLen₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (bU32 + bPq + bBv + bAd + bPl) := by
  refine liftReE_of_qFree _ rfl ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨_, pq1, _, ad1⟩, pl1⟩, ⟨⟨_, pq2, _, ad2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
    have hbyteFit : ∀ (x y : List (BitVec 8)), x.length ≤ mLen₁ → y.length ≤ mLen₂ →
        Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
          (Sum.inl (Sum.inl (.bytesEq 32 32))) (x, y) + 1)) := by
      intro x y hx hy
      have hx' := Nat.div_le_div_right (c := 32) (by omega : x.length + 31 ≤ mLen₁ + 31)
      have hy' := Nat.div_le_div_right (c := 32) (by omega : y.length + 31 ≤ mLen₂ + 31)
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hm
      change (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) + 1 + 1 ≤ _
      omega
    have hplFit : Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (Sum.inl (Sum.inl .plainEq)) (pl1, pl2) + 1)) := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hℓ
      change (1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1 + 1 ≤ _
      omega
    refine ⟨⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩,
      ⟨⟨trivial, trivial⟩, trivial, hbyteFit pq1 pq2 hP.1 hP.2.2.1⟩,
      ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩,
      ?_,
      ⟨⟨trivial, trivial⟩, trivial, hplFit⟩⟩
    cases ad1 with
    | none => cases ad2 <;> exact ⟨trivial, trivial, trivial⟩
    | some a =>
        cases ad2 with
        | none => exact ⟨trivial, trivial, trivial⟩
        | some b =>
            exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial,
              hbyteFit a b hP.2.1 hP.2.2.2⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨pn1, pq1, s1, ad1⟩, pl1⟩, ⟨⟨pn2, pq2, s2, ad2⟩, pl2⟩⟩, _ | ⟨_, _⟩⟩
    have h1 := hU32 (pn1, pn2)
    have h2 := hPq pq1 pq2 hP.1 hP.2.2.1
    have h3 := hBv (s1, s2)
    have h5 := hPl (pl1, pl2)
    change (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) (pn1, pn2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (pq1, pq2)) +
      ((0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) (s1, s2)) +
      ((0 + Option.elim ad1 (0 + Option.elim ad2 0 (fun _ => 0))
        (fun a => 0 + Option.elim ad2 0 (fun b =>
          0 + Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)))) +
      (0 + Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) (pl1, pl2))))) ≤ _
    cases ad1 with
    | none => cases ad2 <;> (simp only [Option.elim]; omega)
    | some a =>
        cases ad2 with
        | none => simp only [Option.elim]; omega
        | some b =>
            have h4b := hAd a b hP.2.1 hP.2.2.2
            simp only [Option.elim]; omega

end FsRecv

end Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
