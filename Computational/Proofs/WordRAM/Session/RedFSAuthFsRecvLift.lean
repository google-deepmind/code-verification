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

/-!
# Parametric `liftReE` `SessOK` Certificates for `aeadDecExpr` & `fsRecvExpr` (`RedFSAuthFsRecvLift`)

**Not trusted.** Completes the parametric `ckaOpMacro` `SessOK` suite started in
`Fig8CkaOpLift.lean` by certifying `aeadDecExpr` and `fsRecvExpr B0 B` (`CKAOp.fsReceive B`).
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

namespace Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr appAux chainGenExpr fsRecvExpr
  lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr pkLitExpr toLEBytes8_length unitsPowExpr)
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
  fits_u32OfNat_ioW lPubOfExpr_sessOK liftReE_appAux optPtBitsLe ptEncTag pureOpSite srkExpr_sessOK
  symTag unitsPowExpr_sessOK valFitsW_bv128 valFitsW_bv256 valFitsW_bytes_of_le valFitsW_opt_plain
  valFitsW_pk valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)

private theorem sessOK_by_env {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Γ, P ρ₀ → SessOK w enc A Wd (fun ρ => P ρ ∧ ρ = ρ₀) cm Q B) :
    SessOK w enc A Wd P cm Q B :=
  ⟨fun ρ hP hρ => (h ρ hP).fits ρ ⟨hP, rfl⟩ hρ, fun ρ hP hρ => (h ρ hP).post ρ ⟨hP, rfl⟩ hρ,
   fun ρ hP hρ => (h ρ hP).dyn ρ ⟨hP, rfl⟩ hρ⟩

private theorem fits64 {w k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hw)

private theorem ioW_bytesAppend8_fits {ℓ w wLen : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    {ser suf : List (BitVec 8)} (hser : ser.length ≤ wLen) (hsuf : suf.length = 8) :
    Fits w (opFitsK * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW (Sum.inl (Sum.inl .bytesAppend8)) (ser, suf) + 1)) := by
  have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, suf) = ser ++ suf := by
    change ser ++ suf.take 8 = _; rw [List.take_of_length_le (by omega)]
  have hlen : (ser ++ suf).length = ser.length + 8 := by rw [List.length_append, hsuf]
  have ha := Nat.div_le_div_right (c := 32) (by omega : ser.length + 31 ≤ wLen + 8 + 31)
  have hb := Nat.div_le_div_right (c := 32) (by omega : (ser ++ suf).length + 31 ≤ wLen + 8 + 31)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoApp
  change (1 + ((ser.length + 31) / 32 + 1) + ((suf.length + 31) / 32 + 1)) +
    (((AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, suf)).length + 31) / 32 + 1) + 1 ≤ _
  rw [hsuf, hres]; omega

section FsRecv

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LReE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "PSite" o:max => pureOpSite C K Dh encPt encT decT lam o
local notation "STag" o:max => symTag C K Dh encPt encT decT lam I o
local notation "PTag" => ptEncTag C K Dh encPt encT decT lam I
local notation "OpP" o:max a:max => Expr.op (O := FOps) (Sum.inl (Sum.inl o)) a
local notation "OpS" o:max a:max => Expr.op (O := FOps) (Sum.inl (Sum.inr (Sum.inr o))) a

private theorem liftReE_none_conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → Option t.denote → Prop} {B : ℕ}
    (hNone : ∀ ρ, P ρ → Q ρ none) :
    SessOK w (aEnc ℓ Pt) A Wd P (LReE (.none : Expr FOps Γ (.opt t))) Q B :=
  (liftReE_none (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (t := t) P).conseq
    (fun _ h => h) (fun ρ _ hP hEq => hEq ▸ hNone ρ hP) (Nat.zero_le B)

theorem aeadDecExpr_fits_sessOK (hw : 64 ≤ w) {ptCap wLen pqCap adCap : ℕ}
    (hℓ : Fits w (8 * ℓ)) (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoPqEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((pqCap + 31) / 32 + 1) + 1 + 1)))
    (hIoAdEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((adCap + 31) / 32 + 1) + 1 + 1)))
    {bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hBvEq : ∀ p, Wd.f (PSite .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (PSite (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (PSite .bytesAppend8) (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (PSite .signalMsgParse) (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (PSite (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (STag .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (PSite .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen → Wd.f (PSite .bytesAppend8) (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (PSite (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (PSite .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap → Wd.q PTag p ≤ bPtEnc)
    (hU8Lit : Wd.f (PSite (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (PSite .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (PSite .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (PSite .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Fits w n → Wd.f (PSite .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen → ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ pqCap → optBytesLen adPub? ≤ adCap →
        Wd.q (STag .signalMsgVerifyMac) (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (PSite (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b => Wd.f (PSite (.bytesEq 32 32)) (a, b)) +
          Wd.q (STag .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT), .prod IdKey IdKey] =>
        let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
        ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧ pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap)
      (LReE (aeadDecExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True)
      (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint) := by
  dsimp only [aeadDecExpr, opSym, opPure]
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let P0 : Env [argT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (_, (((_, (_, T?)), (_, pqPub, _, adPub?)), ((ser, _), _))) := envHd ρ
    ser.length ≤ wLen ∧ optPtBitsLe ptCap T? ∧ pqPub.length ≤ pqCap ∧ optBytesLen adPub? ≤ adCap
  have hcond : SessOK w (aEnc ℓ Pt) A Wd P0
      (LReE (OpP .bv256Eq (.pair (.snd (.snd (.snd (.var .zero)))) (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))))
      (fun _ _ => True) bBvEq :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
      (fun _ _ _ => trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; change 0 + Wd.f (PSite .bv256Eq) _ ≤ bBvEq; rw [Nat.zero_add]; exact hBvEq _)
  let P0t : Env [argT, .prod IdKey IdKey] → Prop := fun ρ => P0 ρ ∧ True
  have hlit8 : SessOK w (aEnc ℓ Pt) A Wd P0t (LReE (OpP (.bytesLit 8 (List.replicate 8 0#8)) .unit))
      (fun _ bs => bs = List.replicate 8 0#8) bLit8 :=
    (liftReE_op_atomicPure (.bytesLit 8 (List.replicate 8 0#8)) (liftReE_unit P0t) (Bo := bLit8) fun _ x _ _ _ => by
      cases x; exact ⟨valFitsW_bytes_of_le (M := 8) (fits64 hw (by norm_num)) (by simp [AtomicPureOp.eval]), fits_opIo_small hw (by decide : 1 + ((8 + 31) / 32 + 1) ≤ 10000), hLit8, rfl⟩).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hser0 : SessOK w (aEnc ℓ Pt) A Wd P0t (LReE (.fst (.fst (.snd (.snd (.var .zero)))))) (fun ρ s => s = (envHd ρ).2.2.1.1) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) (fun _ _ _ => le_rfl)
  have happ0 : SessOK w (aEnc ℓ Pt) A Wd P0t
      (LReE (OpP .bytesAppend8 (.pair (.fst (.fst (.snd (.snd (.var .zero))))) (OpP (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
      (fun ρ bs => bs = (envHd ρ).2.2.1.1 ++ List.replicate 8 0#8) (bLit8 + bApp0) :=
    (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser0 hlit8) (Bo := bApp0) fun ρ p hP hp _ => by
      rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
      have hpe : p = (ser, List.replicate 8 0#8) := Prod.ext hp.1 hp.2; subst hpe
      have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, List.replicate 8 0#8) = ser ++ List.replicate 8 0#8 := by
        change ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8 = _; simp
      have hblen : (ser ++ List.replicate 8 (0#8 : BitVec 8)).length = ser.length + 8 := by rw [List.length_append, List.length_replicate]
      exact ⟨hres ▸ valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by have := hP.1.1; omega),
        ioW_bytesAppend8_fits hIoApp hP.1.1 (by simp), hApp0 ser hP.1.1, hres⟩).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hparse : SessOK w (aEnc ℓ Pt) A Wd P0t
      (LReE (OpP .signalMsgParse (OpP .bytesAppend8 (.pair (.fst (.fst (.snd (.snd (.var .zero))))) (OpP (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
      (fun ρ (res : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).denote) =>
        ∀ hdr ct pq ad?, res = some (hdr, (ct, (pq, ad?))) → ct.length + pq.length + optBytesLen ad? ≤ (envHd ρ).2.2.1.1.length + 8)
      (bLit8 + bApp0 + bParse) :=
    liftReE_op_atomicPure .signalMsgParse happ0 (Bo := bParse) fun ρ body hP hbody _ => by
      rcases ρ with _ | ⟨⟨_, _, ⟨⟨ser, _⟩, _⟩⟩, _⟩
      have hbEq : body = ser ++ List.replicate 8 0#8 := hbody
      have hserLe : ser.length ≤ wLen := hP.1.1
      have hblen : body.length = ser.length + 8 := by rw [hbEq, List.length_append, List.length_replicate]
      have hsum_all : ∀ hdr ct pq ad?, AtomicPureOp.eval ℓ Pt .signalMsgParse body = some (hdr, (ct, (pq, ad?))) →
          ct.length + pq.length + optBytesLen ad? ≤ ser.length + 8 := fun hdr ct pq ad? hm => by
        have := signalMsgParse_eval_sum_le ℓ Pt body hm; omega
      refine ⟨?_, ?_, hbEq ▸ hParse ser hserLe, hsum_all⟩
      · generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
        cases parsed with
        | none => trivial
        | some v' =>
            rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩; have hs := hsum_all _ _ _ _ hpm
            have hctLe : ct.length ≤ wLen + 8 := by omega
            have hpqLe : pq.length ≤ wLen + 8 := by omega
            refine ⟨⟨valFitsW_u8 hw v8, valFitsW_pk hw pk, valFitsW_u32 hw u1, valFitsW_u32 hw u2⟩,
              valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hctLe, valFitsW_bytes_of_le (M := wLen + 8) hWLenFit hpqLe, ?_⟩
            cases ad? with | none => trivial | some a => exact valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by simp [optBytesLen] at hs; omega)
      · have hbin : (body.length + 31) / 32 ≤ (wLen + 8 + 31) / 32 := Nat.div_le_div_right (by omega)
        refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoParse
        change ((body.length + 31) / 32 + 1) + ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) + 1 ≤ _
        generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
        cases parsed with
        | none => change _ + 1 + 1 ≤ _; omega
        | some v' =>
            rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩; have hs := hsum_all _ _ _ _ hpm
            have hct := Nat.div_le_div_right (c := 32) (by omega : ct.length + 31 ≤ wLen + 8 + 31)
            have hpq := Nat.div_le_div_right (c := 32) (by omega : pq.length + 31 ≤ wLen + 8 + 31)
            cases ad? with
            | none =>
                have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, none)) =
                    1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + 1))) := rfl
                rw [this]; omega
            | some a =>
                have had := Nat.div_le_div_right (c := 32) (by simp [optBytesLen] at hs; omega : a.length + 31 ≤ wLen + 8 + 31)
                have : ReductionDsl.Ty.io (.opt signalParsedT) (some ((v8, pk, u1, u2), ct, pq, some a)) =
                    1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1))))) := rfl
                rw [this]; omega
  let P1 : Env (signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0t (envTl ρ') ∧ ((envHd ρ').2.1.length + (envHd ρ').2.2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8)
  have hmU32Lit : SessOK w (aEnc ℓ Pt) A Wd P1 (LReE (OpP (.u32Lit 0#32) .unit)) (fun _ _ => True) bU32Lit :=
    (liftReE_op_atomicPure (.u32Lit 0#32) (liftReE_unit P1) (Q := fun _ _ => True) (Bo := bU32Lit) fun _ u _ _ _ => by
      cases u; exact ⟨valFitsW_u32 hw 0#32, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000), hU32Lit, trivial⟩).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hmMks : SessOK w (aEnc ℓ Pt) A Wd P1
      (LReE (OpS .deriveMsgKeys (.pair (.fst (.var (.succ .zero))) (.pair (OpP (.u32Lit 0#32) .unit)
        (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))))))) (fun _ _ => True) (bU32Lit + bDerive) := by
    have hv := liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P1 (.succ .zero : Var (signalParsedT :: [argT, .prod IdKey IdKey]) argT)
    exact (liftReE_op_sym .deriveMsgKeys (liftReE_pair (liftReE_fst hv) (liftReE_pair hmU32Lit
      (liftReE_some (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_snd hv)))))))))
      (Bq := bDerive) (Q := fun _ _ => True) (fun _ x _ _ _ => hDerive x)
      (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1, valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let Binner : ℕ := bU64Le + bAppTag + bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint
  have hinner : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) => P1 (envTl ρ'') ∧ True)
      (LReE (.ite (.and
          (OpS .signalMsgVerifyMac (.pair (OpP .bytesAppend8 (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
              (OpP .u64LeBytes (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
            (.pair (.snd (.snd (.snd (.var (.succ .zero)))))
              (.pair (.fst (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                (.var (.succ (.succ (.succ .zero)))) (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                (.pair (.snd (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
                  (.var (.succ (.succ (.succ .zero)))) (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
                  (.fst (.snd (.var .zero))))))))
          (.and (OpP .u8Eq (.pair (.fst (.fst (.var (.succ .zero)))) (OpP (.u8Lit currentVersion) .unit)))
            (.and (OpP .pkEq (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                  (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey) (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
              (.and (OpP .u32Eq (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
                  (OpP .u32OfNat (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
                (.and (OpP .u32Eq (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero)))))) (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
                  (.and (OpP (.bytesEq 32 32) (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
                    (optBytesEqExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var (.succ .zero)))))
                      (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
        (OpS .aes256CbcDec (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero))))))) .none))
      (fun _ _ => True) Binner := by
    refine sessOK_by_env fun ρ₀ hρ₀ => ?_
    rcases ρ₀ with _ | ⟨⟨encKey, macKey, iv, u0⟩, _ | ⟨⟨hdr, ct, pqP, adP?⟩,
      _ | ⟨⟨seed, ⟨⟨⟨i, t, T?⟩, ⟨pn, pqPub, aSalt, adPub?⟩⟩, ⟨⟨ser, tag⟩, cSalt⟩⟩⟩, _ | ⟨⟨idA, idB⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
    let idsPair := if t % 2 = 1 then (idA, idB) else (idB, idA); let idS := idsPair.1; let idR := idsPair.2
    let P2 : Env (mksT :: signalParsedT :: [argT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
      (P1 (envTl ρ'') ∧ True) ∧ ρ'' = .cons (encKey, macKey, iv, u0) (.cons (hdr, ct, pqP, adP?)
        (.cons (seed, (((i, (t, T?)), (pn, pqPub, aSalt, adPub?)), ((ser, tag), cSalt))) (.cons (idA, idB) .nil)))
    have hserLe : ser.length ≤ wLen := hρ₀.1.1.1.1
    have hsumLe : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 := hρ₀.1.2
    have hpqPubLe : pqPub.length ≤ pqCap := hρ₀.1.1.1.2.2.1
    have hadPubLe : optBytesLen adPub? ≤ adCap := hρ₀.1.1.1.2.2.2
    let wMac := Wd.q (STag .signalMsgVerifyMac) (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey))))
    let wPq := Wd.f (PSite (.bytesEq 32 32)) (pqP, pqPub)
    let wAd := Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b => Wd.f (PSite (.bytesEq 32 32)) (a, b)
    let wDec := Wd.q (STag .aes256CbcDec) (encKey, (iv, ct))
    have hJt : wMac + wPq + wAd + wDec ≤ bJoint := hJoint ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hserLe hsumLe hpqPubLe hadPubLe
    have hfullWire : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (OpP .bytesAppend8 (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
          (OpP .u64LeBytes (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ bs => bs = ser ++ toLEBytes 8 tag) (bU64Le + bAppTag) := by
      have hu64 : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (OpP .u64LeBytes (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
          (fun _ bs => bs = toLEBytes 8 tag) bU64Le :=
        liftReE_of_qFree _ rfl
          (fun _ hP _ => by
            rcases hP with ⟨_, rfl⟩
            exact ⟨trivial, valFitsW_bytes_of_le (M := 8) (fits64 hw (by norm_num)) (show (toLEBytes 8 tag).length ≤ 8 by rw [toLEBytes8_length]),
              fits_opIo_small hw (by change 1 + ((toLEBytes 8 tag).length + 31) / 32 + 1 ≤ 10000; rw [toLEBytes8_length]; decide)⟩)
          (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl)
          (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; change 0 + Wd.f (PSite .u64LeBytes) tag ≤ bU64Le; have := hU64Le tag; omega)
      have hser2 : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) (fun _ bs => bs = ser) 0 :=
        liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
      exact (liftReE_op_atomicPure .bytesAppend8 (liftReE_pair hser2 hu64) (Bo := bAppTag) fun _ p _ hp _ => by
        have hpe : p = (ser, toLEBytes 8 tag) := Prod.ext hp.1 hp.2; subst hpe
        have htlen := toLEBytes8_length tag
        have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser, toLEBytes 8 tag) = ser ++ toLEBytes 8 tag := by
          change ser ++ (toLEBytes 8 tag).take 8 = _; rw [List.take_of_length_le (by omega)]
        have hlen : (ser ++ toLEBytes 8 tag).length = ser.length + 8 := by rw [List.length_append, htlen]
        exact ⟨hres ▸ valFitsW_bytes_of_le (M := wLen + 8) hWLenFit (by omega), ioW_bytesAppend8_fits hIoApp hserLe htlen, hAppTag ser tag hserLe, hres⟩).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hids : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
          (.var (.succ (.succ (.succ .zero)))) (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))))
        (fun _ p => p = idsPair) 0 :=
      liftReE_of_qFree _ rfl
        (fun _ hP _ => by
          rcases hP with ⟨_, rfl⟩
          exact ⟨⟨⟨fits64 hw (by norm_num), trivial⟩, fits64 hw (by norm_num)⟩,
            by by_cases he : t % 2 = 1 <;> (change (if decide (t % 2 = 1) = true then True else True ∧ True); simp [he])⟩)
        (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; change (if decide (t % 2 = 1) = true then (idA, idB) else (idB, idA)) = idsPair; by_cases he : t % 2 = 1 <;> simp [idsPair, he])
        (fun _ _ _ => le_rfl)
    have hmk : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (.fst (.snd (.var .zero)))) (fun _ k => k = macKey) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hadP : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (.snd (.snd (.snd (.var (.succ .zero)))))) (fun _ a => a = adP?) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; rfl) (fun _ _ _ => le_rfl)
    have hmacOk := (liftReE_op_sym .signalMsgVerifyMac
      (liftReE_pair hfullWire (liftReE_pair hadP (liftReE_pair (liftReE_fst hids) (liftReE_pair (liftReE_snd hids) hmk))))
      (Bq := wMac) (Q := fun _ _ => True)
      (fun _ x _ hx _ => by
        have hxe : x = (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) :=
          Prod.ext hx.1 (Prod.ext hx.2.1 (Prod.ext (by obtain ⟨_, hp, h⟩ := hx.2.2.1; rw [h, hp])
            (Prod.ext (by obtain ⟨_, hp, h⟩ := hx.2.2.2.1; rw [h, hp]) hx.2.2.2.2)))
        rw [hxe])
      (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
      (by show (bU64Le + bAppTag + (0 + (0 + (0 + 0)))) + wMac ≤ (bU64Le + bAppTag) + wMac; omega)
    have hTarg : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))))
        (fun _ op => optPtBitsLe ptCap op) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; exact hρ₀.1.1.1.2.1) (fun _ _ _ => le_rfl)
    have hsrk : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
          (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey) (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
        (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc) :=
      (srkExpr_sessOK hw _ hTarg hPkLit hPkOf hPtEnc).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hu8Eq : SessOK w (aEnc ℓ Pt) A Wd P2 (LReE (OpP .u8Eq (.pair (.fst (.fst (.var (.succ .zero)))) (OpP (.u8Lit currentVersion) .unit))))
        (fun _ _ => True) (bU8Lit + bU8Eq) :=
      liftReE_of_qFree _ rfl
        (fun _ _ _ => ⟨⟨trivial, ⟨trivial, valFitsW_u8 hw currentVersion, fits_opIo_small hw (by decide : 1 + 1 ≤ 10000)⟩⟩,
          trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
        (fun _ _ _ => trivial) (fun _ hP _ => by
          rcases hP with ⟨_, rfl⟩
          change (0 + (0 + Wd.f (PSite (.u8Lit currentVersion)) ())) + Wd.f (PSite .u8Eq) (hdr.1, currentVersion) ≤ _
          have := hU8Eq (hdr.1, currentVersion); omega)
    have hpkEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (OpP .pkEq (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
            (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey) (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))))
        (fun _ _ => True) (max (bPkLit + bPkOf) bPtEnc + bPkEq) :=
      (liftReE_op_atomicPure .pkEq (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_fst
        (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2 (.succ .zero))))) hsrk)
        (Q := fun _ _ => True) (Bo := bPkEq) fun _ p _ _ _ => ⟨trivial, fits_opIo_small hw (by decide : (1 + 2 + 2) + 1 ≤ 10000), hPkEq p, trivial⟩).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hu32Eq1 : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (OpP .u32Eq (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
          (OpP .u32OfNat (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))))
        (fun _ _ => True) (bU32OfNat + bU32Eq) :=
      liftReE_of_qFree _ rfl
        (fun _ hP hfit => by
          rcases hP with ⟨_, rfl⟩
          exact ⟨⟨trivial, ⟨⟨trivial, fits64 hw (by norm_num)⟩, valFitsW_u32 hw _,
            fits_u32OfNat_ioW hw (lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1)⟩⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
        (fun _ _ _ => trivial)
        (fun _ hP hfit => by
          rcases hP with ⟨_, rfl⟩
          change (0 + (0 + Wd.f (PSite .u32OfNat) (i - 1))) + Wd.f (PSite .u32Eq) _ ≤ _
          exact Nat.add_le_add (by rw [Nat.zero_add, Nat.zero_add]; exact hU32OfNat (i - 1) (lt_of_le_of_lt (Nat.sub_le i 1) hfit.2.2.1.2.1.1.1)) (hU32Eq _))
    have hu32Eq2 : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (OpP .u32Eq (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero)))))) (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
        (fun _ _ => True) bU32Eq :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial, fits_opIo_small hw (by decide : (1 + 1 + 1) + 1 ≤ 10000)⟩)
        (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; change 0 + Wd.f (PSite .u32Eq) (hdr.2.2.2, pn) ≤ _; have := hU32Eq (hdr.2.2.2, pn); omega)
    have hpqEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (OpP (.bytesEq 32 32) (.pair (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ _ => True) wPq :=
      liftReE_of_qFree _ rfl
        (fun _ hP _ => by
          rcases hP with ⟨_, rfl⟩
          exact ⟨⟨trivial, trivial⟩, trivial, lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
            change (1 + ((pqP.length + 31) / 32 + 1) + ((pqPub.length + 31) / 32 + 1)) + 1 + 1 ≤ _
            have := Nat.div_le_div_right (c := 32) (by omega : pqP.length + 31 ≤ wLen + 8 + 31)
            have := Nat.div_le_div_right (c := 32) (by omega : pqPub.length + 31 ≤ pqCap + 31); omega)) hIoPqEq⟩)
        (fun _ _ _ => trivial) (fun _ hP _ => by rcases hP with ⟨_, rfl⟩; change 0 + wPq ≤ wPq; omega)
    have hadEq : SessOK w (aEnc ℓ Pt) A Wd P2
        (LReE (optBytesEqExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var (.succ .zero)))))
          (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))) (fun _ _ => True) wAd :=
      liftReE_of_qFree _ rfl
        (fun _ hP _ => by
          rcases hP with ⟨_, rfl⟩
          cases adP? with
          | none => cases adPub? <;> exact ⟨trivial, trivial, trivial⟩
          | some a => cases adPub? with
            | none => exact ⟨trivial, trivial, trivial⟩
            | some b =>
                refine ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hIoAdEq⟩⟩
                change (1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1 ≤ _
                have ha : a.length ≤ wLen + 8 := by simp [optBytesLen] at hsumLe; omega
                have hb : b.length ≤ adCap := by simp [optBytesLen] at hadPubLe; exact hadPubLe
                have := Nat.div_le_div_right (c := 32) (by omega : a.length + 31 ≤ wLen + 8 + 31)
                have := Nat.div_le_div_right (c := 32) (by omega : b.length + 31 ≤ adCap + 31); omega)
        (fun _ _ _ => trivial)
        (fun _ hP _ => by
          rcases hP with ⟨_, rfl⟩
          cases adP? with
          | none => cases adPub? <;> exact Nat.zero_le _
          | some a => cases adPub? with
            | none => exact Nat.zero_le _
            | some b => change 0 + (0 + (0 + Wd.f (PSite (.bytesEq 32 32)) (a, b))) ≤ _; simp only [Nat.zero_add]; exact le_rfl)
    have hguard := liftReE_and hmacOk (liftReE_and hu8Eq (liftReE_and hpkEq (liftReE_and hu32Eq1 (liftReE_and hu32Eq2 (liftReE_and hpqEq hadEq)))))
    have hdecArg0 : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' => P2 ρ'' ∧ True)
        (LReE (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
        (fun _ x => x = (encKey, (iv, ct))) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ hP _ => by rcases hP with ⟨⟨_, rfl⟩, _⟩; rfl) (fun _ _ _ => le_rfl)
    have hdec : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' => P2 ρ'' ∧ True)
        (LReE (OpS .aes256CbcDec (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero))))))))
        (fun _ _ => True) wDec :=
      (liftReE_op_sym .aes256CbcDec hdecArg0 (Bq := wDec) (Q := fun _ _ => True)
        (fun _ x _ hx _ => by rw [hx]) (fun _ _ om _ _ _ _ => ⟨valFitsW_opt_plain hℓ om, trivial⟩)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    exact (liftReE_ite_u (hguard.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (hdec.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
      (liftReE_none_conseq (B := wDec) fun _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
      (by show (((bU64Le + bAppTag) + wMac) + ((bU8Lit + bU8Eq) + ((max (bPkLit + bPkOf) bPtEnc + bPkEq) +
            ((bU32OfNat + bU32Eq) + (bU32Eq + (wPq + wAd)))))) + wDec ≤ Binner; dsimp only [Binner]; omega)
  have hletMks := liftReE_letE (Qb := fun _ _ => True) hmMks hinner
  have hcase := liftReE_caseOpt (Q := fun _ _ => True) (Qa := fun (ρ : Env [argT, .prod IdKey IdKey]) (x : (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.2.1.length + x.2.2.1.length + optBytesLen x.2.2.2 ≤ (envHd ρ).2.2.1.1.length + 8)
    hparse (fun _ x _ hx => by rcases x with ⟨hdr, ct, pq, ad?⟩; exact hx hdr ct pq ad? rfl)
    (liftReE_none_conseq (t := PlainT) fun _ _ => trivial) hletMks
  exact (liftReE_ite_u hcond (hcase.conseq (fun _ h => ⟨h, trivial⟩) (fun _ _ _ _ => trivial) le_rfl)
    (liftReE_none_conseq (t := PlainT) fun _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem fsRecvExpr_fits_sessOK (hw : 64 ≤ w) (B0 B : ℕ)
    (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) (hB : Fits w B) {ptCap wLen : ℕ}
    (hℓ : Fits w (8 * ℓ)) (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    {bLitC bLitM bHmac bBvEq bLit8 bApp0 bParse bU32Lit bDerive bU64Le bAppTag
      bPkLit bPkOf bPtEnc bU8Lit bU8Eq bPkEq bU32Eq bU32OfNat bJoint : ℕ}
    (hLitC : Wd.f (PSite (.bytesLit 1 [chainKeySeed])) () ≤ bLitC)
    (hLitM : Wd.f (PSite (.bytesLit 1 [messageKeySeed])) () ≤ bLitM)
    (hHmac : ∀ (k : BitVec 256) (s : List (BitVec 8)), s.length = 1 → Wd.q (STag (.hmacSha256Op 1)) (k, s) ≤ bHmac)
    (hBvEq : ∀ p, Wd.f (PSite .bv256Eq) p ≤ bBvEq)
    (hLit8 : Wd.f (PSite (.bytesLit 8 (List.replicate 8 0#8))) () ≤ bLit8)
    (hApp0 : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (PSite .bytesAppend8) (ser, List.replicate 8 0#8) ≤ bApp0)
    (hParse : ∀ ser : List (BitVec 8), ser.length ≤ wLen → Wd.f (PSite .signalMsgParse) (ser ++ List.replicate 8 0#8) ≤ bParse)
    (hU32Lit : Wd.f (PSite (.u32Lit 0#32)) () ≤ bU32Lit)
    (hDerive : ∀ x, Wd.q (STag .deriveMsgKeys) x ≤ bDerive)
    (hU64Le : ∀ tag, Wd.f (PSite .u64LeBytes) tag ≤ bU64Le)
    (hAppTag : ∀ (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen → Wd.f (PSite .bytesAppend8) (ser, toLEBytes 8 tag) ≤ bAppTag)
    (hPkLit : Wd.f (PSite (.pbytesLit 32 (vecU8 dummyKey.bytes))) () ≤ bPkLit)
    (hPkOf : Wd.f (PSite .pkOfPbytes) (vecU8 dummyKey.bytes) ≤ bPkOf)
    (hPtEnc : ∀ p : Pt, (BitCodec.encode p).length ≤ ptCap → Wd.q PTag p ≤ bPtEnc)
    (hU8Lit : Wd.f (PSite (.u8Lit currentVersion)) () ≤ bU8Lit)
    (hU8Eq : ∀ p, Wd.f (PSite .u8Eq) p ≤ bU8Eq)
    (hPkEq : ∀ p, Wd.f (PSite .pkEq) p ≤ bPkEq)
    (hU32Eq : ∀ p, Wd.f (PSite .u32Eq) p ≤ bU32Eq)
    (hU32OfNat : ∀ n : ℕ, Fits w n → Wd.f (PSite .u32OfNat) n ≤ bU32OfNat)
    (hJoint : ∀ (ser : List (BitVec 8)) (tag : BitVec 64)
        (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
        (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
        (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128),
        ser.length ≤ wLen → ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8 →
        pqPub.length ≤ wLen + 8 → optBytesLen adPub? ≤ wLen + 8 →
        Wd.q (STag .signalMsgVerifyMac) (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
          Wd.f (PSite (.bytesEq 32 32)) (pqP, pqPub) +
          (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b => Wd.f (PSite (.bytesEq 32 32)) (a, b)) +
          Wd.q (STag .aes256CbcDec) (encKey, (iv, ct)) ≤ bJoint) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧ wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2)
      (LReE (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      ((bLit8 + bApp0 + bParse) + (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) +
        (bBvEq + bLit8 + bApp0 + bParse + bU32Lit + bDerive + bU64Le + bAppTag +
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint)) := by
  dsimp only [fsRecvExpr]
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let P0 : Env [inT, .prod IdKey IdKey] → Prop := fun ρ =>
    let (rs, hdr, (_, wsc)) := envHd ρ
    Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧ wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap hdr.2
  have hwsc : SessOK w (aEnc ℓ Pt) A Wd P0 (LReE (.snd (.snd (.snd (.var .zero))))) (fun ρ x => x = (envHd ρ).2.2.2 ∧ x.1.1.length ≤ wLen) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _, _, _⟩, _⟩; exact ⟨rfl, hP.2.2.1⟩) (fun _ _ _ => le_rfl)
  have hlpub := lPubOfExpr_sessOK (I := I) (A := A) (Wd := Wd) hw hWLenFit hIoApp hIoParse (.snd (.snd (.snd (.var .zero)))) (fun ρ => (envHd ρ).2.2.2) hwsc hLit8 hApp0 hParse
  let P1 : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P0 (envTl ρ') ∧ (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.2.1.1.length + 8 ∧
    (envHd ρ').2.1.length + optBytesLen (envHd ρ').2.2.2 ≤ wLen + 8
  have hfound : SessOK w (aEnc ℓ Pt) A Wd P1
      (LReE (.findB B0 (.snd (.snd (.fst (.var (.succ .zero))))) (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ _ => True) 0 := by
    have hsk : SessOK w (aEnc ℓ Pt) A Wd P1 (LReE (.snd (.snd (.fst (.var (.succ .zero))))))
        (fun _ (xs : List (ℕ × BitVec 256)) => (xs.take B0).length ≤ B0 ∧ ∀ x ∈ xs.take B0, True) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) (fun _ _ _ => le_rfl)
    have hpred : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) => P1 (envTl ρ'') ∧ True)
        (LReE (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) (fun _ _ => True) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    exact (liftReE_findB B0 B0 hB0 hsk hpred).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let postKey : Env (lpubT :: [inT, .prod IdKey IdKey]) → Option (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → Prop :=
    fun ρ' res => ∀ mk rs', res = some (mk, rs') →
      rs'.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧ rs'.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps
  have hsomeFound : SessOK w (aEnc ℓ Pt) A Wd (fun ρ'' : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) => P1 (envTl ρ'') ∧ True)
      (LReE (.some (.pair (.snd (.var .zero)) (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
        (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero)))))) (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
          (.ite (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
            (.var (.succ .zero)) (.cons (.var .zero) (.var (.succ .zero))))))))))
      (fun ρ'' res => postKey (envTl ρ'') res) 0 := by
    let P2s : Env (.prod .nat BV256 :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' => P1 (envTl ρ'') ∧ True
    have hfl : ∀ (k : ℕ) (xs : List (ℕ × BitVec 256)), (xs.foldr (fun e acc => if decide (e.1 = k) = true then acc else e :: acc) []).length ≤ xs.length := by
      intro k xs; induction xs with | nil => exact le_rfl | cons x xs ih =>
        dsimp only [List.foldr_cons]; split_ifs <;> simp only [List.length_cons] <;> omega
    have hfilt : SessOK w (aEnc ℓ Pt) A Wd P2s
        (LReE (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
          (.ite (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
            (.var (.succ .zero)) (.cons (.var .zero) (.var (.succ .zero))))))
        (fun ρ'' (ys : List (ℕ × BitVec 256)) => ys.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length) 0 := by
      refine liftReE_of_qFree _ rfl ?_ ?_ ?_
      · intro ρ'' _ _; rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        refine ⟨hB0, trivial, trivial, fun j x _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        by_cases h : x.1 = idx
        · change (if decide (x.1 = idx) = true then True else _); simp [h]
        · change (if decide (x.1 = idx) = true then True else True ∧ True ∧ Fits w (_ + 1)); simp only [decide_eq_true_eq, h, ↓reduceIte]
          have hsub : ((sk.take B0).drop (j + 1)).length ≤ B0 := by rw [List.length_drop, List.length_take]; omega
          exact ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right (le_trans (hfl idx _) hsub) 1) hB01⟩
      · intro ρ'' _ _; rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        have h1 := hfl idx (sk.take B0); rw [List.length_take] at h1; exact h1
      · intro ρ'' _ _; rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk⟩, _, idx, _⟩, _⟩⟩⟩
        simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
        have hz0 : ∀ (l acc : List (ℕ × BitVec 256)), Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
            (fun (e : ℕ × BitVec 256) (a : List (ℕ × BitVec 256)) => if decide (e.1 = idx) = true then a else e :: a)
            (fun _ _ => max (0 : ℕ) 0) l acc = 0 := fun l => by
          induction l with | nil => intro _; rfl | cons _ _ ih => intro _; simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, ih]; rfl
        exact le_of_eq (hz0 (sk.take B0) [])
    have hlastE : SessOK w (aEnc ℓ Pt) A Wd P2s (LReE (.fst (.snd (.fst (.var (.succ (.succ .zero))))))) (fun ρ'' l => l = (envHd (envTl (envTl ρ''))).1.2.1) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => trivial) (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl) (fun _ _ _ => le_rfl)
    exact (liftReE_some (liftReE_pair (liftReE_snd (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s .zero))
      (liftReE_pair (liftReE_fst (liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) P2s (.succ (.succ .zero)))))
        (liftReE_pair hlastE hfilt)))).conseq (fun _ h => h)
      (fun ρ'' res _ hres mk rs' hEq => by
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩
        obtain ⟨x, hx, hsome⟩ := hres; have h1 : x = (mk, rs') := Option.some.inj (hsome.symm.trans hEq); subst h1
        exact ⟨le_trans (le_of_eq hx.2.2.1) (le_trans (Nat.le_add_right _ maxForwardJumps) (Nat.le_succ _)), le_trans hx.2.2.2 (Nat.le_add_right _ _)⟩)
      (by omega)
  have hMFJ : Fits w maxForwardJumps := fits64 hw (by norm_num [maxForwardJumps])
  have hMFJ1 : Fits w (maxForwardJumps + 1) := fits64 hw (by norm_num [maxForwardJumps])
  let P1c : Env (lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ' =>
    P1 ρ' ∧ (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧ ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)
  have hcond1 : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => P1 ρ' ∧ True)
      (LReE (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
        (.not (.lt (.nat maxForwardJumps) (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))))))
      (fun ρ' b => b = true → (envHd (envTl ρ')).1.2.1 < (envHd (envTl ρ')).2.2.1 ∧
        ¬ (maxForwardJumps < (envHd (envTl ρ')).2.2.1 - (envHd (envTl ρ')).1.2.1 - 1)) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, hMFJ, ⟨⟨trivial, trivial⟩, fits64 hw (by norm_num)⟩⟩)
      (fun ρ' _ _ hb => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩
        change (decide (last < idx) && !decide (maxForwardJumps < idx - last - 1)) = true at hb
        dsimp only [envHd, envTl]
        simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] using hb)
      (fun _ _ _ => le_rfl)
  have hskipFold : SessOK w (aEnc ℓ Pt) A Wd P1c
      (LReE (.foldrB maxForwardJumps (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
          (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
        (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
        (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
          (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
            (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero)))))))))))
      (fun ρ' st => ∃ m ≤ maxForwardJumps, st.2.1 = (envHd (envTl ρ')).1.2.1 + m ∧ st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + m)
      (maxForwardJumps * (bLitC + bLitM + 2 * bHmac)) := by
    let Inv : Env (lpubT :: [inT, .prod IdKey IdKey]) → ℕ → (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
      fun ρ' j st => st.2.1 = (envHd (envTl ρ')).1.2.1 + j ∧ st.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + j
    have hcnt : SessOK w (aEnc ℓ Pt) A Wd P1c
        (LReE (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))) (fun _ _ => True) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, fits64 hw (by norm_num)⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    have hl : SessOK w (aEnc ℓ Pt) A Wd P1c
        (LReE (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
          (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))) (fun _ xs => ∀ x ∈ xs.take maxForwardJumps, True) 0 :=
      (liftReE_take hcnt (unitsPowExpr_sessOK (I := I) (A := A) (Wd := Wd) (P := P1c) 15 (fits64 hw (by norm_num)))).conseq
        (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
    have hz : SessOK w (aEnc ℓ Pt) A Wd P1c
        (LReE (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero)))))))))
        (fun ρ' st => Inv ρ' 0 st) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, hB0, trivial⟩)
        (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩; change last = last + 0 ∧ (sk.take B0).length ≤ min B0 sk.length + 0; rw [List.length_take]; exact ⟨rfl, le_rfl⟩)
        (fun _ _ _ => le_rfl)
    refine (liftReE_foldrB maxForwardJumps hMFJ hMFJ1 (fun _ _ => True) Inv hl hz (Bf := bLitC + bLitM + 2 * bHmac) fun j hj => ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    let Ps : Env (.unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop :=
      fun ρ4 => P1c (envTl (envTl ρ4)) ∧ True ∧ Inv (envTl (envTl ρ4)) j (envHd (envTl ρ4))
    have hcg := chainGenExpr_sessOK hw (.fst (.var (.succ .zero)))
      ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) Ps (.succ .zero))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hLitC hLitM hHmac
    have hbody : SessOK w (aEnc ℓ Pt) A Wd (fun ρ5 : Env (.prod BV256 BV256 :: .unit :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) => Ps (envTl ρ5) ∧ True)
        (LReE (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
          (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero)))))))))
        (fun ρ5 y => Inv (envTl (envTl (envTl ρ5))) (j + 1) y) 0 :=
      liftReE_of_qFree _ rfl
        (fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          simp only [Ps, Inv, P1c, P1, P0, envHd_cons, envTl_cons] at hP
          have h1Fit := fits64 hw (by norm_num : 1 < 2 ^ 64)
          have hlastFit : Fits w (stLast + 1) :=
            lt_of_le_of_lt (by rw [hP.1.2.2.1]; exact Nat.add_le_add_left (Nat.le_succ_of_le hj) last) hP.1.1.1.1.1
          have hlenFit : Fits w (stSk.length + 1) :=
            lt_of_le_of_lt (by have h1 := Nat.add_le_add_right hP.1.2.2.2 1; rw [Nat.add_assoc] at h1; exact le_trans h1 (Nat.add_le_add (Nat.min_le_left _ _) hj)) hP.1.1.1.1.2.1
          exact ⟨trivial, ⟨trivial, h1Fit, hlastFit⟩, ⟨⟨trivial, h1Fit, hlastFit⟩, trivial⟩, trivial, hlenFit⟩)
        (fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, stLast, stSk⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _⟩, _⟩⟩⟩⟩⟩
          simp only [Ps, Inv, envHd_cons, envTl_cons] at hP
          exact ⟨by show stLast + 1 = last + (j + 1); rw [hP.1.2.2.1, Nat.add_assoc],
            by show stSk.length + 1 ≤ min B0 sk.length + (j + 1); exact Nat.add_le_add_right hP.1.2.2.2 1⟩)
        (fun _ _ _ => le_rfl)
    exact (liftReE_letE (Qb := fun ρ4 y => Inv (envTl (envTl ρ4)) (j + 1) y) hcg hbody).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hnoneFound : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' => P1 ρ' ∧ True)
      (LReE (.ite (.and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
          (.not (.lt (.nat maxForwardJumps) (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)))))
        (.letE (.foldrB maxForwardJumps (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero))))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
              (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
            (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
            (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
              (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1)) (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero))))))))))
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
            (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var (.succ .zero))))))))))
        .none))
      postKey ((maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac)) := by
    let Psk : Env (fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
      P1c (envTl ρ'') ∧ ∃ m ≤ maxForwardJumps,
        (envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1.2.1 + m ∧ (envHd ρ'').2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + m
    have hcgLast := chainGenExpr_sessOK hw (.fst (.var .zero))
      ((liftReE_fst (liftReE_var (I := I) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) Psk .zero)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hLitC hLitM hHmac
    have hpack : SessOK w (aEnc ℓ Pt) A Wd (fun ρ3 : Env (.prod BV256 BV256 :: fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) => Psk (envTl ρ3) ∧ True)
        (LReE (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var (.succ .zero)))))))))
        (fun ρ3 res => postKey (envTl (envTl ρ3)) res) 0 :=
      liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun ρ3 hP _ mk rs' hEq => by
          rcases ρ3 with _ | ⟨⟨ckN, mkN⟩, _ | ⟨⟨_, _, skN⟩, _ | ⟨_, _ | ⟨⟨⟨_, last, sk⟩, _, idx, _⟩, _⟩⟩⟩⟩
          simp only [Psk, P1c, P1, P0, envHd_cons, envTl_cons] at hP ⊢
          change some (mkN, (ckN, (idx, skN))) = some (mk, rs') at hEq
          have hrs : (ckN, (idx, skN)) = rs' := congrArg Prod.snd (Option.some.inj hEq); rw [← hrs]
          obtain ⟨m, hm, _, hskLe⟩ := hP.1.2; have hskip : idx - last - 1 ≤ maxForwardJumps := Nat.le_of_not_lt hP.1.1.2.2
          exact ⟨(Nat.sub_le_iff_le_add.mp (Nat.sub_le_iff_le_add.mp hskip)).trans (by rw [Nat.add_comm, Nat.add_assoc]), le_trans hskLe (Nat.add_le_add_left hm _)⟩)
        (fun _ _ _ => le_rfl)
    have hinnerCG : SessOK w (aEnc ℓ Pt) A Wd Psk
        (LReE (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
          (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
            (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var (.succ .zero))))))))))
        (fun ρ'' res => postKey (envTl ρ'') res) (0 + bLitC + bLitM + 2 * bHmac + 0) :=
      liftReE_letE hcgLast hpack
    have hthen := liftReE_letE (Qb := postKey) hskipFold
      (hinnerCG.conseq (fun _ ⟨h1, m, hm, hlast, hsk⟩ => ⟨h1, m, hm, hlast, hsk⟩) (fun _ _ _ h => h) le_rfl)
    exact (liftReE_ite hcond1 (hthen.conseq (fun _ ⟨h1, h2⟩ => ⟨h1.1, h2 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (liftReE_none_conseq (t := .prod BV256 fsRecvStT) (fun _ _ _ _ h => nomatch h))
      (fun hq _ _ _ => by cases hq) (fun hq _ _ _ => by cases hq)).conseq (fun _ h => h) (fun _ _ _ h => h)
      (by have : maxForwardJumps * (bLitC + bLitM + 2 * bHmac) + (bLitC + bLitM + 2 * bHmac) = (maxForwardJumps + 1) * (bLitC + bLitM + 2 * bHmac) := by ring
          omega)
  have hkeyOpt := liftReE_caseOpt (Qa := fun _ _ => True) hfound (fun _ _ _ _ => trivial)
    hnoneFound (hsomeFound.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
  let P2 : Env (.prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) → Prop := fun ρ'' =>
    P1 (envTl ρ'') ∧ (envHd ρ'').2.2.1 ≤ (envHd (envTl (envTl ρ''))).1.2.1 + maxForwardJumps + 1 ∧
    (envHd ρ'').2.2.2.length ≤ min B0 (envHd (envTl (envTl ρ''))).1.2.2.length + maxForwardJumps
  have hdecArg : SessOK w (aEnc ℓ Pt) A Wd P2
      (LReE (.pair (.fst (.var .zero)) (.pair (.pair (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero)))))) (.fst (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero)))
        (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ a => a.2.2.1.1.length ≤ wLen ∧ optPtBitsLe ptCap a.2.1.1.2.2 ∧ a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8) 0 :=
    liftReE_of_qFree _ rfl (fun _ _ _ => ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun ρ'' hP _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨pub, _ | ⟨⟨_, hdr, _, wsc⟩, _⟩⟩⟩
        simp only [P2, P1, P0, envHd_cons, envTl_cons] at hP
        dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; have hlen := hP.1.2.2
        exact ⟨hP.1.1.2.2.1, hP.1.1.2.2.2, by omega, by omega⟩) (fun _ _ _ => le_rfl)
  have hdecApp := liftReE_appAux (a := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)) (b := .opt PlainT)
    (Paux := fun a _ => a.2.2.1.1.length ≤ wLen ∧ optPtBitsLe ptCap a.2.1.1.2.2 ∧ a.2.1.2.2.1.length ≤ wLen + 8 ∧ optBytesLen a.2.1.2.2.2.2 ≤ wLen + 8)
    (Qaux := fun _ _ _ => True) (aeadDecExpr ℓ Pt C Dh encPt encT lam) _ (.succ (.succ (.succ .zero))) hdecArg
    (aeadDecExpr_fits_sessOK (I := I) (A := A) (Wd := Wd) (pqCap := wLen + 8) (adCap := wLen + 8)
      hw hℓ hWLenFit hIoApp hIoParse hIoBytesEq hIoBytesEq hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat hJoint)
    (fun _ _ _ hx => hx) (fun _ _ _ _ _ _ => trivial)
  let postOut : Env [inT, .prod IdKey IdKey] → Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) → Prop :=
    fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧ rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
      i' ≤ B ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8
  have hretSome : SessOK w (aEnc ℓ Pt) A Wd (fun ρ3 : Env (PlainT :: .prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey]) => P2 (envTl ρ3) ∧ True)
      (LReE (.some (.pair (.snd (.var (.succ .zero))) (.pair (.ite (.lt (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
        (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B)) (.pair (.var (.succ (.succ .zero))) (.var .zero))))))
      (fun ρ3 res => postOut (envTl (envTl (envTl ρ3))) res) 0 :=
    liftReE_of_qFree _ rfl
      (fun ρ3 _ _ => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, idx, _⟩, _⟩⟩⟩⟩
        refine ⟨trivial, ⟨⟨trivial, hB⟩, ?_⟩, trivial, trivial⟩
        by_cases h : idx < B <;> (change (if decide (idx < B) = true then True else Fits w B); simp [h, hB]))
      (fun ρ3 hP _ rs' i' pub m hEq => by
        rcases ρ3 with _ | ⟨m0, _ | ⟨⟨_, rs0⟩, _ | ⟨pub0, _ | ⟨⟨_, _, idx, wsc⟩, _⟩⟩⟩⟩
        change some (rs0, (if decide (idx < B) = true then idx else B, (pub0, m0))) = some (rs', (i', (pub, m))) at hEq
        have hp := Option.some.inj hEq
        have hrs : rs0 = rs' := congrArg Prod.fst hp; have hi : (if decide (idx < B) = true then idx else B) = i' := congrArg (fun z => z.2.1) hp
        have hpub : pub0 = pub := congrArg (fun z => z.2.2.1) hp; subst hrs hpub
        simp only [P2, P1, P0, envHd_cons, envTl_cons] at hP ⊢
        refine ⟨hP.1.2.1, hP.1.2.2, ?_, hP.1.1.2.1⟩
        by_cases h : idx < B
        · simp only [decide_eq_true h, ↓reduceIte] at hi; exact hi ▸ Nat.le_of_lt h
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte] at hi; exact hi ▸ le_rfl)
      (fun _ _ _ => le_rfl)
  let outT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))
  have hdecCase := liftReE_caseOpt (Q := fun (ρ'' : Env (.prod BV256 fsRecvStT :: lpubT :: [inT, .prod IdKey IdKey])) res => postOut (envTl (envTl ρ'')) res)
    (Qa := fun _ _ => True) hdecApp (fun _ _ _ _ => trivial) (liftReE_none_conseq (t := outT) fun _ _ _ _ _ _ h => nomatch h) hretSome
  have hkeyCase := liftReE_caseOpt (Q := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) res => postOut (envTl ρ') res)
    (Qa := fun (ρ' : Env (lpubT :: [inT, .prod IdKey IdKey])) (kr : BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
      kr.2.2.1 ≤ (envHd (envTl ρ')).1.2.1 + maxForwardJumps + 1 ∧ kr.2.2.2.length ≤ min B0 (envHd (envTl ρ')).1.2.2.length + maxForwardJumps)
    hkeyOpt (fun _ kr _ h => h kr.1 kr.2 rfl) (liftReE_none_conseq (t := outT) fun _ _ _ _ _ _ h => nomatch h) hdecCase
  exact (liftReE_caseOpt (Q := postOut)
    (Qa := fun (ρ : Env [inT, .prod IdKey IdKey]) (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8 ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8)
    hlpub (fun _ pub _ h => let h' := h pub rfl; ⟨h'.1, h'.2.1⟩) (liftReE_none_conseq (t := outT) fun _ _ _ _ _ _ h => nomatch h) hkeyCase).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end FsRecv

end Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift
