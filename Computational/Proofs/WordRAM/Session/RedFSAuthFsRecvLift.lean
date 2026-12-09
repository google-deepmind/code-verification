/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signature
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import aeadDecExpr/fsRecvExpr helpers, optPtBitsLe, and SessOK appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift

/-!
# Parametric `liftReE` `SessOK` Certificates for `aeadDecExpr` & `fsRecvExpr` (`RedFSAuthFsRecvLift`)

**Not trusted.** Thin delegates to `Fig8CkaFsRecvLift.{aeadDecExpr_fits,fsRecvExpr_fits}`
certifying `aeadDecExpr` and `fsRecvExpr B0 B` (`CKAOp.fsReceive B`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Env IdKey Iface atomicSessionOps atomicSig fig8HdrT fsRecvStT lctT lpubT
  toLEBytes wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr fsRecvExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (aeadDecExpr_fits fsRecvExpr_fits)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe ptEncTag pureOpSite symTag)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)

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

local notation "LReE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "PSite" o:max => pureOpSite C K Dh encPt encT decT lam o
local notation "STag" o:max => symTag C K Dh encPt encT decT lam I o
local notation "PTag" => ptEncTag C K Dh encPt encT decT lam I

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
        bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint) :=
  aeadDecExpr_fits hw hℓ hWLenFit hIoApp hIoParse hIoPqEq hIoAdEq hBvEq hLit8 hApp0 hParse
    hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc hU8Lit hU8Eq hPkEq hU32Eq hU32OfNat hJoint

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
          bU8Eq + bU8Lit + bPkEq + max (bPkLit + bPkOf) bPtEnc + 2 * bU32Eq + bU32OfNat + bJoint)) :=
  fsRecvExpr_fits hw B0 B hB0 hB01 hB hℓ hWLenFit hIoApp hIoParse hIoBytesEq hLitC hLitM hHmac
    hBvEq hLit8 hApp0 hParse hU32Lit hDerive hU64Le hAppTag hPkLit hPkOf hPtEnc hU8Lit hU8Eq
    hPkEq hU32Eq hU32OfNat hJoint

end FsRecv

end Computational.Proofs.WordRAM.Session.RedFSAuthFsRecvLift
