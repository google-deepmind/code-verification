/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift  -- proof-setup: allow-public-import fsRecvExpr_fits and fsRecvExpr appear in exported SessOK signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import fsSendExpr_fits, optPtBitsLe, and pureOpSite appear in exported SessOK signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimAnsOk, PrimQueryBnd, FitsBytesHead appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.LiftReC

/-!
# Shared `fsSendExpr` / `fsRecvExpr` & `PureOpBnds` `SessOK` Lifting Engine (`AutoSessFig8FsDynFsOps`)

**Not trusted.** Reusable shard-internal engine providing:
- `PureOpBnds` & `pureOpBnds_of_le`: uniform pure-op dynamic cost bounds on `1377 * cost + 1377 * compSz`.
- `fsSendExpr_fits_of_prim` & `fsSendExpr_fits_of_head`: 1-shot polymorphic `SessOK` for `fsSendExpr`.
- `fsRecvExpr_fits_of_prim` & `fsRecvExpr_fits_of_head`: 1-shot polymorphic `SessOK` for `fsRecvExpr`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp Env IdKey Iface Ops PlainT Ty atomicPureOps atomicSessionOps
  atomicSig fig8HdrT fsRecvStT fsSendStT lctT lpubT signalParsedT toLEBytes)

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps

open Computational.Proofs.ReductionDsl.Fig8Atomic (fsRecvExpr fsSendExpr toLEBytes8_length)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (fsRecvExpr_fits)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits fsSendExpr_fits
  optPtBitsLe pureOpSite symTag)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  fitsBytesHead_bytes fits_const_le fits_mono)

private theorem fitsBytesHead_io_le {w ℓ byteCap k : ℕ} (hH : FitsBytesHead w ℓ byteCap)
    (hk : k ≤ byteCap + 2 * (ℓ / 32) + 256) : Fits w (opFitsK * w * k) :=
  fits_mono (Nat.mul_le_mul_left (16 * w) hk) hH

local macro "fs_pure_io_omega" : tactic => `(tactic|
  (dsimp only [atomicPureOps, compSz, Ops.ioW, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
    List.length_cons, List.length_nil];
   (try simp only [PNat.val_ofNat, List.length_replicate]); omega))

private theorem add_div_le_div_add {a b c : ℕ} (hc : 0 < c) : a / c + b / c ≤ (a + b) / c := by
  rw [Nat.le_div_iff_mul_le hc, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

private theorem bits_div256_le {m cap : ℕ} (hm : m ≤ cap) :
    ReductionDsl.bits m / 256 ≤ cap / 256 + 1 := by
  have hb : ReductionDsl.bits m ≤ cap + 1 :=
    Nat.add_le_add_right ((Nat.log_le_self 2 m).trans hm) 1
  have := Nat.div_le_div_right (c := 256) hb; omega

private theorem vecU8_dummyKey_bytes_len : (vecU8 dummyKey.bytes).length = 32 := by simp [vecU8]

/-- Uniform pure-op work bounds used by `fsSendExpr_fits` and `fsRecvExpr_fits`. -/
structure PureOpBnds (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (f : (p : AtomicPureOp) → (AtomicPureOp.dom ℓ Pt p).denote → ℕ) : Prop where
  pbytes32 : ∀ bs : List UInt8, bs.length = 32 → f (.pbytesLit 32 bs) () ≤ 95000
  pkOf32 : ∀ bs : List UInt8, bs.length = 32 → f .pkOfPbytes bs ≤ 60000
  litC : f (.bytesLit 1 [chainKeySeed]) () ≤ 8000
  litM : f (.bytesLit 1 [messageKeySeed]) () ≤ 8000
  u32Lit0 : f (.u32Lit 0#32) () ≤ 5000
  u8LitVer : f (.u8Lit currentVersion) () ≤ 5000
  u32OfNat : ∀ n : ℕ, ReductionDsl.bits n ≤ w → w ≤ 192 → f .u32OfNat n ≤ 10000
  bLen : ∀ (rawCap : ℕ) (raw : List (BitVec 8)), raw.length ≤ rawCap →
    f (.bytesLen 32) raw ≤ 1377 * (rawCap / 32 + rawCap / 256) + 20000
  bTake : ∀ (rawCap m : ℕ) (raw : List (BitVec 8)), m ≤ rawCap → raw.length ≤ rawCap →
    f (.bytesTake 32) (m, raw) ≤ 1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000
  bDrop : ∀ (rawCap m : ℕ) (raw : List (BitVec 8)), m = raw.length - 8 → raw.length ≤ rawCap →
    f (.bytesDrop 32) (m, raw) ≤ 1377 * (rawCap / 32 + rawCap / 256) + 60000
  bTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 → f (.bytesTakeK 32 8) bs ≤ 62000
  toU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 → f .bytesToU64Le bs ≤ 17000
  bvEq : ∀ p, f .bv256Eq p ≤ 10000
  lit8 : f (.bytesLit 8 (List.replicate 8 0#8)) () ≤ 28000
  app0 : ∀ (wLen : ℕ) (ser : List (BitVec 8)), ser.length ≤ wLen →
    f .bytesAppend8 (ser, List.replicate 8 0#8) ≤ 1377 * (2 * (wLen / 32)) + 16000
  parse : ∀ (wLen : ℕ) (ser : List (BitVec 8)), ser.length ≤ wLen →
    f .signalMsgParse (ser ++ List.replicate 8 0#8) ≤ 1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000
  u64Le : ∀ tag, f .u64LeBytes tag ≤ 16000
  appTag : ∀ (wLen : ℕ) (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen →
    f .bytesAppend8 (ser, toLEBytes 8 tag) ≤ 1377 * (2 * (wLen / 32)) + 16000
  u8Eq : ∀ p, f .u8Eq p ≤ 8000
  pkEq : ∀ p, f .pkEq p ≤ 12000
  u32Eq : ∀ p, f .u32Eq p ≤ 8000
  bytesEq : ∀ a b : List (BitVec 8), 0 < w →
    f (.bytesEq 32 32) (a, b) ≤ 1377 * 65 + 1377 * (a.length / w)

theorem pureOpBnds_of_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (f : (p : AtomicPureOp) → (AtomicPureOp.dom ℓ Pt p).denote → ℕ)
    (hf : ∀ p x, f p x ≤ 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x) :
    PureOpBnds ℓ w Pt f where
  pbytes32 bs hbs := (hf (.pbytesLit 32 bs) ()).trans (by
    have hc : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 bs) = 64 := by
      dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat, hbs]
    have hs : compSz ℓ Pt w (.pbytesLit 32 bs) () = 3 := by
      change 1 + ((bs.length + 31) / 32 + 1) = 3; rw [hbs]
    rw [hc, hs]; omega)
  pkOf32 bs hbs := (hf .pkOfPbytes bs).trans (by
    have hs : compSz ℓ Pt w .pkOfPbytes bs = 4 := by
      change ((bs.length + 31) / 32 + 1) + 2 = 4; rw [hbs]
    rw [show (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 from rfl, hs]; omega)
  litC := (hf (.bytesLit 1 [chainKeySeed]) ()).trans (by fs_pure_io_omega)
  litM := (hf (.bytesLit 1 [messageKeySeed]) ()).trans (by fs_pure_io_omega)
  u32Lit0 := (hf (.u32Lit 0#32) ()).trans (by fs_pure_io_omega)
  u8LitVer := (hf (.u8Lit currentVersion) ()).trans (by fs_pure_io_omega)
  u32OfNat n hb hw192 := (hf .u32OfNat n).trans (by
    have hdiv : ReductionDsl.bits n / 256 = 0 := by omega
    rw [show (atomicPureOps ℓ Pt).cost .u32OfNat = 1 from rfl,
      show compSz ℓ Pt w .u32OfNat n = ReductionDsl.bits n / 256 + 2 from rfl, hdiv]; omega)
  bLen rawCap raw hraw := (hf (.bytesLen 32) raw).trans (by
    have := bits_div256_le hraw
    rw [show (atomicPureOps ℓ Pt).cost (.bytesLen 32) = 8 from rfl,
      show compSz ℓ Pt w (.bytesLen 32) raw = ((raw.length + 31) / 32 + 1) + (ReductionDsl.bits raw.length / 256 + 1) from rfl]; omega)
  bTake rawCap m raw hm hraw := (hf (.bytesTake 32) (m, raw)).trans (by
    have := (List.length_take_le' m raw).trans hraw; have := bits_div256_le hm
    rw [show (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 from rfl,
      show compSz ℓ Pt w (.bytesTake 32) (m, raw) = (1 + (ReductionDsl.bits m / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.take m).length + 31) / 32 + 1) from rfl]; omega)
  bDrop rawCap m raw hmEq hraw := (hf (.bytesDrop 32) (m, raw)).trans (by
    have : (raw.drop m).length ≤ 8 := by rw [List.length_drop, hmEq]; omega
    have := bits_div256_le (show m ≤ rawCap by omega)
    rw [show (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 from rfl,
      show compSz ℓ Pt w (.bytesDrop 32) (m, raw) = (1 + (ReductionDsl.bits m / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.drop m).length + 31) / 32 + 1) from rfl]; omega)
  bTakeK bs _ := (hf (.bytesTakeK 32 8) bs).trans (by
    have := List.length_take_le 8 bs
    rw [show (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 from rfl,
      show compSz ℓ Pt w (.bytesTakeK 32 8) bs = ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) from rfl]; omega)
  toU64 bs hbs := (hf .bytesToU64Le bs).trans (by
    rw [show (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 from rfl,
      show compSz ℓ Pt w .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 from rfl]; omega)
  bvEq p := (hf .bv256Eq p).trans (by fs_pure_io_omega)
  lit8 := (hf (.bytesLit 8 (List.replicate 8 0#8)) ()).trans (by fs_pure_io_omega)
  app0 wLen ser hser := (hf .bytesAppend8 (ser, List.replicate 8 0#8)).trans (by
    have htk : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
    rw [show (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 from rfl,
      show compSz ℓ Pt w .bytesAppend8 (ser, List.replicate 8 0#8) = (1 + ((ser.length + 31) / 32 + 1) + (((List.replicate 8 (0#8 : BitVec 8)).length + 31) / 32 + 1)) + (((ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8).length + 31) / 32 + 1) from rfl,
      htk, List.length_append, List.length_replicate]; omega)
  parse wLen ser hser := (hf .signalMsgParse (ser ++ List.replicate 8 0#8)).trans (by
    let body := ser ++ List.replicate 8 0#8
    have hbl : body.length ≤ wLen + 8 := by
      dsimp only [body]; rw [List.length_append, List.length_replicate]; omega
    have hioLe : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (wLen / 32) + 25 := by
      change ((body.length + 31) / 32 + 1) + ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ _
      generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
      cases parsed with
      | none => change _ + 1 ≤ _; omega
      | some v' =>
          rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
          have hs := signalMsgParse_eval_sum_le ℓ Pt body hpm
          have hdiv1 : ct.length / 32 + pq.length / 32 ≤ (ct.length + pq.length) / 32 := add_div_le_div_add (by decide)
          cases ad? with
          | none =>
              have hdiv2 : (ct.length + pq.length) / 32 ≤ (wLen + 8) / 32 := Nat.div_le_div_right (by dsimp only [optBytesLen] at hs; omega)
              change _ + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + 1)))) ≤ _; omega
          | some a =>
              have hdiv2 : (ct.length + pq.length) / 32 + a.length / 32 ≤ (ct.length + pq.length + a.length) / 32 := add_div_le_div_add (by decide)
              have hdiv3 : (ct.length + pq.length + a.length) / 32 ≤ (wLen + 8) / 32 := Nat.div_le_div_right (by dsimp only [optBytesLen] at hs; omega)
              change _ + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1)))))) ≤ _; omega
    rw [show (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 from rfl,
      show compSz ℓ Pt w .signalMsgParse body = (atomicPureOps ℓ Pt).ioW .signalMsgParse body from rfl]; omega)
  u64Le tag := (hf .u64LeBytes tag).trans (by
    rw [show (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 from rfl,
      show compSz ℓ Pt w .u64LeBytes tag = 1 + (((toLEBytes 8 tag).length + 31) / 32 + 1) from rfl,
      toLEBytes8_length tag]; omega)
  appTag wLen ser tag hser := (hf .bytesAppend8 (ser, toLEBytes 8 tag)).trans (by
    have hl := toLEBytes8_length tag
    have htk : (toLEBytes 8 tag).take 8 = toLEBytes 8 tag := List.take_of_length_le (le_of_eq hl)
    rw [show (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 from rfl,
      show compSz ℓ Pt w .bytesAppend8 (ser, toLEBytes 8 tag) = (1 + ((ser.length + 31) / 32 + 1) + (((toLEBytes 8 tag).length + 31) / 32 + 1)) + (((ser ++ (toLEBytes 8 tag).take 8).length + 31) / 32 + 1) from rfl,
      htk, List.length_append, hl]; omega)
  u8Eq p := (hf .u8Eq p).trans (by fs_pure_io_omega)
  pkEq p := (hf .pkEq p).trans (by fs_pure_io_omega)
  u32Eq p := (hf .u32Eq p).trans (by fs_pure_io_omega)
  bytesEq a b _ := (hf (.bytesEq 32 32) (a, b)).trans (by
    have hc : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := by
      dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat]
    have hd : min a.length b.length / w ≤ a.length / w := Nat.div_le_div_right (Nat.min_le_left _ _)
    rw [hc, show compSz ℓ Pt w (.bytesEq 32 32) (a, b) = min a.length b.length / w + 1 from rfl]; omega)

private theorem fsSend_budget_le (qHmac1 qDerive qAesEnc qPtEnc qSigEncSlope qSigEncBase rawCap pqB addrB BfsSend : ℕ)
    (h : (2 * qHmac1 + 16000) + (qDerive + qAesEnc + max 155000 qPtEnc + 20000 +
      (qSigEncSlope * (rawCap + pqB + addrB) + qSigEncBase) +
      1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend) :
    8000 + 8000 + 2 * qHmac1 + (5000 + qDerive + qAesEnc + 5000 + max (95000 + 60000) qPtEnc + 10000 +
      (qSigEncSlope * (rawCap + pqB + addrB) + qSigEncBase) + (1377 * (rawCap / 32 + rawCap / 256) + 20000) +
      (1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000) + (1377 * (rawCap / 32 + rawCap / 256) + 20000) +
      (1377 * (rawCap / 32 + rawCap / 256) + 60000) + 62000 + 17000) ≤ BfsSend := by
  have : 95000 + 60000 = 155000 := rfl; rw [this]; linarith

private theorem fsRecv_joint_arith {w wLen ser8Len ctLen pqLen adLen qMacSlope qMacBase qAesDecSlope qAesDecBase vMac vPq vAd vDec : ℕ}
    (hw0 : 0 < w) (hwlen8 : ser8Len ≤ wLen + 8) (hsum : ctLen + pqLen + adLen ≤ wLen + 8)
    (hmac : vMac ≤ qMacSlope * (ser8Len + adLen) + qMacBase) (hpq : vPq ≤ 1377 * 65 + 1377 * (pqLen / w))
    (had : vAd ≤ 1377 * 65 + 1377 * (adLen / w)) (hdec : vDec ≤ qAesDecSlope * ctLen + qAesDecBase) :
    vMac + vPq + vAd + vDec ≤
      1377 * ((wLen + 8) / w) + (qMacSlope + max qMacSlope qAesDecSlope) * (wLen + 8) +
        qMacBase + qAesDecBase + 200000 := by
  have hdiv : pqLen / w + adLen / w ≤ (wLen + 8) / w :=
    (add_div_le_div_add hw0).trans (Nat.div_le_div_right (by omega))
  have hml : qMacSlope * ser8Len ≤ qMacSlope * (wLen + 8) := Nat.mul_le_mul_left _ hwlen8
  have hm2 : qMacSlope * adLen + qAesDecSlope * ctLen ≤ max qMacSlope qAesDecSlope * (wLen + 8) := by
    have h1 : qMacSlope * adLen ≤ max qMacSlope qAesDecSlope * adLen := Nat.mul_le_mul_right _ (le_max_left _ _)
    have h2 : qAesDecSlope * ctLen ≤ max qMacSlope qAesDecSlope * ctLen := Nat.mul_le_mul_right _ (le_max_right _ _)
    have h3 : max qMacSlope qAesDecSlope * (adLen + ctLen) ≤ max qMacSlope qAesDecSlope * (wLen + 8) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at h3; omega
  rw [Nat.mul_add] at hmac; rw [Nat.add_mul]; nlinarith

private theorem fsRecv_budget_le (ℓ wLen qHmac1 qDerive qPtEnc bJoint BfsRecv : ℕ)
    (h : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qHmac1 + 16000) + qDerive + max 155000 qPtEnc + bJoint ≤ BfsRecv) :
    (28000 + (1377 * (2 * (wLen / 32)) + 16000) + (1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000)) +
      (maxForwardJumps + 1) * (8000 + 8000 + 2 * qHmac1) +
      (10000 + 28000 + (1377 * (2 * (wLen / 32)) + 16000) + (1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000) +
        5000 + qDerive + 16000 + (1377 * (2 * (wLen / 32)) + 16000) + 8000 + 5000 + 12000 +
        max (95000 + 60000) qPtEnc + 2 * 8000 + 10000 + bJoint) ≤ BfsRecv := by
  have h1 : maxForwardJumps = 25000 := rfl; have h2 : 95000 + 60000 = 155000 := rfl; rw [h1, h2]; linarith

section PrimLift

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

attribute [local irreducible] fsSendExpr fsRecvExpr

set_option maxRecDepth 1024 in
/-- Polymorphic `fsSendExpr` `SessOK` from `PrimAnsOk` + `PrimQueryBnd` and explicit `Fits` bounds. -/
theorem fsSendExpr_fits_of_prim (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (rawCap pqB addrB BfsSend : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam I hw0 A rawCap rawCap)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (hRawFits : Fits w (9 * rawCap + 1))
    (hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) + ((rawCap + 31) / 32 + 1) + 4)))
    (hbFsSend : (2 * qb.qHmac1 + 16000) + (qb.qDerive + qb.qAesEnc + max 155000 qb.qPtEnc + 20000 +
      (qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase) +
      1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
        pub.2.1.length ≤ pqB ∧ optBytesLen pub.2.2.2 ≤ addrB)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      BfsSend := by
  have hp := pureOpBnds_of_le (w := w) (fun p x => Wd.f (pureOpSite C K Dh encPt encT decT lam p) x) qb.ok_pure
  exact (fsSendExpr_fits (I := I) (hw0 := hw0) (A := A) (Wd := Wd) hw64
    (ptCap := 512) (pqCap := pqB) (adCap := addrB) (ctCap := rawCap) (rawCap := rawCap)
    hRawFits hRawFits hIoBytes
    (bLitC := 8000) (bLitM := 8000) (bHmac := qb.qHmac1) (bU32Lit := 5000)
    (bDerive := qb.qDerive) (bAesEnc := qb.qAesEnc) (bPkLit := 95000) (bPkOf := 60000)
    (bPtEnc := qb.qPtEnc) (bU8Lit := 5000) (bU32OfNat := 10000)
    (bSigEnc := qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase)
    (bBLen := 1377 * (rawCap / 32 + rawCap / 256) + 20000)
    (bBTake := 1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000)
    (bBDrop := 1377 * (rawCap / 32 + rawCap / 256) + 60000)
    (bBTakeK := 62000) (bToU64 := 17000)
    hp.litC hp.litM (fun k s hs => qb.ok_hmac1 k s (le_of_eq hs)) hp.u32Lit0 qb.ok_derive qb.ok_aesEnc pa.aesEnc_len
    (hp.pbytes32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len) (hp.pkOf32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len)
    (fun p _ => qb.ok_ptEnc p) hp.u8LitVer (fun n hn => hp.u32OfNat n (bits_le_of_fits hw0 hn) hw192)
    (fun hdr ct pq ad? idS idR mk hct hpq had => by
      have hadEq : Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen ad? = optBytesLen ad? := by cases ad? <;> rfl
      refine (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans ?_; rw [hadEq]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _)
    pa.sigEnc_len (hp.bLen rawCap) (hp.bTake rawCap) (hp.bDrop rawCap) hp.bTakeK hp.toU64).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (fsSend_budget_le _ _ _ _ _ _ _ _ _ _ hbFsSend)

/-- Corollary of `fsSendExpr_fits_of_prim` deriving `hRawFits` and `hIoBytes` from `FitsBytesHead`. -/
theorem fsSendExpr_fits_of_head (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (rawCap pqB addrB BfsSend : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam I hw0 A rawCap rawCap)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (hHeadSend : FitsBytesHead w ℓ (max (rawCap + pqB + addrB) rawCap))
    (hbFsSend : (2 * qb.qHmac1 + 16000) + (qb.qDerive + qb.qAesEnc + max 155000 qb.qPtEnc + 20000 +
      (qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase) +
      1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
        pub.2.1.length ≤ pqB ∧ optBytesLen pub.2.2.2 ≤ addrB)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ rawCap ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      BfsSend := by
  have hRawHead : FitsBytesHead w ℓ rawCap :=
    fits_mono (Nat.mul_le_mul_left (16 * w) (Nat.add_le_add_right (Nat.add_le_add_right (le_max_right _ _) _) _)) hHeadSend
  have hRawFits : Fits w (9 * rawCap + 1) := fitsBytesHead_bytes hw64 hRawHead (Nat.le_add_right _ _)
  have hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) + ((rawCap + 31) / 32 + 1) + 4)) :=
    fitsBytesHead_io_le hRawHead (by clear pa qb hHeadSend hRawHead hRawFits hbFsSend; omega)
  exact fsSendExpr_fits_of_prim hw64 hw192 rawCap pqB addrB BfsSend pa qb hRawFits hIoBytes hbFsSend

set_option maxRecDepth 1024 in
/-- Polymorphic `fsRecvExpr` `SessOK` from `PrimQueryBnd` and explicit `Fits` bounds. -/
theorem fsRecvExpr_fits_of_prim (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (B0 B wLen BfsRecv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (hB0 : Fits w B0) (hB01 : Fits w (B0 + 1)) (hB : Fits w B)
    (hℓFit : Fits w (8 * ℓ)) (hWLenFit : Fits w (9 * (wLen + 8) + 1))
    (hIoApp : Fits w (opFitsK * w * (2 * ((wLen + 8 + 31) / 32 + 1) + 8)))
    (hIoParse : Fits w (opFitsK * w * (4 * ((wLen + 8 + 31) / 32 + 1) + 20)))
    (hIoBytesEq : Fits w (opFitsK * w * (1 + ((wLen + 8 + 31) / 32 + 1) + ((wLen + 8 + 31) / 32 + 1) + 1 + 1)))
    (hbFsRecv : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qb.qHmac1 + 16000) + qb.qDerive + max 155000 qb.qPtEnc +
      (1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
        qb.qMacBase + qb.qAesDecBase + 200000) ≤ BfsRecv) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe 512 hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      BfsRecv := by
  have hp := pureOpBnds_of_le (w := w) (fun p x => Wd.f (pureOpSite C K Dh encPt encT decT lam p) x) qb.ok_pure
  let bJoint := 1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
    qb.qMacBase + qb.qAesDecBase + 200000
  exact (fsRecvExpr_fits (I := I) (hw0 := hw0) (A := A) (Wd := Wd) hw64 B0 B hB0 hB01 hB
    (ptCap := 512) (wLen := wLen) hℓFit hWLenFit hIoApp hIoParse hIoBytesEq
    (bLitC := 8000) (bLitM := 8000) (bHmac := qb.qHmac1) (bBvEq := 10000) (bLit8 := 28000)
    (bApp0 := 1377 * (2 * (wLen / 32)) + 16000) (bParse := 1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000)
    (bU32Lit := 5000) (bDerive := qb.qDerive) (bU64Le := 16000) (bAppTag := 1377 * (2 * (wLen / 32)) + 16000)
    (bPkLit := 95000) (bPkOf := 60000) (bPtEnc := qb.qPtEnc) (bU8Lit := 5000) (bU8Eq := 8000)
    (bPkEq := 12000) (bU32Eq := 8000) (bU32OfNat := 10000) (bJoint := bJoint)
    hp.litC hp.litM (fun k s hs => qb.ok_hmac1 k s (le_of_eq hs)) hp.bvEq hp.lit8 (hp.app0 wLen) (hp.parse wLen)
    hp.u32Lit0 qb.ok_derive hp.u64Le (hp.appTag wLen) (hp.pbytes32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len)
    (hp.pkOf32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len) (fun p _ => qb.ok_ptEnc p)
    hp.u8LitVer hp.u8Eq hp.pkEq hp.u32Eq (fun n hn => hp.u32OfNat n (bits_le_of_fits hw0 hn) hw192)
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum _ _ => by
      have hwlen8 : (ser ++ toLEBytes 8 tag).length ≤ wLen + 8 := by
        rw [List.length_append, toLEBytes8_length]; exact Nat.add_le_add_right hser 8
      have hmac : Wd.q (symTag C K Dh encPt encT decT lam I .signalMsgVerifyMac) (ser ++ toLEBytes 8 tag, adP?, idS, idR, macKey) ≤
          qb.qMacSlope * ((ser ++ toLEBytes 8 tag).length + optBytesLen adP?) + qb.qMacBase := by
        have h0 := qb.ok_mac (ser ++ toLEBytes 8 tag) adP? idS idR macKey
        have : Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen adP? = optBytesLen adP? := by cases adP? <;> rfl
        rwa [this] at h0
      have had : (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
            Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) ≤
          1377 * 65 + 1377 * (optBytesLen adP? / w) := by
        cases adP? with
        | none => exact Nat.zero_le _
        | some a => cases adPub? with | none => exact Nat.zero_le _ | some b => exact hp.bytesEq a b hw0
      exact fsRecv_joint_arith hw0 hwlen8 (hsum.trans (Nat.add_le_add_right hser 8))
        hmac (hp.bytesEq pqP pqPub hw0) had (qb.ok_aesDec encKey iv ct))).conseq
    (fun _ h => h) (fun _ _ _ hy => hy) (fsRecv_budget_le ℓ wLen qb.qHmac1 qb.qDerive qb.qPtEnc bJoint BfsRecv hbFsRecv)

/-- Corollary of `fsRecvExpr_fits_of_prim` deriving `Fits` bounds from `FitsBytesHead w ℓ (2 * wLen + 80)`. -/
theorem fsRecvExpr_fits_of_head (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (B0 B wLen BfsRecv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadRecv : FitsBytesHead w ℓ (2 * wLen + 80))
    (hbFsRecv : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qb.qHmac1 + 16000) + qb.qDerive + max 155000 qb.qPtEnc +
      (1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) +
        qb.qMacBase + qb.qAesDecBase + 200000) ≤ BfsRecv) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe 512 hdr.2)
      (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      BfsRecv := by
  have hB00 : Fits w B0 := fits_mono (Nat.le_add_right B0 maxForwardJumps) hB0
  have hB01 : Fits w (B0 + 1) := fits_mono (Nat.add_le_add_left (by decide : 1 ≤ maxForwardJumps) B0) hB0
  have hℓFit : Fits w (8 * ℓ) := fits_const_le hw64 (show 8 * ℓ < 2 ^ 64 by clear qb hHeadRecv hbFsRecv hB0 hB hB00 hB01; omega)
  have hWLenHead : FitsBytesHead w ℓ (wLen + 8) :=
    fits_mono (Nat.mul_le_mul_left (16 * w) (Nat.add_le_add_right (Nat.add_le_add_right (by omega) _) _)) hHeadRecv
  exact fsRecvExpr_fits_of_prim hw64 hw192 B0 B wLen BfsRecv qb hB00 hB01 hB hℓFit
    (fitsBytesHead_bytes hw64 hWLenHead (Nat.le_add_right _ _))
    (fitsBytesHead_io_le hHeadRecv (by clear qb hHeadRecv hbFsRecv hB0 hB hB00 hB01 hℓFit hWLenHead; omega))
    (fitsBytesHead_io_le hHeadRecv (by clear qb hHeadRecv hbFsRecv hB0 hB hB00 hB01 hℓFit hWLenHead; omega))
    (fitsBytesHead_io_le hHeadRecv (by clear qb hHeadRecv hbFsRecv hB0 hB hB00 hB01 hℓFit hWLenHead; omega))
    hbFsRecv

end PrimLift

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
