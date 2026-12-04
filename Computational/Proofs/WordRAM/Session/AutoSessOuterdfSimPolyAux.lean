/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit  -- proof-setup: allow-public-import initV1BraidStAtomicE appears in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub  -- proof-setup: allow-public-import boolOrE and boolEqE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import toWireAtomicE, lctSaltEqAtomicE, lctSaltEqOfLctAtomicE appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept  -- proof-setup: allow-public-import defaultMcAtomicE appears in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase  -- proof-setup: allow-public-import PolyPrimQuerySuite and shared SessOK combinators
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Target-Polymorphic Pure Byte, List, Wire, & SPQR-Init `SessOK` Helpers (`AutoSessOuterdfSimPolyAux`)

**Not trusted.** Shared target-polymorphic `{ιW} {W} {I}` pure/list/wire/byte/init `SessOK`
certificates consumed by both `#51` (`simFig8`) and `#52` (`simDeliverForge`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoVerification.E2E (Bytes toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits natToBits)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp B BV128 BV256 BV512 Comp Env Expr
  IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8 Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  bits fig8CtT lctT lpubT recvResultDec recvResultT spqrStatePartsT wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initV1BraidStAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE boolOrE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (lctSaltEqAtomicE
  lctSaltEqOfLctAtomicE toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (optBytesLitE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eval_sOpPure idKeyAtomLitE
  liftFig8Expr listGetDConstE listSetAtConstE pkLitE runFig8WithIds sOpPure takeListE unconsB)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (pkLitExpr toLEBytes8_length)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite exprWork_of_noOpE exprWork_pureOp_step liftFig8Expr_eq_inlOpsE liftSessReE_and_sessOK liftSessReE_ite_u_sessOK liftSessReE_liftFig8Expr_eq liftSessReE_not_sessOK liftSessReE_pureOp_sessOK liftSessReE_spqrOp_poly_sessOK noGrow_sessOK noOpE qFree_of_noOpE noOp_fits_sessOK pure_mem_gsupp_poly sat_bv256 sat_bytes32_of_len_le sat_bytes_of_len_le sat_idKey sat_pk sat_plain sat_u32 sat_u64 sessOK_poly_pure sessOK_poly_pureB fits_opFitsK sOpPure_small_poly_sessOK sOpPure_unit_poly_sessOK sokWB wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_bv256 valFitsW_bytes_of_le
  valFitsW_pk valFitsW_plain valFitsW_u32 valFitsW_u64)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (idKey_valFitsW pbytes32_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest honestBytesShp
  honestFig8CtShp outerPrimCap primAnsShp spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK liftSessReE_some_sessOK optBytesLitE_ok pureOp_siteD1600_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section PureAuxHelpers


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

theorem pkLitE_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} (pk : PublicKey) (ρ : Env Γ) :
    exprFitsW w (sEnc)
        (pkLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) pk) ρ ∧
      SatE PK (2, 256)
        ((pkLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) pk).eval ρ) ∧
      exprWork (WD16 (by omega) qc).f
        (pkLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) pk) ρ ≤ 2 ^ 18 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hvlen : (toU8 pk.bytes.toList).length = 32 := by simp [toU8, pk.bytes.toList_length]
  have hio1 : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (toU8 pk.bytes.toList)) () = 3 := by
    change 1 + (((toU8 pk.bytes.toList).length + 31) / 32 + 1) = 3; rw [hvlen]
  have hio2 : (atomicPureOps ℓ Pt).ioW .pkOfPbytes (toU8 pk.bytes.toList) = 4 := by
    change ((toU8 pk.bytes.toList).length + 31) / 32 + 1 + 2 = 4; rw [hvlen]
  have hm1 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (toU8 pk.bytes.toList)) () + 1) < 2 ^ w := by
    rw [hio1]; dsimp only [opFitsK]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 hw192))
      (lt_of_lt_of_le (by norm_num) h2pow)
  have hm2 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .pkOfPbytes (toU8 pk.bytes.toList) + 1) < 2 ^ w := by
    rw [hio2]; dsimp only [opFitsK]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192))
      (lt_of_lt_of_le (by norm_num) h2pow)
  have hv2 : ValFitsW w (sEnc) PK (AtomicPureOp.eval ℓ Pt .pkOfPbytes (toU8 pk.bytes.toList)) := by
    change (BitCodec.encode _).length < 2 ^ w; rw [pk_len]
    exact lt_of_lt_of_le (by norm_num) h2pow
  refine ⟨⟨⟨trivial, pbytes32_valFitsW hw64 _ hvlen, hm1⟩, hv2, hm2⟩,
    ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩, ?_⟩
  dsimp only [pkLitE]
  have h1 := exprWork_pureOp_step hw64 qc .pkOfPbytes (sOpPure (.pbytesLit 32 (toU8 pk.bytes.toList)) .unit) ρ
  have h2 := exprWork_pureOp_step hw64 qc (.pbytesLit 32 (toU8 pk.bytes.toList)) .unit ρ
  have hw0_u : exprWork (WD16 (by omega) qc).f (Expr.unit : Expr (aSessOps) Γ .unit) ρ = 0 := rfl
  have hc1 : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 (toU8 pk.bytes.toList)) = 64 := by
    change 32 + (toU8 pk.bytes.toList).length = 64; rw [hvlen]
  have hc2 : (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 := rfl
  have hev : (sOpPure (.pbytesLit 32 (toU8 pk.bytes.toList)) (Expr.unit : Expr (aSessOps) Γ .unit)).eval ρ =
      toU8 pk.bytes.toList := rfl
  rw [hev, hc2, hio2] at h1
  rw [hw0_u, hc1, hio1] at h2
  exact (h1.trans (Nat.add_le_add_right h2 _)).trans (by norm_num)

/-- `SessOK` certificate for `pkLitE pk` (`≤ 2 ^ 18`, returning `Sat PK (2, 256)`). -/
theorem pkLitE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} (pk : PublicKey) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (pkLitE pk))
      (fun _ y => SatE PK (2, 256) y) (2 ^ 18) := by
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  exact SessOK.ret A (WD16 (by omega) qc) (fun ρ _ _ => (pkLitE_ok hw64 hw192 qc pk ρ).1)
    (fun ρ _ _ => (pkLitE_ok hw64 hw192 qc pk ρ).2.1) (fun ρ _ _ => (pkLitE_ok hw64 hw192 qc pk ρ).2.2)

/-- `SessOK` certificate for `idKeyAtomLitE ik` (`≤ 2 ^ 18`, returning `Sat IdKey (2, 256)`). -/
theorem idKeyAtomLitE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (sBaseI) (sReFn (by omega))))
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} (ik : IdentityKey) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (idKeyAtomLitE ik))
      (fun _ y => SatE IdKey (2, 256) y) (2 ^ 18) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hvlen : (toU8 ik.publicKey.bytes.toList).length = 32 := by simp [toU8, ik.publicKey.bytes.toList_length]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
  · have hio1 : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) () = 3 := by
      change 1 + (((toU8 ik.publicKey.bytes.toList).length + 31) / 32 + 1) = 3
      rw [hvlen]
    have hio2 : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (toU8 ik.publicKey.bytes.toList) = 4 := by
      change ((toU8 ik.publicKey.bytes.toList).length + 31) / 32 + 1 + 2 = 4
      rw [hvlen]
    have hm1 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW
        (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) () + 1) < 2 ^ w := by
      rw [hio1]; dsimp only [opFitsK]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 hw192))
        (lt_of_lt_of_le (by norm_num) h2pow)
    have hm2 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .idKeyOfPbytes
        (toU8 ik.publicKey.bytes.toList) + 1) < 2 ^ w := by
      rw [hio2]; dsimp only [opFitsK]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192))
        (lt_of_lt_of_le (by norm_num) h2pow)
    exact ⟨⟨trivial, pbytes32_valFitsW hw64 _ hvlen, hm1⟩, idKey_valFitsW hw64 _, hm2⟩
  · exact ⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [encode_identityKey_len]⟩
  · dsimp only [idKeyAtomLitE]
    have h1 := exprWork_pureOp_step hw64 qc .idKeyOfPbytes
      (sOpPure (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) .unit) ρ
    have h2 := exprWork_pureOp_step hw64 qc (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) .unit ρ
    have hw0_u : exprWork (WD16 (by omega) qc).f (Expr.unit : Expr (aSessOps) Γ .unit) ρ = 0 := rfl
    have hc1 : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) = 64 := by
      change 32 + (toU8 ik.publicKey.bytes.toList).length = 64; rw [hvlen]
    have hc2 : (atomicPureOps ℓ Pt).cost .idKeyOfPbytes = 33 := rfl
    have hio1 : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList)) () = 3 := by
      change 1 + (((toU8 ik.publicKey.bytes.toList).length + 31) / 32 + 1) = 3; rw [hvlen]
    have hio2 : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (toU8 ik.publicKey.bytes.toList) = 4 := by
      change ((toU8 ik.publicKey.bytes.toList).length + 31) / 32 + 1 + 2 = 4; rw [hvlen]
    have hev : (sOpPure (.pbytesLit 32 (toU8 ik.publicKey.bytes.toList))
        (Expr.unit : Expr (aSessOps) Γ .unit)).eval ρ =
        toU8 ik.publicKey.bytes.toList := rfl
    rw [hev, hc2, hio2] at h1
    rw [hw0_u, hc1, hio1] at h2
    exact (h1.trans (Nat.add_le_add_right h2 _)).trans (by norm_num)

/-- Pure `.u32OfNat` `exprFitsW` + `Sat` + `exprWork ≤ 10000` helper for any `n < 2 ^ 62`. -/
theorem u32OfNat_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (qc : QueryCode (sBaseI))
 {Γ : List (Ty (sSig))}
 (a : Expr (aSessOps) Γ .nat) (ρ : Env Γ)
 (hfa : exprFitsW w (sEnc) a ρ) (hna : a.eval ρ < 2 ^ 62) :
    exprFitsW w (sEnc) (sOpPure .u32OfNat a) ρ ∧ SatE U32 (1, 32) ((sOpPure .u32OfNat a).eval ρ) ∧
      exprWork (WD16 (by omega) qc).f (sOpPure .u32OfNat a) ρ ≤
        exprWork (WD16 (by omega) qc).f a ρ + 10000 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hbits : bits (a.eval ρ) ≤ 63 := by
    have h1 := ReductionDsl.bits_mono (Nat.le_of_lt hna)
    have h2 : bits (2 ^ 62) ≤ 63 := by decide
    omega
  have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat (a.eval ρ) ≤ 3 := by
    change (bits (a.eval ρ) / 256 + 1) + 1 ≤ 3
    omega
  have hm : opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32OfNat (a.eval ρ) + 1) < 2 ^ w := by
    dsimp only [opFitsK]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega : _ ≤ 4))
      (lt_of_lt_of_le (by norm_num) h2pow)
  have hv : ValFitsW w (sEnc) U32 (AtomicPureOp.eval ℓ Pt .u32OfNat (a.eval ρ)) := by
    show (BitCodec.encode (_ : BitVec 32)).length < 2 ^ w
    rw [encode_bv_length]
    exact lt_of_lt_of_le (by norm_num) h2pow
  have hstep := exprWork_pureOp_step hw64 qc .u32OfNat a ρ
  have hc : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
  rw [hc] at hstep
  refine ⟨⟨hfa, hv, hm⟩, ⟨le_rfl, by show (BitCodec.encode (_ : BitVec 32)).length ≤ 32; rw [encode_bv_length]⟩, ?_⟩
  exact hstep.trans (Nat.add_le_add_left (by omega) _)


theorem runFig8WithIds_poly_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 {A : AnsPred (reSampI (sBaseI) (sReFn (by omega)))}
 {qc : QueryCode
 (sBaseI)}
 (idA idB : IdentityKey)
 {Γ : List (Ty (sSig))} {a b : Ty (sSig)}
 {P : Env Γ → Prop}
 {f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b}
 {arg : Expr (aSessOps) Γ a}
 {Pf : a.denote → Prop}
 {Qa : Env Γ → a.denote → Prop}
 {Qf : a.denote → b.denote → Prop}
 {Barg Bf : ℕ}
 (harg : SOKw A (WD16 (by omega) qc) P (lReE (by omega) arg) Qa Barg)
 (hPa : ∀ ρ va, P ρ → Qa ρ va → Pf va)
 (hf : SOKw A (WD16 (by omega) qc) (fun ρf : Env [a, .prod IdKey IdKey] => Pf (envHd ρf)) (lRE I (by omega) f)
 (fun ρf y => Qf (envHd ρf) y) Bf) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (runFig8WithIds idA idB f arg))
      (fun ρ y => ∃ va, Qa ρ va ∧ Qf va y)
      (Barg + Bf + 2 ^ 19) := by
  let hw0 : 0 < w := by omega
  dsimp only [runFig8WithIds, eLet]
  have hidA := idKeyAtomLitE_sessOK hw64 hw192 A qc (P := P) idA
  have hidB := idKeyAtomLitE_sessOK hw64 hw192 A qc (P := P) idB
  have hids := liftSessReE_pair_sessOK hidA hidB
  have htop := liftSessReE_pair_sessOK harg hids
  let tTop := Ty.prod a (.prod (IdKey (ℓ := ℓ) (Pt := Pt)) IdKey)
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (Qa (envTl ρ₁) (envHd ρ₁).1 ∧ SatE IdKey (2, 256) (envHd ρ₁).2.1 ∧
      SatE IdKey (2, 256) (envHd ρ₁).2.2)
  have hsnd : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (.snd .v0)) (fun ρ₁ p => p = (envHd ρ₁).2) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); rfl) (fun _ _ _ => le_rfl)
  let P2 : Env (.prod IdKey IdKey :: tTop :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ envHd ρ₂ = (envHd (envTl ρ₂)).2
  have hfst : SOKw A (WD16 hw0 qc) P2 (lReE hw0 (.fst .v1)) (fun ρ₂ va => va = (envHd (envTl ρ₂)).1) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => trivial)
      (fun ρ₂ _ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); rfl) (fun _ _ _ => le_rfl)
  let ξf : ∀ ⦃u⦄, Var [a, .prod IdKey IdKey] u → Var (a :: .prod IdKey IdKey :: tTop :: Γ) u :=
    fun ⦃_⦄ v => match v with
      | .zero => .zero
      | .succ .zero => .succ .zero
  have hfEq : lReE hw0 (liftFig8Expr (K := K) (decT := decT) (f.renameM ξf)) =
      (lRE I hw0 f).renameM ξf := by
    rw [liftSessReE_liftFig8Expr_eq, liftReE_renameM C K Dh encPt encT decT lam I hw0 ξf f]
  have hfRen : SOKw A (WD16 hw0 qc)
      (fun ρ₃ : Env (a :: .prod IdKey IdKey :: tTop :: Γ) =>
        P2 (envTl ρ₃) ∧ envHd ρ₃ = (envHd (envTl (envTl ρ₃))).1)
      (lReE hw0 (liftFig8Expr (K := K) (decT := decT) (f.renameM ξf)))
      (fun ρ₃ y => ∃ va, Qa (envTl (envTl (envTl ρ₃))) va ∧ Qf va y) Bf := by
    rw [hfEq]
    exact hf.renameM ξf fun ρ₃ hp₃ hρ₃ => by
      rcases ρ₃ with (_ | ⟨va, _ | ⟨ids, _ | ⟨⟨va0, ids0⟩, ρ₀⟩⟩⟩)
      have hva : va = va0 := hp₃.2
      subst hva
      have hqa : Qa ρ₀ va := hp₃.1.1.2.1
      have hpf : Pf va := hPa ρ₀ va hp₃.1.1.1 hqa
      refine ⟨.cons va (.cons ids .nil), hpf, ⟨hρ₃.1, hρ₃.2.1, trivial⟩, ?_, fun y hy => ⟨va, hqa, hy⟩⟩
      intro u v
      cases v with
      | zero => rfl
      | succ v' => cases v' with
        | zero => rfl
        | succ v'' => exact nomatch v''
  have hb2 := liftSessReE_letE_sessOK
    (Qb := fun (ρ₂ : Env (.prod IdKey IdKey :: tTop :: Γ)) y =>
      ∃ va, Qa (envTl (envTl ρ₂)) va ∧ Qf va y) hfst hfRen
  have hb1 := liftSessReE_letE_sessOK
    (Qb := fun (ρ₁ : Env (tTop :: Γ)) y => ∃ va, Qa (envTl ρ₁) va ∧ Qf va y) hsnd hb2
  have hpow : 2 ^ 18 + 2 ^ 18 = 2 ^ 19 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun ρ y => ∃ va, Qa ρ va ∧ Qf va y) htop hb1).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-! ### Op-Free Walker (`noOpE` / `noGrowE`), Fuel List Combinators, & Wire/Salt Helpers -/


private theorem foldrX_eq_zero {α β : Type} (f : α → β → β) {g : α → β → ℕ}
    (hg : ∀ a b, g a b = 0) : ∀ (xs : List α) (init : β), foldrX f g xs init = 0
  | [], _ => rfl
  | x :: xs, init => by simp [foldrX, foldrX_eq_zero f hg xs init, hg]

end AutoVars

@[expose] def unconsOpt {α : Type} : List α → Option (α × List α)
  | [] => none
  | h :: tl => some (h, tl)


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "sReFnM" => sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w
local notation "lReEM" => liftSessReE C K_ml Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "sTblLM" => sessTblL ℓ Pt W C K_ml Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem foldr_uncons_eq {α : Type} : ∀ (l : List α), l.foldr (fun x (acc : Option (α × List α)) =>
          match acc with
          | none => some (x, [])
          | some p => some (x, p.1 :: p.2))
        none = unconsOpt l
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by
      have ih := foldr_uncons_eq (y :: ys)
      dsimp only [List.foldr] at ih ⊢
      rw [ih]; rfl

private theorem foldr_unconsOpt_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (ρ : Env Γ) (ys : List t.denote) : ys.foldr (fun y acc =>
        (Expr.caseOpt (O := O) (.var (.succ .zero)) (.some (.pair (.var .zero) .nil))
          (.some (.pair (.var (.succ .zero)) (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval
          (.cons y (.cons acc ρ)))
      none = unconsOpt ys := by
  rw [← foldr_uncons_eq]
  congr 1; funext y acc; cases acc <;> rfl

theorem unconsB_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseIM) (sReFnM hw0))}
 {WD : SiteD (aSessOpsM)
 (reSampI (sBaseIM) (sReFnM hw0))}
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop} (K : ℕ) (hK : Fits w K)
 {xs : Expr (aSessOpsM) Γ (.list t)}
 {Qxs : Env Γ → List t.denote → Prop} {Bxs : ℕ}
 (hqxs : qFree (sTblLM) xs = true)
 (hxs : SOKw A WD P (lReEM hw0 xs) Qxs Bxs) :
    SOKw A WD P (lReEM hw0 (unconsB K xs))
      (fun ρ y => ∃ l, Qxs ρ l ∧ y = unconsOpt (l.take K)) Bxs := by
  have hqu : qFree (sTblLM) (unconsB K xs) = true := by dsimp only [unconsB, Expr.v0, Expr.v1, qFree]; simp [hqxs]
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 (unconsB K xs) hqu]
  rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 xs hqxs] at hxs
  refine SessOK.ret A WD (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
  · dsimp only [unconsB, Expr.v0, Expr.v1, exprFitsW]
    refine ⟨hK, hxs.fits ρ hp hρ, trivial, fun j x _ => ⟨trivial, ?_⟩⟩
    have hacc := foldr_unconsOpt_eval (O := aSessOpsM) ρ (((xs.eval ρ).take K).drop (j + 1))
    have hacc' : List.foldr
        (fun y acc =>
          (Expr.caseOpt (O := aSessOpsM) (.var (.succ .zero)) (.some (.pair (.var .zero) .nil))
            (.some (.pair (.var (.succ .zero)) (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval
            (.cons y (.cons acc ρ)))
        ((Expr.none (O := aSessOpsM)).eval ρ)
        (((xs.eval ρ).take K).drop (j + 1)) =
      unconsOpt (((xs.eval ρ).take K).drop (j + 1)) := by
      dsimp only [Expr.eval]
      exact hacc
    generalize hr : List.foldr
        (fun y acc =>
          (Expr.caseOpt (O := aSessOpsM) (.var (.succ .zero)) (.some (.pair (.var .zero) .nil))
            (.some (.pair (.var (.succ .zero)) (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval
            (.cons y (.cons acc ρ)))
        ((Expr.none (O := aSessOpsM)).eval ρ)
        (((xs.eval ρ).take K).drop (j + 1)) = r at hacc' ⊢
    subst hacc'
    dsimp only [Expr.eval, Env.get]
    cases hdrop : ((xs.eval ρ).take K).drop (j + 1) with
    | nil => exact ⟨trivial, trivial⟩
    | cons hd tl =>
        dsimp only [unconsOpt, Expr.eval, Env.get_cons_zero]
        refine ⟨trivial, trivial, trivial, ?_⟩
        have hlen1 : (hd :: tl).length ≤ ((xs.eval ρ).take K).length := by rw [← hdrop]; simp
        have hlen2 : ((xs.eval ρ).take K).length ≤ K := List.length_take_le K _
        exact fits_mono (by simpa using hlen1.trans hlen2) hK
  · refine ⟨xs.eval ρ, hxs.post ρ hp hρ (xs.eval ρ) (pure_mem_gsupp_poly _), ?_⟩
    change List.foldr
      (fun y acc =>
        (Expr.caseOpt (.var (.succ .zero)) (.some (.pair (.var .zero) .nil)) (.some (.pair (.var (.succ .zero))
            (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval
          (.cons y (.cons acc ρ)))
      none ((xs.eval ρ).take K) = unconsOpt ((xs.eval ρ).take K)
    exact foldr_unconsOpt_eval (O := aSessOpsM) ρ ((xs.eval ρ).take K)
  · have hz : foldrX
        (fun x acc =>
          (Expr.caseOpt (O := aSessOpsM) (.var (.succ .zero)) (.some (.pair (.var .zero) .nil))
            (.some (.pair (.var (.succ .zero))
              (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval (.cons x (.cons acc ρ)))
        (fun x acc =>
          exprWork WD.f
            (.caseOpt (.var (.succ .zero)) (.some (.pair (.var .zero) .nil)) (.some (.pair (.var (.succ .zero))
                (.cons (.fst (.var .zero)) (.snd (.var .zero))))))
            (.cons x (.cons acc ρ)))
        ((xs.eval ρ).take K) none = 0 :=
      foldrX_eq_zero _ (fun x acc => exprWork_of_noOpE WD.f _ rfl (.cons x (.cons acc ρ))) _ _
    change exprWork WD.f xs ρ + 0 +
      foldrX
        (fun x acc =>
          (Expr.caseOpt (O := aSessOpsM) (.var (.succ .zero)) (.some (.pair (.var .zero) .nil))
            (.some (.pair (.var (.succ .zero))
              (.cons (.fst (.var .zero)) (.snd (.var .zero)))))).eval (.cons x (.cons acc ρ)))
        (fun x acc =>
          exprWork WD.f
            (.caseOpt (.var (.succ .zero)) (.some (.pair (.var .zero) .nil)) (.some (.pair (.var (.succ .zero))
                (.cons (.fst (.var .zero)) (.snd (.var .zero))))))
            (.cons x (.cons acc ρ)))
        ((xs.eval ρ).take K) none ≤ Bxs
    rw [Nat.add_zero, hz, Nat.add_zero]
    exact hxs.dyn ρ hp hρ

theorem listGetDConstE_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseIM) (sReFnM hw0))}
 {WD : SiteD (aSessOpsM)
 (reSampI (sBaseIM) (sReFnM hw0))}
 (fuel : ℕ) (hfuel : Fits w (fuel + 1)) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop} {Inv : Env Γ → t.denote → Prop}
      {xs : Expr (aSessOpsM) Γ (.list t)}
      {idx : Expr (aSessOpsM) Γ .nat}
      {defVal : Expr (aSessOpsM) Γ t}
      {Bxs Bidx Bdef : ℕ},
      SOKw A WD P (lReEM hw0 xs) (fun ρ l => l.length ≤ fuel ∧ ∀ x ∈ l, Inv ρ x) Bxs →
      SOKw A WD P (lReEM hw0 idx) (fun _ _ => True) Bidx →
      SOKw A WD P (lReEM hw0 defVal) Inv Bdef →
      SOKw A WD P (lReEM hw0 (listGetDConstE fuel xs idx defVal))
        Inv (Bxs + Bidx + Bdef) := by
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ hdef
      dsimp only [listGetDConstE]
      exact hdef <~ (by omega)
  | succ f ih =>
      intro Γ t P Inv xs idx defVal Bxs Bidx Bdef hxs hidx hdef
      have hf1 : Fits w (f + 1) := fits_mono (by omega) hfuel
      have h0fit : Fits w 0 := fits_mono (by omega) hfuel
      have h1fit : Fits w 1 := fits_mono (by omega) hfuel
      dsimp only [listGetDConstE, eLet]
      have harg := liftSessReE_pair_sessOK hxs (liftSessReE_pair_sessOK hidx hdef)
      let tArg := Ty.prod (.list t) (.prod .nat t)
      let P1 : Env (tArg :: Γ) → Prop := fun ρ₁ =>
        P (envTl ρ₁) ∧ ((envHd ρ₁).1.length ≤ f + 1 ∧ ∀ x ∈ (envHd ρ₁).1, Inv (envTl ρ₁) x) ∧
          True ∧ Inv (envTl ρ₁) (envHd ρ₁).2.2
      have hfst0 : SOKw A WD P1 (lReEM hw0 (.fst .v0)) (fun ρ₁ l => l = (envHd ρ₁).1) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); rfl) (fun _ _ _ => le_rfl)
      have hunc0 := unconsB_sessOK (f + 1) hf1 rfl hfst0
      have hunc : SOKw A WD P1 (lReEM hw0 (unconsB (f + 1) (.fst .v0)))
          (fun ρ₁ y => ∀ p : t.denote × List t.denote, y = some p →
            Inv (envTl ρ₁) p.1 ∧ p.2.length ≤ f ∧ ∀ x ∈ p.2, Inv (envTl ρ₁) x) 0 :=
        hunc0.conseq (fun _ h => h)
          (fun ρ₁ y hp₁ ⟨l, hlEq, hy⟩ p hp => by
            rcases ρ₁ with (_ | ⟨⟨l0, _⟩, ρTail⟩)
            have hinv : l0.length ≤ f + 1 ∧ ∀ x ∈ l0, Inv ρTail x := hp₁.2.1
            change l = l0 at hlEq
            subst l
            have hlt : l0.take (f + 1) = l0 := List.take_of_length_le hinv.1
            rw [hlt, hp] at hy
            cases l0 with
            | nil => cases hy
            | cons hd tl =>
                dsimp only [unconsOpt] at hy
                injection hy with hpEq
                subst hpEq
                exact ⟨hinv.2 hd List.mem_cons_self, by have := hinv.1; simp at this; omega,
                  fun x hx => hinv.2 x (List.mem_cons_of_mem hd hx)⟩) le_rfl
      have hnone : SOKw A WD P1 (lReEM hw0 (.snd (.snd .v0))) (fun ρ₁ y => Inv (envTl ρ₁) y) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2) (fun _ _ _ => le_rfl)
      let P2 : Env (.prod t (.list t) :: tArg :: Γ) → Prop := fun ρ₂ =>
        P1 (envTl ρ₂) ∧ Inv (envTl (envTl ρ₂)) (envHd ρ₂).1 ∧
          (envHd ρ₂).2.length ≤ f ∧ ∀ x ∈ (envHd ρ₂).2, Inv (envTl (envTl ρ₂)) x
      have hcond : SOKw A WD P2 (lReEM hw0 (.eqN (.fst (.snd .v1)) (.nat 0))) (fun _ _ => True) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h0fit⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      have hthen : SOKw A WD P2 (lReEM hw0 (.fst .v0)) (fun ρ₂ y => Inv (envTl (envTl ρ₂)) y) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2.1) (fun _ _ _ => le_rfl)
      have htl : SOKw A WD P2 (lReEM hw0 (.snd .v0))
          (fun ρ₂ l => l.length ≤ f ∧ ∀ x ∈ l, Inv (envTl (envTl ρ₂)) x) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact ⟨hp₂.2.2.1, hp₂.2.2.2⟩)
          (fun _ _ _ => le_rfl)
      have hsub : SOKw A WD P2 (lReEM hw0 (.sub (.fst (.snd .v1)) (.nat 1))) (fun _ _ => True) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h1fit⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      have hdef2 : SOKw A WD P2 (lReEM hw0 (.snd (.snd .v1))) (fun ρ₂ y => Inv (envTl (envTl ρ₂)) y) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
          (fun _ _ _ => le_rfl)
      have helse := ih hf1 htl hsub hdef2
      have hsome := (liftSessReE_ite_u_sessOK hcond hthen helse).conseq (B' := 0) (fun _ h => h)
        (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h) (by omega)
      have hcase := (liftSessReE_caseOpt_sessOK hunc hnone hsome).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact (liftSessReE_letE_sessOK harg hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

theorem listSetAtConstE_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseIM) (sReFnM hw0))}
 {WD : SiteD (aSessOpsM)
 (reSampI (sBaseIM) (sReFnM hw0))}
 (fuel : ℕ) (hfuel : Fits w (fuel + 1)) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} {P : Env Γ → Prop} {Inv : Env Γ → t.denote → Prop} (L : ℕ)
      {xs : Expr (aSessOpsM) Γ (.list t)}
      {idx : Expr (aSessOpsM) Γ .nat}
      {val : Expr (aSessOpsM) Γ t}
      {Bxs Bidx Bval : ℕ},
      SOKw A WD P (lReEM hw0 xs) (fun ρ l => l.length ≤ fuel ∧ l.length ≤ L ∧ ∀ x ∈ l, Inv ρ x) Bxs →
      SOKw A WD P (lReEM hw0 idx) (fun _ _ => True) Bidx →
      SOKw A WD P (lReEM hw0 val) Inv Bval →
      SOKw A WD P (lReEM hw0 (listSetAtConstE fuel xs idx val))
        (fun ρ l' => l'.length ≤ fuel ∧ l'.length ≤ L ∧ ∀ x ∈ l', Inv ρ x) (Bxs + Bidx + Bval) := by
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ hxs _ _
      dsimp only [listSetAtConstE]
      exact hxs <~ (by omega)
  | succ f ih =>
      intro Γ t P Inv L xs idx val Bxs Bidx Bval hxs hidx hval
      have hf1 : Fits w (f + 1) := fits_mono (by omega) hfuel
      have h0fit : Fits w 0 := fits_mono (by omega) hfuel
      have h1fit : Fits w 1 := fits_mono (by omega) hfuel
      dsimp only [listSetAtConstE, eLet]
      have harg := liftSessReE_pair_sessOK hxs (liftSessReE_pair_sessOK hidx hval)
      let tArg := Ty.prod (.list t) (.prod .nat t)
      let P1 : Env (tArg :: Γ) → Prop := fun ρ₁ =>
        P (envTl ρ₁) ∧
          ((envHd ρ₁).1.length ≤ f + 1 ∧ (envHd ρ₁).1.length ≤ L ∧ ∀ x ∈ (envHd ρ₁).1, Inv (envTl ρ₁) x) ∧
          True ∧ Inv (envTl ρ₁) (envHd ρ₁).2.2
      have hfst0 : SOKw A WD P1 (lReEM hw0 (.fst .v0)) (fun ρ₁ l => l = (envHd ρ₁).1) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); rfl) (fun _ _ _ => le_rfl)
      have hunc0 := unconsB_sessOK (f + 1) hf1 rfl hfst0
      have hunc : SOKw A WD P1 (lReEM hw0 (unconsB (f + 1) (.fst .v0)))
          (fun ρ₁ y => ∀ p : t.denote × List t.denote, y = some p →
            Inv (envTl ρ₁) p.1 ∧ p.2.length ≤ f ∧ p.2.length + 1 ≤ L ∧
              ∀ x ∈ p.2, Inv (envTl ρ₁) x) 0 :=
        hunc0.conseq (fun _ h => h)
          (fun ρ₁ y hp₁ ⟨l, hlEq, hy⟩ p hp => by
            rcases ρ₁ with (_ | ⟨⟨l0, _⟩, ρTail⟩)
            have hinv : l0.length ≤ f + 1 ∧ l0.length ≤ L ∧ ∀ x ∈ l0, Inv ρTail x := hp₁.2.1
            change l = l0 at hlEq
            subst l
            have hlt : l0.take (f + 1) = l0 := List.take_of_length_le hinv.1
            rw [hlt, hp] at hy
            cases l0 with
            | nil => cases hy
            | cons hd tl =>
                dsimp only [unconsOpt] at hy
                injection hy with hpEq
                subst hpEq
                exact ⟨hinv.2.2 hd List.mem_cons_self, by have := hinv.1; simp at this; omega,
                  by have := hinv.2.1; simpa using this,
                  fun x hx => hinv.2.2 x (List.mem_cons_of_mem hd hx)⟩) le_rfl
      have hnil : SOKw A WD P1 (lReEM hw0 (Expr.nil (t := t)))
          (fun ρ₁ l' => l'.length ≤ f + 1 ∧ l'.length ≤ L ∧ ∀ x ∈ l', Inv (envTl ρ₁) x) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun _ _ _ => ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
          (fun _ _ _ => le_rfl)
      let P2 : Env (.prod t (.list t) :: tArg :: Γ) → Prop := fun ρ₂ =>
        P1 (envTl ρ₂) ∧ Inv (envTl (envTl ρ₂)) (envHd ρ₂).1 ∧
          (envHd ρ₂).2.length ≤ f ∧ (envHd ρ₂).2.length + 1 ≤ L ∧
          ∀ x ∈ (envHd ρ₂).2, Inv (envTl (envTl ρ₂)) x
      have hcond : SOKw A WD P2 (lReEM hw0 (.eqN (.fst (.snd .v1)) (.nat 0))) (fun _ _ => True) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h0fit⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      have hthen : SOKw A WD P2 (lReEM hw0 (.cons (.snd (.snd .v1)) (.snd .v0)))
          (fun ρ₂ l' =>
            l'.length ≤ f + 1 ∧ l'.length ≤ L ∧ ∀ x ∈ l', Inv (envTl (envTl ρ₂)) x) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        refine SessOK.ret A WD (fun ρ₂ hp₂ _ => ?_) (fun ρ₂ hp₂ _ => ?_) (fun _ _ _ => le_rfl)
        · rcases ρ₂ with (_ | ⟨p, _⟩)
          have hpLen : p.2.length ≤ f := hp₂.2.2.1
          dsimp only [exprFitsW, Expr.eval, Expr.v0, Env.get_cons_zero]
          exact ⟨trivial, trivial, fits_mono (by omega) hf1⟩
        · rcases ρ₂ with (_ | ⟨p, _ | ⟨arg, ρ₀⟩⟩)
          have hlenp : p.2.length ≤ f := hp₂.2.2.1
          have hlenL : p.2.length + 1 ≤ L := hp₂.2.2.2.1
          refine ⟨?_, ?_, fun x hx => ?_⟩
          · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, List.length_cons]
            omega
          · dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, List.length_cons]
            exact hlenL
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hp₂.1.2.2.2
            · exact hp₂.2.2.2.2 x hx
      have htl : SOKw A WD P2 (lReEM hw0 (.snd .v0))
          (fun ρ₂ l => l.length ≤ f ∧ l.length ≤ L - 1 ∧ ∀ x ∈ l, Inv (envTl (envTl ρ₂)) x) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₂ hp₂ _ => by
            rcases ρ₂ with (_ | ⟨p, _⟩)
            have hpL : p.2.length + 1 ≤ L := hp₂.2.2.2.1
            dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero]
            exact ⟨hp₂.2.2.1, by omega, hp₂.2.2.2.2⟩)
          (fun _ _ _ => le_rfl)
      have hsub : SOKw A WD P2 (lReEM hw0 (.sub (.fst (.snd .v1)) (.nat 1))) (fun _ _ => True) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => ⟨trivial, h1fit⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
      have hval2 : SOKw A WD P2 (lReEM hw0 (.snd (.snd .v1))) (fun ρ₂ y => Inv (envTl (envTl ρ₂)) y) 0 := by
        rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
        exact SessOK.ret A WD (fun _ _ _ => trivial)
          (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
          (fun _ _ _ => le_rfl)
      have hrec := (ih hf1 (L - 1) htl hsub hval2).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
      have hqRec : qFree (sTblLM) (listSetAtConstE (Γ := .prod t (.list t) :: tArg :: Γ) f (.snd .v0)
            (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1))) = true := by
        have hno : ∀ m {Δ} (a : Expr (aSessOpsM) Δ (.list t)) (b : Expr _ Δ .nat) (c : Expr _ Δ t),
            noOpE a = true → noOpE b = true → noOpE c = true →
            noOpE (listSetAtConstE m a b c) = true := by
          intro m; induction m with
          | zero => intro _ _ _ _ ha _ _; exact ha
          | succ m ihm =>
              intro Δ a b c ha hb hc
              have hrecNo := ihm (Δ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Δ)
                (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) rfl rfl rfl
              dsimp only [Expr.v0, Expr.v1] at hrecNo
              dsimp only [listSetAtConstE, eLet, unconsB, Expr.v0, Expr.v1, noOpE]
              simp [ha, hb, hc, hrecNo]
        exact qFree_of_noOpE _ _ (hno f _ _ _ rfl rfl rfl)
      have hqCons : qFree (sTblLM) (Expr.cons (Γ := .prod t (.list t) :: tArg :: Γ) (.fst .v0)
            (listSetAtConstE f (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
              (.snd (.snd .v1)))) = true := by
        have hqRec' := hqRec
        dsimp only [Expr.v0] at hqRec'
        dsimp only [Expr.v0, qFree]; simp [hqRec']
      rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 _ hqRec] at hrec
      have helse : SOKw A WD P2 (lReEM hw0
            (.cons (.fst .v0) (listSetAtConstE f (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)))))
          (fun ρ₂ l' =>
            l'.length ≤ f + 1 ∧ l'.length ≤ L ∧ ∀ x ∈ l', Inv (envTl (envTl ρ₂)) x) 0 := by
        rw [liftSessReE_of_qFree C K_ml Dh encPt encT decT lam I hw0 _ hqCons]
        refine SessOK.ret A WD (fun ρ₂ hp₂ hρ₂ => ?_) (fun ρ₂ hp₂ hρ₂ => ?_) (fun ρ₂ hp₂ hρ₂ => ?_)
        · have hpost := hrec.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)
          exact ⟨trivial, hrec.fits ρ₂ hp₂ hρ₂, fits_mono (by omega) hf1⟩
        · have hpost := hrec.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)
          rcases ρ₂ with (_ | ⟨p, _ | ⟨_, _⟩⟩)
          have hLpos : p.2.length + 1 ≤ L := hp₂.2.2.2.1
          refine ⟨by dsimp only [Expr.eval, List.length_cons]; omega,
                  by dsimp only [Expr.eval, List.length_cons]; omega,
                  fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hp₂.2.1
          · exact hpost.2.2 x hx
        · dsimp only [exprWork, Expr.v0]
          rw [Nat.zero_add]
          exact hrec.dyn ρ₂ hp₂ hρ₂
      have hsome := (liftSessReE_ite_u_sessOK hcond hthen helse).conseq (B' := 0) (fun _ h => h)
        (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h) (by omega)
      have hcase := (liftSessReE_caseOpt_sessOK hunc hnil hsome).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
      exact (liftSessReE_letE_sessOK harg hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

end AutoVars

private theorem natToBits_length_le_of_lt_pow : ∀ (k n : ℕ), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hn => by
      unfold natToBits
      simp only [List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
      exact Nat.succ_le_succ (natToBits_length_le_of_lt_pow k ((m + 1) / 2) hdiv)

theorem encode_opt_recvResult_len_le {ℓ nc : ℕ} {Pt : Type} [BitCodec Pt] (hnc : nc < 2 ^ 62)
    (rr? : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hsat : Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (nc, (nc, (ℓ / 32 + 1, 8 * ℓ)))) rr?) :
    (BitCodec.encode (rr?.map recvResultDec)).length ≤ 8 * ℓ + 1024 := by
  rcases rr? with _ | (⟨⟩ | ⟨t, i, m?⟩)
  · change ([false] : List Bool).length ≤ 8 * ℓ + 1024
    simp only [List.length_cons, List.length_nil]; omega
  · change ([true, false] : List Bool).length ≤ 8 * ℓ + 1024
    simp only [List.length_cons, List.length_nil]; omega
  · obtain ⟨ht, hi, _⟩ := hsat
    have htBits : (natToBits t).length ≤ 62 := natToBits_length_le_of_lt_pow 62 t (lt_of_le_of_lt ht hnc)
    have hiBits : (natToBits i).length ≤ 62 := natToBits_length_le_of_lt_pow 62 i (lt_of_le_of_lt hi hnc)
    have htLen : (BitCodec.encode t).length ≤ 126 := by rw [encode_nat_length_eq]; omega
    have hiLen : (BitCodec.encode i).length ≤ 126 := by rw [encode_nat_length_eq]; omega
    have hmLen : (BitCodec.encode m?).length ≤ 8 * ℓ + 1 := by
      cases m? with
      | none =>
          change ([false] : List Bool).length ≤ 8 * ℓ + 1
          simp only [List.length_cons, List.length_nil]; omega
      | some m =>
          change (true :: BitCodec.encode m).length ≤ 8 * ℓ + 1
          rw [List.length_cons, encode_plain_length ℓ m]
    change (true :: true :: (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?))).length ≤ 8 * ℓ + 1024
    simp only [List.length_cons, List.length_append]
    omega

/-- `SessOK` for `.snd (.fst defaultMcAtomicE)` (`Sat (ℓ / 32 + 1, 8 * ℓ)`, `≤ 100 * ℓ + 50000`). -/
theorem defaultMcPlain_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega)
        (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)))))
      (fun _ m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (100 * ℓ + 100000) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h8m : 8000000 < 2 ^ 64 := by norm_num
  have h240 : 16 * 192 * 32000 < 2 ^ 64 := by norm_num
  have h8ℓ : Fits w (8 * ℓ) := lt_of_lt_of_le (lt_of_le_of_lt (by omega : 8 * ℓ ≤ 8000000) h8m) h2pow
  have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  let salt0 := ReductionDsl.salt32V (CryptoGames.effectiveHkdfSalt32 none)
  let lpubDefE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lpubT (ℓ := ℓ) (Pt := Pt)) :=
    .pair (sOpPure (.u32Lit 0#32) .unit)
      (.pair (sOpPure (.bytesLit 32 []) .unit) (.pair (sOpPure (.bv256Lit salt0) .unit)
          (.none (t := B (ℓ := ℓ) (Pt := Pt) 32))))
  have h1fit : Fits w 1 := lt_of_lt_of_le (by norm_num) h2pow
  have hcFit4 : 16 * 192 * 4 < 2 ^ 64 := by norm_num
  have hioSmall : Fits w (opFitsK * w * (2 + 1)) := by
    dsimp only [opFitsK]
    exact lt_of_lt_of_le (lt_of_le_of_lt
      ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)).trans (by norm_num)) hcFit4) h2pow
  have hu32 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure (.u32Lit 0#32) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.u32Lit 0#32) (Q := fun (_ : Env Γ) _ => True) (Bp := 10000)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => ⟨valFitsW_u32 hw64 0#32, hioSmall, trivial, by
        have hc : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit 0#32) () = 2 := rfl
        rw [hc, hio]; norm_num⟩)) <~ (Nat.zero_add 10000).le
  have hlit0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure (.bytesLit 32 []) .unit))
      (fun _ _ => True) 60000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.bytesLit 32 []) (Q := fun (_ : Env Γ) _ => True) (Bp := 60000)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ () _ _ => by
        have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () = 2 := by
          change 1 + ((([] : Bytes).length + 31) / 32 + 1) = 2; decide
        exact ⟨valFitsW_bytes_of_le h1fit (le_rfl : ([] : Bytes).length ≤ 0),
          hio ▸ hioSmall, trivial, by rw [hc, hio]; norm_num⟩)) <~ (Nat.zero_add 60000).le
  have hbvSalt : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure (.bv256Lit salt0) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.bv256Lit salt0) (Q := fun (_ : Env Γ) _ => True) (Bp := 10000)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => ⟨valFitsW_bv256 hw64 salt0, hioSmall, trivial, by
        have hc : (atomicPureOps ℓ Pt).cost (.bv256Lit salt0) = 2 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bv256Lit salt0) () = 2 := rfl
        rw [hc, hio]; norm_num⟩)) <~ (Nat.zero_add 10000).le
  have hbv0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure (.bv256Lit 0#256) .unit))
      (fun _ _ => True) 10000 :=
    (liftSessReE_pureOp_sessOK hw64 A qc (.bv256Lit 0#256) (Q := fun (_ : Env Γ) _ => True) (Bp := 10000)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ => ⟨valFitsW_bv256 hw64 0#256, hioSmall, trivial, by
        have hc : (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) = 2 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () = 2 := rfl
        rw [hc, hio]; norm_num⟩)) <~ (Nat.zero_add 10000).le
  have hplain : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure .plainDefault .unit))
      (fun _ m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (100 * ℓ + 6400) :=
    (liftSessReE_pureOp_sessOK hw64 A qc .plainDefault
      (Q := fun (_ : Env Γ) m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (noGrow_sessOK (P := P) (Q := fun _ _ => True) .unit rfl (fun _ _ _ => trivial))
      (Bp := 100 * ℓ + 6400)
      fun _ x _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW .plainDefault x = 1 + (ℓ / 32 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost .plainDefault = ℓ / 32 + 2 := rfl
        refine ⟨valFitsW_plain h8ℓ _, ?_, sat_plain _, ?_⟩
        · rw [hio]; dsimp only [opFitsK]
          have h1 : 1 + (ℓ / 32 + 1) + 1 ≤ 32000 := by omega
          have hm : 16 * w * (1 + (ℓ / 32 + 1) + 1) ≤ 16 * 192 * 32000 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) h1
          exact lt_of_lt_of_le (lt_of_le_of_lt hm h240) h2pow
        · rw [hc, hio]; omega) <~ (by linarith)
  have hlpub : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) lpubDefE)
      (fun _ _ => True) 80000 :=
    (liftSessReE_pair_sessOK hu32 (liftSessReE_pair_sessOK hlit0 (liftSessReE_pair_sessOK hbvSalt
          (noGrow_sessOK (P := P) (Q := fun _ _ => True)
            (.none (t := B (ℓ := ℓ) (Pt := Pt) 32)) rfl (fun _ _ _ => trivial))))) <~T (by omega)
  have hmc := liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hlpub hplain) hbv0
  have hfst := liftSessReE_fst_sessOK
    (Q₁ := fun _ (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) =>
      Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) p.2)
    hmc (fun _ _ ⟨⟨_, hm⟩, _⟩ => hm)
  exact (liftSessReE_snd_sessOK (Q₂ := fun _ m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
    hfst (fun _ _ h => h)).conseq
    (B' := 100 * ℓ + 100000) (fun _ h => h) (fun _ _ _ h => h) (by linarith)

/-- `SessOK` for `lctSaltEqAtomicE cE saltE` (`≤ Bc + Bs + 16000`). -/
theorem lctSaltEqAtomicE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {saltE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256}
    {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {Qs : Env Γ → BitVec 256 → Prop} {Bc Bs : ℕ}
    (hc : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) cE) Qc Bc)
    (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) saltE) Qs Bs) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (lctSaltEqAtomicE cE saltE))
      (fun ρ v => ∃ c s, Qc ρ c ∧ Qs ρ s ∧ v = (c.2.2.2 == s))
      (Bc + Bs + 16000) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hlt64 : 16 * 192 * 5 < 2 ^ 64 := by norm_num
  dsimp only [lctSaltEqAtomicE]
  have hc1 := liftSessReE_snd_sessOK (Q₂ := fun ρ x => ∃ c, Qc ρ c ∧ x = c.2) hc (fun _ c h => ⟨c, h, rfl⟩)
  have hc2 := liftSessReE_snd_sessOK (Q₂ := fun ρ x => ∃ c, Qc ρ c ∧ x = c.2.2)
    hc1 (fun _ _ ⟨c, h, hEq⟩ => ⟨c, h, congrArg Prod.snd hEq⟩)
  have hcSalt := liftSessReE_snd_sessOK (Q₂ := fun ρ x => ∃ c, Qc ρ c ∧ x = c.2.2.2)
    hc2 (fun _ _ ⟨c, h, hEq⟩ => ⟨c, h, congrArg Prod.snd hEq⟩)
  have hpair := liftSessReE_pair_sessOK hcSalt hs
  refine (liftSessReE_pureOp_sessOK hw64 A qc .bv256Eq
    (Q := fun (ρ : Env Γ) v => ∃ c s, Qc ρ c ∧ Qs ρ s ∧ v = (c.2.2.2 == s))
    hpair (Bp := 16000) fun _ x _ ⟨⟨c, hqc, hcEq⟩, hqs⟩ => ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  have hio : (atomicPureOps ℓ Pt).ioW .bv256Eq x = 4 := rfl
  have hc' : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
  refine ⟨trivial, ?_, ⟨c, x.2, hqc, hqs, by dsimp only [AtomicPureOp.eval]; rw [hcEq]⟩, ?_⟩
  · rw [hio]; dsimp only [opFitsK]
    have hm : 16 * w * 5 ≤ 16 * 192 * 5 := Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left 16 hw192)
    exact lt_of_lt_of_le (lt_of_le_of_lt hm hlt64) h2pow
  · rw [hc', hio]; norm_num

/-- `SessOK` for `lctSaltEqOfLctAtomicE cE lctE` (`≤ Bc + Blct + 16000`). -/
theorem lctSaltEqOfLctAtomicE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {lctE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {Qlct : Env Γ → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop} {Bc Blct : ℕ}
    (hc : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) cE) Qc Bc)
    (hlct : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) lctE) Qlct Blct) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (lctSaltEqOfLctAtomicE cE lctE))
      (fun ρ v => ∃ c lct, Qc ρ c ∧ Qlct ρ lct ∧ v = (c.2.2.2 == lct.2.2))
      (Bc + Blct + 16000) := by
  dsimp only [lctSaltEqOfLctAtomicE]
  have hs1 := liftSessReE_snd_sessOK (Q₂ := fun ρ x => ∃ lct, Qlct ρ lct ∧ x = lct.2)
    hlct (fun _ p h => ⟨p, h, rfl⟩)
  have hs := liftSessReE_snd_sessOK (Q₂ := fun ρ x => ∃ lct, Qlct ρ lct ∧ x = lct.2.2)
    hs1 (fun _ _ ⟨p, h, hEq⟩ => ⟨p, h, congrArg Prod.snd hEq⟩)
  exact (lctSaltEqAtomicE_poly_sessOK hw64 hw192 hc hs).conseq (fun _ h => h)
    (fun _ _ _ ⟨c, _, hqc, ⟨lct, hql, rfl⟩, hv⟩ => ⟨c, lct, hqc, hql, hv⟩) le_rfl

/-- `SessOK` for `sOpPure .plainDefault .unit` (`≤ 100 * ℓ + 6400`), certifying
`Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ)`. -/
theorem sOpPure_plainDefault_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure .plainDefault .unit))
      (fun _ m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (100 * ℓ + 6400) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h8m : 8000000 < 2 ^ 64 := by norm_num
  have h240 : 16 * 192 * 32000 < 2 ^ 64 := by norm_num
  have h8ℓ : Fits w (8 * ℓ) := lt_of_lt_of_le (lt_of_le_of_lt (by omega : 8 * ℓ ≤ 8000000) h8m) h2pow
  have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
  have hunit : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) .unit)
      (fun _ _ => True) 0 :=
    noGrow_sessOK .unit rfl (fun _ _ _ => trivial)
  refine (liftSessReE_pureOp_sessOK hw64 A qc .plainDefault
    (Q := fun (_ : Env Γ) m => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m)
    hunit (Bp := 100 * ℓ + 6400)
    fun _ x _ _ => ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)
  have hio : (atomicPureOps ℓ Pt).ioW .plainDefault x = 1 + (ℓ / 32 + 1) := rfl
  have hc : (atomicPureOps ℓ Pt).cost .plainDefault = ℓ / 32 + 2 := rfl
  refine ⟨valFitsW_plain h8ℓ _, ?_, sat_plain _, ?_⟩
  · rw [hio]; dsimp only [opFitsK]
    have h1 : 1 + (ℓ / 32 + 1) + 1 ≤ 32000 := by omega
    have hm : 16 * w * (1 + (ℓ / 32 + 1) + 1) ≤ 16 * 192 * 32000 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) h1
    exact lt_of_lt_of_le (lt_of_le_of_lt hm h240) h2pow
  · rw [hc, hio]; omega

/-- `SessOK` for `toWireAtomicE cE` (`≤ Bc + 100 * M + 40000`), bounding the serialized
wire ciphertext length by `M + 8` and certifying its `B 32` shape. -/
theorem toWireAtomicE_wire_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (M : ℕ) (hMio0 : Fits w (400 * M + 2 ^ 31))
    {cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {Bc : ℕ} (hc : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) cE)
      (fun _ c => c.2.2.1.1.length ≤ M) Bc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (toWireAtomicE cE))
      (fun _ bs => bs.length ≤ M + 8 ∧ Sat (aEnc ℓ Pt) (B 32) ((M + 8 + 31) / 32, 9 * (M + 8) + 1) bs)
      (Bc + 100 * M + 40000) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have h73 : 9 * 8 + 1 < 2 ^ 64 := by norm_num
  have hdivM : 32 * (M / 32) ≤ M := Nat.mul_div_le M 32
  have hc73_31 : 73 ≤ (2 : ℕ) ^ 31 := by norm_num
  have hMfit : Fits w (9 * (M + 8) + 1) := fits_mono (by linarith) hMio0
  have hMio : Fits w (16 * w * (2 * (M / 32) + 12)) := by
    have h16w : 16 * w ≤ 3072 := by linarith
    have hm1 : 16 * w * (2 * (M / 32) + 12) ≤ 3072 * (2 * (M / 32) + 12) := Nat.mul_le_mul_right _ h16w
    have hm2 : 3072 * 2 * (M / 32) = 192 * (32 * (M / 32)) := by ring
    have hc31 : 3072 * 12 ≤ (2 : ℕ) ^ 31 := by norm_num
    exact fits_mono (hm1.trans (by linarith)) hMio0
  dsimp only [toWireAtomicE, eLet]
  have hc1 := liftSessReE_snd_sessOK (Q₂ := fun _ (x : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
    x.2.1.1.length ≤ M) hc (fun _ _ h => h)
  have hc2 := liftSessReE_snd_sessOK
    (Q₂ := fun _ (x : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
      x.1.1.length ≤ M) hc1 (fun _ _ h => h)
  have hwsc := liftSessReE_fst_sessOK
    (Q₁ := fun _ (x : (Ty.prod (B 32) U64 : Ty (atomicSig ℓ Pt)).denote) => x.1.length ≤ M)
    hc2 (fun _ _ h => h)
  let tWsc : Ty (atomicSig ℓ Pt) := .prod (B 32) U64
  let Pwsc : Env (tWsc :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ (envHd ρ₁).1.length ≤ M
  have hfst : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) Pwsc
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (.fst .v0))
      (fun _ (ct : Bytes) => ct.length ≤ M) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
  have hsnd : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) Pwsc
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (.snd .v0))
      (fun _ _ => True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hu64 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) Pwsc
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sOpPure .u64LeBytes (.snd .v0)))
      (fun _ (tb : Bytes) => tb.length = 8) (0 + 17600) :=
    liftSessReE_pureOp_sessOK hw64 A qc .u64LeBytes
      (Q := fun (_ : Env (tWsc :: Γ)) (tb : Bytes) => tb.length = 8) (Bp := 17600)
      hsnd fun _ tag _ _ => by
        let tb := (atomicPureOps ℓ Pt).eval .u64LeBytes tag
        have htbLen : tb.length = 8 := toLEBytes8_length tag
        have hio1 : (atomicPureOps ℓ Pt).ioW .u64LeBytes tag = 3 := by
          change 1 + ((tb.length + 31) / 32 + 1) = 3; rw [htbLen]
        have hc1' : (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 := rfl
        refine ⟨?_, ?_, htbLen, by rw [hc1', hio1]⟩
        · show (aEnc ℓ Pt (.bytes 8) tb).length < 2 ^ w
          rw [aEnc_bytes_length, htbLen]; exact lt_of_lt_of_le h73 h2pow
        · rw [hio1]; dsimp only [opFitsK]
          exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega : 4 ≤ 2 * (M / 32) + 12)) hMio
  have hpairWsc := liftSessReE_pair_sessOK hfst hu64
  have hbody : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) Pwsc
      (liftSessReE C K Dh encPt encT decT lam I (by omega)
        (sOpPure .bytesAppend8 (.pair (.fst .v0) (sOpPure .u64LeBytes (.snd .v0)))))
      (fun _ (bs : Bytes) => bs.length ≤ M + 8 ∧ Sat (aEnc ℓ Pt) (B 32) ((M + 8 + 31) / 32, 9 * (M + 8) + 1) bs)
      (100 * M + 40000) :=
    (liftSessReE_pureOp_sessOK hw64 A qc .bytesAppend8
      (Q := fun (_ : Env (tWsc :: Γ)) (bs : Bytes) => bs.length ≤ M + 8 ∧
        Sat (aEnc ℓ Pt) (B 32) ((M + 8 + 31) / 32, 9 * (M + 8) + 1) bs)
      hpairWsc (Bp := 100 * M + 20000) fun _ ⟨ct, tb⟩ _ ⟨hct, htbLen⟩ => by
        have hct' : ct.length ≤ M := hct
        have htbLen' : tb.length = 8 := htbLen
        have houtLen : (ct ++ tb.take 8).length ≤ M + 8 := by
          rw [List.length_append, List.length_take, htbLen']; omega
        have hd1 : (ct.length + 31) / 32 ≤ M / 32 + 1 := by omega
        have hd2 : ((ct ++ tb.take 8).length + 31) / 32 ≤ M / 32 + 2 := by omega
        have hio2 : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ct, tb) ≤ 2 * (M / 32) + 8 := by
          change (1 + ((ct.length + 31) / 32 + 1) + ((tb.length + 31) / 32 + 1)) +
            (((ct ++ tb.take 8).length + 31) / 32 + 1) ≤ 2 * (M / 32) + 8
          rw [htbLen']; omega
        have hc2' : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
        refine ⟨?_, ?_, ⟨houtLen, sat_bytes32_of_len_le houtLen⟩, ?_⟩
        · show (aEnc ℓ Pt (.bytes 32) (ct ++ tb.take 8)).length < 2 ^ w
          rw [aEnc_bytes_length]
          exact fits_mono (by omega) hMfit
        · have hio2' : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ct, tb) + 1 ≤
              2 * (M / 32) + 12 := by omega
          dsimp only [opFitsK]
          exact fits_mono (Nat.mul_le_mul_left (16 * w) hio2') hMio
        · rw [hc2']
          have h1 : 1600 * (2 + (atomicPureOps ℓ Pt).ioW .bytesAppend8 (ct, tb)) ≤
              1600 * (2 * (M / 32)) + 16000 := by linarith
          have h2 : 1600 * (2 * (M / 32)) = 100 * (32 * (M / 32)) := by ring
          linarith) <~ (by linarith)
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) (bs : Bytes) => bs.length ≤ M + 8 ∧
      Sat (aEnc ℓ Pt) (B 32) ((M + 8 + 31) / 32, 9 * (M + 8) + 1) bs)
    hwsc hbody).conseq (fun _ hp => hp) (fun _ _ _ h => h) (by linarith)


theorem boolOrE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool} {Ba Bb : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 a) (fun _ _ => True) Ba)
    (hb : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 b) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (boolOrE a b))
      (fun _ _ => True) (Ba + Bb) := by
  have hTrue : SessOK w (aEnc ℓ Pt) A WD P
      (liftSessReE C K Dh encPt encT decT lam I hw0 (.bool true)) (fun _ _ => True) Bb := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.bool true) rfl]
    exact SessOK.ret A WD (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)
  exact liftSessReE_ite_sessOK ha hTrue hb

theorem boolEqE_poly_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool} {Ba Bb : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 a) (fun _ _ => True) Ba)
    (hb : SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 b) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (boolEqE a b))
      (fun _ _ => True) (Ba + Bb) :=
  liftSessReE_ite_sessOK ha hb (liftSessReE_not_sessOK (Q := fun _ _ => True) hb)

theorem bits_mono_poly {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := Nat.add_le_add_right (Nat.log_mono_right h) 1

section PureOpWrappers
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem valFitsW_bytes_small (hw64 : 64 ≤ w) {m : ℕ+} {bs : Bytes} (h : bs.length ≤ 2 ^ 25) :
    ValFitsW w (aEnc ℓ Pt) (B m) bs := by
  change Fits w (aEnc ℓ Pt (.bytes m) bs).length; rw [aEnc_bytes_length]
  exact lt_of_le_of_lt (by omega : 9 * bs.length + 1 ≤ 9 * 2 ^ 25 + 1)
    (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))

private theorem valFitsW_bv_small {k : ℕ} (hw64 : 64 ≤ w) (hk : k ≤ 256)
    (v : BitVec k) : (BitCodec.encode v).length < 2 ^ w := by
  rw [encode_bv_length]
  exact lt_of_le_of_lt hk (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hw64))

theorem bytesLit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m : ℕ+) (xs : Bytes) (hm : m.1 ≤ 4096) (hxs : xs.length ≤ 64)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.bytesLit m xs) .unit))
      (fun _ v => v.length = xs.length ∧ Sat (aEnc ℓ Pt) (B m) ((xs.length + m.1 - 1) / m.1, 9 * xs.length + 1) v)
      (2 ^ 24) :=
  sOpPure_unit_poly_sessOK hw64 hw192 A qc (.bytesLit m xs) .unit (K := 10) (M := 4230) (by norm_num) (by norm_num) rfl
    fun _ _ => by
      dsimp only [Expr.eval, AtomicPureOp.eval]
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit m xs) () ≤ 10 := by change 1 + ((xs.length + 31) / 32 + 1) ≤ 10; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesLit m xs) ≤ 4160 := by change m.1 + xs.length ≤ 4160; omega
      exact ⟨valFitsW_bytes_small hw64 (bs := xs) (by omega), hio, by change m.1 + xs.length + _ ≤ 4230; omega, rfl, sat_bytes_of_len_le m le_rfl⟩

theorem bytesTakeK_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m k : ℕ+) (hm : m.1 ≤ 4096) (hk : k.1 ≤ 4096) {L : ℕ} (hL : L ≤ 2 ^ 24)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (B m)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ bs => bs.length ≤ L) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure (.bytesTakeK m k) a))
      (fun _ v => v.length ≤ k.1 ∧ Sat (aEnc ℓ Pt) (B k) (1, 9 * k.1 + 1) v) (Ba + 1600 * (8400 + L)) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesTakeK m k) (K := 2 ^ 24 + 140) (M := 8400 + L)
    (by norm_num) le_rfl ha fun _ bs _ hbs => by
      have htk : (bs.take k.1).length ≤ k.1 := List.length_take_le k.1 bs
      have hioL : (atomicPureOps ℓ Pt).ioW (.bytesTakeK m k) bs ≤ L + 140 := by
        change ((bs.length + 31) / 32 + 1) + (((bs.take k.1).length + 31) / 32 + 1) ≤ _; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesTakeK m k) ≤ 8192 := by change m.1 + k.1 ≤ 8192; omega
      have hkpos : 0 < k.1 := k.pos
      have hdiv : ((bs.take k.1).length + k.1 - 1) / k.1 ≤ 1 :=
        Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hkpos).mpr (by omega))
      exact ⟨valFitsW_bytes_small hw64 (bs := bs.take k.1) (by omega), by omega, by omega, htk, hdiv,
        by rw [aEnc_bytes_length]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 htk) 1⟩

theorem bytesDrop_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m : ℕ+) (hm : m.1 ≤ 4096) {L : ℕ} (hL : L ≤ 2 ^ 24)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod .nat (B m))} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ L) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure (.bytesDrop m) a))
      (fun _ v => v.length ≤ L ∧ Sat (aEnc ℓ Pt) (B m) ((L + m.1 - 1) / m.1, 9 * L + 1) v) (Ba + 1600 * (4110 + 2 * L)) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesDrop m) (K := 2 * 2 ^ 24 + 8) (M := 4110 + 2 * L)
    (by norm_num) le_rfl ha fun _ ⟨d, bs⟩ _ ⟨hd, hbs⟩ => by
      dsimp only at hd hbs
      have hdr : (bs.drop d).length ≤ L := List.length_drop.trans_le ((Nat.sub_le _ _).trans hbs)
      have hbD : bits d / 256 + 1 ≤ 2 := by
        have := bits_mono_poly (Nat.le_of_lt hd); have : bits (2 ^ 60) ≤ 62 := by decide
        omega
      have hioL : (atomicPureOps ℓ Pt).ioW (.bytesDrop m) (d, bs) ≤ 2 * L + 8 := by
        change (1 + (bits d / 256 + 1) + ((bs.length + 31) / 32 + 1)) + (((bs.drop d).length + 31) / 32 + 1) ≤ _; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesDrop m) ≤ 4097 := by change m.1 + 1 ≤ 4097; omega
      exact ⟨valFitsW_bytes_small hw64 (bs := bs.drop d) (by omega), by omega, by omega, hdr, sat_bytes_of_len_le m hdr⟩

theorem bytesTake_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m : ℕ+) (hm : m.1 ≤ 4096) {L : ℕ} (hL : L ≤ 2 ^ 24)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod .nat (B m))} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ L) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure (.bytesTake m) a))
      (fun _ v => v.length ≤ L ∧ Sat (aEnc ℓ Pt) (B m) ((L + m.1 - 1) / m.1, 9 * L + 1) v) (Ba + 1600 * (4110 + 2 * L)) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesTake m) (K := 2 * 2 ^ 24 + 8) (M := 4110 + 2 * L)
    (by norm_num) le_rfl ha fun _ ⟨d, bs⟩ _ ⟨hd, hbs⟩ => by
      dsimp only at hd hbs
      have htk : (bs.take d).length ≤ L := (List.length_take_le' d bs).trans hbs
      have hbD : bits d / 256 + 1 ≤ 2 := by
        have := bits_mono_poly (Nat.le_of_lt hd); have : bits (2 ^ 60) ≤ 62 := by decide
        omega
      have hioL : (atomicPureOps ℓ Pt).ioW (.bytesTake m) (d, bs) ≤ 2 * L + 8 := by
        change (1 + (bits d / 256 + 1) + ((bs.length + 31) / 32 + 1)) + (((bs.take d).length + 31) / 32 + 1) ≤ _; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesTake m) ≤ 4097 := by change m.1 + 1 ≤ 4097; omega
      exact ⟨valFitsW_bytes_small hw64 (bs := bs.take d) (by omega), by omega, by omega, htk, sat_bytes_of_len_le m htk⟩

theorem bytesLen_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m : ℕ+) (hm : m.1 ≤ 4096) {L : ℕ} (hL : L ≤ 2 ^ 24)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (B m)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ bs => bs.length ≤ L) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.bytesLen m) a)) (fun _ n => n ≤ L) (Ba + 1600 * (220 + L)) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesLen m) (K := 2 ^ 24 + 5) (M := 220 + L)
    (by norm_num) le_rfl ha fun _ bs _ hbs => by
      have hbs24 : bs.length ≤ 2 ^ 24 := hbs.trans hL
      have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      have hbL : bits bs.length / 256 + 1 ≤ 2 := by
        have := bits_mono_poly hbs24; have : bits (2 ^ 24) ≤ 26 := by decide
        omega
      have hioL : (atomicPureOps ℓ Pt).ioW (.bytesLen m) bs ≤ L + 4 := by
        change ((bs.length + 31) / 32 + 1) + (bits bs.length / 256 + 1) ≤ _; omega
      have hbM : bits m.1 ≤ 14 := by
        have := bits_mono_poly hm; have : bits 4096 ≤ 14 := by decide
        omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesLen m) ≤ 200 := by change (m.1 + 31) / 32 + bits m.1 + 1 ≤ 200; omega
      exact ⟨lt_of_le_of_lt hbs24 (lt_of_lt_of_le (by norm_num) h2pow), by omega, by omega, hbs⟩

theorem bytesCat_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m₁ m₂ : ℕ+) (hm₁ : m₁.1 ≤ 4096) (hm₂ : m₂.1 ≤ 4096) {L₁ L₂ : ℕ} (hL₁ : L₁ ≤ 4096) (hL₂ : L₂ ≤ 4096)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod (B m₁) (B m₂))} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
      (fun _ p => p.1.length ≤ L₁ ∧ p.2.length ≤ L₂) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure (.bytesCat m₁ m₂) a))
      (fun _ v => v.length ≤ L₁ + L₂ ∧
        Sat (aEnc ℓ Pt) (B (m₁ + m₂)) (((L₁ + L₂) + (m₁ + m₂).1 - 1) / (m₁ + m₂).1, 9 * (L₁ + L₂) + 1) v)
      (Ba + 2 ^ 24) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesCat m₁ m₂) (K := 600) (M := 8800)
    (by norm_num) (by norm_num) ha fun _ ⟨x, y⟩ _ ⟨hx, hy⟩ => by
      dsimp only at hx hy
      have hxy : (x ++ y).length ≤ L₁ + L₂ := by rw [List.length_append]; omega
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesCat m₁ m₂) (x, y) ≤ 600 := by
        change (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) + (((x ++ y).length + 31) / 32 + 1) ≤ 600; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesCat m₁ m₂) ≤ 8192 := by change m₁.1 + m₂.1 ≤ 8192; omega
      exact ⟨valFitsW_bytes_small hw64 (bs := x ++ y) (by omega), hio, by omega, hxy, sat_bytes_of_len_le (m₁ + m₂) hxy⟩

theorem bytesEq_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (m₁ m₂ : ℕ+) (hm₁ : m₁.1 ≤ 64) (hm₂ : m₂.1 ≤ 64) {L₁ L₂ : ℕ} (hL₁ : L₁ ≤ 64) (hL₂ : L₂ ≤ 64)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod (B m₁) (B m₂))} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a)
      (fun _ p => p.1.length ≤ L₁ ∧ p.2.length ≤ L₂) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure (.bytesEq m₁ m₂) a)) (fun _ _ => True) (Ba + 2 ^ 20) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc (.bytesEq m₁ m₂) (K := 20) (M := 148)
    (by norm_num) (by norm_num) ha fun _ ⟨x, y⟩ _ ⟨hx, hy⟩ => by
      dsimp only at hx hy
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq m₁ m₂) (x, y) ≤ 20 := by
        change (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) + 1 ≤ 20; omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesEq m₁ m₂) ≤ 128 := by change m₁.1 + m₂.1 ≤ 128; omega
      exact ⟨trivial, hio, by omega, trivial⟩

theorem bv256Eq_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod BV256 BV256)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .bv256Eq a)) (fun _ _ => True) (Ba + 16384) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .bv256Eq (K := 4) (M := 6) (by norm_num) (by norm_num) ha
    fun _ _ _ _ => ⟨trivial, le_rfl, le_rfl, trivial⟩

theorem bv512ToBytes64_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ BV512} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) (sOpPure .bv512ToBytes64 a))
      (fun _ bs => bs.length = 64 ∧ Sat (aEnc ℓ Pt) (B 64) (1, 9 * 64 + 1) bs) (Ba + 131072) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .bv512ToBytes64 (K := 5) (M := 69) (by norm_num) (by norm_num) ha
    fun _ v _ _ => by
      have hlen : (CryptoVerification.LibsignalSpqrV1.coinBytes v).length = 64 :=
        CryptoVerification.LibsignalSpqrV1.coinBytes_length v
      have hio : (atomicPureOps ℓ Pt).ioW .bv512ToBytes64 v = 5 := by
        change 2 + (((CryptoVerification.LibsignalSpqrV1.coinBytes v).length + 31) / 32 + 1) = 5; rw [hlen]
      exact ⟨valFitsW_bytes_small hw64 (bs := CryptoVerification.LibsignalSpqrV1.coinBytes v) (by omega), hio.le, by rw [hio]; change 64 + 5 ≤ 69; decide, hlen, sat_bytes_of_len_le 64 hlen.le⟩

theorem bytesToBv256_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ (B 32)} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ bs => bs.length ≤ 32) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .bytesToBv256 a)) (fun _ kv => Sat (aEnc ℓ Pt) BV256 (1, 256) kv) (Ba + 65536) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .bytesToBv256 (K := 3) (M := 35) (by norm_num) (by norm_num) ha
    fun _ bs _ hbs => by
      have hio : (atomicPureOps ℓ Pt).ioW .bytesToBv256 bs ≤ 3 := by change ((bs.length + 31) / 32 + 1) + 1 ≤ 3; omega
      exact ⟨valFitsW_bv_small hw64 le_rfl _, hio, by change 32 + _ ≤ 35; omega, sat_bv256 _⟩

theorem u64ToNat_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ U64} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .u64ToNat a)) (fun _ n => n < 2 ^ 64) (Ba + 131072) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .u64ToNat (K := 3) (M := 67) (by norm_num) (by norm_num) ha
    fun _ v _ _ => by
      have hlt : v.toNat < 2 ^ 64 := v.isLt
      have hb : bits v.toNat / 256 + 1 ≤ 2 := by
        have := bits_mono_poly (Nat.le_of_lt hlt); have : bits (2 ^ 64) ≤ 66 := by decide
        omega
      have hio : (atomicPureOps ℓ Pt).ioW .u64ToNat v ≤ 3 := by change 1 + (bits v.toNat / 256 + 1) ≤ 3; omega
      exact ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hw64), hio, by change 64 + _ ≤ 67; omega, hlt⟩

theorem u32OfNat_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {a : Expr aSessOps Γ .nat} {Ba : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (lReE (by omega) a) (fun _ n => n < 2 ^ 62) Ba) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (lReE (by omega) (sOpPure .u32OfNat a)) (fun _ v => Sat (aEnc ℓ Pt) U32 (1, 32) v) (Ba + 16384) :=
  sOpPure_small_poly_sessOK hw64 hw192 A qc .u32OfNat (K := 3) (M := 4) (by norm_num) (by norm_num) ha
    fun _ n _ hn => by
      have hb : bits n / 256 + 1 ≤ 2 := by
        have := bits_mono_poly (Nat.le_of_lt hn); have : bits (2 ^ 62) ≤ 64 := by decide
        omega
      have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat n ≤ 3 := by change (bits n / 256 + 1) + 1 ≤ 3; omega
      exact ⟨valFitsW_bv_small hw64 (by decide) _, hio, by change 1 + _ ≤ 4; omega, sat_u32 _⟩

end PureOpWrappers


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}


theorem spqrV1Init_poly_sessOK [Inhabited Pt] 
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (sessSpqrKemOp .spqrV1InitOp (.pair (.bool isAlice) (.var .zero))))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (2 * 10 ^ 9) := by
  have ha : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam I (by omega) (.pair (.bool isAlice) (.var .zero)))
      (fun _ va => Sat (aEnc ℓ Pt) (.prod .bool BV256) ((), (1, 256)) va) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact ⟨trivial, hp⟩)
      (fun _ _ _ => le_rfl)
  refine (liftSessReE_spqrOp_poly_sessOK hw64 hPt hℓ A qc hSuite .spqrV1InitOp
    ((), (1, 256)) ha).conseq (fun _ hp => hp) (fun _ _ _ h => h.1) ?_
  have hbeq : (AtomicSpqrKemOp.spqrV1InitOp == AtomicSpqrKemOp.spqrChainAddEpoch) = false := rfl
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [AtomicSpqrKemOp.dom, AtomicSpqrKemOp.cod, SessionPrim.spqrCod, BV256, B, sLayPtK, tyDomBits]
  have hc : 0 + 97 * (24 + (1 + 256)) + (147 + 2) * 2 ^ 23 + 147 + 192 + 33000 ≤ 2 * 10 ^ 9 := by norm_num
  exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33000).trans hc

theorem negotiateInitArg_poly_sessOK [Inhabited Pt] 
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam I (by
          omega) (.pair (sessPureOp (.u8Lit 1#8) .unit)
          (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
            (sessPureOp .bv256ToBytes32 (.var .zero)))))
      (fun _ va => Sat (aEnc ℓ Pt) (.prod ReductionDsl.U8 (.prod U32 (B 32))) ((1, 8), ((1, 32), (1, 9 * 32 + 1))) va)
      (2 ^ 20) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (BV256 :: Γ) (.prod ReductionDsl.U8 (.prod U32 (B 32))) :=
    .pair (sessPureOp (.u8Lit 1#8) .unit)
      (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
        (sessPureOp .bv256ToBytes32 (.var .zero)))
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ _ _ => ?_) (fun ρ _ _ => ?_) (fun ρ _ _ => ?_)
  · have hm8 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) () + 1) < 2 ^ 64 := by
      have : (atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) () = 2 := rfl
      rw [this]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hm32 : 16 * w * ((atomicPureOps ℓ Pt).ioW
        (.u32Lit (if isAlice then 0#32 else 1#32)) () + 1) < 2 ^ 64 := by
      have : (atomicPureOps ℓ Pt).ioW (.u32Lit (if isAlice then 0#32 else 1#32)) () = 2 := rfl
      rw [this]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hmbv : ∀ x : BitVec 256, 16 * w * ((atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x + 1) < 2 ^ 64 := fun x => by
      have hlen : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length = 32 := by
        change (CryptoGames.HMAC.keyToBytes32 x).length = 32
        simp [CryptoGames.HMAC.keyToBytes32]
      have hio : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x = 3 := by
        change 1 + (((AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length + 31) / 32 + 1) = 3
        rw [hlen]
      rw [hio]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hv8 : ValFitsW w (aEnc ℓ Pt) ReductionDsl.U8 (1#8) :=
      lt_of_lt_of_le (by show (BitCodec.encode (1#8)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
    have hv32 : ValFitsW w (aEnc ℓ Pt) U32 (if isAlice then 0#32 else 1#32) :=
      lt_of_lt_of_le (by show (BitCodec.encode (_ : BitVec 32)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
    have hvbv : ∀ x : BitVec 256, ValFitsW w (aEnc ℓ Pt) (B 32) (CryptoGames.HMAC.keyToBytes32 x) := fun x => by
      have hlen : (CryptoGames.HMAC.keyToBytes32 x).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
      show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 x)).length < 2 ^ w
      rw [aEnc_bytes_length, hlen]
      exact lt_of_lt_of_le (by norm_num) h2pow
    exact ⟨⟨trivial, hv8, lt_of_lt_of_le hm8 h2pow⟩, ⟨trivial, hv32, lt_of_lt_of_le hm32 h2pow⟩,
      ⟨trivial, hvbv _, lt_of_lt_of_le (hmbv _) h2pow⟩⟩
  · rcases ρ with (_ | ⟨k, _⟩)
    refine ⟨⟨le_rfl, by change (BitCodec.encode (1#8)).length ≤ 8; rw [encode_bv_length]⟩,
      ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩, ?_⟩
    have hlen : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
    refine ⟨?_, ?_⟩
    · change ((CryptoGames.HMAC.keyToBytes32 k).length + 31) / 32 ≤ 1
      rw [hlen]
    · show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 k)).length ≤ 9 * 32 + 1
      rw [aEnc_bytes_length, hlen]
  · rcases ρ with (_ | ⟨k, ρ₀⟩)
    have h1 := exprWork_pureOp_step hw64 qc (.u8Lit 1#8) .unit (Env.cons k ρ₀)
    have h2 := exprWork_pureOp_step hw64 qc (.u32Lit (if isAlice then 0#32 else 1#32)) .unit (Env.cons k ρ₀)
    have h3 := exprWork_pureOp_step hw64 qc .bv256ToBytes32 (.var .zero) (Env.cons k ρ₀)
    have hlen : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
    have hio3 : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 ((Expr.var Var.zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval
          (Env.cons k ρ₀)) = 3 := by
      change 1 + (((CryptoGames.HMAC.keyToBytes32 k).length + 31) / 32 + 1) = 3
      rw [hlen]
    have hc1 : (atomicPureOps ℓ Pt).cost (.u8Lit 1#8) = 1 := rfl
    have hc2 : (atomicPureOps ℓ Pt).cost (.u32Lit (if isAlice then 0#32 else 1#32)) = 1 := rfl
    have hc3 : (atomicPureOps ℓ Pt).cost .bv256ToBytes32 = 32 := rfl
    have hio1 : (atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval
          (Env.cons k ρ₀)) = 2 := rfl
    have hio2 : (atomicPureOps ℓ Pt).ioW (.u32Lit (if isAlice then 0#32 else 1#32))
        ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval (Env.cons k ρ₀)) = 2 := rfl
    have hw0_u : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f (Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _) (Env.cons k ρ₀) = 0 := rfl
    have hw0_v : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f (Expr.var Var.zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _)
        (Env.cons k ρ₀) = 0 := rfl
    rw [hw0_u, hc1, hio1] at h1
    rw [hw0_u, hc2, hio2] at h2
    rw [hw0_v, hc3, hio3] at h3
    have heq_w : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f argE (Env.cons k ρ₀) = exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
          (sessPureOp (.u8Lit 1#8) .unit) (Env.cons k ρ₀) +
        (exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
            (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit) (Env.cons k ρ₀) +
          exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
            (sessPureOp .bv256ToBytes32 (.var .zero)) (Env.cons k ρ₀)) := by
      dsimp only [argE]
      generalize (spqrSiteD1600 (w := w) (by omega) qc).f = wf
      rfl
    rw [heq_w]
    exact (Nat.add_le_add h1 (Nat.add_le_add h2 h3)).trans (by norm_num)

theorem braidScrut_poly_sessOK [Inhabited Pt] 
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam I (by
            omega) (.snd (sessSpqrKemOp .spqrNegotiateInit (.pair (sessPureOp (.u8Lit 1#8) .unit)
            (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
              (sessPureOp .bv256ToBytes32 (.var .zero)))))))
      (fun _ y => ∀ x, y = some x → Sat (aEnc ℓ Pt) (.opt (B 32)) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x)
      (25 * 10 ^ 8) := by
  have hArg := negotiateInitArg_poly_sessOK hw64 hw192 C K Dh encPt encT decT lam A qc (Γ := Γ) isAlice
  have hSpqr := liftSessReE_spqrOp_poly_sessOK hw64 hPt hℓ A qc hSuite
    .spqrNegotiateInit ((1, 8), ((1, 32), (1, 9 * 32 + 1))) hArg
  refine (liftSessReE_snd_sessOK hSpqr (fun _ p hp => ?_)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) ?_
  · intro x hx
    have hs2 := hp.1.2
    rw [hx] at hs2
    exact hs2
  · have hbeq : (AtomicSpqrKemOp.spqrNegotiateInit == AtomicSpqrKemOp.spqrChainAddEpoch) = false := rfl
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [AtomicSpqrKemOp.dom, AtomicSpqrKemOp.cod, SessionPrim.spqrCod, ReductionDsl.U8,
      U32, B, sLayPtK, tyDomBits]
    have hconst : 2 ^ 20 + 97 * (24 + (8 + (32 + (9 * 32 + 1)))) + (25 + (147 + 35 + 35) + 12 + 2) * 2 ^ 23 +
        (25 + (147 + 35 + 35) + 12) + 192 + 33000 ≤ 25 * 10 ^ 8 := by norm_num
    exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33000).trans hconst

theorem emptyBytes32_poly_sessOK 
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) (sessPureOp (.bytesLit 32 []) .unit))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (2 ^ 20) := by
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
  · exact (optBytesLitE_ok (C := C) (K_ml := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 hw192 hPt qc (some []) (by intro _ h; cases h; decide) ρ).1
  · refine ⟨by show (([] : Bytes).length + 31) / 32 ≤ outerPrimCap ℓ / 9 + 1; exact Nat.zero_le _, ?_⟩
    show (aEnc ℓ Pt (.bytes 32) ([] : Bytes)).length ≤ outerPrimCap ℓ
    rw [aEnc_bytes_length, List.length_nil]
    dsimp only [outerPrimCap]
    exact (by norm_num : 9 * 0 + 1 ≤ 2 ^ 23).trans (Nat.le_add_left _ _)
  · have hok := (optBytesLitE_ok (C := C) (K_ml := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 hw192 hPt qc (some []) (by intro _ h; cases h; decide) ρ).2.2
    have heq_opt : exprWork (spqrSiteD1600 (w := w) (by omega) qc).f (sessPureOp (.bytesLit 32 []) .unit) ρ =
      exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
        (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (some [])) ρ := by
      generalize (spqrSiteD1600 (w := w) (by omega) qc).f = wf
      rfl
    rw [heq_opt]
    exact hok

theorem initV1BraidSt_poly_sessOK [Inhabited Pt] 
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam I (by
          omega) (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) isAlice (.var .zero)))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (25 * 10 ^ 8 + 2 ^ 20) := by
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [initV1BraidStAtomicE]
  refine liftSessReE_caseOpt_sessOK (Qa := fun _ x => Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp x)
    (Be := 25 * 10 ^ 8) (Bbody := 2 ^ 20)
    (braidScrut_poly_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam A qc hSuite isAlice)
    (emptyBytes32_poly_sessOK hw64 hw192 hPt C K Dh encPt encT decT lam A qc) ?_
  · have hVar0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
        (fun ρ' : Env (.opt (B 32) :: BV256 :: Γ) =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ')) ∧
            Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp (envHd ρ'))
        (liftSessReE C K Dh encPt encT decT lam I (by omega) (.var .zero))
        (fun _ y => ∀ x, y = some x → Sat (aEnc ℓ Pt) (B 32) pqShp x) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ _ _ => trivial)
        (fun ρ' hp' _ x hx => by
          rcases ρ' with (_ | ⟨v, _⟩)
          have hs : Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp v := hp'.2
          have hv : v = some x := hx
          rw [hv] at hs
          exact hs)
        (fun _ _ _ => le_rfl)
    have hSome0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
        (fun ρ'' : Env (B 32 :: .opt (B 32) :: BV256 :: Γ) =>
          (Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl (envTl ρ''))) ∧ Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp (envHd (envTl ρ''))) ∧
          Sat (aEnc ℓ Pt) (B 32) pqShp (envHd ρ''))
        (liftSessReE C K Dh encPt encT decT lam I (by omega) (.var .zero))
        (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (2 ^ 20) := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (spqrSiteD1600 (w := w) (by omega) qc) (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨bs, _⟩); exact hp''.2)
        (fun _ _ _ => Nat.zero_le _)
    exact (liftSessReE_caseOpt_sessOK (Qa := fun _ bs => Sat (aEnc ℓ Pt) (B 32) pqShp bs)
      (Be := 0) (Bbody := 2 ^ 20) hVar0
      (emptyBytes32_poly_sessOK hw64 hw192 hPt C K Dh encPt encT decT lam A qc)
      hSome0) <~ (Nat.zero_add _).le


end AutoVars

end PureAuxHelpers

end Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux
