/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported fsRouterOpW_pure_le / fsRouterOpW_tbl_le / routerHooks_fs_sound_core signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import fsAuthCapK and fsAuthCapIn appear in exported fsAuthBsome and budget theorem signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks, maxWNat, ofCaps, slotAdShp, fig8PubAdShp, wireSaltCtShp, and wireSignalHdrShp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import aeadKDecSomeWork and router budget functions appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import sessPureHooks and sessDynKit appear in exported fsPureOpW and soundness signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Shared FS Router Operator Weights, Soundness & Work Bounds (`Session/RouterSOKBase`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to `Specifications/`).

Factors the shared tight router operator cost tables (`fsPureOpW`, `fsRouterOpW`, `fsAuthBsome`),
their `RouterHooks.Sound` soundness dischargers (`fsRouterOpW_pure_le`, `fsRouterOpW_tbl_le`,
`routerHooks_fs_sound_core`), `aeadKDecSomeWork_fs_le`, and the shared per-subroutine router
work-budget inequalities consumed by both `OuterDFFsRouterSOK` (`#56`) and `RedFSAuthPkgInst` (`#47`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (B BV128 BV256 Expr IdKey Ops PK PlainT PtT Sig Ty U32 U8 Var atomicFig8Ops
  atomicFsOps atomicPureOps atomicSig atomicSymOps derivedMsgKeysT fsaeadHeaderIface
  wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RouterSOKBase

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKEncExpr chainGenExpr eqFig8PubAdExpr
  eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr idKeyLitExpr
  lHeaderExpr lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr
  saltOfSlotAdExpr signalEncodeSerOnlyExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsExpr)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessBaseWireBij
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (LiftOpHooks aExprL aWorkL mkFig8CapHooks
  mkFig8OpHooks)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (sessOpTag_len_grp sessOpTag_len_sym_hmac1
  sessOpTag_len_sym_nonHmac)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primQueryBnd_fs_opCap
  primQueryBnd_opCap_eqs)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_bytes_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (fsAuthCapIn fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterHooks fig8PubAdShp hybRecShp
  lpubShp maxWNat ofCaps slotAdShp wireSaltCtShp wireSignalHdrShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (aeadKDecParseBudget
  aeadKDecParseScrutExpr aeadKDecSomeBodyExpr aeadKDecSomeWork aeadRDecOfKdBudget aeadREncBudget
  anyInTransitAsymBudget anyInTransitAtomE eqPlainBudget findInTransitAsymBudget
  findInTransitAtomE genStepKcBudget genUpToBudget hybHsShp lPubZeroBudget prgGenOpBudget
  routerHooks_sound_of_sessWireAnsA_le sampleIdealBudget sampleIdeal_appE sampleIdeal_initE
  sampleIdeal_lHdrBody0 sampleIdeal_u64E slotKeyBudget)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  isSessPureOverride ofCapAndNat sessPureHooks sessPureHooks_sound sessPureShp setBaseE)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (saltSlotShp)

/-! ## §1. Tight Router Operator Weights (`fsPureOpW`, `fsRouterOpW`, `fsAuthBsome`) -/

private theorem bits_lt256_of_fits {w k : ℕ} (hw192 : w ≤ 192) (hk : Fits w k) :
    ReductionDsl.bits k / 256 = 0 := by
  have hlt : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw192)
  unfold ReductionDsl.bits
  by_cases h0 : k = 0
  · subst h0; decide
  · have hlog : Nat.log 2 k < 192 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hlt
    omega

/-- Tight shape-indexed pure-op cost bound on `AtomicPureOp`. -/
@[expose] def fsPureOpW (ℓ w : ℕ) (Pt : Type) :
    (p : ReductionDsl.AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ
  | .bytesEq m1 m2, s | .pbytesEq m1 m2, s =>
      1377 * ((m1 : ℕ) + (m2 : ℕ)) + 1377 * (min (s.1.2 / 9) (s.2.2 / 9) / w + 1)
  | .bytesAppend8, s | .bytesAppend16, s =>
      1377 * (2 + 2 * (s.1.2 / 288) + s.2.2 / 288 + 10)
  | .bytesTake m, s | .bytesDrop m, s =>
      1377 * ((m : ℕ) + 2 * (s.2.2 / 288) + 10)
  | .bytesTakeK m k, s => 1377 * ((m : ℕ) + (k : ℕ) + 2 * (s.2 / 288) + 6)
  | .bytesLen m, s => 1377 * (((m : ℕ) + 31) / 32 + ReductionDsl.bits m + 2 * (s.2 / 288) + 8)
  | .signalMsgParse, s => 1377 * ((ℓ / 32 + 18) + 4 * (s.2 / 288) + 24)
  | .bytesLit m v, _ | .pbytesLit m v, _ => 1377 * ((m : ℕ) + 2 * v.length + 6)
  | .u8Lit _, _ | .u32Lit _, _ | .pu32Lit _, _ | .u64Lit _, _
  | .bv128Lit _, _ | .bv256Lit _, _ | .bv512Lit _, _
  | .u8Eq, _ | .u8Lt, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .pu32Eq, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _
  | .bv128Eq, _ | .bv128Xor, _ | .bv256Eq, _ | .pkEq, _ | .idKeyEq, _
  | .u8OfNat, _ | .u32OfNat, _ | .pu32OfNat, _ | .u64OfNat, _
  | .u8ToNat, _ | .u32ToNat, _ | .pu32ToNat, _ | .u64ToNat, _
  | .pu32ToU32, _ | .u32ToPu32, _ | .u64Trunc8, _ | .u32BeBytes, _ | .u64LeBytes, _
  | .bv128ToBytes16, _ | .bv256ToBytes32, _ | .bv256ToPbytes32, _
  | .idKeySerialize, _ | .pkSerialize, _ => 200000
  | .bytesToU64Le, s | .bytesToBv128, s | .bytesToBv256, s | .pbytesToBv256, s
  | .idKeyOfPbytes, s | .pkOfPbytes, s => 1377 * (40 + s.2 / 288)
  | .plainDefault, _ | .plainToBytes, _ | .plainEq, _ => 1377 * (4 * (ℓ / 32) + 16)
  | p, s => 1377 * ((atomicPureOps ℓ Pt).cost p + (sessPureHooks ℓ Pt).opIo p s)

/-- Tight shape-indexed operator cost bound on `atomicFig8Ops` against `fsQC` (`sessOpAnsCap ℓ`). -/
@[expose] def fsRouterOpW (ℓ w : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ
  | .inl (.inl p), s => fsPureOpW ℓ w Pt p s
  | .inl (.inr (.inl .ptEncPk)), _ => 3200000
  | .inl (.inr (.inr sm)), s =>
      match sm, s with
      | .aes256CbcEnc, _ => 54812 * ℓ + 50000000
      | .aes256CbcDec, s => 97 * s.2.2.2 + 54036 * ℓ + 50000000
      | .signalMsgEncode, s => 97 * (s.2.1.2 + s.2.2.1.2 + s.2.2.2.1.2) + 54036 * ℓ + 50000000
      | .signalMsgVerifyMac, s => 97 * (s.1.2 + s.2.1.2) + 3300000
      | .hmacSha256Op m, s =>
          97 * ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2) + 3300000
      | _, _ => 3300000
  | .inr _, _ => 3300000

/-- Tight joint-conservation `Bsome` bound for `aeadKDecSomeWork` at `capQ = fsAuthCapIn ℓ n + 72`. -/
@[expose] def fsAuthBsome (ℓ n : ℕ) : ℕ :=
  let capQ := fsAuthCapIn ℓ n + 72
  194 * capQ + 1377 * (2 * (capQ / 288) + (capQ + 74) / 576) + 54036 * ℓ + 62000000

private theorem bytes_io_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (B (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (B m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.bytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_bytes_length] at he; omega

private theorem pbytes_len_le_se {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+}
    {s : ℕ × ℕ} {x : (ReductionDsl.PB (ℓ := ℓ) (Pt := Pt) m).denote}
    (hx : Sat (aEnc ℓ Pt) (ReductionDsl.PB m) s x) :
    x.length ≤ s.2 / 9 ∧ (x.length + 31) / 32 + 1 ≤ s.2 / 288 + 2 := by
  have he : (aEnc ℓ Pt (.pbytes m) x).length ≤ s.2 := hx.2
  rw [aEnc_pbytes_length] at he; omega

/-! ## §2. `fsRouterOpW` Soundness (`fsRouterOpW_pure_le`, `fsRouterOpW_tbl_le`, `routerHooks_fs_sound_core`) -/

section RouterSound

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
local notation "FsReI(" h ")" =>
  reSampI FsBI (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)
local notation "OPW" =>
  fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
local notation "FSQC(" h ")" =>
  fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w h n q

/-- Pure-op work bound equating `sessDynKit.W.f` against `fsRouterOpW` on `AtomicPureOp`. -/
theorem fsRouterOpW_pure_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {hw0 : 0 < w}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (FsReI(hw0))} (hfin : GsuppFiniteAll _ Af)
    (p : ReductionDsl.AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
    (x : ((atomicPureOps ℓ Pt).dom p).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (hfx : ValFitsW w (aEnc ℓ Pt) _ x) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.f
      (.inl (.inl (.inl (.inl p)))) x ≤ OPW (.inl (.inl p)) s := by
  have hgp := (sessPureHooks_sound ℓ Pt (fun a => (hPt a).trans (by omega)) p s x hx).2
  change 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x ≤ fsPureOpW ℓ w Pt p s
  cases p with
  | bytesEq _ _ | pbytesEq _ _ =>
    have h1 := id (by first | exact (bytes_io_le_se hx.1).1 | exact (pbytes_len_le_se hx.1).1)
    have h2 := id (by first | exact (bytes_io_le_se hx.2).1 | exact (pbytes_len_le_se hx.2).1)
    have hm : min x.1.length x.2.length / w ≤ min (s.1.2 / 9) (s.2.2 / 9) / w :=
      Nat.div_le_div_right (le_min ((Nat.min_le_left _ _).trans h1) ((Nat.min_le_right _ _).trans h2))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost, compSz]; omega
  | bytesAppend8 | bytesAppend16 =>
    have h1 := (bytes_io_le_se hx.1).1; have h2 := (bytes_io_le_se hx.2).1
    have hl : ∀ k, (x.1 ++ x.2.take k).length ≤ x.1.length + k := fun k => by
      rw [List.length_append]; have := List.length_take_le k x.2; omega
    have _ := hl 8; have _ := hl 16
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesTake _ | bytesDrop _ =>
    have hb := bits_lt256_of_fits hw192 hfx.1; have h2 := (bytes_io_le_se hx.2).1
    have ht : (x.2.take x.1).length ≤ x.2.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    have hd : (x.2.drop x.1).length ≤ x.2.length := by rw [List.length_drop]; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesTakeK _ k =>
    have h1 := (bytes_io_le_se hx).1
    have ht : (x.take k).length ≤ x.length := by rw [List.length_take]; exact Nat.min_le_right _ _
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesLen _ =>
    have h1 := (bytes_io_le_se hx).1
    have hbits : ReductionDsl.bits x.length / 256 ≤ s.2 / 288 + 1 := by
      unfold ReductionDsl.bits; by_cases h0 : x.length = 0
      · rw [h0]; simp
      · have := Nat.log_le_self 2 x.length; omega
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | signalMsgParse =>
    have h1 := (bytes_io_le_se hx).1
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse x ≤ 2 * (x.length / 32) + 24 := by
      change ((x.length + 31) / 32 + 1) +
        (Ty.opt ReductionDsl.signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse x) ≤ _
      cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse x with
      | none => change ((x.length + 31) / 32 + 1) + 1 ≤ _; omega
      | some parsed =>
        rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
        have hsum := signalMsgParse_eval_sum_le ℓ Pt x hres
        have haio : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤ (optBytesLen addr? + 31) / 32 + 2 := by
          cases addr? with
          | none => change 1 ≤ _; dsimp only [optBytesLen]; omega
          | some a => change 1 + ((a.length + 31) / 32 + 1) ≤ _; dsimp only [optBytesLen]; omega
        change ((x.length + 31) / 32 + 1) + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) +
          (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) +
            (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr?)))) ≤ _; omega
    have hdiv : x.length / 32 ≤ s.2 / 288 :=
      (Nat.div_le_div_right h1).trans_eq (Nat.div_div_eq_div_mul s.2 9 32)
    have hcsz : compSz ℓ Pt w .signalMsgParse x = (atomicPureOps ℓ Pt).ioW .signalMsgParse x := rfl
    dsimp only [fsPureOpW, ReductionDsl.AtomicPureOp.cost]; rw [hcsz]; omega
  | bytesLit _ _ | pbytesLit _ _ | u8Lit _ | u32Lit _ | pu32Lit _ | u64Lit _
  | bv128Lit _ | bv256Lit _ | bv512Lit _ | u8Eq | u8Lt | u32Eq | u32Lt | u32Add | u32Sub
  | pu32Eq | u64Eq | u64Lt | u64Add | u64Sub | bv128Eq | bv128Xor | bv256Eq | pkEq | idKeyEq
  | pu32ToU32 | u32ToPu32 | u64Trunc8 | plainDefault | plainEq =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | u8ToNat | u32ToNat | pu32ToNat | u64ToNat =>
    have hb : ReductionDsl.bits (by first | exact BitVec.toNat x | exact UInt32.toNat x) / 256 = 0 :=
      bits_lt256_of_fits (w := 64) (by norm_num)
        (by first | exact BitVec.isLt x | exact lt_trans (BitVec.isLt x) (by decide)
                  | exact lt_trans (UInt32.toNat_lt x) (by decide))
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | u32BeBytes | u64LeBytes | bv128ToBytes16 | bv256ToBytes32 | bv256ToPbytes32
  | idKeySerialize | pkSerialize | plainToBytes =>
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]
    simp only [CryptoGames.HMAC.toBEBytes, ReductionDsl.toLEBytes,
      CryptoGames.HMAC.keyToBytes32, SignalPqxdh.word256ToBytes, IdentityKey.serialize,
      PublicKey.serialize, List.length_ofFn, List.length_cons, List.Vector.toList_length]
    omega
  | u8OfNat | u32OfNat | pu32OfNat | u64OfNat =>
    have hb := bits_lt256_of_fits hw192 hfx
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | bytesToU64Le | bytesToBv128 | bytesToBv256 =>
    have h1 := (bytes_io_le_se hx).2
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | idKeyOfPbytes | pkOfPbytes | pbytesToBv256 =>
    have h1 := (pbytes_len_le_se hx).2
    dsimp only [fsPureOpW, atomicPureOps, ReductionDsl.AtomicPureOp.cost,
      ReductionDsl.AtomicPureOp.eval, compSz, Ops.ioW, Ty.io, ReductionDsl.AtomicSort.io]; omega
  | _ => dsimp only [fsPureOpW, compSz]; omega

section TblLe

attribute [local irreducible] Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight

private theorem sessDynKit_Wq_eq (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Af : AnsPred (FsReI(by omega))} (hfin : GsuppFiniteAll _ Af)
    (qc : QueryCode FsBI) (g : (FsBI).Tag) (x : ((FsBI).dom g).denote) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q g x = qc.XQ g x + 6 := rfl

local macro "pb_close1" pb:ident "," af:ident "," hf:ident "," h1:term "," e1:term : tactic =>
  `(tactic| (
    dsimp only [fsQC]; have hpb := $h1
    dsimp only [$pb:ident, primQueryBnd_fs_opCap] at hpb; dsimp only [fsRouterOpW]
    rw [$e1:term] at hpb; exact hpb.trans (by clear! $af:ident $hf:ident; omega)))

local macro "pb_close2" pb:ident "," af:ident "," hf:ident "," h1:term "," e1:term "," e2:term : tactic =>
  `(tactic| (
    dsimp only [fsQC]; have hpb := $h1
    dsimp only [$pb:ident, primQueryBnd_fs_opCap] at hpb; dsimp only [fsRouterOpW]
    rw [$e1:term, $e2:term] at hpb; exact hpb.trans (by clear! $af:ident $hf:ident; omega)))

/-- Table-lifted primitive-op query cost bound equating `sessDynKit.W.q` against `fsRouterOpW`. -/
theorem fsRouterOpW_tbl_le (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {hw0 : 0 < w}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Af : AnsPred (FsReI(hw0))} (hfin : GsuppFiniteAll _ Af)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
      decT lam (.inl (.inl o))).isSome = true)
    (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (_hfx : ValFitsW w (aEnc ℓ Pt) _ x) :
    (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.q
      (.inl ⟨.inl (.inl o), h⟩) x ≤ OPW o s := by
  have hPt768 : ∀ a : Pt, (BitCodec.encode a).length ≤ 768 := fun a => (hPt a).trans (by omega)
  obtain ⟨hqPtEnc, _, hqDerive, hqAesEnc, hqSigBase, hqSigSlope, hqMacBase, hqMacSlope,
    hqDecBase, hqDecSlope, hqPtBase, hqPtLam, hqPtDh, hqExtPrf, hqRootExp, hqPtEq, _⟩ :=
    primQueryBnd_opCap_eqs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0
      (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight
        (ℓ := ℓ) (Pt := Pt) w hw0 (fsAnsCap ℓ q n) fsCapNat) hw64 hw192 hfin hPt768
  let hPB := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := fsCapNat) hw0 hw64 hw192 (fsAnsCap ℓ q n) hfin hPt768
  have hB32 : ∀ (bs : Bytes) (sb : Shp (B (ℓ := ℓ) (Pt := Pt) 32)),
      Sat (aEnc ℓ Pt) (B 32) sb bs → 9 * bs.length + 1 ≤ sb.2 := fun bs sb hb => by
    have h1 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ sb.2 := hb.2; rwa [aEnc_bytes_length] at h1
  have hOptB : ∀ (addr : Option (List (BitVec 8))) (sb : Shp (.opt (B 32))),
      Sat (aEnc ℓ Pt) (.opt (B 32)) sb addr →
      9 * Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen addr ≤ sb.2 := by
    intro addr sb ha; cases addr with
    | none => exact Nat.zero_le _
    | some bs =>
      have := hB32 bs sb ha
      dsimp only [Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen]; omega
  have hCapOp : ∀ (o' : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (ho' : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
        decT lam (.inl (.inl o'))).isSome = true)
      (so : SessOp)
      (hTag : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := fsaeadHeaderIface ℓ Pt) (.inl ⟨.inl (.inl o'), ho'⟩) = some so)
      (y : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o').denote) (L B : ℕ),
      (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fsaeadHeaderWireBij ℓ Pt)).toQ (.inl ⟨.inl (.inl o'), ho'⟩) y)).length ≤ L →
      97 * L + 3002 * sessOpAnsCap ℓ so + w + 100000 ≤ B →
      (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.q (.inl ⟨.inl (.inl o'), ho'⟩) y ≤ B :=
    fun o' ho' so hTag y L B hLen hLe => by
      refine (sessDynKit_Wq_eq hw64 hw192 hfin _ _ _).trans_le ?_
      dsimp only [fsQC, fsSessQueryCode_opCap]
      have hm := mkSessQueryCodeOfChal_opCap_prim_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ)
        (Computational.Proofs.WordRAM.Session.Fig8TightCodecs.fsChalQC_tight
          (ℓ := ℓ) (Pt := Pt) w hw0 (fsAnsCap ℓ q n) fsCapNat) (.inl ⟨.inl (.inl o'), ho'⟩) so hTag y
      have hBound : 97 * L + (3002 * sessOpAnsCap ℓ so + w + 8000) ≤ B :=
        le_trans (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hLe
      exact hm.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 97 hLen) _).trans hBound)
  have hQEnc : ∀ (so : SessOp) (v2 : SessOp.Dom ℓ Pt so),
      (BitCodec.encode (Sum.inl (⟨so, v2⟩ : (sessPrimSpec ℓ Pt).Domain) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length =
        1 + ((BitCodec.encode so).length + (BitCodec.encode v2).length) := by
    intro so v2; rw [encode_sum_inl, List.length_cons]
    change (BitCodec.encode so ++ BitCodec.encode v2).length + 1 = _; rw [List.length_append]; omega
  have hFixed : ∀ (so : SessOp) (v2 : SessOp.Dom ℓ Pt so) (L : ℕ),
      (BitCodec.encode so).length ≤ 40 → (BitCodec.encode v2).length + 45 ≤ L →
      (BitCodec.encode (Sum.inl (⟨so, v2⟩ : (sessPrimSpec ℓ Pt).Domain) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ L :=
    fun so v2 L ht hv => by have := hQEnc so v2; clear * - this ht hv; omega
  have hFixedOp : ∀ (o' : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (ho' : (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT
        decT lam (.inl (.inl o'))).isSome = true)
      (so : SessOp)
      (hTag : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := fsaeadHeaderIface ℓ Pt) (.inl ⟨.inl (.inl o'), ho'⟩) = some so)
      (y : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o').denote)
      (v2 : SessOp.Dom ℓ Pt so) (L B : ℕ),
      (sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fsaeadHeaderWireBij ℓ Pt)).toQ (.inl ⟨.inl (.inl o'), ho'⟩) y = Sum.inl ⟨so, v2⟩ →
      (BitCodec.encode so).length ≤ 40 → (BitCodec.encode v2).length + 45 ≤ L →
      97 * L + 3002 * sessOpAnsCap ℓ so + w + 100000 ≤ B →
      (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W.q (.inl ⟨.inl (.inl o'), ho'⟩) y ≤ B :=
    fun o' ho' so hTag y v2 L B hEq ht hv hB =>
      hCapOp o' ho' so hTag y L B (hEq ▸ hFixed so v2 L ht hv) hB
  rcases o with ((p | (pe | sm)) | grp)
  · cases h
  · cases pe; pb_close1 hPB, Af, hfin, hPB.ok_ptEnc x, hqPtEnc
  · cases sm with
    | deriveMsgKeys =>
      rcases x with ⟨seed, ctr, salt?⟩; pb_close1 hPB, Af, hfin, hPB.ok_derive (seed, ctr, salt?), hqDerive
    | aes256CbcEnc =>
      rcases x with ⟨k, iv, m⟩; pb_close1 hPB, Af, hfin, hPB.ok_aesEnc (k, iv, m), hqAesEnc
    | aes256CbcDec =>
      rcases x with ⟨k, iv, ct⟩; have _ := hB32 ct s.2.2 hx.2.2
      pb_close2 hPB, Af, hfin, hPB.ok_aesDec k iv ct, hqDecSlope, hqDecBase
    | signalMsgEncode =>
      rcases x with ⟨⟨ver, rk, cnt, prev⟩, ct, pq, addr, idA, idB, mk⟩
      have _ := hB32 ct s.2.1 hx.2.1; have _ := hB32 pq s.2.2.1 hx.2.2.1
      have _ := hOptB addr s.2.2.2.1 hx.2.2.2.1
      pb_close2 hPB, Af, hfin, hPB.ok_sigEnc (ver, rk, cnt, prev) ct pq addr idA idB mk, hqSigBase, hqSigSlope
    | signalMsgVerifyMac =>
      rcases x with ⟨wire, addr, idA, idB, mk⟩
      have _ := hB32 wire s.1 hx.1; have _ := hOptB addr s.2.1 hx.2.1
      pb_close2 hPB, Af, hfin, hPB.ok_mac wire addr idA idB mk, hqMacBase, hqMacSlope
    | hmacSha256Op m =>
      rcases x with ⟨ck, bs⟩
      refine hCapOp _ h (.sym (.hmacSha256Op m)) rfl (ck, bs)
        ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length + s.2.2 + 260) _ ?_
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
      have hbs : (BitCodec.encode bs).length ≤ s.2.2 := by
        have h1 : (aEnc ℓ Pt (.bytes m) bs).length ≤ s.2.2 := hx.2.2
        rw [aEnc_bytes_length] at h1; rw [encode_bytes_length]; clear * - h1; omega
      have hlen := hQEnc (.sym (.hmacSha256Op m)) (ck, bs)
      change _ = 1 + ((BitCodec.encode (SessOp.sym (.hmacSha256Op m))).length +
        (BitCodec.encode (ck, bs)).length) at hlen
      rw [encode_prod_length, encode_bitVec_length] at hlen; dsimp only at hlen
      change (BitCodec.encode (Sum.inl ⟨SessOp.sym (.hmacSha256Op m), (ck, bs)⟩ :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ _
      clear * - hbs hlen; omega
    | sessionKeyPairGen =>
      let y : BitVec 256 := x
      exact hFixedOp _ h (.sym .sessionKeyPairGen) rfl x y 310 _ rfl
        (sessOpTag_len_sym_nonHmac .sessionKeyPairGen fun _ hc => by cases hc)
        (by rw [show (BitCodec.encode (α := SessOp.Dom ℓ Pt (.sym .sessionKeyPairGen)) y).length =
          (BitCodec.encode y).length from rfl, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
    | sessionRootCreateChain =>
      rcases x with ⟨rk, pk, priv⟩
      exact hFixedOp _ h (.sym .sessionRootCreateChain) rfl (rk, pk, priv) (rk, pk, priv) 820 _ rfl
        (sessOpTag_len_sym_nonHmac .sessionRootCreateChain fun _ hc => by cases hc)
        (by have := encode_publicKey_length pk; simp only [encode_prod_length, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
    | chainStep | aes256EncBlock | aes256DecBlock =>
      rcases x with ⟨a, b⟩
      exact hFixedOp _ h (.sym _) rfl (a, b) (a, b) 450 _ rfl
        (sessOpTag_len_sym_nonHmac _ fun _ hc => by cases hc)
        (by simp only [encode_prod_length, encode_bitVec_length]; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)
  · cases grp with
    | ptBase => pb_close1 hPB, Af, hfin, hPB.ok_ptBase x, hqPtBase
    | ptLam => pb_close1 hPB, Af, hfin, hPB.ok_ptLam x, hqPtLam
    | ptDh => pb_close1 hPB, Af, hfin, hPB.ok_ptDh x, hqPtDh
    | extractPrfTag => pb_close1 hPB, Af, hfin, hPB.ok_extractPrf x, hqExtPrf
    | rootExpandPrg => pb_close1 hPB, Af, hfin, hPB.ok_rootExpand x, hqRootExp
    | ptEq => pb_close1 hPB, Af, hfin, hPB.ok_ptEq x, hqPtEq
    | ptIsZero | ptEncBytes =>
      exact hFixedOp _ h (.grp _) rfl x x 560 _ rfl (sessOpTag_len_grp _) (by have := hPt x; omega)
        (by dsimp only [fsRouterOpW, sessOpAnsCap]; clear * - hw192; omega)

end TblLe

/-- Shared `RouterHooks.Sound` discharger for `fsRouterOpW` against `fsQC` (`sessOpAnsCap ℓ`). -/
theorem routerHooks_fs_sound_core {capQ : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {hw0 : 0 < w}
    (hPQ : 18 * ℓ + 2 ^ 23 ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (FsReI(hw0))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ (maxWNat w) OPW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin (FSQC(hw0))).W := by
  refine routerHooks_sound_of_sessWireAnsA_le (fsaeadHeaderWireBij ℓ Pt) hw0
    (capPrim := 18 * ℓ + 2 ^ 23) (by omega) (by omega) hPQ hQfit hPt OPW
    (fun g₁ x y hy => by
      dsimp only [fsChalAnsA_opCap,
        Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessAnsPred_opCap] at hy
      cases h : Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (I := fsaeadHeaderIface ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o))
    (fsRouterOpW_pure_le hw64 hw192 hPt hfin) (fsRouterOpW_tbl_le hw64 hw192 hPt hfin)

end RouterSound

/-! ## §3. Shared Router Work-Budget Bounds -/

private theorem aenv_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (s : Shp t) (ε : AEnv Γ) :
    (AEnv.cons s ε).get .zero = s := rfl

private theorem aenv_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S} (s : Shp a) (ε : AEnv Γ)
    (v : Var Γ t) : (AEnv.cons s ε).get (.succ v) = ε.get v := rfl

private theorem vecU8_length32 (v : List.Vector (BitVec 8) 32) : (vecU8 v).length = 32 := by
  simp [vecU8, CryptoVerification.E2E.toU8, v.toList_length]

private abbrev rH {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (capK capN : ℕ) :=
  RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    capK capN (fsRouterOpW ℓ w Pt)

local macro "rwork_dsimp" : tactic =>
  `(tactic| (
    dsimp only [rH, RouterHooks, mkFig8CapHooks, mkFig8OpHooks, aWorkL, aExprL, liftFsExpr,
      opPure, opSym, opPtEncPk, inlOpsE, fsRouterOpW, fsPureOpW, sessPureHooks,
      Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks, isSessPureOverride,
      sessPureShp, setBaseE, Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
      ofCapAndNat, wireSaltCtShp, slotAdShp, fig8PubAdShp, lpubShp, wireSignalHdrShp, ofCaps,
      Shp, Shp.max, Shp.zero, B, ReductionDsl.PB, atomicFig8Ops, atomicSymOps, ReductionDsl.Ops.sum,
      ReductionDsl.AtomicSymOp.cod, ReductionDsl.AtomicPureOp.cod, ReductionDsl.atomicPtEncOps]))

local macro "rwork_simp" : tactic =>
  `(tactic| (
    rwork_dsimp
    simp only [aenv_get_zero, aenv_get_succ, PNat.val_ofNat, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, max_self, Nat.zero_max, Nat.max_zero]))

private theorem min_div9_div_w_le {w a b : ℕ} (hw64 : 64 ≤ w) : min (a / 9) (b / 9) / w ≤ a / 576 :=
  (Nat.div_le_div_right (Nat.min_le_left _ _)).trans
    ((Nat.div_le_div_left hw64 (by decide)).trans_eq (Nat.div_div_eq_div_mul a 9 64))

/-- Joint-conservation `aeadKDecSomeWork` bound against `fsAuthBsome ℓ n`. -/
theorem aeadKDecSomeWork_fs_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (cCt cPq cAd : ℕ)
    (_hcCt : cCt ≤ fsAuthCapIn ℓ n + 72 + 72) (_hcPq : cPq ≤ fsAuthCapIn ℓ n + 72 + 72)
    (_hcAd : cAd ≤ fsAuthCapIn ℓ n + 72 + 72) (hcSum : cCt + cPq + cAd ≤ fsAuthCapIn ℓ n + 72 + 74) :
    aeadKDecSomeWork (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      idOf w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) cCt cPq cAd (fsRouterOpW ℓ w Pt) ≤
      fsAuthBsome ℓ n := by
  have hpq_div := min_div9_div_w_le (a := cPq) (b := fsAuthCapIn ℓ n + 72) hw64
  have had_div := min_div9_div_w_le (a := cAd) (b := fsAuthCapIn ℓ n + 72) hw64
  have hDiv576 : cPq / 576 + cAd / 576 ≤ (fsAuthCapIn ℓ n + 72 + 74) / 576 + 1 := by omega
  dsimp only [aeadKDecSomeWork, fsAuthBsome, aeadKDecSomeBodyExpr, lHeaderExpr,
    eqWireSignalHdrExpr, optBytesEqExpr, idKeyLitExpr, pkLitExpr, Expr.renameM]
  rwork_dsimp
  simp only [aenv_get_zero, aenv_get_succ, vecU8_length32, PNat.val_ofNat, ↓reduceIte,
    Nat.zero_add, Nat.add_zero, max_self, Nat.zero_max, Nat.max_zero]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num, show (9 * 32 + 1) / 288 = 1 by norm_num,
      show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num]
  linarith

section BudgetLemmas

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "OPW" =>
  fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
local notation "RH(" k "," m ")" =>
  rH (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) k m
local notation "FsE(" Γ "," t ")" => Expr (atomicFsOps ℓ Pt C encT) Γ t

/-- Tight work bound for `prgGenOpBudget` under `fsRouterOpW`. -/
theorem prgGenOpBudget_fs_le {capK : ℕ} :
    prgGenOpBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      capK OPW ≤ 12000000 := by
  have ht1 : (BitCodec.encode (SessOp.sym (.hmacSha256Op 1))).length ≤ 40 := sessOpTag_len_sym_hmac1
  dsimp only [prgGenOpBudget, chainGenExpr]; rwork_dsimp
  simp only [List.length_cons, List.length_nil, PNat.val_ofNat, ↓reduceIte, Nat.zero_add]; linarith

/-- Tight work bound for `genUpToBudget` under `fsRouterOpW`. -/
theorem genUpToBudget_fs_le {capK : ℕ} :
    genUpToBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      capK 6 OPW ≤ 310000000000 := by
  have hPrg := prgGenOpBudget_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (capK := capK)
  dsimp only [genUpToBudget, genStepKcBudget] at hPrg ⊢
  have hmf : maxForwardJumps = 25000 := rfl; rw [hmf]; linarith

/-- Tight work bound for `lPubZeroBudget` under `fsRouterOpW`. -/
theorem lPubZeroBudget_fs_le (cap : ℕ) :
    lPubZeroBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      cap OPW ≤ 1377 * (6 * (cap / 288) + ℓ / 32 + 120) := by
  have h1 : (cap + 72) / 288 ≤ cap / 288 + 1 := by omega
  dsimp only [lPubZeroBudget, lPubOfExpr]; rwork_dsimp
  simp only [aenv_get_zero, List.length_replicate, PNat.val_ofNat, ↓reduceIte,
    Nat.zero_add, Nat.add_zero, max_self]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num]; linarith

/-- Tight work bound for `aeadKDecParseBudget` under `fsRouterOpW`. -/
theorem aeadKDecParseBudget_fs_le [BitCodec Pt] [SampleableType Pt] {capK capQ : ℕ} :
    aeadKDecParseBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      w capK capQ OPW ≤ 1377 * (6 * (capQ / 288) + ℓ / 32 + 120) := by
  have h1 : (capQ + 72) / 288 ≤ capQ / 288 + 1 := by omega
  dsimp only [aeadKDecParseBudget, aeadKDecParseScrutExpr]; rwork_dsimp
  simp only [aenv_get_zero, List.length_replicate, PNat.val_ofNat, ↓reduceIte, Nat.zero_add]
  rw [show (9 * 8 + 1) / 288 = 0 by norm_num]; linarith

/-- Tight work bound for `aeadRDecOfKdBudget` under `fsRouterOpW`. -/
theorem aeadRDecOfKdBudget_fs_le {capQ Bkd : ℕ} :
    aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      capQ Bkd OPW ≤ Bkd + 4000000 := by
  dsimp only [aeadRDecOfKdBudget, saltOfSlotAdExpr]; rwork_simp; linarith

section LiftRw
variable {Γ : List (Ty (atomicSig ℓ Pt))} (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) (ε : AEnv Γ)
local notation "AW(" e ")" => aWorkL w H ε (liftFsExpr (C := C) (encT := encT) e)
local notation "AE(" e ")" => Prod.fst (aExprL w H ε (liftFsExpr (C := C) (encT := encT) e))
private theorem aWorkL_lift_var {t} (v : Var Γ t) : AW(.var v) = 0 := rfl
private theorem aWorkL_lift_unit : AW(.unit) = 0 := rfl
private theorem aWorkL_lift_nat (k : ℕ) : AW(.nat k) = 0 := rfl
private theorem aWorkL_lift_none {t} : AW((.none : FsE(Γ, .opt t))) = 0 := rfl
private theorem aWorkL_lift_some {t} (a : FsE(Γ, t)) : AW(.some a) = AW(a) := rfl
private theorem aWorkL_lift_pair {t u} (a : FsE(Γ, t)) (b : FsE(Γ, u)) :
    AW(.pair a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_fst {t u} (a : FsE(Γ, .prod t u)) : AW(.fst a) = AW(a) := rfl
private theorem aWorkL_lift_snd {t u} (a : FsE(Γ, .prod t u)) : AW(.snd a) = AW(a) := rfl
private theorem aWorkL_lift_sub (a b : FsE(Γ, .nat)) : AW(.sub a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_eqN (a b : FsE(Γ, .nat)) : AW(.eqN a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_modK (k : ℕ) (a : FsE(Γ, .nat)) : AW(.modK k a) = AW(a) := rfl
private theorem aWorkL_lift_ite {t} (c : FsE(Γ, .bool)) (a b : FsE(Γ, t)) :
    AW(.ite c a b) = AW(c) + max AW(a) AW(b) := rfl
private theorem aWorkL_lift_and (a b : FsE(Γ, .bool)) : AW(.and a b) = AW(a) + AW(b) := rfl
private theorem aWorkL_lift_letE {t u} (e : FsE(Γ, t)) (b : FsE(t :: Γ, u)) :
    AW(.letE e b) = AW(e) + aWorkL w H (.cons AE(e) ε) (liftFsExpr b) := rfl
private theorem aWorkL_lift_caseOpt {t u} (e : FsE(Γ, .opt t)) (n : FsE(Γ, u)) (s : FsE(t :: Γ, u)) :
    AW(.caseOpt e n s) =
      AW(e) + max AW(n) (aWorkL w H (.cons (t := t) (aExprL w H ε (liftFsExpr e)).1 ε) (liftFsExpr s)) := rfl
private theorem aExprL_fst_var {t} (v : Var Γ t) : AE(.var v) = ε.get v := rfl
private theorem aExprL_fst_nat (k : ℕ) : AE(.nat k) = (show Shp .nat from k) := rfl
private theorem aExprL_fst_none {t} : AE((.none : FsE(Γ, .opt t))) = Shp.zero t := rfl
private theorem aExprL_fst_some {t} (a : FsE(Γ, t)) : AE(.some a) = AE(a) := rfl
private theorem aExprL_fst_pair {t u} (a : FsE(Γ, t)) (b : FsE(Γ, u)) :
    AE(.pair a b) = (AE(a), AE(b)) := rfl
private theorem aExprL_fst_fst {t u} (a : FsE(Γ, .prod t u)) : AE(.fst a) = AE(a).1 := rfl
private theorem aExprL_fst_snd {t u} (a : FsE(Γ, .prod t u)) : AE(.snd a) = AE(a).2 := rfl
private theorem aExprL_fst_sub (a b : FsE(Γ, .nat)) : AE(.sub a b) = AE(a) := rfl
private theorem aExprL_fst_caseOpt {t u} (e : FsE(Γ, .opt t)) (n : FsE(Γ, u)) (s : FsE(t :: Γ, u)) :
    AE(.caseOpt e n s) = Shp.max u AE(n)
      (aExprL w H (.cons (t := t) (aExprL w H ε (liftFsExpr e)).1 ε) (liftFsExpr s)).1 := rfl
private theorem aExprL_fst_opPure (p : ReductionDsl.AtomicPureOp) (e : FsE(Γ, p.dom ℓ Pt)) :
    AE(opPure ℓ Pt C encT p e) = H.opShp (.inl (.inl p)) AE(e) := rfl
end LiftRw

private theorem aWorkL_opPtEncPk {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (e : FsE(Γ, PtT)) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (opPtEncPk ℓ Pt C encT e)) =
      aWorkL w (RH(capK, capN)) ε (liftFsExpr e) + 3200000 := rfl

private theorem aWorkL_letE_opSym_sigEnc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (capK capN : ℕ) (ε : AEnv Γ)
    (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .signalMsgEncode)) (body : FsE(B 32 :: Γ, t)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (.letE (opSym ℓ Pt C encT .signalMsgEncode arg) body)) =
      aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .signalMsgEncode arg)) +
        aWorkL w H (.cons (t := B 32) (capK + 2, capK) ε) (liftFsExpr body) := rfl

private theorem aWorkL_opPure_step {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (p : ReductionDsl.AtomicPureOp) (e : FsE(Γ, p.dom ℓ Pt)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opPure ℓ Pt C encT p e)) =
      aWorkL w H ε (liftFsExpr e) + fsPureOpW ℓ w Pt p (aExprL w H ε (liftFsExpr e)).1 := rfl

private theorem aWorkL_idKeyLit {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (ik : IdentityKey) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (idKeyLitExpr ℓ Pt C encT ik)) =
      1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1) := by
  dsimp only [idKeyLitExpr]
  rw [aWorkL_opPure_step, aWorkL_opPure_step, aWorkL_lift_unit, aExprL_fst_opPure]
  rwork_dsimp; rw [vecU8_length32]; norm_num

private theorem aWorkL_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (pk : PublicKey) :
    aWorkL w (RH(capK, capN)) ε (liftFsExpr (pkLitExpr ℓ Pt C encT pk)) =
      1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1) := by
  dsimp only [pkLitExpr]
  rw [aWorkL_opPure_step, aWorkL_opPure_step, aWorkL_lift_unit, aExprL_fst_opPure]
  rwork_dsimp; rw [vecU8_length32]; norm_num

private theorem aWorkL_opSym_sigEnc_tup {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (sHdr : FsE(Γ, .prod U8 (.prod PK (.prod U32 U32))))
    (ct pq : FsE(Γ, B 32)) (ad : FsE(Γ, .opt (B 32)))
    (id1 id2 : FsE(Γ, IdKey)) (mk : FsE(Γ, BV256)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .signalMsgEncode
        (.pair sHdr (.pair ct (.pair pq (.pair ad (.pair id1 (.pair id2 mk)))))))) =
      (aWorkL w H ε (liftFsExpr sHdr) + (aWorkL w H ε (liftFsExpr ct) + (aWorkL w H ε (liftFsExpr pq) +
        (aWorkL w H ε (liftFsExpr ad) + (aWorkL w H ε (liftFsExpr id1) +
          (aWorkL w H ε (liftFsExpr id2) + aWorkL w H ε (liftFsExpr mk))))))) +
      (97 * ((aExprL w H ε (liftFsExpr ct)).1.2 + (aExprL w H ε (liftFsExpr pq)).1.2 +
        (aExprL w H ε (liftFsExpr ad)).1.2) + 54036 * ℓ + 50000000) := rfl

private theorem aWorkL_opSym_aesEnc {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ) (ε : AEnv Γ)
    (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .aes256CbcEnc)) :
    let H := RH(capK, capN)
    aWorkL w H ε (liftFsExpr (opSym ℓ Pt C encT .aes256CbcEnc arg)) =
      aWorkL w H ε (liftFsExpr arg) + (54812 * ℓ + 50000000) := rfl

private theorem aExprL_fst_opSym_aesEnc {Γ : List (Ty (atomicSig ℓ Pt))} (capK capN : ℕ)
    (ε : AEnv Γ) (arg : FsE(Γ, ReductionDsl.AtomicSymOp.dom ℓ Pt .aes256CbcEnc)) :
    (aExprL w (RH(capK, capN)) ε (liftFsExpr (opSym ℓ Pt C encT .aes256CbcEnc arg))).1 =
      (capK + 2, capK) := rfl

private theorem aeadKEnc_work_le (idOf : Party → IdentityKey) (capK capN : ℕ) :
    aWorkL w (RH(capK, capN))
      (.cons (ofCaps capK 0 0 derivedMsgKeysT, (slotAdShp capK capN, (capK + 2, capK))) .nil)
      (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)) ≤
      108848 * ℓ + 97 * capK + 20000 * (capK / 288) + 120000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  have hm8 : min (9 * 8 + 1) capK / 288 = 0 :=
    Nat.div_eq_of_lt ((min_le_left _ _).trans_lt (by norm_num))
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr]
  rw [aWorkL_letE_opSym_sigEnc, aWorkL_opSym_sigEnc_tup, aWorkL_opSym_aesEnc, aExprL_fst_opSym_aesEnc]
  simp only [aWorkL_idKeyLit, aWorkL_pkLit, aWorkL_opPtEncPk, aWorkL_opPure_step,
    aWorkL_lift_var, aWorkL_lift_unit, aWorkL_lift_nat, aWorkL_lift_none, aWorkL_lift_some,
    aWorkL_lift_pair, aWorkL_lift_fst, aWorkL_lift_snd, aWorkL_lift_sub, aWorkL_lift_eqN,
    aWorkL_lift_modK, aWorkL_lift_ite, aWorkL_lift_caseOpt, aExprL_fst_var, aExprL_fst_nat,
    aExprL_fst_none, aExprL_fst_some, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd,
    aExprL_fst_sub, aExprL_fst_caseOpt, aExprL_fst_opPure]
  rwork_simp
  rw [show (32 + 31) / 32 = 1 by norm_num,
      show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num, hm8]
  omega

/-- Tight work bound for `aeadKEncExpr` at `fsAuthCapK ℓ` under `fsRouterOpW`. -/
theorem aeadKEnc_fs_le (idOf : Party → IdentityKey) :
    aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        (fsAuthCapK ℓ) (maxWNat w) OPW)
      (.cons (ofCaps (fsAuthCapK ℓ) 0 0 derivedMsgKeysT,
        (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ))) .nil)
      (liftFsExpr (aeadKEncExpr ℓ Pt C encT idOf)) ≤ 135000 * ℓ + 2800000000 := by
  refine (aeadKEnc_work_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) idOf (fsAuthCapK ℓ) (maxWNat w)).trans ?_
  have hCapK : fsAuthCapK ℓ = 36 * ℓ + 8388608 := by dsimp only [fsAuthCapK]; norm_num
  have hDivK : fsAuthCapK ℓ / 288 ≤ ℓ + 29128 := by
    rw [hCapK]; exact Nat.div_le_of_le_mul (by linarith)
  linarith

/-- Tight work bound for `aeadREncBudget` at `fsAuthCapK ℓ` under `fsRouterOpW`. -/
theorem aeadREncBudget_fs_le (idOf : Party → IdentityKey) :
    aeadREncBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) (fsAuthCapK ℓ) OPW ≤ 135000 * ℓ + 2810000000 := by
  have hke := aeadKEnc_fs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) idOf
  have hsalt : aWorkL (Γ := [.prod BV256 (.prod ReductionDsl.slotAdT (PlainT (ℓ := ℓ) (Pt := Pt)))]) w
      (RH(fsAuthCapK ℓ, maxWNat w))
      (.cons ((fsAuthCapK ℓ + 2, fsAuthCapK ℓ),
        (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ))) .nil)
      (liftFsExpr (opSym ℓ Pt C encT .deriveMsgKeys (.pair (.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (.fst (.snd (.var .zero))))))))) ≤ 10000000 := by
    dsimp only [saltOfSlotAdExpr]; rwork_simp; linarith
  dsimp only [aeadREncBudget]; linarith

private theorem sampleIdeal_ser_work_le (capK capN : ℕ) :
    aWorkL (Γ := [.prod wireSignalHdrT (B 32)]) w (RH(capK, capN))
      (.cons (wireSignalHdrShp capK, (capK + 2, capK)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤
      54036 * ℓ + 97 * capK + 12000 * (capK / 288) + 60000000 := by
  have hb32 : ReductionDsl.bits 32 ≤ 6 := by decide
  dsimp only [signalEncodeSerOnlyExpr]
  rw [aWorkL_letE_opSym_sigEnc, aWorkL_opSym_sigEnc_tup, aWorkL_idKeyLit]
  simp only [aWorkL_opPure_step, aWorkL_lift_var, aWorkL_lift_unit, aWorkL_lift_nat,
    aWorkL_lift_none, aWorkL_lift_some, aWorkL_lift_pair, aWorkL_lift_fst, aWorkL_lift_snd,
    aWorkL_lift_sub, aWorkL_lift_caseOpt, aExprL_fst_var, aExprL_fst_nat, aExprL_fst_none,
    aExprL_fst_some, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd, aExprL_fst_sub,
    aExprL_fst_caseOpt, aExprL_fst_opPure]
  rwork_simp; rw [show (32 + 31) / 32 = 1 by norm_num]; omega

/-- Tight work bound for `sampleIdealBudget` at `fsAuthCapK ℓ` under `fsRouterOpW`. -/
theorem sampleIdealBudget_fs_le (hℓ : ℓ < 10 ^ 6) :
    sampleIdealBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
      (fsAuthCapK ℓ) 6 OPW ≤ 70000 * ℓ + 5400000000000 := by
  let H := RH(fsAuthCapK ℓ, maxWNat w)
  have hnB : nBlocks ℓ ≤ 62500 := by
    dsimp only [nBlocks]; have : ℓ / 16 < 62500 := Nat.div_lt_of_lt_mul (by linarith); linarith
  have hinit : aWorkL (Γ := [ReductionDsl.slotAdT]) w H
      (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
      (sampleIdeal_initE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 500000 := by
    dsimp only [H, sampleIdeal_initE]; rwork_dsimp; simp only [List.length_nil, PNat.val_ofNat]; linarith
  have happ : 6 + aWorkL (Γ := [BV128, B 32, ReductionDsl.slotAdT]) w H
      (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) (.cons (ℓ / 32 + 2, 9 * ℓ + 256)
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)))
      (sampleIdeal_appE (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 86300000 := by
    have hDiv9 : (9 * ℓ + 256) / 288 ≤ 31251 := Nat.div_le_of_le_mul (by linarith)
    dsimp only [H, sampleIdeal_appE]; rwork_simp; rw [show (9 * 16 + 1) / 288 = 0 by norm_num]; linarith
  have hmul := (Nat.mul_le_mul hnB happ).trans (by norm_num : 62500 * 86300000 ≤ 5395000000000)
  have hu64 : 6 + aWorkL (Γ := [BV128, B 32, ReductionDsl.slotAdT]) w H
      (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) (.cons (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)))
      (sampleIdeal_u64E (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam)) ≤ 1000000 := by
    dsimp only [H, sampleIdeal_u64E]; rwork_simp
    rw [show (9 * 16 + 1) / 288 = 0 by norm_num, show min (9 * 8 + 1) (9 * 16 + 1) / 288 = 0 by norm_num]
    linarith
  have hlHdr : max (aWorkL (Γ := [ReductionDsl.slotAdT]) w H
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
        (liftFsExpr (lHeaderExpr ℓ Pt C encT (.var .zero))))
      (aWorkL (Γ := [ReductionDsl.slotAdT]) w H
        (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w)) .nil)
        (sampleIdeal_lHdrBody0 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam))) ≤ 10000000 := by
    dsimp only [H, sampleIdeal_lHdrBody0, lHeaderExpr, pkLitExpr]; rwork_dsimp
    simp only [vecU8_length32, PNat.val_ofNat, ↓reduceIte, Nat.zero_add, Nat.add_zero, max_self]
    rw [show (9 * 32 + 1) / 288 = 1 by norm_num,
        show max (1377 * (32 + 2 * 32 + 6) + 1377 * (40 + 1)) 3200000 = 3200000 by norm_num]; linarith
  have hser : aWorkL (Γ := [.prod wireSignalHdrT (B 32)]) w H
      (.cons (wireSignalHdrShp (fsAuthCapK ℓ), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
      (liftFsExpr (signalEncodeSerOnlyExpr ℓ Pt C encT)) ≤ 70000 * ℓ + 1600000000 := by
    refine (sampleIdeal_ser_work_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (fsAuthCapK ℓ) (maxWNat w)).trans ?_
    have hCapK : fsAuthCapK ℓ = 36 * ℓ + 8388608 := by dsimp only [fsAuthCapK]; norm_num
    have hDivK : fsAuthCapK ℓ / 288 ≤ ℓ + 29128 := by
      rw [hCapK]; exact Nat.div_le_of_le_mul (by linarith)
    linarith
  dsimp only [sampleIdealBudget, H] at hinit hmul hu64 hlHdr hser ⊢; linarith

/-- Tight work bound for `slotKeyBudget` for any `uMax ≤ 2 * q + 2` under `fsRouterOpW`. -/
theorem slotKeyBudget_fs_le {q uMax qR capK : ℕ} (idOf : Party → IdentityKey)
    (huMax : uMax ≤ 2 * q + 2) {Γ : List (Ty (CryptoGames.AEAD.Costed.saltWireSig Pt ℓ))}
    (tailCtx : AEnv (mapPureCtx (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Γ)) :
    slotKeyBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) capK uMax qR 6 6 OPW tailCtx ≤ 2000000 * (q + 2) + 5000000 := by
  have hmin : min (2 * qR + 4) (uMax + 1) ≤ 2 * q + 3 :=
    (Nat.min_le_right _ _).trans (by omega)
  have hmin0 : min (2 * qR + 4) uMax ≤ 2 * q + 2 := (Nat.min_le_right _ _).trans huMax
  dsimp only [slotKeyBudget]
  dsimp only [slotSwMacroBundle] at tailCtx ⊢
  dsimp only [rH, RouterHooks, mkFig8CapHooks, mkFig8OpHooks, aWorkL, aExprL, liftFsExpr,
    Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.saltSlotStAtomTy,
    Computational.Proofs.ReductionDsl.MacroLift.mapTy,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy,
    compilePureExpr, mapPureVar, mapPureCtx,
    Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
    CryptoGames.AEAD.Costed.saltWireOps, CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    eqSaltExpr, opPure, opSym, Expr.wkTop1, Expr.renameM, ReductionDsl.liftRen, inlOpsE,
    saltSlotShp, fsRouterOpW, fsPureOpW, sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    isSessPureOverride, sessPureShp, setBaseE,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks, ofCapAndNat, ofCaps,
    Shp.max, Shp.zero, B, atomicFig8Ops, atomicSymOps, ReductionDsl.Ops.sum, Sum.elim]
  simp only [aenv_get_zero, aenv_get_succ, Nat.zero_add, Nat.add_zero]; linarith

/-- Tight work bound for `eqSlotAdExpr` under `fsRouterOpW`. -/
theorem eqSlotAd_fs_le {capK capQ : ℕ} (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) OPW)
      (.cons (slotAdShp capK (maxWNat w), slotAdShp capQ (maxWNat w)) .nil)
      (liftFsExpr (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 250000000 := by
  dsimp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, Expr.renameM]
  rwork_simp; linarith

/-- Tight work bound for `eqFig8PubAdExpr.wkTop1` in any context `ε` under `fsRouterOpW`. -/
theorem eqFig8PubAd_wkTop1_fs_le {capK capQ : ℕ} {Δ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Δ)
    (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) OPW)
      (.cons (fig8PubAdShp capK (maxWNat w), fig8PubAdShp capQ (maxWNat w)) ε)
      (liftFsExpr ((eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).wkTop1)) ≤
      250000000 := by
  have hEq : (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod (ReductionDsl.fig8PubAdT (ℓ := ℓ) (Pt := Pt))
      ReductionDsl.fig8PubAdT]) (.fst (.var .zero)) (.snd (.var .zero))).wkTop1 (Γ := Δ) =
    eqFig8PubAdExpr ℓ Pt C encT (Γ := .prod ReductionDsl.fig8PubAdT ReductionDsl.fig8PubAdT :: Δ)
      (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  rw [hEq]; dsimp only [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, Expr.renameM]
  rwork_simp; linarith

/-- Tight work bound for `eqWireSaltCtExpr` in any context `ε` under `fsRouterOpW`. -/
theorem eqWireSaltCt_anyCtx_fs_le {capK capQ : ℕ}
    (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ) :
    aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        capQ (maxWNat w) OPW)
      (.cons (wireSaltCtShp capK, wireSaltCtShp capQ) ε)
      (liftFsExpr (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤
      140000000 := by
  dsimp only [eqWireSaltCtExpr]
  simp only [aWorkL_lift_letE, aWorkL_lift_and, aWorkL_opPure_step, aWorkL_lift_var, aWorkL_lift_pair,
    aWorkL_lift_fst, aWorkL_lift_snd, aExprL_fst_var, aExprL_fst_pair, aExprL_fst_fst, aExprL_fst_snd]
  rwork_simp; omega

/-- Tight work bounds for `findInTransitAsymBudget` and `anyInTransitAsymBudget` for `uMax ≤ 2 * q + 2`. -/
theorem inTransit_fs_le {q uMax qR capK capQ : ℕ} (idOf : Party → IdentityKey)
    (huMax : uMax ≤ 2 * q + 2) (hminK : min (capK / 9) (capQ / 9) / w ≤ 80000) :
    findInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) capK capQ uMax qR OPW ≤ 800000000 * (q + 2) ∧
    anyInTransitAsymBudget (idOf := idOf) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (w := w) capK capQ uMax qR OPW ≤ 800000000 * (q + 2) := by
  have hminLoop : min (2 * qR + 4) uMax ≤ 2 * (q + 2) := (Nat.min_le_right _ _).trans (by omega)
  have hWkWire : ∀ {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr.wkTop1 (Γ := Δ) (eqWireSaltCtExpr ℓ Pt C encT
        (Γ := [.prod wireSaltCtT wireSaltCtT]) (.fst (.var .zero)) (.snd (.var .zero))) =
      eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)) := fun {_} => rfl
  constructor <;> (
    dsimp only [findInTransitAsymBudget, findInTransitAtomE, CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody,
      anyInTransitAsymBudget, anyInTransitAtomE, CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody,
      CryptoGames.FSAEAD.Thm5.Costed.hsInTransit, compilePureExpr, mapPureVar, mapPureCtx,
      Expr.wkTop1, Expr.renameM, ReductionDsl.liftRen, liftFsExpr, aWorkL, aExprL,
      hybHsShp, Expr.v0, Expr.v1]
    simp only [Nat.zero_add]
    refine (Nat.mul_le_mul hminLoop (m₂ := 250000000 + 140000000) ?_).trans (by linarith)
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE,
      CryptoGames.FSAEAD.Thm5.Costed.eqCE, CryptoGames.FSAEAD.Thm5.Costed.recAd,
      CryptoGames.FSAEAD.Thm5.Costed.recCt, compilePureExpr, mapPureVar, mapPureCtx,
      Computational.Proofs.ReductionDsl.MacroLift.mapTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.hybBaseTy,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro,
      CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
      ReductionDsl.Ops.sum, Sum.elim, liftFsExpr, aWorkL, aExprL, hybRecShp, Expr.v0, Expr.v1]
    simp only [aenv_get_zero, aenv_get_succ, Nat.zero_add]
    exact Nat.add_le_add (eqFig8PubAd_wkTop1_fs_le _ hminK)
      (by rw [hWkWire]; exact eqWireSaltCt_anyCtx_fs_le hminK _))

/-- Tight work bound for `eqPlainBudget` under `fsRouterOpW`. -/
theorem eqPlain_fs_le {cap : ℕ} :
    eqPlainBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (w := w) cap OPW ≤ 200 * ℓ + 1000000 := by
  dsimp only [eqPlainBudget, eqPlainExpr]; rwork_dsimp
  have := Nat.div_mul_le_self ℓ 32; linarith

/-- Tight work bound for `eqSaltExpr` under `fsRouterOpW`. -/
theorem eqSalt_fs_le {cap : ℕ} :
    aWorkL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        cap (maxWNat w) OPW)
      (.cons ((cap + 2, cap), (cap + 2, cap)) .nil)
      (liftFsExpr (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) ≤ 300000 := by
  dsimp only [eqSaltExpr]; rwork_dsimp; linarith

end BudgetLemmas

end Computational.Proofs.WordRAM.Session.RouterSOKBase
