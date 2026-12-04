/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import NSerI, nserPrefixed, nwSerCode, and SerKeepN appear in statements
public import Computational.Proofs.WordRAM.Native.SessAnsBridge  -- proof-setup: allow-public-import sLay, aEnc, sessCodTy, sessCodLay, and target answer bridges appear in statements
public import Computational.Proofs.WordRAM.Native.PqAnsBridge  -- proof-setup: allow-public-import pqLenGuardBlk appears in statements
public import Computational.Proofs.WordRAM.Compile.QueryGN  -- proof-setup: allow-public-import DesFOKN, codeQueryN, queryPrimOKN_loose, and queryPrimOKN appear in statements
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaToQ, prngToQ, fsHdrToQ, fig8ToQ, and fig8DFToQ appear in statements
public import Computational.Proofs.WordRAM.Session.FsWireSurj  -- proof-setup: allow-public-import saltPrfWireBij, slotOtccaWireBij, and fsaeadPubWireBij appear in statements

/-!
# Native bit-stream query serializers and `QueryGN` assembly for Session (`Native/SessQuerySer`)

**Not trusted.**

Shared native query serializers (`SerI.NSerI` / `nwSerCode`) and `QueryGN` primitive assembly for
Session (`SC2`, `SC3`, `SC4`):

1. **Generic structural serializer `flatSer` (§1)**:
   * `tyFlat`: types built from `.base`, `.unit`, `.bool`, `.nat`, `.opt`, `.prod`, and `.sum`
     (including `.nat`, via `SerI.nserNat`).
   * `flatSer` and `prefixedFlatSer`: path-based `NSerI` emitting `(t.bitCodec h).encode v`
     (with arbitrary static bit prefix `pre : List Bool`), with linear step bound
     `time v ≤ 48 * (bits v).length + flatTimeConst t []`.
2. **`SessOp` primitive query serializers (§2)**:
   * `sessOpTagBits`, `sessDomTy`, `sessDomIn`, `sessDomSer` (and per-family helpers `symOpDomSer`,
     `grpOpDomSer`, `spqrFlatOpDomSer`, `ptEncDomSer`, `ptDecDomSer`, `curveOpDomSer`,
     `samplePtDomSer`), all parameterized by `(pre : List Bool)` so `pre = []` targets coin-only
     `sessPrimSpec ℓ Pt` and `pre = [false]` targets `.inl` of `sessPrimSpec ℓ Pt + W`.
3. **Session assumption-game query serializers (§3)**:
   * Exact bit-matching `NSerI` serializers (parameterized by `pre : List Bool`, with `pre = [true]`
     targeting `.inr` of `sessPrimSpec ℓ Pt + W` and `pre = []` targeting standalone `W`) for
     `ckaTargetIface`, `prngTargetIface`, `fsaeadHeaderIface`, `fig8SmIface`, `fig8SmIfaceDF`,
     `extractPtPrfBaseIface` / `extractPtPrfIface`, `saltPrfTargetIface`, `slotOtccaTargetIface`,
     and `fsaeadPubTargetIface`.
4. **List-inclusive `layNoNatTag`, `sLay` `DesFOKN`, and `QueryGN` `PrimOKC` assembly (§4)**:
   * `layNoNatTag` and `valFitsW_of_layNoNatTag` (extending `PqAnsBridge.layNoNat` to `.list`,
     covering all 32 `SessOp` answer layouts).
   * `sLayDesCode`, `sLay_desFOKN`, `sLay_desFOKN_of_fits`, `lawful_wireBij_domCodec`,
     `nativeQueryPrimOKN_loose`, and `nativeQueryPrimOKN`.
-/

public section

set_option autoImplicit false

open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMInstr Fits packBits)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface SigCodec atomicSig AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicCurveCheckOp PK PtT B BV256 PlainT CKATag PRNGTag OTCCATag FSAEADTag SMTag
  SMTagDF boolToParty salt32OfV lpubT lpubOfV wireSaltCtT wireSaltCtOfV lctT lctOfV fig8HdrT
  fig8PubAdT fig8PubAdOfV slotAdT slotAdOfV fig8CtT fig8CtOfV ckaTargetIface prngTargetIface
  fsaeadHeaderIface fig8SmIface fig8SmIfaceDF saltPrfTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface extractPtPrfIface)
open _root_.SessionPrim (SessOp SessPrimQuery sessPrimSpec instBitCodecSessDom)
open _root_.CryptoVerification.E2E.RAM (CkaG PrngG FsG Fig8G Fig8DFG SaltPrfG SlotG FsPubG PtPrfG)

namespace Computational.Proofs.WordRAM.Native.SessQuerySer

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (symIn grpIn spqrIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp AnsPred ValFitsW wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN queryPrimOKN_loose
  queryPrimOKN)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList LayOK)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode nwCode_length)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono ndes_desFOKN')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay adm sLay_layEnc sLay_layOK sLay_layW)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodTy sessCodLay
  sessCodLay_layW sessCodLay_layOK encode_salt32OfV sLay_lpub_layEnc sLay_wireSaltCt_layEnc
  sLay_lct_layEnc sLay_fig8Ct_layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp keep_regFp)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserPrefixed nserUnit nserBool nserNat
  nserBase nserProd nserOpt nserSum nwSerCode nwSerCode_length SerKeepN serKeepN_regFp_regQ
  nwSer_serFOK)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ prngToQ fsHdrToQ fig8ToQ fig8DFToQ)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij
  fsaeadPubWireBij)

/-! ## 1. Generic flat structural serializer `flatSer` -/

/-- `regQ` (`r14`) satisfies `SerI`'s `13 ≤ lenR.val` side condition. -/
theorem regQ_ge13 : 13 ≤ regQ.val := by decide

/-- `MacroWord.Ser.sEnc` on `atomicSig ℓ Pt` is definitionally `PqLay.aEnc ℓ Pt`. -/
theorem sEnc_eq_aEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (sEnc (S := atomicSig ℓ Pt)) = aEnc ℓ Pt := rfl

/-- Types built from `.base`, `.unit`, `.bool`, `.nat`, `.opt`, `.prod`, and `.sum` (no `.list` or
`.tbl`). -/
@[expose] def tyFlat {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => tyFlat t
  | .prod t u | .sum t u => tyFlat t && tyFlat u
  | .list _ | .tbl _ => false

/-- Every `tyFlat` type is table-free. -/
theorem tyFlat_noTbl {S : Sig} : ∀ (t : Ty S), tyFlat t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyFlat_noTbl t h
  | .prod t u, h | .sum t u, h =>
      ⟨tyFlat_noTbl t (Bool.and_eq_true_iff.1 h).1, tyFlat_noTbl u (Bool.and_eq_true_iff.1 h).2⟩
  | .list _, h | .tbl _, h => Bool.noConfusion h

/-- Structural native bit-stream serializer for any `tyFlat` type `t` at navigation path `π`. -/
@[expose] def flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) : (t : Ty S) → tyFlat t = true → (π : List Bool) → NSerI w sEnc lenR t π
  | .base b, _, π => nserBase h13 b π
  | .unit, _, π => nserUnit π
  | .bool, _, π => nserBool h13 π
  | .nat, _, π => nserNat h13 π
  | .opt t, h, π => nserOpt h13 (flatSer h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      nserProd h13 (flatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (flatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      nserSum h13 (flatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (flatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

/-- **`flatSer` emits the exact structural `Ty.bitCodec` bit string.** -/
theorem flatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).bits v = (t.bitCodec (tyFlat_noTbl t h)).encode v
  | .base _, _, _, _ => rfl
  | .unit, _, _, _ => rfl
  | .bool, _, _, _ => rfl
  | .nat, _, _, _ => rfl
  | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => by
      simp only [flatSer, nserOpt]
      rw [flatSer_bits h13 t h (π ++ [false]) a]
      rfl
  | .prod t u, h, π, v => by
      simp only [flatSer, nserProd]
      rw [flatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1,
        flatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2]
      rfl
  | .sum t _, h, π, .inl a => by
      simp only [flatSer, nserSum]
      rw [flatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a]
      rfl
  | .sum _ u, h, π, .inr b => by
      simp only [flatSer, nserSum]
      rw [flatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b]
      rfl
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

/-- Static per-tree step overhead of `flatSer` above `48 * |bits|`. -/
@[expose] def flatTimeConst {S : Sig} : Ty S → List Bool → Nat
  | .unit, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 41
  | .base _, π => (navCode π).length + 17
  | .opt t, π => (navCode π).length + 18 + flatTimeConst t (π ++ [false])
  | .prod t u, π => flatTimeConst t (π ++ [false]) + flatTimeConst u (π ++ [true])
  | .sum t u, π =>
      (navCode π).length + 19 +
        max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
  | .list _, _ | .tbl _, _ => 0

/-- Linear step bound for `flatSer` (including `.nat` leaves). -/
theorem flatSer_time_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        48 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, π, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, π, _ => by simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, π, _ => by simp only [flatSer, nserNat, flatTimeConst]; omega
  | .opt _, _, π, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, π, some a => by
      have ih := flatSer_time_le (w := w) h13 t h (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]
      omega
  | .prod t u, h, π, v => by
      have ih1 := flatSer_time_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := flatSer_time_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]
      omega
  | .sum t u, h, π, .inl a => by
      have ih := flatSer_time_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      have hm : flatTimeConst t (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_left _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega
  | .sum t u, h, π, .inr b => by
      have ih := flatSer_time_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      have hm : flatTimeConst u (π ++ [true]) ≤
          max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true])) :=
        Nat.le_max_right _ _
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]
      omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

/-- Root `flatSer` preceded by a static tag prefix `pre : List Bool`. -/
@[expose] def prefixedFlatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) :
    NSerI w sEnc lenR t [] :=
  nserPrefixed h13 pre (flatSer h13 t h [])

theorem prefixedFlatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) (v : t.denote) :
    (prefixedFlatSer (w := w) h13 pre t h).bits v = pre ++ (t.bitCodec (tyFlat_noTbl t h)).encode v := by
  simp only [prefixedFlatSer, nserPrefixed, flatSer_bits]

theorem prefixedFlatSer_time_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) (v : t.denote) :
    (prefixedFlatSer (w := w) h13 pre t h).time v ≤
      48 * ((prefixedFlatSer (w := w) h13 pre t h).bits v).length + flatTimeConst t [] := by
  have ht := flatSer_time_le (w := w) h13 t h [] v
  simp only [prefixedFlatSer, nserPrefixed, List.length_append]
  omega

/-! ## 2. `SessOp` primitive query serializers -/

section SessOpSer

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Canonical bit encoding of a `SessOp` constructor tag (`PrimOracle.instBitCodecSessOp`). -/
@[expose] def sessOpTagBits (o : SessOp) : List Bool :=
  BitCodec.encode o

theorem sessOpTagBits_eq (o : SessOp) : sessOpTagBits o = BitCodec.encode o := rfl

/-- `AtomicSpqrKemOp` constructors whose domain is `tyFlat` (all 11 except `.spqrChainAddEpoch`,
whose `spqrChainT` argument contains `.list`). -/
@[expose] def spqrOpFlat : AtomicSpqrKemOp → Bool
  | .spqrChainAddEpoch => false
  | _ => true

/-- `SessOp` constructors whose domain is `tyFlat` (31 of 32 `SessOp`s; 100% of `fsTbl` and
`fig8Tbl`). -/
@[expose] def sessOpFlat : SessOp → Bool
  | .spqr o => spqrOpFlat o
  | _ => true

/-- `SessOp.Dom ℓ Pt o` as an `atomicSig ℓ Pt` type. -/
@[expose, reducible] def sessDomTy (ℓ : ℕ) (Pt : Type) : SessOp → Ty (atomicSig ℓ Pt)
  | .sym o => AtomicSymOp.dom ℓ Pt o
  | .grp o => AtomicGroupOp.dom ℓ Pt o
  | .spqr o => AtomicSpqrKemOp.dom ℓ Pt o
  | .ptEnc => PtT
  | .ptDec => PK
  | .curve .decEncCheck => PK
  | .curve .checkRatchetKeyOnCurve => B 32
  | .samplePt => .unit

/-- Conversion from `(sessDomTy ℓ Pt o).denote` to `SessOp.Dom ℓ Pt o`. -/
@[expose] def sessDomIn (ℓ : ℕ) (Pt : Type) :
    (o : SessOp) → (sessDomTy ℓ Pt o).denote → SessOp.Dom ℓ Pt o
  | .sym o => symIn ℓ Pt o
  | .grp o => grpIn ℓ Pt o
  | .spqr o => spqrIn ℓ Pt o
  | .ptEnc => id
  | .ptDec => id
  | .curve .decEncCheck => id
  | .curve .checkRatchetKeyOnCurve => id
  | .samplePt => id

omit [BitCodec Pt] in
theorem sessDom_noTbl (o : SessOp) : (sessDomTy ℓ Pt o).NoTbl := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> trivial
  · cases o <;> trivial
  · cases o <;> trivial
  · trivial
  · trivial
  · cases o <;> trivial
  · trivial

omit [BitCodec Pt] in
theorem sessDom_tyFlat (o : SessOp) (ho : sessOpFlat o = true) :
    tyFlat (sessDomTy ℓ Pt o) = true := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> first | rfl | cases ho
  · rfl
  · rfl
  · cases o <;> rfl
  · rfl

theorem sessDom_bitCodec (o : SessOp) (h : (sessDomTy ℓ Pt o).NoTbl)
    (x : (sessDomTy ℓ Pt o).denote) :
    ((sessDomTy ℓ Pt o).bitCodec h).encode x =
      (instBitCodecSessDom ℓ Pt o).encode (sessDomIn ℓ Pt o x) := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · rfl
  · rfl
  · cases o <;> rfl
  · rfl

/-- **Native query serializer for any flat `SessOp`**, parameterized by a wire prefix
`pre : List Bool` (`pre = []` for coin-only `sessPrimSpec ℓ Pt`, `pre = [false]` for `.inl` in
`sessPrimSpec ℓ Pt + W`). -/
@[expose] def sessDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) :
    NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt o) [] :=
  prefixedFlatSer h13 (pre ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho)

theorem sessDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x =
      pre ++ BitCodec.encode (⟨o, sessDomIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) := by
  rw [sessDomSer, prefixedFlatSer_bits, sessDom_bitCodec, sessOpTagBits, List.append_assoc]
  rfl

theorem sessDomSer_bits_coin (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [] o ho).bits x =
      BitCodec.encode (⟨o, sessDomIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) := by
  simpa using sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w h13 [] o ho x

theorem sessDomSer_bits_add {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
    (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false] o ho).bits x =
      BitCodec.encode (.inl ⟨o, sessDomIn ℓ Pt o x⟩ : (sessPrimSpec ℓ Pt + W).Domain) :=
  sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w h13 [false] o ho x

/-! ### Per-family `SessOp` serializer aliases (no `ho` proof argument needed) -/

@[expose] def symOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSymOp) : NSerI w (aEnc ℓ Pt) lenR (AtomicSymOp.dom ℓ Pt o) [] :=
  sessDomSer w h13 pre (.sym o) rfl

theorem symOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSymOp) (x : (AtomicSymOp.dom ℓ Pt o).denote) :
    (symOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x =
      pre ++ BitCodec.encode (⟨.sym o, symIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.sym o) rfl x

@[expose] def grpOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicGroupOp) : NSerI w (aEnc ℓ Pt) lenR (AtomicGroupOp.dom ℓ Pt o) [] :=
  sessDomSer w h13 pre (.grp o) rfl

theorem grpOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicGroupOp) (x : (AtomicGroupOp.dom ℓ Pt o).denote) :
    (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x =
      pre ++ BitCodec.encode (⟨.grp o, grpIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.grp o) rfl x

@[expose] def spqrFlatOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : AtomicSpqrKemOp) (ho : spqrOpFlat o = true) :
    NSerI w (aEnc ℓ Pt) lenR (AtomicSpqrKemOp.dom ℓ Pt o) [] :=
  sessDomSer w h13 pre (.spqr o) ho

theorem spqrFlatOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : AtomicSpqrKemOp) (ho : spqrOpFlat o = true)
    (x : (AtomicSpqrKemOp.dom ℓ Pt o).denote) :
    (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x =
      pre ++ BitCodec.encode (⟨.spqr o, spqrIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.spqr o) ho x

@[expose] def ptEncDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
  sessDomSer w h13 pre .ptEnc rfl

theorem ptEncDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : Pt) :
    (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode (⟨.ptEnc, x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .ptEnc rfl x

@[expose] def ptDecDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PK (ℓ := ℓ) (Pt := Pt)) [] :=
  sessDomSer w h13 pre .ptDec rfl

theorem ptDecDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (PK (ℓ := ℓ) (Pt := Pt)).denote) :
    (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode (⟨.ptDec, x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .ptDec rfl x

@[expose] def curveOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicCurveCheckOp) : NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt (.curve o)) [] :=
  sessDomSer w h13 pre (.curve o) rfl

theorem curveOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicCurveCheckOp) (x : (sessDomTy ℓ Pt (.curve o)).denote) :
    (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x =
      pre ++ BitCodec.encode (⟨.curve o, sessDomIn ℓ Pt (.curve o) x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.curve o) rfl x

@[expose] def samplePtDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) : NSerI w (aEnc ℓ Pt) lenR (.unit : Ty (atomicSig ℓ Pt)) [] :=
  sessDomSer w h13 pre .samplePt rfl

theorem samplePtDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : Unit) :
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .samplePt rfl x

end SessOpSer

/-! ## 3. Session assumption-game challenger query serializers -/

section TargetChalSer

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-! ### 3.0 Value-level `Ty.bitCodec = BitCodec.encode` bridges for `TargetCodecs` types -/

omit [BitCodec Pt] in
theorem encode_boolToParty (b : Bool) : BitCodec.encode (boolToParty b) = BitCodec.encode b := by
  cases b <;> rfl

theorem bitCodec_lpub (h : (lpubT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (lpubOfV v) := by
  rw [← sLay_layEnc lpubT h v, sLay_lpub_layEnc h v]

theorem bitCodec_wireSaltCt (h : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((wireSaltCtT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (wireSaltCtOfV v) := by
  rw [← sLay_layEnc wireSaltCtT h v, sLay_wireSaltCt_layEnc h v]

theorem bitCodec_lct (h : (lctT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (lctOfV v) := by
  rw [← sLay_layEnc lctT h v, sLay_lct_layEnc h v]

theorem bitCodec_fig8Ct (h : (fig8CtT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (fig8CtOfV v) := by
  rw [← sLay_layEnc fig8CtT h v, sLay_fig8Ct_layEnc h v]

theorem bitCodec_fig8PubAd (h : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (fig8PubAdOfV v) := by
  rcases v with ⟨hdr, pv⟩
  change ((fig8HdrT (ℓ := ℓ) (Pt := Pt)).bitCodec h.1).encode hdr ++
      ((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec h.2).encode pv =
    BitCodec.encode hdr ++ BitCodec.encode (lpubOfV pv)
  rw [bitCodec_lpub h.2 pv]

theorem bitCodec_slotAd (h : (slotAdT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (slotAdOfV v) := by
  rcases v with ⟨i, a⟩
  change BitCodec.encode i ++ ((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec h.2).encode a =
    BitCodec.encode i ++ BitCodec.encode (fig8PubAdOfV a)
  rw [bitCodec_fig8PubAd h.2 a]

/-! ### 3.1 `ckaTargetIface` (`CkaG Pt`) -/

@[expose] def ckaChalPrefix : CKATag → List Bool
  | .send => [false, false, false, false]
  | .sendBad => [false, false, false, true]
  | .chall => [false, false, true]
  | .receive => [false, true]
  | .corr => [true]

omit [BitCodec Pt] in
theorem ckaDom_tyFlat [SampleableType Pt] (g : CKATag) :
    tyFlat ((ckaTargetIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def ckaChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : CKATag) :
    NSerI w (aEnc ℓ Pt) lenR ((ckaTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ ckaChalPrefix g) ((ckaTargetIface ℓ Pt).dom g) (ckaDom_tyFlat g)

theorem ckaChalSer_bits [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (ckaToQ ℓ Pt g x : (CkaG Pt).Domain) := by
  rw [ckaChalSer, prefixedFlatSer_bits, List.append_assoc]
  congr 1
  rcases g with _ | _ | _ | _ | _
  · simpa [ckaChalPrefix, ckaToQ] using (encode_boolToParty x).symm
  · rcases x with ⟨p, r⟩
    change [false, false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode r) =
      [false, false, false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode r)
    rw [encode_boolToParty]
  · simpa [ckaChalPrefix, ckaToQ] using (encode_boolToParty x).symm
  · simpa [ckaChalPrefix, ckaToQ] using (encode_boolToParty x).symm
  · simpa [ckaChalPrefix, ckaToQ] using (encode_boolToParty x).symm

theorem ckaChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (ckaToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain) :=
  ckaChalSer_bits w h13 [true] g x

/-! ### 3.2 `prngTargetIface` (`PrngG Pt`) -/

@[expose] def prngChalPrefix : PRNGTag → List Bool
  | .process => [false, false, false]
  | .challPrng => [false, false, true]
  | .challPrf => [false, true]
  | .corr => [true]

omit [BitCodec Pt] in
theorem prngDom_tyFlat [SampleableType Pt] (g : PRNGTag) :
    tyFlat ((prngTargetIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def prngChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : PRNGTag) :
    NSerI w (aEnc ℓ Pt) lenR ((prngTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ prngChalPrefix g) ((prngTargetIface ℓ Pt).dom g) (prngDom_tyFlat g)

theorem prngChalSer_bits [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (prngToQ ℓ Pt g x : (PrngG Pt).Domain) := by
  rw [prngChalSer, prefixedFlatSer_bits, List.append_assoc]
  congr 1
  cases g <;> rfl

theorem prngChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (prngToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + PrngG Pt).Domain) :=
  prngChalSer_bits w h13 [true] g x

/-! ### 3.3 `fsaeadHeaderIface` (`FsG Pt ℓ`) -/

@[expose] def fsaeadChalPrefix : FSAEADTag → List Bool
  | .tr => [false, false, false, false, false]
  | .ch => [false, false, false, false, true]
  | .cs => [false, false, false, true]
  | .cr => [false, false, true]
  | .dl => [false, true]
  | .ij => [true]

omit [BitCodec Pt] in
theorem fsaeadHeaderDom_tyFlat [SampleableType Pt] (g : FSAEADTag) :
    tyFlat ((fsaeadHeaderIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def fsaeadHeaderChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : FSAEADTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fsaeadHeaderIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fsaeadChalPrefix g) ((fsaeadHeaderIface ℓ Pt).dom g)
    (fsaeadHeaderDom_tyFlat g)

theorem fsaeadHeaderChalSer_bits [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote) :
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (fsHdrToQ ℓ Pt g x : (FsG Pt ℓ).Domain) := by
  rw [fsaeadHeaderChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  rcases g with _ | _ | _ | _ | _ | _
  · rcases x with ⟨a, pv, m⟩
    change [false, false, false, false, false] ++ (BitCodec.encode a ++ (((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv ++ BitCodec.encode m)) =
      [false, false, false, false, false] ++ (BitCodec.encode a ++ (BitCodec.encode (lpubOfV pv) ++ BitCodec.encode m))
    rw [bitCodec_lpub _ pv]
  · rcases x with ⟨a, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    change [false, false, false, false, true] ++ (BitCodec.encode a ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv0 ++ BitCodec.encode m0) ++ (((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv1 ++ BitCodec.encode m1))) =
      [false, false, false, false, true] ++ (BitCodec.encode a ++ ((BitCodec.encode (lpubOfV pv0) ++ BitCodec.encode m0) ++ (BitCodec.encode (lpubOfV pv1) ++ BitCodec.encode m1)))
    rw [bitCodec_lpub _ pv0, bitCodec_lpub _ pv1]
  · cases x; rfl
  · cases x; rfl
  · rcases x with ⟨a, cv⟩
    change [false, true] ++ (BitCodec.encode a ++ ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [false, true] ++ (BitCodec.encode a ++ BitCodec.encode (lctOfV cv))
    rw [bitCodec_lct _ cv]
  · rcases x with ⟨a, cv⟩
    change [true] ++ (BitCodec.encode a ++ ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [true] ++ (BitCodec.encode a ++ BitCodec.encode (lctOfV cv))
    rw [bitCodec_lct _ cv]

theorem fsaeadHeaderChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote) :
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fsHdrToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain) :=
  fsaeadHeaderChalSer_bits w h13 [true] g x

/-! ### 3.4 `fig8SmIface` (`Fig8G Pt ℓ`) -/

@[expose] def fig8SmChalPrefix : SMTag → List Bool
  | .tr => [false, false, false, false]
  | .ch => [false, false, false, true]
  | .dl => [false, false, true]
  | .ij => [false, true]
  | .cr => [true]

omit [BitCodec Pt] in
theorem fig8SmDom_tyFlat [SampleableType Pt] (g : SMTag) :
    tyFlat ((fig8SmIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def fig8SmChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fig8SmIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fig8SmChalPrefix g) ((fig8SmIface ℓ Pt).dom g) (fig8SmDom_tyFlat g)

theorem fig8SmChalSer_bits [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTag)
    (x : ((fig8SmIface ℓ Pt).dom g).denote) :
    (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (fig8ToQ ℓ Pt g x : (Fig8G Pt ℓ).Domain) := by
  rw [fig8SmChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  rcases g with _ | _ | _ | _ | _
  · rcases x with ⟨p, ⟨pv, m⟩, r⟩
    change [false, false, false, false] ++ (BitCodec.encode p ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv ++ BitCodec.encode m) ++ BitCodec.encode r)) =
      [false, false, false, false] ++ (BitCodec.encode (boolToParty p) ++ ((BitCodec.encode (lpubOfV pv) ++ BitCodec.encode m) ++ BitCodec.encode r))
    rw [encode_boolToParty, bitCodec_lpub _ pv]
  · rcases x with ⟨p, ⟨pv0, m0⟩, ⟨pv1, m1⟩, r⟩
    change [false, false, false, true] ++ (BitCodec.encode p ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv0 ++ BitCodec.encode m0) ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv1 ++ BitCodec.encode m1) ++ BitCodec.encode r))) =
      [false, false, false, true] ++ (BitCodec.encode (boolToParty p) ++ ((BitCodec.encode (lpubOfV pv0) ++ BitCodec.encode m0) ++ ((BitCodec.encode (lpubOfV pv1) ++ BitCodec.encode m1) ++ BitCodec.encode r)))
    rw [encode_boolToParty, bitCodec_lpub _ pv0, bitCodec_lpub _ pv1]
  · rcases x with ⟨p, cv⟩
    change [false, false, true] ++ (BitCodec.encode p ++ ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [false, false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode (fig8CtOfV cv))
    rw [encode_boolToParty, bitCodec_fig8Ct _ cv]
  · rcases x with ⟨p, cv⟩
    change [false, true] ++ (BitCodec.encode p ++ ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode (fig8CtOfV cv))
    rw [encode_boolToParty, bitCodec_fig8Ct _ cv]
  · simpa [fig8SmChalPrefix, fig8ToQ] using (encode_boolToParty x).symm

theorem fig8SmChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) :
    (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fig8ToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain) :=
  fig8SmChalSer_bits w h13 [true] g x

/-! ### 3.5 `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) -/

@[expose] def fig8SmDFChalPrefix : SMTagDF → List Bool
  | .tr => [false, false, false, false, false]
  | .ch => [false, false, false, false, true]
  | .dl => [false, false, false, true]
  | .ij => [false, false, true]
  | .cr => [false, true]
  | .df => [true]

omit [BitCodec Pt] in
theorem fig8SmDFDom_tyFlat [SampleableType Pt] (g : SMTagDF) :
    tyFlat ((fig8SmIfaceDF ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def fig8SmDFChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTagDF) :
    NSerI w (aEnc ℓ Pt) lenR ((fig8SmIfaceDF ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fig8SmDFChalPrefix g) ((fig8SmIfaceDF ℓ Pt).dom g)
    (fig8SmDFDom_tyFlat g)

theorem fig8SmDFChalSer_bits [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTagDF)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) :
    (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (fig8DFToQ ℓ Pt g x : (Fig8DFG Pt ℓ).Domain) := by
  rw [fig8SmDFChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  rcases g with _ | _ | _ | _ | _ | _
  · rcases x with ⟨p, ⟨pv, m⟩, r⟩
    change [false, false, false, false, false] ++ (BitCodec.encode p ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv ++ BitCodec.encode m) ++ BitCodec.encode r)) =
      [false, false, false, false, false] ++ (BitCodec.encode (boolToParty p) ++ ((BitCodec.encode (lpubOfV pv) ++ BitCodec.encode m) ++ BitCodec.encode r))
    rw [encode_boolToParty, bitCodec_lpub _ pv]
  · rcases x with ⟨p, ⟨pv0, m0⟩, ⟨pv1, m1⟩, r⟩
    change [false, false, false, false, true] ++ (BitCodec.encode p ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv0 ++ BitCodec.encode m0) ++ ((((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode pv1 ++ BitCodec.encode m1) ++ BitCodec.encode r))) =
      [false, false, false, false, true] ++ (BitCodec.encode (boolToParty p) ++ ((BitCodec.encode (lpubOfV pv0) ++ BitCodec.encode m0) ++ ((BitCodec.encode (lpubOfV pv1) ++ BitCodec.encode m1) ++ BitCodec.encode r)))
    rw [encode_boolToParty, bitCodec_lpub _ pv0, bitCodec_lpub _ pv1]
  · rcases x with ⟨p, cv⟩
    change [false, false, false, true] ++ (BitCodec.encode p ++ ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [false, false, false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode (fig8CtOfV cv))
    rw [encode_boolToParty, bitCodec_fig8Ct _ cv]
  · rcases x with ⟨p, cv⟩
    change [false, false, true] ++ (BitCodec.encode p ++ ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv) = [false, false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode (fig8CtOfV cv))
    rw [encode_boolToParty, bitCodec_fig8Ct _ cv]
  · simpa [fig8SmDFChalPrefix, fig8DFToQ] using (encode_boolToParty x).symm
  · rcases x with ⟨p, cv1, cv2⟩
    change [true] ++ (BitCodec.encode p ++ (((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv1 ++ ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode cv2)) =
      [true] ++ (BitCodec.encode (boolToParty p) ++ (BitCodec.encode (fig8CtOfV cv1) ++ BitCodec.encode (fig8CtOfV cv2)))
    rw [encode_boolToParty, bitCodec_fig8Ct _ cv1, bitCodec_fig8Ct _ cv2]

theorem fig8SmDFChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) :
    (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fig8DFToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain) :=
  fig8SmDFChalSer_bits w h13 [true] g x

/-! ### 3.6 `extractPtPrfBaseIface` / `extractPtPrfIface` (`PtPrfG Pt`, SC4) -/

@[expose] def extractPtPrfChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
  prefixedFlatSer h13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl

theorem extractPtPrfChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (x : Pt) :
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode (x : (PtPrfG Pt).Domain) :=
  prefixedFlatSer_bits h13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl x

theorem extractPtPrfChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (x : ((extractPtPrfIface ℓ Pt).dom ()).denote) :
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true]).bits x =
      BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain) :=
  extractPtPrfChalSer_bits w h13 [true] x

/-! ### 3.7 `saltPrfTargetIface` (`SaltPrfG`, SC2) -/

@[expose] def saltPrfChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (BV256 (ℓ := ℓ) (Pt := Pt)) [] :=
  prefixedFlatSer h13 pre (BV256 (ℓ := ℓ) (Pt := Pt)) rfl

theorem saltPrfChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (x : BitVec 256) :
    (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode ((saltPrfWireBij ℓ Pt).toQ () x : SaltPrfG.Domain) := by
  refine (prefixedFlatSer_bits h13 pre (BV256 (ℓ := ℓ) (Pt := Pt)) rfl x).trans ?_
  change pre ++ BitCodec.encode x = pre ++ BitCodec.encode (salt32OfV x)
  rw [encode_salt32OfV]

theorem saltPrfChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (x : BitVec 256) :
    (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true]).bits x =
      BitCodec.encode (.inr ((saltPrfWireBij ℓ Pt).toQ () x) :
        (sessPrimSpec ℓ Pt + SaltPrfG).Domain) :=
  saltPrfChalSer_bits w h13 [true] x

/-! ### 3.8 `slotOtccaTargetIface` (`SlotG Pt ℓ`, SC2) -/

@[expose] def otccaChalPrefix : OTCCATag → List Bool
  | .enc => [false]
  | .dec => [true]

omit [BitCodec Pt] in
theorem slotOtccaDom_tyFlat (g : OTCCATag) :
    tyFlat ((slotOtccaTargetIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def slotOtccaChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : OTCCATag) :
    NSerI w (aEnc ℓ Pt) lenR ((slotOtccaTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ otccaChalPrefix g) ((slotOtccaTargetIface ℓ Pt).dom g)
    (slotOtccaDom_tyFlat g)

theorem slotOtccaChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote) :
    (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ g x : (SlotG Pt ℓ).Domain) := by
  rw [slotOtccaChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  rcases g with _ | _
  · rcases x with ⟨a, m⟩
    change [false] ++ (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ BitCodec.encode m) = [false] ++ (BitCodec.encode (slotAdOfV a) ++ BitCodec.encode m)
    rw [bitCodec_slotAd _ a]
  · rcases x with ⟨a, c⟩
    change [true] ++ (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ ((wireSaltCtT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode c) =
      [true] ++ (BitCodec.encode (slotAdOfV a) ++ BitCodec.encode (wireSaltCtOfV c))
    rw [bitCodec_slotAd _ a, bitCodec_wireSaltCt _ c]

theorem slotOtccaChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote) :
    (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr ((slotOtccaWireBij ℓ Pt).toQ g x) :
        (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain) :=
  slotOtccaChalSer_bits w h13 [true] g x

/-! ### 3.9 `fsaeadPubTargetIface` (`FsPubG Pt ℓ`, SC2) -/

omit [BitCodec Pt] in
theorem fsaeadPubDom_tyFlat (g : FSAEADTag) :
    tyFlat ((fsaeadPubTargetIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def fsaeadPubChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : FSAEADTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fsaeadPubTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fsaeadChalPrefix g) ((fsaeadPubTargetIface ℓ Pt).dom g)
    (fsaeadPubDom_tyFlat g)

theorem fsaeadPubChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote) :
    (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode ((fsaeadPubWireBij ℓ Pt).toQ g x : (FsPubG Pt ℓ).Domain) := by
  rw [fsaeadPubChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  rcases g with _ | _ | _ | _ | _ | _
  · rcases x with ⟨a, m⟩
    change [false, false, false, false, false] ++ (((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ BitCodec.encode m) =
      [false, false, false, false, false] ++ (BitCodec.encode (fig8PubAdOfV a) ++ BitCodec.encode m)
    rw [bitCodec_fig8PubAd _ a]
  · rcases x with ⟨a, m0, m1⟩
    change [false, false, false, false, true] ++ (((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ (BitCodec.encode m0 ++ BitCodec.encode m1)) =
      [false, false, false, false, true] ++ (BitCodec.encode (fig8PubAdOfV a) ++ (BitCodec.encode m0 ++ BitCodec.encode m1))
    rw [bitCodec_fig8PubAd _ a]
  · cases x; rfl
  · cases x; rfl
  · rcases x with ⟨a, c⟩
    change [false, true] ++ (((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode c) =
      [false, true] ++ (BitCodec.encode (fig8PubAdOfV a) ++ BitCodec.encode (lctOfV c))
    rw [bitCodec_fig8PubAd _ a, bitCodec_lct _ c]
  · rcases x with ⟨a, c⟩
    change [true] ++ (((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode a ++ ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode c) =
      [true] ++ (BitCodec.encode (fig8PubAdOfV a) ++ BitCodec.encode (lctOfV c))
    rw [bitCodec_fig8PubAd _ a, bitCodec_lct _ c]

theorem fsaeadPubChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote) :
    (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr ((fsaeadPubWireBij ℓ Pt).toQ g x) :
        (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain) :=
  fsaeadPubChalSer_bits w h13 [true] g x

end TargetChalSer

/-! ## 4. List-inclusive `layNoNatTag`, `sLay` `DesFOKN`, and `QueryGN` `PrimOKC` assembly -/

section Assembly

/-- Layouts built from `.unit`, `.bool`, `.base`, `.opt`, `.prod`, `.sum`, and `.list` (no `.nat`,
`.natFix`, or `.tag`). -/
@[expose] def layNoNatTag {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .base _ _ => true
  | _, .opt L | _, .list L => layNoNatTag L
  | _, .prod L M | _, .sum L M => layNoNatTag L && layNoNatTag M
  | _, .nat | _, .natFix _ | _, .tag _ => false

theorem length_lt_layEncList {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) : ∀ l : List t.denote, l.length < (layEncList enc L l).length
  | [] => by simp [layEncList]
  | _ :: l => by
      have ih := length_lt_layEncList (enc := enc) L l
      simp only [layEncList, List.length_cons, List.length_append]
      omega

theorem mem_layEnc_le_layEncList {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) :
    ∀ (l : List t.denote) (x : t.denote), x ∈ l →
      (layEnc enc L x).length ≤ (layEncList enc L l).length
  | [], _, hx => by simp at hx
  | _ :: l, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp only [layEncList, List.length_cons, List.length_append]; omega
      · have ih := mem_layEnc_le_layEncList (enc := enc) L l x hmem
        simp only [layEncList, List.length_cons, List.length_append]
        omega

/-- On any `layNoNatTag` layout (including `.list`), `Fits w (layEnc enc L v).length` automatically
implies `ValFitsW w enc t v`. -/
theorem valFitsW_of_layNoNatTag {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (L : Lay t), layNoNatTag L = true → ∀ (v : t.denote),
      Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ => trivial
  | _, .bool, _, _, _ => trivial
  | _, .base _ _, _, _, hf => by simpa only [layEnc, ValFitsW] using hf
  | _, .opt _, _, none, _ => trivial
  | _, .opt L, h, some a, hf =>
      valFitsW_of_layNoNatTag L h a (fits_mono hf (by simp [layEnc]))
  | _, .prod L M, h, v, hf =>
      ⟨valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 v.1
        (fits_mono hf (by simp [layEnc])),
       valFitsW_of_layNoNatTag M (Bool.and_eq_true_iff.1 h).2 v.2
        (fits_mono hf (by simp [layEnc]))⟩
  | _, .sum L _, h, .inl a, hf =>
      valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 a (fits_mono hf (by simp [layEnc]))
  | _, .sum _ M, h, .inr b, hf =>
      valFitsW_of_layNoNatTag M (Bool.and_eq_true_iff.1 h).2 b (fits_mono hf (by simp [layEnc]))
  | _, .list L, h, l, hf =>
      ⟨fits_mono hf (Nat.le_of_lt (by simpa only [layEnc] using length_lt_layEncList L l)),
       fun x hx => valFitsW_of_layNoNatTag L h x
        (fits_mono hf (by simpa only [layEnc] using mem_layEnc_le_layEncList L l x hx))⟩
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .tag _, h, _, _ => Bool.noConfusion h

/-- All 32 `SessOp` answer layouts satisfy `layNoNatTag = true`. -/
theorem sessCod_noNatTag {ℓ : ℕ} {Pt : Type} (o : SessOp) :
    layNoNatTag (sessCodLay ℓ Pt o) = true := by
  rcases o with o | o | o | _ | _ | _ | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Pull-back query codec `B.domCodec` inherits `LawfulBitCodec` from `W.Domain`. -/
theorem lawful_wireBij_domCodec {S : Sig} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {J : Iface S (_root_.unifSpec + W)}
    (B : WireBij W J) (hW : LawfulBitCodec W.Domain) :
    @LawfulBitCodec (Σ g : J.Tag, (J.dom g).denote) B.domCodec := by
  intro gx rest
  change (BitCodec.decode (α := W.Domain) (BitCodec.encode (B.toQ gx.1 gx.2) ++ rest)).map
      (fun p => (B.ofQ p.1, p.2)) = some (gx, rest)
  rw [hW (B.toQ gx.1 gx.2) rest]
  simp [B.ofQ_toQ]

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Concrete `nwCode`-wrapped native deserializer block for `sLay ℓ Pt t h` at word size `w`. -/
@[expose] def sLayDesCode (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (o : Nat) : List (RAMInstr numRegs) :=
  nwCode (ndes w (aEnc ℓ Pt) hw (sLay ℓ Pt t h) (sLay_layW w t h)) regC regQ regX o

/-- Instruction length of `sLayDesCode`. -/
@[expose] def sLayDesLen (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : Nat :=
  8 + (ndes w (aEnc ℓ Pt) hw (sLay ℓ Pt t h) (sLay_layW w t h)).len + 1

theorem sLayDesCode_length (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (o : Nat) :
    (sLayDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o).length = sLayDesLen (ℓ := ℓ) (Pt := Pt) w hw t h :=
  nwCode_length _ _ _ _ _

/-- **Closed `DesFOKN` instance** for any `adm` + `layNoNatTag` Session type (`ValFitsW` discharged
automatically from `Fits w bs.length`). -/
theorem sLay_desFOKN_of_fits {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (sLayDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) :=
  ndes_desFOKN' (sLay ℓ Pt t (adm_noTbl t ha)) (sLay_layW w t (adm_noTbl t ha)) hw M p o hb
    regC regQ regT regX (· = regFp) _ nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs, sLay_layOK hPt t (adm_noTbl t ha) ha v,
       valFitsW_of_layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hf)⟩) hc

/-- **End-to-end native `PrimOKC` (`QueryGN.queryPrimOKN`)** for any tag `g` of an
`atomicSig ℓ Pt` interface `I` equipped with an `NSerI` root serializer `S0` and `adm` +
`layNoNatTag` codomain layouts across `I`. -/
theorem nativeQueryPrimOKN {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : Nat} {M : RAMMacros} (hw : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (g : I.Tag)
    (hno : layNoNatTag (sLay ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y) :
    PrimOKC (O := O) w M (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          cap)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLay ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w Lx + 12) := by
  have hGuard : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (pqLenGuardBlk cap o) →
      AGuardOK w M
        (fun g' _ y =>
          (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
            cap)
        p o 5 regQ regC regT (fun _ => 4) := fun _ _ hblk =>
    lenGuardOK
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
      (fun _ _ _ => Iff.rfl)
      (fun g' x y => by rw [hsplit g' x y, List.length_append])
      hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  refine queryPrimOKN (O := O) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) v ∧
        Fits w bs.length)
    hw g (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
    serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩)
    hdec hGuard
    (fun p o hb hblk => sLay_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno M p o hb hblk)
    (fun x y hy =>
      ⟨layEnc (aEnc ℓ Pt) (sLay ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y,
       ⟨rfl, fits_mono hcap hy⟩, hsplit g x y⟩)
    (fun x y hy => by
      rw [hsplit g x y, List.length_append]
      exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLay ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w)

end Assembly

end Computational.Proofs.WordRAM.Native.SessQuerySer
