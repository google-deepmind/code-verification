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

/-! # Native bit-stream query serializers for Session (`Native/SessQuerySer`) -/

public section

set_option autoImplicit false

open _root_.MainSecurity (BitCodec LawfulBitCodec Fits)
open _root_.ReductionDsl (Sig Ty Iface SigCodec atomicSig AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicCurveCheckOp PK PtT B BV256 CKATag PRNGTag OTCCATag FSAEADTag SMTag
  SMTagDF boolToParty salt32OfV lpubT lpubOfV wireSaltCtT wireSaltCtOfV lctT lctOfV
  fig8PubAdT fig8PubAdOfV slotAdT slotAdOfV fig8CtT fig8CtOfV ckaTargetIface prngTargetIface
  fsaeadHeaderIface fig8SmIface fig8SmIfaceDF saltPrfTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface extractPtPrfIface)
open _root_.SessionPrim (SessOp SessPrimQuery sessPrimSpec instBitCodecSessDom)
open _root_.CryptoVerification.E2E.RAM (CkaG PrngG FsG Fig8G Fig8DFG SaltPrfG SlotG FsPubG PtPrfG)

namespace Computational.Proofs.WordRAM.Native.SessQuerySer

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (symIn grpIn spqrIn)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs ValFitsW)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (sessCodLay encode_salt32OfV
  sLay_lpub_layEnc sLay_wireSaltCt_layEnc sLay_lct_layEnc sLay_fig8Ct_layEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserPrefixed nserUnit nserBool nserNat
  nserBase nserProd nserOpt nserSum)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ prngToQ fsHdrToQ fig8ToQ fig8DFToQ)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij fsaeadPubWireBij)

theorem regQ_ge13 : 13 ≤ regQ.val := by decide
theorem sEnc_eq_aEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : (sEnc (S := atomicSig ℓ Pt)) = aEnc ℓ Pt := rfl

@[expose] def tyFlat {S : Sig} : Ty S → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => tyFlat t
  | .prod t u | .sum t u => tyFlat t && tyFlat u
  | .list _ | .tbl _ => false

theorem tyFlat_noTbl {S : Sig} : ∀ (t : Ty S), tyFlat t = true → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h => tyFlat_noTbl t h
  | .prod t u, h | .sum t u, h => ⟨tyFlat_noTbl t (Bool.and_eq_true_iff.1 h).1, tyFlat_noTbl u (Bool.and_eq_true_iff.1 h).2⟩
  | .list _, h | .tbl _, h => Bool.noConfusion h

@[expose] def flatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) : (t : Ty S) → tyFlat t = true → (π : List Bool) → NSerI w sEnc lenR t π
  | .base b, _, π => nserBase h13 b π
  | .unit, _, π => nserUnit π
  | .bool, _, π => nserBool h13 π
  | .nat, _, π => nserNat h13 π
  | .opt t, h, π => nserOpt h13 (flatSer h13 t h (π ++ [false]))
  | .prod t u, h, π => nserProd h13 (flatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false])) (flatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π => nserSum h13 (flatSer h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true])) (flatSer h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

theorem flatSer_bits {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).bits v = (t.bitCodec (tyFlat_noTbl t h)).encode v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => congrArg (true :: ·) (flatSer_bits h13 t h (π ++ [false]) a)
  | .prod t u, h, _, v => congrArg₂ (· ++ ·) (flatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 _ v.1) (flatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 _ v.2)
  | .sum t _, h, _, .inl a => congrArg (false :: ·) (flatSer_bits h13 t (Bool.and_eq_true_iff.1 h).1 _ a)
  | .sum _ u, h, _, .inr b => congrArg (true :: ·) (flatSer_bits h13 u (Bool.and_eq_true_iff.1 h).2 _ b)
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

@[expose] def flatTimeConst {S : Sig} : Ty S → List Bool → Nat
  | .unit, _ | .list _, _ | .tbl _, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 41
  | .base _, π => (navCode π).length + 17
  | .opt t, π => (navCode π).length + 18 + flatTimeConst t (π ++ [false])
  | .prod t u, π => flatTimeConst t (π ++ [false]) + flatTimeConst u (π ++ [true])
  | .sum t u, π => (navCode π).length + 19 + max (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))

theorem flatSer_time_le {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤ 48 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, π, _ | .unit, _, π, _ | .bool, _, π, _ | .nat, _, π, _ | .opt _, _, π, none => by
      simp only [flatSer, nserBase, nserUnit, nserBool, nserNat, nserOpt, flatTimeConst, List.length_nil, List.length_singleton]; omega
  | .opt t, h, π, some a => by
      have ih := flatSer_time_le (w := w) h13 t h (π ++ [false]) a; simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, π, v => by
      have ih1 := flatSer_time_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := flatSer_time_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, π, .inl a => by
      have ih := flatSer_time_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      have := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, π, .inr b => by
      have ih := flatSer_time_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      have := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

@[expose] def prefixedFlatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) : NSerI w sEnc lenR t [] :=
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
  simp only [prefixedFlatSer, nserPrefixed, List.length_append]; omega

section SessOpSer
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def sessOpTagBits (o : SessOp) : List Bool := BitCodec.encode o
theorem sessOpTagBits_eq (o : SessOp) : sessOpTagBits o = BitCodec.encode o := rfl

@[expose] def spqrOpFlat : AtomicSpqrKemOp → Bool
  | .spqrChainAddEpoch => false | _ => true

@[expose] def sessOpFlat : SessOp → Bool
  | .spqr o => spqrOpFlat o | _ => true

@[expose, reducible] def sessDomTy (ℓ : ℕ) (Pt : Type) : SessOp → Ty (atomicSig ℓ Pt)
  | .sym o => AtomicSymOp.dom ℓ Pt o | .grp o => AtomicGroupOp.dom ℓ Pt o
  | .spqr o => AtomicSpqrKemOp.dom ℓ Pt o | .ptEnc => PtT
  | .ptDec | .curve .decEncCheck => PK | .curve .checkRatchetKeyOnCurve => B 32 | .samplePt => .unit

@[expose] def sessDomIn (ℓ : ℕ) (Pt : Type) : (o : SessOp) → (sessDomTy ℓ Pt o).denote → SessOp.Dom ℓ Pt o
  | .sym o => symIn ℓ Pt o | .grp o => grpIn ℓ Pt o | .spqr o => spqrIn ℓ Pt o
  | .ptEnc | .ptDec | .curve .decEncCheck | .curve .checkRatchetKeyOnCurve | .samplePt => id

omit [BitCodec Pt] in
theorem sessDom_noTbl (o : SessOp) : (sessDomTy ℓ Pt o).NoTbl := by
  rcases o with o | o | o | _ | _ | o | _ <;> first | (cases o <;> trivial) | trivial

omit [BitCodec Pt] in
theorem sessDom_tyFlat (o : SessOp) (ho : sessOpFlat o = true) : tyFlat (sessDomTy ℓ Pt o) = true := by
  rcases o with o | o | o | _ | _ | o | _ <;> first | (cases o <;> first | rfl | cases ho) | rfl

theorem sessDom_bitCodec (o : SessOp) (h : (sessDomTy ℓ Pt o).NoTbl) (x : (sessDomTy ℓ Pt o).denote) :
    ((sessDomTy ℓ Pt o).bitCodec h).encode x = (instBitCodecSessDom ℓ Pt o).encode (sessDomIn ℓ Pt o x) := by
  rcases o with o | o | o | _ | _ | o | _ <;> first | (cases o <;> rfl) | rfl

@[expose] def sessDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) : NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt o) [] :=
  prefixedFlatSer h13 (pre ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho)

theorem sessDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x =
      pre ++ BitCodec.encode (⟨o, sessDomIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) := by
  rw [sessDomSer, prefixedFlatSer_bits, sessDom_bitCodec, sessOpTagBits, List.append_assoc]; rfl

theorem sessDomSer_bits_coin (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (o : SessOp) (ho : sessOpFlat o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [] o ho).bits x =
      BitCodec.encode (⟨o, sessDomIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) := by
  simpa using sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w h13 [] o ho x

theorem sessDomSer_bits_add {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain]
    (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (o : SessOp) (ho : sessOpFlat o = true)
    (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false] o ho).bits x =
      BitCodec.encode (.inl ⟨o, sessDomIn ℓ Pt o x⟩ : (sessPrimSpec ℓ Pt + W).Domain) :=
  sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w h13 [false] o ho x

@[expose] def symOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicSymOp) :
    NSerI w (aEnc ℓ Pt) lenR (AtomicSymOp.dom ℓ Pt o) [] := sessDomSer w h13 pre (.sym o) rfl
theorem symOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSymOp) (x : (AtomicSymOp.dom ℓ Pt o).denote) :
    (symOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x = pre ++ BitCodec.encode (⟨.sym o, symIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.sym o) rfl x

@[expose] def grpOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicGroupOp) :
    NSerI w (aEnc ℓ Pt) lenR (AtomicGroupOp.dom ℓ Pt o) [] := sessDomSer w h13 pre (.grp o) rfl
theorem grpOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicGroupOp) (x : (AtomicGroupOp.dom ℓ Pt o).denote) :
    (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x = pre ++ BitCodec.encode (⟨.grp o, grpIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.grp o) rfl x

@[expose] def spqrFlatOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSpqrKemOp) (ho : spqrOpFlat o = true) : NSerI w (aEnc ℓ Pt) lenR (AtomicSpqrKemOp.dom ℓ Pt o) [] :=
  sessDomSer w h13 pre (.spqr o) ho
theorem spqrFlatOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSpqrKemOp) (ho : spqrOpFlat o = true) (x : (AtomicSpqrKemOp.dom ℓ Pt o).denote) :
    (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x = pre ++ BitCodec.encode (⟨.spqr o, spqrIn ℓ Pt o x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.spqr o) ho x

@[expose] def ptEncDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PtT (ℓ := ℓ) (Pt := Pt)) [] := sessDomSer w h13 pre .ptEnc rfl
theorem ptEncDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (x : Pt) :
    (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x = pre ++ BitCodec.encode (⟨.ptEnc, x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .ptEnc rfl x

@[expose] def ptDecDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PK (ℓ := ℓ) (Pt := Pt)) [] := sessDomSer w h13 pre .ptDec rfl
theorem ptDecDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (x : (PK (ℓ := ℓ) (Pt := Pt)).denote) :
    (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x = pre ++ BitCodec.encode (⟨.ptDec, x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .ptDec rfl x

@[expose] def curveOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicCurveCheckOp) :
    NSerI w (aEnc ℓ Pt) lenR (sessDomTy ℓ Pt (.curve o)) [] := sessDomSer w h13 pre (.curve o) rfl
theorem curveOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicCurveCheckOp) (x : (sessDomTy ℓ Pt (.curve o)).denote) :
    (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x = pre ++ BitCodec.encode (⟨.curve o, sessDomIn ℓ Pt (.curve o) x⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre (.curve o) rfl x

@[expose] def samplePtDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (.unit : Ty (atomicSig ℓ Pt)) [] := sessDomSer w h13 pre .samplePt rfl
theorem samplePtDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (x : Unit) :
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x = pre ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) :=
  sessDomSer_bits w h13 pre .samplePt rfl x
end SessOpSer

section TargetChalSer
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
theorem encode_boolToParty (b : Bool) : BitCodec.encode (boolToParty b) = BitCodec.encode b := by cases b <;> rfl

theorem bitCodec_lpub (h : (lpubT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((lpubT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (lpubOfV v) :=
  (sLay_layEnc lpubT h v).symm.trans (sLay_lpub_layEnc h v)

theorem bitCodec_wireSaltCt (h : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((wireSaltCtT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (wireSaltCtOfV v) :=
  (sLay_layEnc wireSaltCtT h v).symm.trans (sLay_wireSaltCt_layEnc h v)

theorem bitCodec_lct (h : (lctT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((lctT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (lctOfV v) :=
  (sLay_layEnc lctT h v).symm.trans (sLay_lct_layEnc h v)

theorem bitCodec_fig8Ct (h : (fig8CtT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fig8CtT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (fig8CtOfV v) :=
  (sLay_layEnc fig8CtT h v).symm.trans (sLay_fig8Ct_layEnc h v)

theorem bitCodec_fig8PubAd (h : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (fig8PubAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((fig8PubAdT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (fig8PubAdOfV v) := by
  rcases v with ⟨_, pv⟩; exact congrArg (_ ++ ·) (bitCodec_lpub h.2 pv)

theorem bitCodec_slotAd (h : (slotAdT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    ((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec h).encode v = BitCodec.encode (slotAdOfV v) := by
  rcases v with ⟨_, a⟩; exact congrArg (_ ++ ·) (bitCodec_fig8PubAd h.2 a)

@[expose] def ckaChalPrefix : CKATag → List Bool
  | .send => [false, false, false, false] | .sendBad => [false, false, false, true]
  | .chall => [false, false, true] | .receive => [false, true] | .corr => [true]
omit [BitCodec Pt] in
theorem ckaDom_tyFlat [SampleableType Pt] (g : CKATag) : tyFlat ((ckaTargetIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def ckaChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : CKATag) :
    NSerI w (aEnc ℓ Pt) lenR ((ckaTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ ckaChalPrefix g) ((ckaTargetIface ℓ Pt).dom g) (ckaDom_tyFlat g)
theorem ckaChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (ckaToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain) := by
  rw [ckaChalSer, prefixedFlatSer_bits, List.append_assoc]; refine congrArg (true :: ·) ?_
  cases g with
  | sendBad => rcases x with ⟨p, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (encode_boolToParty p).symm)
  | _ => simpa [ckaChalPrefix, ckaToQ] using (encode_boolToParty x).symm

@[expose] def prngChalPrefix : PRNGTag → List Bool
  | .process => [false, false, false] | .challPrng => [false, false, true] | .challPrf => [false, true] | .corr => [true]
omit [BitCodec Pt] in
theorem prngDom_tyFlat [SampleableType Pt] (g : PRNGTag) : tyFlat ((prngTargetIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def prngChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : PRNGTag) :
    NSerI w (aEnc ℓ Pt) lenR ((prngTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ prngChalPrefix g) ((prngTargetIface ℓ Pt).dom g) (prngDom_tyFlat g)
theorem prngChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g).denote) :
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (prngToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + PrngG Pt).Domain) := by
  rw [prngChalSer, prefixedFlatSer_bits, List.append_assoc]; refine congrArg (true :: ·) ?_; cases g <;> rfl

@[expose] def fsaeadChalPrefix : FSAEADTag → List Bool
  | .tr => [false, false, false, false, false] | .ch => [false, false, false, false, true]
  | .cs => [false, false, false, true] | .cr => [false, false, true] | .dl => [false, true] | .ij => [true]
omit [BitCodec Pt] in
theorem fsaeadHeaderDom_tyFlat [SampleableType Pt] (g : FSAEADTag) : tyFlat ((fsaeadHeaderIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def fsaeadHeaderChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : FSAEADTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fsaeadHeaderIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fsaeadChalPrefix g) ((fsaeadHeaderIface ℓ Pt).dom g) (fsaeadHeaderDom_tyFlat g)
theorem fsaeadHeaderChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g).denote) :
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fsHdrToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain) := by
  rw [fsaeadHeaderChalSer, prefixedFlatSer_bits, List.append_assoc, List.cons_append, List.nil_append]
  refine congrArg (true :: ·) ?_
  cases g with
  | tr => rcases x with ⟨_, pv, _⟩; exact congrArg (false :: false :: false :: false :: false :: ·) (congrArg (_ ++ ·) (congrArg (· ++ _) (bitCodec_lpub _ pv)))
  | ch => rcases x with ⟨_, ⟨pv0, _⟩, ⟨pv1, _⟩⟩
          exact congrArg (false :: false :: false :: false :: true :: ·) (congrArg (_ ++ ·) (congrArg₂ (· ++ ·) (congrArg (· ++ _) (bitCodec_lpub _ pv0)) (congrArg (· ++ _) (bitCodec_lpub _ pv1))))
  | cs | cr => cases x; rfl
  | dl => rcases x with ⟨_, cv⟩; exact congrArg (false :: true :: ·) (congrArg (_ ++ ·) (bitCodec_lct _ cv))
  | ij => rcases x with ⟨_, cv⟩; exact congrArg (true :: ·) (congrArg (_ ++ ·) (bitCodec_lct _ cv))

@[expose] def fig8SmChalPrefix : SMTag → List Bool
  | .tr => [false, false, false, false] | .ch => [false, false, false, true]
  | .dl => [false, false, true] | .ij => [false, true] | .cr => [true]
omit [BitCodec Pt] in
theorem fig8SmDom_tyFlat [SampleableType Pt] (g : SMTag) : tyFlat ((fig8SmIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def fig8SmChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fig8SmIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fig8SmChalPrefix g) ((fig8SmIface ℓ Pt).dom g) (fig8SmDom_tyFlat g)
theorem fig8SmChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : SMTag) (x : ((fig8SmIface ℓ Pt).dom g).denote) :
    (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fig8ToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain) := by
  rw [fig8SmChalSer, prefixedFlatSer_bits, List.append_assoc, List.cons_append, List.nil_append]
  refine congrArg (true :: ·) ?_
  cases g with
  | tr => rcases x with ⟨p, ⟨pv, _⟩, _⟩
          exact congrArg (false :: false :: false :: false :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (congrArg (· ++ _) (congrArg (· ++ _) (bitCodec_lpub _ pv))))
  | ch => rcases x with ⟨p, ⟨pv0, _⟩, ⟨pv1, _⟩, _⟩
          exact congrArg (false :: false :: false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm
            (congrArg₂ (· ++ ·) (congrArg (· ++ _) (bitCodec_lpub _ pv0)) (congrArg (· ++ _) (congrArg (· ++ _) (bitCodec_lpub _ pv1)))))
  | dl => rcases x with ⟨p, cv⟩; exact congrArg (false :: false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (bitCodec_fig8Ct _ cv))
  | ij => rcases x with ⟨p, cv⟩; exact congrArg (false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (bitCodec_fig8Ct _ cv))
  | cr => exact congrArg (true :: ·) (encode_boolToParty x).symm

@[expose] def fig8SmDFChalPrefix : SMTagDF → List Bool
  | .tr => [false, false, false, false, false] | .ch => [false, false, false, false, true]
  | .dl => [false, false, false, true] | .ij => [false, false, true] | .cr => [false, true] | .df => [true]
omit [BitCodec Pt] in
theorem fig8SmDFDom_tyFlat [SampleableType Pt] (g : SMTagDF) : tyFlat ((fig8SmIfaceDF ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def fig8SmDFChalSer [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTagDF) :
    NSerI w (aEnc ℓ Pt) lenR ((fig8SmIfaceDF ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fig8SmDFChalPrefix g) ((fig8SmIfaceDF ℓ Pt).dom g) (fig8SmDFDom_tyFlat g)
theorem fig8SmDFChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g).denote) :
    (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr (fig8DFToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain) := by
  rw [fig8SmDFChalSer, prefixedFlatSer_bits, List.append_assoc, List.cons_append, List.nil_append]
  refine congrArg (true :: ·) ?_
  cases g with
  | tr => rcases x with ⟨p, ⟨pv, _⟩, _⟩
          exact congrArg (false :: false :: false :: false :: false :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (congrArg (· ++ _) (congrArg (· ++ _) (bitCodec_lpub _ pv))))
  | ch => rcases x with ⟨p, ⟨pv0, _⟩, ⟨pv1, _⟩, _⟩
          exact congrArg (false :: false :: false :: false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm
            (congrArg₂ (· ++ ·) (congrArg (· ++ _) (bitCodec_lpub _ pv0)) (congrArg (· ++ _) (congrArg (· ++ _) (bitCodec_lpub _ pv1)))))
  | dl => rcases x with ⟨p, cv⟩; exact congrArg (false :: false :: false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (bitCodec_fig8Ct _ cv))
  | ij => rcases x with ⟨p, cv⟩; exact congrArg (false :: false :: true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (bitCodec_fig8Ct _ cv))
  | cr => exact congrArg (false :: true :: ·) (encode_boolToParty x).symm
  | df => rcases x with ⟨p, cv1, cv2⟩
          exact congrArg (true :: ·) (congrArg₂ (· ++ ·) (encode_boolToParty p).symm (congrArg₂ (· ++ ·) (bitCodec_fig8Ct _ cv1) (bitCodec_fig8Ct _ cv2)))

@[expose] def extractPtPrfChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (PtT (ℓ := ℓ) (Pt := Pt)) [] := prefixedFlatSer h13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl
theorem extractPtPrfChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (x : Pt) :
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x = pre ++ BitCodec.encode (x : (PtPrfG Pt).Domain) :=
  prefixedFlatSer_bits h13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl x
theorem extractPtPrfChalSer_bits_inr [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (x : ((extractPtPrfIface ℓ Pt).dom ()).denote) :
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true]).bits x = BitCodec.encode (.inr x : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain) :=
  extractPtPrfChalSer_bits w h13 [true] x

@[expose] def saltPrfChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (BV256 (ℓ := ℓ) (Pt := Pt)) [] := prefixedFlatSer h13 pre (BV256 (ℓ := ℓ) (Pt := Pt)) rfl
theorem saltPrfChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (x : BitVec 256) :
    (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x = pre ++ BitCodec.encode ((saltPrfWireBij ℓ Pt).toQ () x : SaltPrfG.Domain) :=
  (prefixedFlatSer_bits h13 pre (BV256 (ℓ := ℓ) (Pt := Pt)) rfl x).trans (congrArg (pre ++ ·) (encode_salt32OfV x).symm)
theorem saltPrfChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (x : BitVec 256) :
    (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true]).bits x =
      BitCodec.encode (.inr ((saltPrfWireBij ℓ Pt).toQ () x) : (sessPrimSpec ℓ Pt + SaltPrfG).Domain) :=
  saltPrfChalSer_bits w h13 [true] x

@[expose] def otccaChalPrefix : OTCCATag → List Bool | .enc => [false] | .dec => [true]
omit [BitCodec Pt] in
theorem slotOtccaDom_tyFlat (g : OTCCATag) : tyFlat ((slotOtccaTargetIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def slotOtccaChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : OTCCATag) :
    NSerI w (aEnc ℓ Pt) lenR ((slotOtccaTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ otccaChalPrefix g) ((slotOtccaTargetIface ℓ Pt).dom g) (slotOtccaDom_tyFlat g)
theorem slotOtccaChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote) :
    (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ g x : (SlotG Pt ℓ).Domain) := by
  rw [slotOtccaChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  cases g with
  | enc => rcases x with ⟨a, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (bitCodec_slotAd _ a))
  | dec => rcases x with ⟨a, c⟩; exact congrArg (_ ++ ·) (congrArg₂ (· ++ ·) (bitCodec_slotAd _ a) (bitCodec_wireSaltCt _ c))
theorem slotOtccaChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote) :
    (slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr ((slotOtccaWireBij ℓ Pt).toQ g x) : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain) :=
  slotOtccaChalSer_bits w h13 [true] g x

omit [BitCodec Pt] in
theorem fsaeadPubDom_tyFlat (g : FSAEADTag) : tyFlat ((fsaeadPubTargetIface ℓ Pt).dom g) = true := by cases g <;> rfl
@[expose] def fsaeadPubChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : FSAEADTag) :
    NSerI w (aEnc ℓ Pt) lenR ((fsaeadPubTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ fsaeadChalPrefix g) ((fsaeadPubTargetIface ℓ Pt).dom g) (fsaeadPubDom_tyFlat g)
theorem fsaeadPubChalSer_bits_inr (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (g : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote) :
    (fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).bits x =
      BitCodec.encode (.inr ((fsaeadPubWireBij ℓ Pt).toQ g x) : (sessPrimSpec ℓ Pt + FsPubG Pt ℓ).Domain) := by
  rw [fsaeadPubChalSer, prefixedFlatSer_bits, List.append_assoc]; refine congrArg (true :: ·) ?_
  cases g with
  | tr => rcases x with ⟨a, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (bitCodec_fig8PubAd _ a))
  | ch => rcases x with ⟨a, _, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (bitCodec_fig8PubAd _ a))
  | cs | cr => cases x; rfl
  | dl | ij => rcases x with ⟨a, c⟩; exact congrArg (_ ++ ·) (congrArg₂ (· ++ ·) (bitCodec_fig8PubAd _ a) (bitCodec_lct _ c))
end TargetChalSer

section Assembly
@[expose] def layNoNatTag {S : Sig} : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .base _ _ => true
  | _, .opt L | _, .list L => layNoNatTag L
  | _, .prod L M | _, .sum L M => layNoNatTag L && layNoNatTag M
  | _, .nat | _, .natFix _ | _, .tag _ => false

theorem length_lt_layEncList {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} (L : Lay t) :
    ∀ l : List t.denote, l.length < (layEncList enc L l).length
  | [] => by simp [layEncList]
  | _ :: l => by have := length_lt_layEncList (enc := enc) L l; simp only [layEncList, List.length_cons, List.length_append]; omega

theorem mem_layEnc_le_layEncList {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} (L : Lay t) :
    ∀ (l : List t.denote) (x : t.denote), x ∈ l → (layEnc enc L x).length ≤ (layEncList enc L l).length
  | [], _, hx => by simp at hx
  | _ :: l, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp only [layEncList, List.length_cons, List.length_append]; omega
      · have := mem_layEnc_le_layEncList (enc := enc) L l x hmem; simp only [layEncList, List.length_cons, List.length_append]; omega

theorem valFitsW_of_layNoNatTag {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (L : Lay t), layNoNatTag L = true → ∀ (v : t.denote), Fits w (layEnc enc L v).length → ValFitsW w enc t v
  | _, .unit, _, _, _ | _, .bool, _, _, _ | _, .opt _, _, none, _ => trivial
  | _, .base _ _, _, _, hf => by simpa only [layEnc, ValFitsW] using hf
  | _, .opt L, h, some a, hf => valFitsW_of_layNoNatTag L h a (fits_mono hf (by simp [layEnc]))
  | _, .prod L M, h, v, hf =>
      ⟨valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 v.1 (fits_mono hf (by simp [layEnc])),
       valFitsW_of_layNoNatTag M (Bool.and_eq_true_iff.1 h).2 v.2 (fits_mono hf (by simp [layEnc]))⟩
  | _, .sum L _, h, .inl a, hf => valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 a (fits_mono hf (by simp [layEnc]))
  | _, .sum _ M, h, .inr b, hf => valFitsW_of_layNoNatTag M (Bool.and_eq_true_iff.1 h).2 b (fits_mono hf (by simp [layEnc]))
  | _, .list L, h, l, hf =>
      ⟨fits_mono hf (Nat.le_of_lt (by simpa only [layEnc] using length_lt_layEncList L l)),
       fun x hx => valFitsW_of_layNoNatTag L h x (fits_mono hf (by simpa only [layEnc] using mem_layEnc_le_layEncList L l x hx))⟩
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .tag _, h, _, _ => Bool.noConfusion h

theorem sessCod_noNatTag {ℓ : ℕ} {Pt : Type} (o : SessOp) : layNoNatTag (sessCodLay ℓ Pt o) = true := by
  rcases o with o | o | o | _ | _ | _ | _ <;> first | (cases o <;> rfl) | rfl

theorem lawful_wireBij_domCodec {S : Sig} {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ q : W.Domain, W.Range q)] {J : Iface S (_root_.unifSpec + W)}
    (B : WireBij W J) (hW : LawfulBitCodec W.Domain) : @LawfulBitCodec (Σ g : J.Tag, (J.dom g).denote) B.domCodec := by
  intro gx rest
  change (BitCodec.decode (α := W.Domain) (BitCodec.encode (B.toQ gx.1 gx.2) ++ rest)).map (fun p => (B.ofQ p.1, p.2)) = some (gx, rest)
  rw [hW (B.toQ gx.1 gx.2) rest]; simp [B.ofQ_toQ]
end Assembly

end Computational.Proofs.WordRAM.Native.SessQuerySer
