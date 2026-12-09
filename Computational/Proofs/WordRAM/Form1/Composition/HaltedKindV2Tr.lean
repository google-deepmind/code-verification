/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eEmbed` in exported definitions)
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
-- proof-setup: allow-public-import (`Fix1275KCOK`, `NextCandKCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
-- proof-setup: allow-public-import (`KEOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`SpqrQryOK`, `spqrKTag`, `compKindIface`, `compKindBij` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# V2 TR-Arm Kem768, Fix1275, HonestExch, & NextCand Certificates (`HaltedKindV2Tr`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Supersedes
`AutoCompHaltedKindTrAux` via `AutoAbsIntV2` (`trOpHooks`) and unified SPQR query wire-length
bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Tr

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed boolEqE
  boolOrE bytes2EqLitE e2eEmbed ekSideIsAE encRandBvE honestExchangeFailsC isHeaderReceivedV1E
  issue1275FixEsC issue1275ScanStepE nextKemCandC pGet swapChunk64StepC swapPairsStep64E
  trE_c trE_e trE_st)
open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue autoExprRel_fst autoExprRel_ite_simple autoExprRel_lt autoExprRel_nat
  autoExprRel_op_hook autoExprRel_pair autoExprRel_snd autoExprRel_var shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode
  compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits
  isDynAnsE2EOp isPow8E2EOp layKB layK_sLay_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.iter_pure KCOK.renComp KCOK.ret KEOK.conseq KEOK.renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (Fix1275KCOK
  NextCandKCOK trInT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono
  KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.pair compKindQueryCode17 kindUniformShp xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.not)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.some KEOK.tabledSimple
  bits_le_of_le_pow fits_of_lt64 fits_opFitsK_of_le40 keok_of_autoExprOKRel kindBaseAbs)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp B BV256 BV512 Comp Env Expr Ops Ty Var
  atomicE2EOps atomicPureOps atomicSig bits e2eKeyIndTargetIface)
open _root_.SignalPqxdh (Setup keyIndSpec)

/-! ## §1. `AutoAbsIntV2` Byte-Op Engine (`trOpHooks`) -/

section ByteEngine

private def trOpVal (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
  | .bytesLit m bs, _ => ((bs.length + m.val - 1) / m.val, 9 * bs.length + 1)
  | .bytesLen _, a => ⟨a.2 / 9, false⟩
  | .bytesTakeK _ k, _ => ((k.val + k.val - 1) / k.val, 9 * k.val + 1)
  | .bytesDrop _, a => a.2
  | .bytesCat _ _, a => ((a.1.2 + a.2.2) / 9 + 1, a.1.2 + a.2.2)
  | .bytesEq _ _, _ => BoolAbs.top
  | .bv256Eq, _ => BoolAbs.top
  | .bv512ToBytes64, _ => (1, 9 * 64 + 1)
  | .bytesToBv256, _ => (1, 256)
  | .u64ToNat, _ => ⟨0 * ℓ + (2 ^ 64 - 1), false⟩
  | o, _ => AbsVal.bot (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)

private theorem pnat_add_val (a b : ℕ+) : (a + b).val = a.val + b.val := rfl

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits
  have h : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

private def trOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesLit _ bs, _ => (bs.length + 31) / 32 + 2
  | .bytesLen _, a => a.2 / 288 + (a.2 / 9 + 1) / 256 + 3
  | .bytesTakeK _ k, a => a.2 / 288 + (k.val + 31) / 32 + 3
  | .bytesDrop _, a => (a.1.cap + 1) / 256 + a.2.2 / 144 + 8
  | .bytesCat _ _, a => a.1.2 / 144 + a.2.2 / 144 + 10
  | .bytesEq _ _, a => a.1.2 / 288 + a.2.2 / 288 + 6
  | .bv256Eq, _ => 4
  | .bv512ToBytes64, _ => 5
  | .bytesToBv256, a => a.2 / 288 + 3
  | .u64ToNat, _ => 2
  | _, _ => 0

private def trOpCost : AtomicPureOp → ℕ
  | .bytesLit m bs => m.val + bs.length
  | .bytesLen m => (m.val + 31) / 32 + m.val + 2
  | .bytesTakeK m k => m.val + k.val
  | .bytesDrop m => m.val + 1
  | .bytesCat m n => m.val + n.val
  | .bytesEq m n => m.val + n.val
  | .bv256Eq => 2
  | .bv512ToBytes64 => 64
  | .bytesToBv256 => 32
  | .u64ToNat => 64
  | _ => 0

private def trOpWork (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesEq _ _, a => 0 * ℓ + (35 + 13 * (min a.1.2 a.2.2 / 64))
  | o, a => 0 * ℓ + (1600 * trOpCost o + 1600 * trOpIo ℓ Pt o a)

private theorem fits_opFitsK_of_le24 {w X : ℕ} (hWin : RAMWordWindow w) (hX : X ≤ 2 ^ 24) :
    Fits w (opFitsK * w * (X + 1)) :=
  fits_opFitsK_of_le40 hWin (hX.trans (by norm_num))

private theorem fits_of_lt28 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 28) :
    Fits w n :=
  fits_of_lt64 hWin (hn.trans (by norm_num))

private def trOpCond {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → Prop
  | .bytesLit _ _, _ | .bytesLen _, _ | .bytesTakeK _ _, _ | .bytesDrop _, _
  | .bytesCat _ _, _ | .bytesEq _ _, _ | .bv256Eq, _ | .bv512ToBytes64, _
  | .bytesToBv256, _ | .u64ToNat, _ => True
  | _, _ => False

private def trOpHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal := trOpVal ℓ Pt
  opIo := trOpIo ℓ Pt
  opWork := trOpWork ℓ Pt
  opCond := trOpCond

private theorem bytes_sat_of_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    {bs : List (BitVec 8)} {L : ℕ} (h : bs.length ≤ L) :
    AbsVal.Sat (kindBaseAbs ℓ Pt) w (B m) ((L + m.val - 1) / m.val, 9 * L + 1) bs := by
  refine ⟨Nat.div_le_div_right (by omega), ?_⟩
  change (aEnc ℓ Pt (.bytes m) bs).length ≤ 9 * L + 1
  rw [aEnc_bytes_length]; omega

private theorem bytes_len_of_sat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {m : ℕ+} {c L : ℕ}
    {bs : List (BitVec 8)} (h : AbsVal.Sat (kindBaseAbs ℓ Pt) w (B m) (c, 9 * L + 1) bs) :
    bs.length ≤ L := by
  have hm : (aEnc ℓ Pt (.bytes m) bs).length ≤ 9 * L + 1 := h.2
  rw [aEnc_bytes_length] at hm; omega

private theorem trOpHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hWin : RAMWordWindow w) :
    (trOpHooks ℓ Pt).Sound w (rkPureOpW ℓ Pt w) := by
  intro o a x _ hsat hcond
  cases o with
  | bytesLit m bs =>
    refine ⟨bytes_sat_of_len m le_rfl, ?_, ?_⟩
    · change 1 + ((bs.length + 31) / 32 + 1) ≤ (bs.length + 31) / 32 + 2; omega
    · dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost, trOpIo,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost]
      change _ + 1600 * (1 + ((bs.length + 31) / 32 + 1)) ≤ _; omega
  | bytesLen m =>
    have hm : (aEnc ℓ Pt (.bytes m) x).length ≤ a.2 := hsat.2
    rw [aEnc_bytes_length] at hm
    have hlen : x.length ≤ a.2 / 9 := by omega
    have hb : bits x.length ≤ a.2 / 9 + 1 :=
      (_root_.ReductionDsl.bits_mono hlen).trans (bits_le_succ _)
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen m) x ≤ trOpIo ℓ Pt (.bytesLen m) a := by
      change (x.length + 31) / 32 + 1 + (bits x.length / 256 + 1) ≤
        a.2 / 288 + (a.2 / 9 + 1) / 256 + 3
      omega
    have hcost : (atomicPureOps ℓ Pt).cost (.bytesLen m) ≤ trOpCost (.bytesLen m) := by
      have hbm := bits_le_succ m.val
      change (m.val + 31) / 32 + bits m.val + 1 ≤ (m.val + 31) / 32 + m.val + 2; omega
    refine ⟨hlen, hio, ?_⟩
    dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork]
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left 1600 hcost) (Nat.mul_le_mul_left 1600 hio)
  | bytesTakeK m k =>
    have hm : (aEnc ℓ Pt (.bytes m) x).length ≤ a.2 := hsat.2
    rw [aEnc_bytes_length] at hm
    have ht : (x.take k.val).length ≤ k.val := List.length_take_le k.val x
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK m k) x ≤ trOpIo ℓ Pt (.bytesTakeK m k) a := by
      change (x.length + 31) / 32 + 1 + (((x.take k.val).length + 31) / 32 + 1) ≤
        a.2 / 288 + (k.val + 31) / 32 + 3
      omega
    exact ⟨bytes_sat_of_len k ht, hio, by
      dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _⟩
  | bytesDrop m =>
    rcases x with ⟨n, bs⟩
    have hn : bits n ≤ a.1.cap + 1 :=
      (_root_.ReductionDsl.bits_mono hsat.1).trans (bits_le_succ _)
    have hd : (bs.drop n).length ≤ bs.length := by rw [List.length_drop]; omega
    have h22 : (aEnc ℓ Pt (.bytes m) bs).length ≤ a.2.2 := hsat.2.2
    rw [aEnc_bytes_length] at h22
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop m) (n, bs) ≤ trOpIo ℓ Pt (.bytesDrop m) a := by
      change (1 + (bits n / 256 + 1) + ((bs.length + 31) / 32 + 1)) +
          (((bs.drop n).length + 31) / 32 + 1) ≤
        (a.1.cap + 1) / 256 + a.2.2 / 144 + 8
      omega
    refine ⟨⟨Nat.le_trans (Nat.div_le_div_right (by
        change (bs.drop n).length + m.val - 1 ≤ bs.length + m.val - 1; omega)) hsat.2.1, ?_⟩, hio, ?_⟩
    · change (aEnc ℓ Pt (.bytes m) (bs.drop n)).length ≤ a.2.2
      rw [aEnc_bytes_length]; omega
    · dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _
  | bytesCat m n =>
    rcases x with ⟨b1, b2⟩
    have h12 : (aEnc ℓ Pt (.bytes m) b1).length ≤ a.1.2 := hsat.1.2
    have h22 : (aEnc ℓ Pt (.bytes n) b2).length ≤ a.2.2 := hsat.2.2
    rw [aEnc_bytes_length] at h12 h22
    have happ : (b1 ++ b2).length = b1.length + b2.length := List.length_append
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesCat m n) (b1, b2) ≤
        trOpIo ℓ Pt (.bytesCat m n) a := by
      change (1 + ((b1.length + 31) / 32 + 1) + ((b2.length + 31) / 32 + 1)) +
          (((b1 ++ b2).length + 31) / 32 + 1) ≤ a.1.2 / 144 + a.2.2 / 144 + 10
      rw [happ]; omega
    refine ⟨⟨?_, ?_⟩, hio, ?_⟩
    · have hmpos : 0 < (m + n).val := (m + n).pos
      change ((b1 ++ b2).length + (m + n).val - 1) / (m + n).val ≤ (a.1.2 + a.2.2) / 9 + 1
      rw [happ]
      have hdiv : (b1.length + b2.length + (m + n).val - 1) / (m + n).val ≤
          (b1.length + b2.length) / (m + n).val + 1 := by
        have h1 : b1.length + b2.length + (m + n).val - 1 ≤ b1.length + b2.length + (m + n).val := by omega
        exact (Nat.div_le_div_right h1).trans (by rw [Nat.add_div_right _ hmpos])
      exact hdiv.trans (Nat.add_le_add_right ((Nat.div_le_self _ _).trans (by omega)) 1)
    · change (aEnc ℓ Pt (.bytes (m + n)) (b1 ++ b2)).length ≤ a.1.2 + a.2.2
      rw [aEnc_bytes_length, happ]; omega
    · dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _
  | bytesEq m n =>
    rcases x with ⟨b1, b2⟩
    have h12 : (aEnc ℓ Pt (.bytes m) b1).length ≤ a.1.2 := hsat.1.2
    have h22 : (aEnc ℓ Pt (.bytes n) b2).length ≤ a.2.2 := hsat.2.2
    rw [aEnc_bytes_length] at h12 h22
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq m n) (b1, b2) ≤
        trOpIo ℓ Pt (.bytesEq m n) a := by
      change 1 + ((b1.length + 31) / 32 + 1) + ((b2.length + 31) / 32 + 1) + 1 ≤
        a.1.2 / 288 + a.2.2 / 288 + 6
      omega
    refine ⟨trivial, hio, ?_⟩
    have hdiv : min (BitCodec.encode b1).length (BitCodec.encode b2).length / w ≤
        min a.1.2 a.2.2 / 64 :=
      (Nat.div_le_div_right (min_le_min hsat.1.2 hsat.2.2)).trans
        (Nat.div_le_div_left hWin.1 (by decide))
    have hb := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w
      (BitCodec.encode b1).length (BitCodec.encode b2).length
    dsimp only [rkPureOpW, trOpHooks, trOpWork]
    omega
  | bv256Eq =>
    exact ⟨trivial, le_rfl, by
      change 1600 * 2 + 1600 * 4 ≤ 0 * ℓ + (1600 * 2 + 1600 * 4); omega⟩
  | bv512ToBytes64 =>
    have hy := CryptoVerification.LibsignalSpqrV1.coinBytes_length x
    have hio : (atomicPureOps ℓ Pt).ioW .bv512ToBytes64 x ≤ 5 := by
      change 2 + ((CryptoVerification.LibsignalSpqrV1.coinBytes x).length + 31) / 32 + 1 ≤ 5
      rw [hy]
    exact ⟨bytes_sat_of_len 64 hy.le, hio, by
      dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _⟩
  | bytesToBv256 =>
    have hm : (aEnc ℓ Pt (.bytes 32) x).length ≤ a.2 := hsat.2
    rw [aEnc_bytes_length] at hm
    have hio : (atomicPureOps ℓ Pt).ioW .bytesToBv256 x ≤ a.2 / 288 + 3 := by
      change ((x.length + 31) / 32 + 1) + 1 ≤ a.2 / 288 + 3; omega
    refine ⟨⟨le_rfl, ?_⟩, hio, by
      dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _⟩
    change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]
  | u64ToNat =>
    have hlt : x.toNat ≤ 0 * ℓ + (2 ^ 64 - 1) := by
      rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_sub_one_of_lt x.isLt
    have hb : bits x.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt x.isLt)
    have hio : (atomicPureOps ℓ Pt).ioW .u64ToNat x ≤ 2 := by
      change 1 + (bits x.toNat / 256 + 1) ≤ 2; omega
    exact ⟨hlt, hio, by
      dsimp only [rkPureOpW, compSz, trOpHooks, trOpWork, trOpCost]; rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _⟩
  | _ => exact hcond.elim

private theorem trOp_step {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (o : AtomicPureOp) {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ}
    {e : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom o)}
    {a : AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o)}
    {Pe : Env Γ → ((atomicPureOps ℓ Pt).dom o).denote → Prop} {we wOut : ℕ}
    (he : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue e a Pe we)
    (hc : trOpCond o a)
    (hcap : AbsVal.Caps (kindBaseAbs ℓ Pt) w ((atomicPureOps ℓ Pt).cod o) (trOpVal ℓ Pt o a))
    (hfit : Fits w (opFitsK * w * (trOpIo ℓ Pt o a + 1)))
    (hw : we + trOpWork ℓ Pt o a ≤ wOut) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue
      (.op (O := atomicPureOps ℓ Pt) o e) (trOpVal ℓ Pt o a) PostTrue wOut :=
  autoExprRel_op_hook (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin) o he _ _ _ hc rfl rfl rfl
    hcap hfit hw

end ByteEngine

/-! ## §2. `Kem768` Query Budgets & Wire-Length Bounds -/

/-- Sharp `compKindQueryCode17` `XQ + 6` budgets for the five `kem768*` calls. -/
@[expose] def bqKem768FromSeed17 : ℕ := 32000000
@[expose] def bqKem768Encaps1_17 : ℕ := 76000000
@[expose] def bqKem768ValidPk17 : ℕ := 85000000
@[expose] def bqKem768Encaps2_17 : ℕ := 97000000
@[expose] def bqKem768Decaps17 : ℕ := 85000000

/-- Bundle of the five `kem768*` `SpqrQryOK` premises consumed by `honestExchangeFailsC`. -/
@[expose] def Kem768QryOK (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (BqFS BqE1 BqV BqE2 BqD : ℕ) : Prop :=
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768FromSeed 1024 BqFS ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps1 (2 ^ 17) BqE1 ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768ValidPk (2 ^ 18) BqV ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Encaps2 (2 ^ 18) BqE2 ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .kem768Decaps (2 ^ 18) BqD

private theorem mk_kem768_qry (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp)
    (N Bq Kl Cap Raw : ℕ)
    (hdynF : isDynAnsE2EOp (spqrAOp ℓ MP op) = false)
    (hpowF : isPow8E2EOp (spqrAOp ℓ MP op) = false)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (spqrKTag S ℓ Pt MP w hWin op))
        (adm_noTbl _ (e2eOpCod_adm MP _ (spqrAOp ℓ MP op)
          (spqrAOp_tabled S ℓ Pt MP op)))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ (spqrAOp ℓ MP op) = Cap)
    (hraw : e2eOpRawExt ℓ (spqrAOp ℓ MP op) 0 = Raw)
    (hB : 321 * N + 2 * Raw + (Kl + 1) * (Cap + 1) + 7426 ≤ Bq) :
    SpqrQryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) op N Bq := by
  intro x hx
  refine ⟨?_, trivial⟩
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    ⟨spqrAOp ℓ MP op, spqrAOp_tabled S ℓ Pt MP op⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) hdynF hpowF x
  dsimp only at h1
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ (spqrAOp ℓ MP op) + 1)
    (Nat.add_le_add_right hk 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (spqrKTag S ℓ Pt MP w hWin op) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length + _ + _ + 10 * w + 5500 at h1
  rw [hraw] at h1; rw [hcap] at hmul h1
  dsimp only [spqrKTag] at hmul h1 hx ⊢
  omega

/-- Combined `Kem768QryOK` bundle witness at `compKindQueryCode17` (total: `375,000,000`). -/
theorem kem768QryOK_xq17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    Kem768QryOK S ℓ w Pt MP hWin (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) bqKem768FromSeed17 bqKem768Encaps1_17 bqKem768ValidPk17
      bqKem768Encaps2_17 bqKem768Decaps17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768FromSeed 1024 bqKem768FromSeed17 465 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, layKB]; omega) rfl rfl (by unfold bqKem768FromSeed17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps1 (2 ^ 17) bqKem768Encaps1_17 500 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, BV256, layKB]; omega) rfl rfl (by unfold bqKem768Encaps1_17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768ValidPk (2 ^ 18) bqKem768ValidPk17 25 1024 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, layKB]; omega) rfl rfl (by unfold bqKem768ValidPk17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Encaps2 (2 ^ 18) bqKem768Encaps2_17 182 65536 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, B, layKB]; omega) rfl rfl (by unfold bqKem768Encaps2_17; norm_num)
  · exact mk_kem768_qry S ℓ w Pt MP hWin .kem768Decaps (2 ^ 18) bqKem768Decaps17 182 1024 131072
      rfl rfl (by refine (layK_sLay_le ℓ Pt _ _).trans ?_; dsimp only [spqrKTag, spqrAOp, e2eIface,
        liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        AtomicSpqrKemOp.cod, BV256, layKB]; omega) rfl rfl (by unfold bqKem768Decaps17; norm_num)

private theorem spqr_toQ_len_le (S : Setup) (ℓ w N : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp)
    (hnh : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.isNonHmacSessOp
      (.spqr op) = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin op)).denote)
    (hser : ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w (spqrAOp ℓ MP op)
        (spqrAOp_tabled S ℓ Pt MP op) rfl).2.bits x).length =
      ([false, true] ++ sessOpTagBits (.spqr op)).length +
        (((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl (.spqr op))).encode x).length)
    (hdom : (((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl (.spqr op))).encode x).length + 22
      ≤ N) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N := by
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w (spqrAOp ℓ MP op)
    (spqrAOp_tabled S ℓ Pt MP op) rfl x)
  have ht := CompQuerySer.sessOpTagBits_len_le (.spqr op) hnh
  have hpre : ([false, true] ++ sessOpTagBits (.spqr op)).length ≤ 22 := by
    rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length =
      ([false, true] ++ sessOpTagBits (.spqr op)).length +
        (((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl (.spqr op))).encode x).length :=
    hb.symm.trans hser
  omega

/-! ## §3. `Fix1275` Continuation & `AutoAbsIntV2` Certificate -/

section Fix1275

/-- Scan-loop state `(rem, flip?)`. -/
abbrev ST (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 512) (.opt .bool)
/-- Outer swap-loop state `(rem, acc)`. -/
abbrev P2 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 2048) (B 2048)
/-- Inner pair-swap state `(rem, acc)`. -/
abbrev P64 (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (B 64) (B 64)

section Cont

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}

@[expose] def errInitE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (B 2080 :: Γ) (ST ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 512) (emb.pureE (.bytesDrop 2080) (.pair (.nat 1536) .v0)))
    .none

@[expose] def needsFlipE {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) .bool :=
  .caseOpt (.snd .v0) (.bool false) .v0

@[expose] def initSwapE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (ST ℓ Pt :: B 2080 :: Γ) (P2 ℓ Pt) :=
  .pair (emb.pureE (.bytesTakeK 2080 2048) .v1) (emb.pureE (.bytesLit 2048 []) .unit)

@[expose] def finalE (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr (atomicE2EOps ℓ P C K decT encT) (P2 ℓ Pt :: ST ℓ Pt :: B 2080 :: Γ) (B 2080) :=
  emb.pureE (.bytesTakeK (2048 + 32) 2080)
    (emb.pureE (.bytesCat 2048 32) (.pair (.snd .v0)
      (emb.pureE (.bytesTakeK 2080 32) (emb.pureE (.bytesDrop 2080) (.pair (.nat 2048) .v2)))))

@[expose] def fixK (emb : KemTrackOpEmbed ℓ Pt C K (atomicE2EOps ℓ P C K decT encT))
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    Comp (atomicE2EOps ℓ P C K decT encT) I (B 2080 :: Γ) (B 2080) :=
  .bind (.iter 256 (errInitE emb) (.ret (issue1275ScanStepE emb)))
    (.ite needsFlipE
      (.bind (.iter 32 (initSwapE emb) (swapChunk64StepC emb)) (.ret (finalE emb)))
      (.ret .v1))

@[expose] def ren1 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a : Ty S₀} :
    ∀ {u}, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero

theorem issue1275FixEsC_eq {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} (esE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (B 2080)) :
    issue1275FixEsC (e2eEmbed ℓ P C K decT encT) (I := I) esE =
      .bind (.ret esE) (renComp ren1 (fixK (e2eEmbed ℓ P C K decT encT) (I := I) (Γ := []))) := by
  unfold issue1275FixEsC fixK errInitE needsFlipE initSwapE finalE
  simp only [renComp, renExpr]; rfl

end Cont

/-- Static budget matching `issue1275FixEsC` (`≈ 31.15B`). -/
@[expose] def bFixK (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) : ℕ :=
  (27200 * (errInitE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost +
      256 * (27200 * 1096)) +
    (0 + (27200 * (initSwapE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost +
      32 * (27200 * 26320) +
      27200 * (finalE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (Γ := [])).cost))

section FixProofs

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem sat_optBool_any (o : Option Bool) :
    AbsVal.Sat (kindBaseAbs ℓ Pt) w (.opt .bool) (.any, BoolAbs.top) o := by
  cases o <;> trivial

private theorem keok_ren1 {a t : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))}
    {P0 : Env [a] → Prop} {P : Env (a :: Δ) → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] t}
    {Q : Env (a :: Δ) → t.denote → Prop} {Q0 : Env [a] → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B)
    (hP : ∀ ρ, P ρ → P0 (.cons (envHd ρ) .nil))
    (hQ : ∀ ρ y, P ρ → Q0 (.cons (envHd ρ) .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (renExpr ren1 e) Q B :=
  KEOK.renExpr ren1 he fun ρ' hp' hF => by
    rcases ρ' with _ | ⟨x, ρ0⟩
    exact ⟨.cons x .nil, hP _ hp', ⟨hF.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => nomatch v),
      fun y hy => hQ _ y hp' hy⟩

private theorem scanStep_keok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (ST ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 512)
      (issue1275ScanStepE EMB (Γ := Δ))
      (fun _ y => y.1.length ≤ 512) (27200 * 1096) := by
  have hren : issue1275ScanStepE EMB (Γ := Δ) = renExpr ren1 (issue1275ScanStepE EMB (Γ := [])) := by
    unfold issue1275ScanStepE boolOrE bytes2EqLitE; simp only [renExpr]; rfl
  rw [hren]
  let a512 : AbsVal (kindBaseAbs ℓ Pt) (B 512) := ((512 + 512 - 1) / 512, 9 * 512 + 1)
  let aSt : AbsVal (kindBaseAbs ℓ Pt) (ST ℓ Pt) := (a512, (.any, BoolAbs.top))
  have hp : ExprOps IsPureE2EOp (issue1275ScanStepE EMB (Γ := [])) := by
    simp [issue1275ScanStepE, boolOrE, bytes2EqLitE, Expr.v0, Expr.v1, ExprOps, IsPureE2EOp]
  have hAuto : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons aSt .nil) RelTrue (pureifyExpr (issue1275ScanStepE EMB (Γ := [])) hp)
      aSt PostTrue (27200 * 1096) := by
    dsimp only [issue1275ScanStepE, boolOrE, bytes2EqLitE, pureifyExpr, exprUnInl, aSt, a512]
    have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
        trOpCond, PNat.val_ofNat])
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat,
          List.length_cons, List.length_nil])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega)
          | omega
          | (simp only [Nat.add_eq, Nat.mul_eq]; omega))
  refine keok_ren1 (a := ST ℓ Pt) (t := ST ℓ Pt)
    (P0 := fun (ρ : Env [ST ℓ Pt]) => (envHd ρ).1.length ≤ 512)
    (Q0 := fun _ (y : (ST ℓ Pt).denote) => y.1.length ≤ 512)
    (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      _ hp hAuto
      (fun ρ (hρ : (envHd ρ).1.length ≤ 512) => by
        rcases ρ with _ | ⟨⟨rem, fl⟩, ρ0⟩; cases ρ0
        exact ⟨⟨⟨bytes_sat_of_len 512 hρ, sat_optBool_any fl⟩, trivial⟩, trivial⟩)
      (fun _ y _ hsy _ => bytes_len_of_sat hsy.1)) (fun _ h => h) (fun _ _ _ h => h)

private theorem pairStep_keok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (P64 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64)
      (swapPairsStep64E EMB (Γ := Δ))
      (fun _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64) 3000000 := by
  have hren : swapPairsStep64E EMB (Γ := Δ) = renExpr ren1 (swapPairsStep64E EMB (Γ := [])) := by
    unfold swapPairsStep64E; simp only [renExpr]; rfl
  rw [hren]
  let a64 : AbsVal (kindBaseAbs ℓ Pt) (B 64) := ((64 + 64 - 1) / 64, 9 * 64 + 1)
  let aP64 : AbsVal (kindBaseAbs ℓ Pt) (P64 ℓ Pt) := (a64, a64)
  have hp : ExprOps IsPureE2EOp (swapPairsStep64E EMB (Γ := [])) := by
    simp [swapPairsStep64E, Expr.v0, ExprOps, IsPureE2EOp]
  have hAuto : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons aP64 .nil) RelTrue (pureifyExpr (swapPairsStep64E EMB (Γ := [])) hp)
      aP64 PostTrue 3000000 := by
    dsimp only [swapPairsStep64E, pureifyExpr, exprUnInl, Expr.v0]
    have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
      (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := .cons aP64 .nil) (R := RelTrue)
      Var.zero
    have hRem := autoExprRel_fst hV0
    have hAcc := autoExprRel_snd hV0
    have hLen := trOp_step hWin (.bytesLen 64) hRem trivial
      (fits_of_lt28 hWin (by dsimp only [aP64, a64, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpIo]; omega)) (wOut := 200000)
      (by dsimp only [aP64, a64, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hCond := autoExprRel_lt (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w)
      (enc := aEnc ℓ Pt) (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := .cons aP64 .nil)
      (R := RelTrue) 1 (fits_of_lt28 hWin (by norm_num))) hLen (wOut := 200000) (by omega)
    have hB0 := trOp_step hWin (.bytesTakeK 64 1) hRem trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 200000) (by dsimp only [aP64, a64, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hDrop1 := trOp_step hWin (.bytesDrop 64)
      (autoExprRel_pair (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := .cons aP64 .nil) (R := RelTrue) 1
        (fits_of_lt28 hWin (by norm_num))) hRem (wOut := 0) le_rfl) trivial
      (fits_of_lt28 hWin (by dsimp only [aP64, a64, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpIo]; omega)) (wOut := 200000)
      (by dsimp only [aP64, a64, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hB1 := trOp_step hWin (.bytesTakeK 64 1) hDrop1 trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 400000)
      (by dsimp only [aP64, a64, trOpVal, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hSw2 := trOp_step hWin (.bytesCat 1 1) (autoExprRel_pair hB1 hB0 (wOut := 600000) (by omega))
      trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 700000) (by dsimp only [trOpVal, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hRest := trOp_step hWin (.bytesDrop 64)
      (autoExprRel_pair (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := .cons aP64 .nil) (R := RelTrue) 2
        (fits_of_lt28 hWin (by norm_num))) hRem (wOut := 0) le_rfl) trivial
      (fits_of_lt28 hWin (by dsimp only [aP64, a64, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpIo]; omega)) (wOut := 200000)
      (by dsimp only [aP64, a64, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hCat2 := trOp_step hWin (.bytesCat 64 (1 + 1))
      (autoExprRel_pair hAcc hSw2 (wOut := 700000) (by omega)) trivial
      (fits_of_lt28 hWin (by
        dsimp only [aP64, a64, trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 1000000)
      (by dsimp only [aP64, a64, trOpVal, trOpWork, trOpCost, trOpIo, pnat_add_val, PNat.val_ofNat]; omega)
    have hAcc' := trOp_step hWin (.bytesTakeK (64 + (1 + 1)) 64) hCat2 trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [aP64, a64, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 1400000)
      (by dsimp only [aP64, a64, trOpVal, trOpWork, trOpCost, trOpIo, pnat_add_val, PNat.val_ofNat]; omega)
    exact autoExprRel_ite_simple hCond (autoExprRel_pair hRest hAcc' (wOut := 1600000) (by omega))
      hV0 (by omega) (by omega)
  refine keok_ren1 (a := P64 ℓ Pt) (t := P64 ℓ Pt)
    (P0 := fun (ρ : Env [P64 ℓ Pt]) => (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64)
    (Q0 := fun _ (y : (P64 ℓ Pt).denote) => y.1.length ≤ 64 ∧ y.2.length ≤ 64)
    (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      _ hp hAuto
      (fun ρ (hρ : (envHd ρ).1.length ≤ 64 ∧ (envHd ρ).2.length ≤ 64) => by
        rcases ρ with _ | ⟨⟨r, a⟩, ρ0⟩; cases ρ0
        exact ⟨⟨⟨bytes_sat_of_len 64 hρ.1, bytes_sat_of_len 64 hρ.2⟩, trivial⟩, trivial⟩)
      (fun _ y _ hsy _ => ⟨bytes_len_of_sat hsy.1, bytes_len_of_sat hsy.2⟩))
    (fun _ h => h) (fun _ _ _ h => h)

private theorem chunkStep_kcok {Δ : List (Ty (atomicSig ℓ Pt))} :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env (P2 ℓ Pt :: Δ)) => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048)
      (swapChunk64StepC EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Δ))
      (fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) (27200 * 26320) := by
  have hrenC : swapChunk64StepC EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Δ) =
      renComp ren1 (swapChunk64StepC EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := [])) := by
    unfold swapChunk64StepC swapPairsStep64E; simp only [renComp, renExpr]; rfl
  rw [hrenC]
  refine KCOK.renComp ren1
    (P := fun (ρ : Env [P2 ℓ Pt]) => (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048)
    (Q := fun _ (y : (P2 ℓ Pt).denote) => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048) ?_ (fun ρ' h hF => by
      rcases ρ' with _ | ⟨x, _⟩
      exact ⟨.cons x .nil, h, ⟨hF.1, trivial⟩,
        (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun _ hy => hy⟩)
  unfold swapChunk64StepC
  let a2048 : AbsVal (kindBaseAbs ℓ Pt) (B 2048) := ((2048 + 2048 - 1) / 2048, 9 * 2048 + 1)
  let a64 : AbsVal (kindBaseAbs ℓ Pt) (B 64) := ((64 + 64 - 1) / 64, 9 * 64 + 1)
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hpCond : ExprOps IsPureE2EOp
      (.lt (.nat 63) ((EMB).pureE (.bytesLen 2048) (.fst .v0)) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [P2 ℓ Pt] .bool) := by
    simp [Expr.v0, ExprOps, IsPureE2EOp]
  have hCond : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons (a2048, a2048) .nil) RelTrue (pureifyExpr _ hpCond) BoolAbs.top PostTrue 10000000 := by
    dsimp only [pureifyExpr, exprUnInl, a2048]
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega))
  have hpInit : ExprOps IsPureE2EOp
      (.pair ((EMB).pureE (.bytesTakeK 2048 64) (.fst .v0)) ((EMB).pureE (.bytesLit 64 []) .unit) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [P2 ℓ Pt] (P64 ℓ Pt)) := by
    simp [Expr.v0, ExprOps, IsPureE2EOp]
  have hInit : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons (a2048, a2048) .nil) RelTrue (pureifyExpr _ hpInit) (a64, a64) PostTrue 15000000 := by
    dsimp only [pureifyExpr, exprUnInl, a2048, a64]
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
        trOpCond, PNat.val_ofNat, List.length_nil])
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat,
          List.length_nil])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega))
  have hpTail : ExprOps IsPureE2EOp
      (.pair ((EMB).pureE (.bytesDrop 2048) (.pair (.nat 64) (.fst .v1)))
        ((EMB).pureE (.bytesTakeK (2048 + 64) 2048)
          ((EMB).pureE (.bytesCat 2048 64) (.pair (.snd .v1) (.snd .v0)))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [P64 ℓ Pt, P2 ℓ Pt] (P2 ℓ Pt)) := by
    simp [Expr.v0, Expr.v1, ExprOps, IsPureE2EOp]
  have hTail : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons (a64, a64) (.cons (a2048, a2048) .nil)) RelTrue (pureifyExpr _ hpTail)
      (a2048, a2048) PostTrue 40000000 := by
    dsimp only [pureifyExpr, exprUnInl, Expr.v0, Expr.v1]
    let εT : AbsEnv (kindBaseAbs ℓ Pt) [P64 ℓ Pt, P2 ℓ Pt] :=
      .cons (a64, a64) (.cons (a2048, a2048) .nil)
    have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
      (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εT) (R := RelTrue) Var.zero
    have hV1 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
      (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εT) (R := RelTrue)
      (Var.succ Var.zero)
    have hDrop := trOp_step hWin (.bytesDrop 2048)
      (autoExprRel_pair (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εT)
        (R := RelTrue) 64 (fits_of_lt28 hWin (by norm_num)))
        (autoExprRel_fst hV1) (wOut := 0) le_rfl) trivial
      (fits_of_lt28 hWin (by dsimp only [εT, AbsEnv.get, a2048, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εT, AbsEnv.get, a2048, trOpIo]; omega)) (wOut := 5000000)
      (by dsimp only [εT, AbsEnv.get, a2048, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hCat := trOp_step hWin (.bytesCat 2048 64)
      (autoExprRel_pair (autoExprRel_snd hV1) (autoExprRel_snd hV0) (wOut := 0) le_rfl) trivial
      (fits_of_lt28 hWin (by dsimp only [εT, AbsEnv.get, a2048, a64, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εT, AbsEnv.get, a2048, a64, trOpIo]; omega)) (wOut := 5000000)
      (by dsimp only [εT, AbsEnv.get, a2048, a64, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hTk := trOp_step hWin (.bytesTakeK (2048 + 64) 2048) hCat trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εT, AbsEnv.get, a2048, a64, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 15000000)
      (by dsimp only [εT, AbsEnv.get, a2048, a64, trOpVal, trOpWork, trOpCost, trOpIo, pnat_add_val, PNat.val_ofNat]; omega)
    exact autoExprRel_pair hDrop hTk (wOut := 40000000) (by omega)
  refine KCOK.conseq
    (KCOK.ite (Qb := fun _ _ => True)
      (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) _ hpCond hCond
        (fun ρ h => by
          rcases ρ with _ | ⟨⟨r, a⟩, ρ0⟩; cases ρ0
          exact ⟨⟨⟨bytes_sat_of_len 2048 h.1, bytes_sat_of_len 2048 h.2⟩, trivial⟩, trivial⟩)
        (fun _ _ _ _ _ => trivial))
      (KCOK.bind (a := P64 ℓ Pt)
        (KCOK.iter_pure 32 hpInit (fun _ _ y => y.1.length ≤ 64 ∧ y.2.length ≤ 64)
          (fits_of_lt64 hWin (by decide))
          (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) _ hpInit
            hInit
            (fun ρ h => by
              rcases ρ with _ | ⟨⟨r, a⟩, ρ0⟩; cases ρ0
              exact ⟨⟨⟨bytes_sat_of_len 2048 h.1.1, bytes_sat_of_len 2048 h.1.2⟩, trivial⟩, trivial⟩)
            (fun _ y _ hsy _ => ⟨bytes_len_of_sat hsy.1, bytes_len_of_sat hsy.2⟩))
          (fun _ _ => KCOK.ret (KEOK.conseq (pairStep_keok (Δ := [P2 ℓ Pt]))
            (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
        (KCOK.ret (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
          _ hpTail hTail
          (fun ρ h => by
            rcases ρ with _ | ⟨⟨r64, a64v⟩, _ | ⟨⟨r2, a2⟩, ρ0⟩⟩; cases ρ0
            exact ⟨⟨⟨bytes_sat_of_len 64 h.2.1, bytes_sat_of_len 64 h.2.2⟩,
              ⟨bytes_sat_of_len 2048 h.1.1.1, bytes_sat_of_len 2048 h.1.1.2⟩, trivial⟩, trivial⟩)
          (fun _ y _ hsy _ => ⟨bytes_len_of_sat hsy.1, bytes_len_of_sat hsy.2⟩))))
      (KCOK.conseq (B := 0) (B' := (15000000 + 32 * 3000000) + 40000000)
        (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h => by cases ρ; exact h.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

/-- **Closed continuation `KCOK`** in the frame `[B 2080]`. -/
theorem fixK_kcok :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun (ρ : Env [B 2080]) => (envHd ρ).length ≤ 7281)
      (fixK EMB (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := []))
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) (bFixK ℓ Pt MP) := by
  let a7281 : AbsVal (kindBaseAbs ℓ Pt) (B 2080) := ((7281 + 2080 - 1) / 2080, 9 * 7281 + 1)
  let a512 : AbsVal (kindBaseAbs ℓ Pt) (B 512) := ((512 + 512 - 1) / 512, 9 * 512 + 1)
  let aSt : AbsVal (kindBaseAbs ℓ Pt) (ST ℓ Pt) := (a512, (.any, BoolAbs.top))
  let a2048 : AbsVal (kindBaseAbs ℓ Pt) (B 2048) := ((2048 + 2048 - 1) / 2048, 9 * 2048 + 1)
  let a2080 : AbsVal (kindBaseAbs ℓ Pt) (B 2080) := ((2080 + 2080 - 1) / 2080, 9 * 2080 + 1)
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hpErr : ExprOps IsPureE2EOp (errInitE EMB (Γ := [])) := by
    simp [errInitE, Expr.v0, ExprOps, IsPureE2EOp]
  have hErrA : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons a7281 .nil) RelTrue (pureifyExpr (errInitE EMB (Γ := [])) hpErr)
      aSt PostTrue (27200 * (errInitE EMB (Γ := [])).cost) := by
    have hcb : (errInitE EMB (Γ := [])).cost = 4688 := by
      unfold errInitE
      dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum,
        _root_.ReductionDsl.atomicAdapterOps, Sum.elim, atomicPureOps, AtomicPureOp.cost,
        PNat.val_ofNat, Expr.v0]
      decide
    rw [hcb]; dsimp only [errInitE, pureifyExpr, exprUnInl, a7281, aSt, a512]
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
        trOpCond, PNat.val_ofNat])
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega)
          | omega
          | (simp only [Nat.add_eq, Nat.mul_eq]; omega))
  have hpSwap : ExprOps IsPureE2EOp (initSwapE EMB (Γ := [])) := by
    simp [initSwapE, Expr.v1, ExprOps, IsPureE2EOp]
  have hSwapA : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons aSt (.cons a7281 .nil)) RelTrue (pureifyExpr (initSwapE EMB (Γ := [])) hpSwap)
      (a2048, a2048) PostTrue (27200 * (initSwapE EMB (Γ := [])).cost) := by
    have hcb : (initSwapE EMB (Γ := [])).cost = 6179 := by
      unfold initSwapE
      dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum,
        _root_.ReductionDsl.atomicAdapterOps, Sum.elim, atomicPureOps, AtomicPureOp.cost,
        PNat.val_ofNat, List.length_nil, Expr.v1]
    rw [hcb]; dsimp only [initSwapE, pureifyExpr, exprUnInl, aSt, a512, a7281, a2048]
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
        trOpCond, PNat.val_ofNat, List.length_nil])
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat,
          List.length_nil])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega))
  have hpFin : ExprOps IsPureE2EOp (finalE EMB (Γ := [])) := by
    simp [finalE, Expr.v0, Expr.v2, ExprOps, IsPureE2EOp]
  have hFinA : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons (a2048, a2048) (.cons aSt (.cons a7281 .nil))) RelTrue
      (pureifyExpr (finalE EMB (Γ := [])) hpFin) a2080 PostTrue
      (27200 * (finalE EMB (Γ := [])).cost) := by
    have hcb : (finalE EMB (Γ := [])).cost = 10450 := by
      unfold finalE
      dsimp only [Expr.cost, atomicE2EOps, _root_.ReductionDsl.Ops.sum,
        _root_.ReductionDsl.atomicAdapterOps, Sum.elim, atomicPureOps, AtomicPureOp.cost,
        PNat.add_coe, PNat.val_ofNat, Expr.v0, Expr.v2]
      decide
    rw [hcb]; dsimp only [finalE, pureifyExpr, exprUnInl, Expr.v0, Expr.v2]
    let εF : AbsEnv (kindBaseAbs ℓ Pt) [P2 ℓ Pt, ST ℓ Pt, B 2080] :=
      .cons (a2048, a2048) (.cons aSt (.cons a7281 .nil))
    have hV0 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
      (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εF) (R := RelTrue) Var.zero
    have hV2 : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) εF RelTrue
        (.var (Var.succ (Var.succ Var.zero))) a7281 PostTrue 0 :=
      autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εF) (R := RelTrue)
        (Var.succ (Var.succ Var.zero))
    have hDrop := trOp_step hWin (.bytesDrop 2080)
      (autoExprRel_pair (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := εF) (R := RelTrue) 2048
        (fits_of_lt28 hWin (by norm_num)))
        hV2 (wOut := 0) le_rfl) trivial
      (fits_of_lt28 hWin (by dsimp only [εF, AbsEnv.get, a7281, trOpVal, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εF, AbsEnv.get, a7281, trOpIo]; omega)) (wOut := 5000000)
      (by dsimp only [εF, AbsEnv.get, a7281, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hTk32 := trOp_step hWin (.bytesTakeK 2080 32) hDrop trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εF, AbsEnv.get, a7281, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 10000000)
      (by dsimp only [εF, AbsEnv.get, a7281, trOpVal, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    have hCat := trOp_step hWin (.bytesCat 2048 32)
      (autoExprRel_pair (autoExprRel_snd hV0) hTk32 (wOut := 10000000) (by omega)) trivial
      (fits_of_lt28 hWin (by dsimp only [εF, AbsEnv.get, a2048, trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εF, AbsEnv.get, a2048, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 15000000)
      (by dsimp only [εF, AbsEnv.get, a2048, trOpVal, trOpWork, trOpCost, trOpIo, PNat.val_ofNat]; omega)
    exact trOp_step hWin (.bytesTakeK (2048 + 32) 2080) hCat trivial
      (fits_of_lt28 hWin (by dsimp only [trOpVal, kindBaseAbs, shpBaseAbs, PNat.val_ofNat]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [εF, AbsEnv.get, a2048, trOpVal, trOpIo, PNat.val_ofNat]; omega))
      (wOut := 27200 * 10450)
      (by dsimp only [εF, AbsEnv.get, a2048, trOpVal, trOpWork, trOpCost, trOpIo, pnat_add_val, PNat.val_ofNat]; omega)
  unfold fixK bFixK
  refine KCOK.bind (a := ST ℓ Pt) (Qa := fun _ y => y.1.length ≤ 512)
    (KCOK.iter_pure 256 hpErr (fun _ _ y => y.1.length ≤ 512) (fits_of_lt64 hWin (by decide))
      (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) _ hpErr hErrA
        (fun ρ h => by rcases ρ with _ | ⟨x, ρ0⟩; cases ρ0; exact ⟨⟨bytes_sat_of_len 2080 h, trivial⟩, trivial⟩)
        (fun _ y _ hsy _ => bytes_len_of_sat hsy.1))
      (fun _ _ => KCOK.ret (KEOK.conseq (scanStep_keok (Δ := [B 2080]))
        (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl)))
    (KCOK.ite (Qb := fun _ _ => True) (KEOK.struct (B := 0) _ rfl (fun _ _ => trivial))
      (KCOK.bind (a := P2 ℓ Pt) (Qa := fun _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048)
        (KCOK.iter_pure 32 hpSwap (fun _ _ y => y.1.length ≤ 2048 ∧ y.2.length ≤ 2048)
          (fits_of_lt64 hWin (by decide))
          (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) _ hpSwap
            hSwapA
            (fun ρ h => by
              rcases ρ with _ | ⟨⟨rem, fl⟩, _ | ⟨x, ρ0⟩⟩; cases ρ0
              exact ⟨⟨⟨bytes_sat_of_len 512 h.1.2, sat_optBool_any fl⟩,
                bytes_sat_of_len 2080 h.1.1, trivial⟩, trivial⟩)
            (fun _ y _ hsy _ => ⟨bytes_len_of_sat hsy.1, bytes_len_of_sat hsy.2⟩))
          (fun _ _ => KCOK.conseq (chunkStep_kcok (Δ := [ST ℓ Pt, B 2080]))
            (fun _ h _ => h.2) (fun _ _ _ _ h => h) le_rfl))
        (KCOK.ret (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
          _ hpFin hFinA
          (fun ρ h => by
            rcases ρ with _ | ⟨⟨r2, a2⟩, _ | ⟨⟨rem, fl⟩, _ | ⟨x, ρ0⟩⟩⟩; cases ρ0
            exact ⟨⟨⟨bytes_sat_of_len 2048 h.2.1, bytes_sat_of_len 2048 h.2.2⟩,
              ⟨bytes_sat_of_len 512 h.1.1.2, sat_optBool_any fl⟩,
              bytes_sat_of_len 2080 h.1.1.1, trivial⟩, trivial⟩)
          (fun _ y _ hsy _ => hsy.2.trans (by norm_num)))))
      (KCOK.conseq (KCOK.ret (KEOK.struct (B := 0) _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩
        have hx : x.length ≤ 7281 := h.1.1
        simp only [Expr.v1, Expr.eval, Env.get, aEnc_bytes_length]; omega))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.zero_le _)))

/-- **`Fix1275KCOK`** (under the plaintext-length bound `hPt`). -/
theorem fix1275KCOK_of_hPt (_ : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    Fix1275KCOK S ℓ Pt MP w hWin cap qc Q_dom (bFixK ℓ Pt MP) := by
  intro _ _ _ Γ P esE Be he
  rw [issue1275FixEsC_eq]
  refine KCOK.bind (Qa := fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16)
    (KCOK.ret he) (KCOK.renComp ren1 fixK_kcok fun ρ' h hf => ?_)
  match ρ', h, hf with
  | .cons x _, ⟨_, hx⟩, hf =>
    have hlen : x.length ≤ 7281 := by
      simp only [envHd] at hx; rw [aEnc_bytes_length] at hx; omega
    exact ⟨.cons x .nil, hlen, ⟨hf.1, trivial⟩,
      fun _ v => (by cases v <;> (try rfl); rename_i v'; cases v'), fun _ hy => hy⟩

end FixProofs

end Fix1275

/-! ## §4. `HonestExch` & `NextCand` Certificates -/

section HonestNext

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **`HonestExchKCOK`**. -/
@[expose] def HonestExchKCOK (BHon : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (seedE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV512)
    (randE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV256)
    (Bs Br : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P seedE (fun _ _ => True) Bs →
    KEOK S ℓ w cap MP hWin qc Q_dom P randE (fun _ _ => True) Br →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (honestExchangeFailsC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) seedE randE)
      (fun _ _ => True) (Bs + Br + BHon)

/-- Work allowance for the pure `bv256Eq` step. -/
@[expose] def hxEqW : ℕ := 2 ^ 20

/-- Work of one `encRandBvE`. -/
@[expose] def encRandC : ℕ := 1600 * 2 ^ 10

/-- Work of the `nextKemCandC` guard (`ekSideIsAE` + `isHeaderReceivedV1E`). -/
@[expose] def nextCandCondC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)

/-- `NextCandKCOK` budget from the `honestExchangeFailsC` budget `BHon`. -/
@[expose] def nextCandB (BHon ℓ q : ℕ) : ℕ :=
  nextCandCondC ℓ + (encRandC + BHon + encRandC) + 0 * q

private theorem spqrTabled {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote →
        Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote →
        Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.ofCapAndNat
          (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) := by
  have hnh : isNonHmacE2EOp (spqrAOp ℓ MP op) = true := by cases op <;> rfl
  have hpost0 : HaltedKindV2Base.isZeroWork
      (((modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP op)).get
        (spqrAOp_tabled S ℓ Pt MP op)).postE Γ) = true := by cases op <;> rfl
  exact KEOK.tabledSimple (hWin := hWin) hℓ hcap (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op)
    hnh hpost0 a ha (fun ρ x hP hx => hQry x (hqlen ρ x hP hx)) hQ

/-- **`honestExch_kcok_xq17`**: closed `HonestExchKCOK` at `compKindQueryCode17`. -/
theorem honestExch_kcok_xq17 [Inhabited Pt] [Zero Pt] {BFix : ℕ}
    (hFix : Fix1275KCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) BFix) :
    HonestExchKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (bqKem768FromSeed17 + bqKem768Encaps1_17 + bqKem768ValidPk17 + BFix +
        (bqKem768Encaps2_17 + bqKem768Decaps17 + hxEqW)) := by
  obtain ⟨hFS, hE1, hV, hE2, hD⟩ := kem768QryOK_xq17 S ℓ w Pt MP hWin
  intro hℓ hcap hW Γ P seedE randE Bs Br hs hr
  have hcap30 : cap ≤ 2 ^ 30 := le_trans hcap (by norm_num)
  refine KCOK.conseq (KCOK.bind (Bk := (0 + bqKem768Encaps1_17) +
      ((0 + bqKem768ValidPk17) + (0 + BFix + ((0 + bqKem768Encaps2_17) +
        ((0 + bqKem768Decaps17) + hxEqW)))))
    (KCOK.ret (KEOK.pair
      (spqrTabled hWin hℓ hcap30 .kem768FromSeed hFS seedE hs
        (fun _ x _ _ => spqr_toQ_len_le S ℓ w 1024 Pt MP hWin .kem768FromSeed rfl x
          ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
            ([false, true] ++ sessOpTagBits (.spqr .kem768FromSeed))
            (sessDomTy ℓ Pt (.spqr .kem768FromSeed)) rfl x)).trans List.length_append)
          (by have hx : (((sessDomTy ℓ Pt (.spqr .kem768FromSeed)).bitCodec
                (sessDom_noTbl (.spqr .kem768FromSeed))).encode x).length = 512 :=
                encode_bv_length (k := 512) x
              omega))
        (Q := fun _ y => (aEnc ℓ Pt (.bytes 64) y.1).length ≤ 2 ^ 16 ∧
          (aEnc ℓ Pt (.bytes 1152) y.2.1).length ≤ 2 ^ 16 ∧
          (aEnc ℓ Pt (.bytes 2400) y.2.2).length ≤ 2 ^ 16)
        (fun _ _ _ _ _ hsy => ⟨hsy.1.2, hsy.2.1.2, hsy.2.2.2⟩)) hr)) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.caseOpt
    (spqrTabled hWin hℓ hcap30 .kem768Encaps1 hE1 _ (Ba := 0)
      (Qa := fun _ x => (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16)
      (KEOK.struct _ rfl fun ρ h => by cases ρ; exact h.2.1.1)
      (fun _ x _ hx => spqr_toQ_len_le S ℓ w (2 ^ 17) Pt MP hWin .kem768Encaps1 rfl x
        ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr .kem768Encaps1))
          (sessDomTy ℓ Pt (.spqr .kem768Encaps1)) rfl x)).trans List.length_append) (by
          change (aEnc ℓ Pt (.bytes 64) x.1 ++ BitCodec.encode x.2).length + 22 ≤ 2 ^ 17
          rw [List.length_append, encode_bv_length]; omega))
      (Q := fun _ o => ∀ v, o = some v → (aEnc ℓ Pt (.bytes 960) v.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 2080) v.2.1).length ≤ 2 ^ 16)
      (fun _ _ y _ _ hsy v hv => by subst hv; exact ⟨hsy.1.2, hsy.2.1.2⟩))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.ite (Qb := fun _ _ => True) (KEOK.not (Q := fun _ _ => True)
      (spqrTabled hWin hℓ hcap30 .kem768ValidPk hV _ (Ba := 0)
        (Qa := fun _ x => (aEnc ℓ Pt (.bytes 64) x.1).length ≤ 2 ^ 16 ∧
          (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16)
        (KEOK.struct _ rfl fun ρ h => by
          cases ρ with | cons _ ρ => cases ρ; exact ⟨h.1.2.1.1, h.1.2.1.2.1⟩)
        (fun _ x _ hx => spqr_toQ_len_le S ℓ w (2 ^ 18) Pt MP hWin .kem768ValidPk rfl x
          ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
            ([false, true] ++ sessOpTagBits (.spqr .kem768ValidPk))
            (sessDomTy ℓ Pt (.spqr .kem768ValidPk)) rfl x)).trans List.length_append) (by
            change (aEnc ℓ Pt (.bytes 64) x.1 ++ aEnc ℓ Pt (.bytes 1152) x.2).length + 22 ≤ 2 ^ 18
            rw [List.length_append]; omega))
        (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ => trivial))
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.bind (hFix hℓ hcap hW _ _ _ 0 (KEOK.struct _ rfl fun ρ h => by
    cases ρ with | cons _ ρ => cases ρ; exact (h.1.2 _ rfl).2)) ?_
  refine KCOK.ret (KEOK.caseOpt
    (Qe := fun _ y => ∀ c, y = some c → (aEnc ℓ Pt (.bytes 128) c).length ≤ 2 ^ 16)
    (spqrTabled hWin hℓ hcap30 .kem768Encaps2 hE2 _ (Ba := 0)
      (Qa := fun _ x => (aEnc ℓ Pt (.bytes 2080) x.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 1152) x.2).length ≤ 2 ^ 16)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨h.2, h.1.1.1.2.1.2.1⟩)
      (fun _ x _ hx => spqr_toQ_len_le S ℓ w (2 ^ 18) Pt MP hWin .kem768Encaps2 rfl x
        ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr .kem768Encaps2))
          (sessDomTy ℓ Pt (.spqr .kem768Encaps2)) rfl x)).trans List.length_append) (by
          change (aEnc ℓ Pt (.bytes 2080) x.1 ++ aEnc ℓ Pt (.bytes 1152) x.2).length + 22 ≤ 2 ^ 18
          rw [List.length_append]; omega))
      (fun _ _ _ _ _ hy c hc => by subst hc; exact hy.2))
    (KEOK.struct _ rfl fun _ _ => trivial) ?_)
  refine KEOK.caseOpt (Qe := fun _ _ => True)
    (spqrTabled hWin hℓ hcap30 .kem768Decaps hD _ (Ba := 0)
      (Qa := fun _ x => (aEnc ℓ Pt (.bytes 2400) x.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 960) x.2.1).length ≤ 2 ^ 16 ∧
        (aEnc ℓ Pt (.bytes 128) x.2.2).length ≤ 2 ^ 16)
      (KEOK.struct _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        exact ⟨h.1.1.1.1.2.1.2.2, (h.1.1.1.2 _ rfl).1, h.2 _ rfl⟩)
      (fun _ x _ hx => spqr_toQ_len_le S ℓ w (2 ^ 18) Pt MP hWin .kem768Decaps rfl x
        ((congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr .kem768Decaps))
          (sessDomTy ℓ Pt (.spqr .kem768Decaps)) rfl x)).trans List.length_append) (by
          change (aEnc ℓ Pt (.bytes 2400) x.1 ++
            (aEnc ℓ Pt (.bytes 960) x.2.1 ++ aEnc ℓ Pt (.bytes 128) x.2.2)).length + 22 ≤ 2 ^ 18
          simp only [List.length_append]; omega))
      (fun _ _ _ _ _ _ => trivial))
    (KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine KEOK.not (Qa := fun _ _ => True) ?_ (fun _ _ _ _ => trivial)
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]; exact ⟨trivial, trivial⟩)
    (fun ρ _ _ => by
      rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
      simp only [exprFitsW, Expr.eval]
      exact ⟨⟨trivial, trivial⟩, trivial, fits_opFitsK_of_le40 hWin (by show 4 ≤ 2 ^ 40; norm_num)⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ => by
      dsimp only [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
        Expr.v0, Expr.v3]
      unfold hxEqW
      simp [rkPureOpW, compSz, AtomicPureOp.cost, Ops.ioW, Ty.io,
        _root_.ReductionDsl.AtomicSort.io])

private theorem encRand_keok {Γ : List (Ty (atomicSig ℓ Pt))} (v : Var Γ (trInT ℓ Pt))
    (P : Env Γ → Prop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (encRandBvE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.snd (.snd (.var v))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV256)
      (fun _ _ => True) encRandC := by
  let e0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [BV512] BV256 :=
    encRandBvE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.var .zero)
  have hp : ExprOps IsPureE2EOp e0 := by simp [e0, encRandBvE, ExprOps, IsPureE2EOp]
  have hAuto : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (.cons (2, 512) .nil) RelTrue (pureifyExpr e0 hp) (1, 256) PostTrue encRandC := by
    dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, encRandC]
    have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
    auto_expr_v2 (trOpHooks ℓ Pt) (trOpHooks_sound ℓ w Pt hWin)
      base:= (dsimp only [kindBaseAbs, shpBaseAbs, trOpHooks, trOpVal, trOpIo, trOpCost, trOpWork,
        trOpCond, PNat.val_ofNat])
      leaf:= (
        (try dsimp only [trOpVal, trOpIo, trOpCost, trOpWork, trOpCond, PNat.val_ofNat])
        first
          | (apply fits_opFitsK_of_le24 hWin; omega)
          | (apply fits_of_lt28 hWin; omega))
  refine KEOK.pure _ (by simp [encRandBvE, ExprOps, IsPureE2EOp])
    (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · have h1 := (hAuto (.cons (ρ.get v).2.2 .nil)
      ⟨fits_of_lt28 hWin (by change (BitCodec.encode _).length < 2 ^ 28; rw [encode_bv_length]; omega),
        trivial⟩
      ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 512; rw [encode_bv_length]⟩, trivial⟩ trivial).1
    dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, Expr.eval, Env.get, exprFitsW] at h1 ⊢
    exact h1
  · have h1 := (hAuto (.cons (ρ.get v).2.2 .nil)
      ⟨fits_of_lt28 hWin (by change (BitCodec.encode _).length < 2 ^ 28; rw [encode_bv_length]; omega),
        trivial⟩
      ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 512; rw [encode_bv_length]⟩, trivial⟩ trivial).2.2.2
    dsimp only [e0, encRandBvE, pureifyExpr, exprUnInl, Expr.eval, Env.get,
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork] at h1 ⊢
    exact h1

private theorem iteCand_keok {Γ : List (Ty (atomicSig ℓ Pt))} (b : Var Γ .bool) (u : Var Γ BV512)
    (v : Var Γ (trInT ℓ Pt)) (P : Env Γ → Prop) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (.ite (.var b) (.some (.pair (.var u)
          (encRandBvE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.snd (.snd (.var v))))))
        .none : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
          (.opt (.prod BV512 BV256)))
      (fun _ _ => True) encRandC := by
  refine KEOK.conseq
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.KEOK.ite (Qb := fun _ _ => True)
      (KEOK.struct (Q := fun _ _ => True) (B := 0) _ rfl fun _ _ => trivial)
      (KEOK.some (KEOK.pair (KEOK.struct (Q := fun _ _ => True) (B := 0) _ rfl fun _ _ => trivial)
        (encRand_keok S ℓ Pt MP w hWin cap qc Q_dom v _)))
      (KEOK.mono (KEOK.struct (Q := fun _ _ => True) (B := 0) _ rfl fun _ _ => trivial)
        (Nat.zero_le (0 + encRandC)))
      (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)

private theorem cond_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    (P : Env (trInT ℓ Pt :: Γ) → Prop)
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (Expr.and (boolEqE (ekSideIsAE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (trE_e (.fst .v0))) (.fst (.snd .v0)))
        (isHeaderReceivedV1E (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (trInT ℓ Pt :: Γ) .bool)
      (fun _ _ => True) (nextCandCondC ℓ) := by
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  have hstLen : ∀ ρ, P ρ →
      (envHd ρ).1.2.2.1.1.length ≤ 2 * ℓ + 233016 ∧
      (envHd ρ).1.2.2.1.2.length ≤ 2 * ℓ + 233016 := by
    intro ρ hρ
    rcases ρ with _ | ⟨⟨tr, b, rq⟩, ρ0⟩
    have htr := hP _ hρ
    simp only [trShpK, kindUniformShp, Sat, envHd] at htr ⊢
    have hs1 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.1).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.1.2
    have hs2 : (aEnc ℓ Pt (.bytes 32) tr.2.2.1.2).length ≤ 18 * ℓ + 2 ^ 21 := htr.2.2.1.2.2
    rw [aEnc_bytes_length] at hs1 hs2
    exact ⟨by omega, by omega⟩
  have hp : ExprOps IsPureE2EOp
      (Expr.and (boolEqE (ekSideIsAE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (trE_e (.fst .v0))) (.fst (.snd .v0)))
        (isHeaderReceivedV1E (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))) :
        Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (trInT ℓ Pt :: Γ) .bool) := by
    simp [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, Expr.v0, ExprOps, IsPureE2EOp]
  have hFitsAux : ∀ (u : BitVec 64) (bs : List (BitVec 8)), bs.length ≤ 2 * ℓ + 233016 →
      Fits w u.toNat ∧
      Fits w (u.toNat % 2) ∧
      Fits w 2 ∧ Fits w 1 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u64ToNat u + 1)) ∧
      Fits w (aEnc ℓ Pt (.bytes 1) (bs.take 1)).length ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 1) bs + 1)) ∧
      Fits w (aEnc ℓ Pt (.bytes 1) [0x3a#8]).length ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 1 [0x3a#8]) () + 1)) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 1 1) (bs.take 1, [0x3a#8]) + 1)) := by
    intro u bs hbs
    have hbU : bits u.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt u.isLt)
    have ht1 : (bs.take 1).length ≤ 1 := List.length_take_le 1 bs
    refine ⟨fits_of_lt64 hWin u.isLt, fits_of_lt28 hWin (by omega),
      fits_of_lt28 hWin (by norm_num), fits_of_lt28 hWin (by norm_num),
      fits_opFitsK_of_le24 hWin (by change 1 + (bits u.toNat / 256 + 1) ≤ 2 ^ 24; omega),
      by rw [aEnc_bytes_length]; exact fits_of_lt28 hWin (by omega),
      fits_opFitsK_of_le24 hWin (by
        change (bs.length + 31) / 32 + 1 + (((bs.take 1).length + 31) / 32 + 1) ≤ 2 ^ 24; omega),
      by rw [aEnc_bytes_length]; exact fits_of_lt28 hWin (by norm_num),
      fits_opFitsK_of_le24 hWin (by
        change 1 + (([0x3a#8].length + 31) / 32 + 1) ≤ 2 ^ 24; norm_num),
      fits_opFitsK_of_le24 hWin (by
        change 1 + (((bs.take 1).length + 31) / 32 + 1) +
          (([0x3a#8].length + 31) / 32 + 1) + 1 ≤ 2 ^ 24
        simp only [List.length_cons, List.length_nil]; omega)⟩
  have hWorkAux : ∀ (u : BitVec 64) (bs : List (BitVec 8)), bs.length ≤ 2 * ℓ + 233016 →
      rkPureOpW ℓ Pt w .u64ToNat u +
      rkPureOpW ℓ Pt w (.bytesTakeK 32 1) bs +
      rkPureOpW ℓ Pt w (.bytesLit 1 [0x3a#8]) () +
      rkPureOpW ℓ Pt w (.bytesEq 1 1) (bs.take 1, [0x3a#8]) ≤ nextCandCondC ℓ := by
    intro u bs hbs
    have hbU : bits u.toNat ≤ 65 := bits_le_of_le_pow (Nat.le_of_lt u.isLt)
    have ht1 : (bs.take 1).length ≤ 1 := List.length_take_le 1 bs
    have hwU : rkPureOpW ℓ Pt w .u64ToNat u ≤ 1600 * 67 := by
      change 1600 * 64 + 1600 * (1 + (bits u.toNat / 256 + 1)) ≤ 1600 * 67; omega
    have hwTake : rkPureOpW ℓ Pt w (.bytesTakeK 32 1) bs ≤ 1600 * (36 + (bs.length + 31) / 32) := by
      change 1600 * (32 + 1) + 1600 * ((bs.length + 31) / 32 + 1 +
        (((bs.take 1).length + 31) / 32 + 1)) ≤ _; omega
    have hwLit : rkPureOpW ℓ Pt w (.bytesLit 1 [0x3a#8]) () ≤ 1600 * 5 := by
      change 1600 * (1 + 1) + 1600 * (1 + ((1 + 31) / 32 + 1)) ≤ _; omega
    have hwEq : rkPureOpW ℓ Pt w (.bytesEq 1 1) (bs.take 1, [0x3a#8]) ≤ 200 := by
      have hbl := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_le_min w
        (BitCodec.encode (bs.take 1)).length (BitCodec.encode ([0x3a#8] : List (BitVec 8))).length
      have he1 : (BitCodec.encode ([0x3a#8] : List (BitVec 8))).length = 10 := by
        change (aEnc ℓ Pt (.bytes 1) [0x3a#8]).length = 10; rw [aEnc_bytes_length]; rfl
      have hdiv : min (BitCodec.encode (bs.take 1)).length
          (BitCodec.encode ([0x3a#8] : List (BitVec 8))).length / w ≤ 10 :=
        (Nat.div_le_self _ _).trans (by rw [he1]; exact min_le_right _ _)
      dsimp only [rkPureOpW]; omega
    unfold nextCandCondC; omega
  refine KEOK.pure _ hp (fun ρ hρ _ => ?_) (fun _ _ _ => trivial) (fun ρ hρ _ => ?_)
  · have ⟨hl1, hl2⟩ := hstLen ρ hρ
    rcases ρ with _ | ⟨⟨tr, b, rq⟩, ρ0⟩
    simp only [envHd] at hl1 hl2
    have hF := hFitsAux tr.1 (if b then tr.2.2.1.2 else tr.2.2.1.1) (by cases b <;> simpa)
    obtain ⟨hu, -, h2, h1, hioU, hfT, hioT, hfL, hioL, hioE⟩ := hF
    cases b
    · simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, pureifyExpr,
        exprUnInl, Expr.v0, Expr.eval, Env.get, AtomicPureOp.eval, exprFitsW, Bool.false_eq_true,
        ↓reduceIte, ite_self, true_and, and_true, PNat.val_ofNat] at hfT hioT hioE ⊢
      exact ⟨⟨⟨h2, hu, hioU⟩, h1⟩, ⟨⟨hfT, hioT⟩, hfL, hioL⟩, trivial, hioE⟩
    · simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, pureifyExpr,
        exprUnInl, Expr.v0, Expr.eval, Env.get, AtomicPureOp.eval, exprFitsW,
        ↓reduceIte, ite_self, true_and, and_true, PNat.val_ofNat] at hfT hioT hioE ⊢
      exact ⟨⟨⟨h2, hu, hioU⟩, h1⟩, ⟨⟨hfT, hioT⟩, hfL, hioL⟩, trivial, hioE⟩
  · have ⟨hl1, hl2⟩ := hstLen ρ hρ
    rcases ρ with _ | ⟨⟨tr, b, rq⟩, ρ0⟩
    simp only [envHd] at hl1 hl2
    have hW := hWorkAux tr.1 (if b then tr.2.2.1.2 else tr.2.2.1.1) (by cases b <;> simpa)
    cases b
    · simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, pureifyExpr,
        exprUnInl, Expr.v0, Expr.eval, Env.get, AtomicPureOp.eval,
        Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Bool.false_eq_true, ↓reduceIte,
        max_self, Nat.add_zero, Nat.zero_add, PNat.val_ofNat, Nat.add_assoc] at hW ⊢
      exact hW
    · simp only [boolEqE, ekSideIsAE, isHeaderReceivedV1E, pGet, trE_st, trE_e, pureifyExpr,
        exprUnInl, Expr.v0, Expr.eval, Env.get, AtomicPureOp.eval,
        Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, ↓reduceIte,
        max_self, Nat.add_zero, Nat.zero_add, PNat.val_ofNat, Nat.add_assoc] at hW ⊢
      exact hW

/-- **`NextCandKCOK` from `HonestExchKCOK`.** -/
theorem nextCandKCOK_of [Inhabited Pt] [Zero Pt] (BHon : ℕ)
    (hHX : HonestExchKCOK S ℓ Pt MP w hWin cap qc Q_dom BHon) :
    NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom (nextCandB BHon) := by
  intro k q hℓ hcap _hk hFq Γ P hP
  have hF33 : Fits w (2 ^ 33) := by unfold Fits at hFq ⊢; omega
  unfold nextKemCandC; dsimp only
  refine KCOK.conseq (Q := fun _ _ => True)
    (B := 0 + (0 + (nextCandCondC ℓ + (0 + (0 + ((0 + encRandC + BHon) + (0 + encRandC)))))))
    ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold nextCandB; omega)
  refine KCOK.bind (Bc := 0)
    (Qa := fun _ (y : (trInT ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) y.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ hp => by
      match ρ, hp with
      | .cons _ _, hp =>
        have h := hP _ hp
        simp only [Expr.eval, Expr.v0] at h ⊢
        exact h)) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (KEOK.struct _ rfl fun _ _ => trivial) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.ite (Qb := fun _ _ => True)
    (cond_keok S ℓ Pt MP w hWin cap qc Q_dom k hℓ _ (fun ρ h => h.1.2)) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.caseSum_pure (Qe := fun _ _ => True) (Be := 0) (by simp [trE_c, ExprOps, Expr.v0])
    (KEOK.struct _ rfl fun _ _ => trivial)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.caseSum_pure (Qe := fun _ _ => True) (Be := 0) (by simp [ExprOps, Expr.v0])
    (KEOK.struct _ rfl fun _ _ => trivial) ?_
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
  refine KCOK.bind (Qa := fun _ _ => True)
    (hHX hℓ hcap hF33 _ _ _ _ 0 encRandC (KEOK.struct _ rfl fun _ _ => trivial)
      (encRand_keok S ℓ Pt MP w hWin cap qc Q_dom _ _)) ?_
  exact KCOK.ret (iteCand_keok S ℓ Pt MP w hWin cap qc Q_dom .zero (.succ .zero)
    (.succ (.succ (.succ .zero))) _)

end HonestNext

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Tr
