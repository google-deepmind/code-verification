/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `Sat`, `kindSessHShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Deliver-arm tracker rebuild leaf (`HaltedKindDlPostRebKEOK`, #67 Dl)

Untrusted, proofs only. Shared frame types / shapes of `stepKemFailDeliverE` and the minimal-frame
`KEOK` of the tracker rebuild after a successful `spqrBraidRecv` at static budget `dlRebC ℓ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Env Expr Ops Ty Var atomicE2EOps atomicPureOps
  atomicSig B U64 BV256 bits)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs NatAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue RelTrue
  absValOfShp autoExprRel_fst autoExprRel_inl_check autoExprRel_ite_simple autoExprRel_pair
  autoExprRel_snd autoExprRel_unit autoExprRel_var sat_absValOfShp_of_natRange shpBaseAbs)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_add)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW
  rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindSessHShp
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (fits_of_lt64
  fits_opFitsK_of_le40 kindBaseAbs)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed kemTrackT
  kemSentEntryT e2eEmbed trE_st trE_e trE_c pSet b64Take48ToB32E)

/-- Static work of the tracker rebuild after a successful braid receive. -/
@[expose] def dlRebC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 19)

/-- The `stepKemFailDeliverE` let-bound triple `(tr, (qB, j))`. -/
abbrev stepT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (.prod .bool .nat)

/-- Payload of a successful braid receive. -/
abbrev recvSomeT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))) (B (ℓ := ℓ) (Pt := Pt) 32)

/-- Sent-entry shape inside `(kindSessHShp ℓ k).1`. -/
@[expose] def entShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemSentEntryT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) (kemSentEntryT ℓ Pt)

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private def rebOpCap (ℓ : ℕ) : AtomicPureOp → ℕ
  | .spqrAssembleMsg => 1600 * (ℓ / 16 + 7400)
  | _ => 1600 * 200

private def rebExcessW (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) : ℕ :=
  rkPureOpW ℓ Pt w o x - rebOpCap ℓ o

private def rebOpVal (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
  | .u64Lit _, _ | .u64Add, _ => (1, 64)
  | .u32Lit _, _ => (1, 32)
  | .u64Eq, _ | .bytesEq _ _, _ => BoolAbs.top
  | .spqrAssembleMsg, _ => (3, 9 * 96 + 1)
  | .bytesDrop _, a => a.2
  | .bytesLit _ v, _ => (v.length, 9 * v.length + 1)
  | o, _ => AbsVal.bot (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)

private def rebOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .u64Lit _, _ | .u32Lit _, _ => 2
  | .u64Add, _ | .u64Eq, _ => 4
  | .spqrAssembleMsg, _ => ℓ / 16 + 7300
  | .bytesDrop _, _ => 20
  | .bytesLit _ _, _ => 5
  | .bytesEq _ _, _ => 20
  | _, _ => 0

private def rebOpCond (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → Prop
  | .u64Lit _, _ | .u32Lit _, _ | .u64Add, _ | .u64Eq, _ => True
  | .spqrAssembleMsg, a => a.2.2.2 ≤ 18 * ℓ + 2 ^ 21
  | .bytesDrop m, a => m.val = 32 ∧ a.1.cap ≤ 64 ∧ a.2.2 ≤ 1024
  | .bytesLit m v, _ => m.val = 32 ∧ v.length ≤ 32
  | .bytesEq m₁ m₂, a => m₁.val = 32 ∧ m₂.val = 32 ∧ a.1.2 ≤ 1024 ∧ a.2.2 ≤ 1024
  | _, _ => False

private def rebOpHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal := rebOpVal ℓ Pt
  opIo := rebOpIo ℓ Pt
  opWork _ _ := 0
  opCond := rebOpCond ℓ Pt

private theorem rebOpHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (rebOpHooks ℓ Pt).Sound w (rebExcessW ℓ w Pt) := by
  intro o a x _ hsat hc
  cases o with
  | u64Lit v =>
    refine ⟨⟨le_rfl, by change (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩, le_rfl, ?_⟩
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, atomicPureOps, AtomicPureOp.cost, Ops.ioW,
      Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.dom, AtomicPureOp.cod, rebOpHooks]; omega
  | u32Lit v =>
    refine ⟨⟨le_rfl, by change (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩, le_rfl, ?_⟩
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, atomicPureOps, AtomicPureOp.cost, Ops.ioW,
      Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.dom, AtomicPureOp.cod, rebOpHooks]; omega
  | u64Add =>
    refine ⟨⟨le_rfl, by change (BitCodec.encode (x.1 + x.2)).length ≤ 64; rw [encode_bv_length]⟩, le_rfl, ?_⟩
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, atomicPureOps, AtomicPureOp.cost, Ops.ioW,
      Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.dom, AtomicPureOp.cod, rebOpHooks]; omega
  | u64Eq =>
    refine ⟨trivial, le_rfl, ?_⟩
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, atomicPureOps, AtomicPureOp.cost, Ops.ioW,
      Ty.io, atomicSig, AtomicSort.io, AtomicPureOp.dom, AtomicPureOp.cod, rebOpHooks]; omega
  | spqrAssembleMsg =>
    have hc' : a.2.2.2 ≤ 18 * ℓ + 2 ^ 21 := hc
    have h96 : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 := List.length_take_le 96 _
    have hx : 9 * x.2.2.length + 1 ≤ a.2.2.2 := by
      have hm := hsat.2.2.2; rw [aEnc_bytes_length] at hm; exact hm
    have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ ℓ / 16 + 7300 := by
      dsimp only [Ops.ioW, Ty.io, atomicPureOps, atomicSig, AtomicSort.io, AtomicPureOp.dom,
        AtomicPureOp.cod]
      omega
    refine ⟨⟨by show ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 ≤ 3; omega,
      by dsimp only [rebOpHooks, rebOpVal, atomicPureOps]; rw [aEnc_bytes_length]; omega⟩, hio, ?_⟩
    have hcost : AtomicPureOp.cost ℓ .spqrAssembleMsg = 6 := rfl
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, rebOpHooks]; omega
  | bytesDrop m =>
    rcases hc with ⟨hm, hcap, h2⟩
    have hd : (List.drop x.1 x.2).length ≤ x.2.length := by rw [List.length_drop]; omega
    have hb64 : bits 64 = 7 := by decide
    have hb : bits x.1 ≤ 7 := by
      have := _root_.ReductionDsl.bits_mono (le_trans hsat.1 hcap); omega
    have hx : 9 * x.2.length + 1 ≤ a.2.2 := by
      have h := hsat.2.2; rw [aEnc_bytes_length] at h; exact h
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop m) x ≤ 20 := by
      dsimp only [Ops.ioW, Ty.io, atomicPureOps, atomicSig, AtomicSort.io, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval]
      omega
    refine ⟨⟨by
      dsimp only [rebOpHooks, rebOpVal, atomicPureOps, AtomicPureOp.eval, AtomicSort.blocks]
      exact le_trans (Nat.div_le_div_right (by omega)) hsat.2.1, by
      dsimp only [rebOpHooks, rebOpVal, atomicPureOps, AtomicPureOp.eval]
      have h' := hsat.2.2; rw [aEnc_bytes_length] at h' ⊢; omega⟩, hio, ?_⟩
    have hcost : AtomicPureOp.cost ℓ (.bytesDrop m) = m.val + 1 := rfl
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, rebOpHooks]; omega
  | bytesLit m v =>
    rcases hc with ⟨hm, hv⟩
    have hm1 : 1 ≤ m.val := m.2
    have hbl : (v.length + m.val - 1) / m.val ≤ v.length := by
      cases hv0 : v.length with
      | zero => rw [Nat.zero_add]; exact (Nat.div_eq_of_lt (Nat.sub_lt m.2 Nat.zero_lt_one)).le
      | succ n =>
        exact Nat.div_le_of_le_mul (by
          rw [Nat.mul_add, Nat.mul_one]; have := Nat.mul_le_mul_right n hm1; omega)
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit m v) x ≤ 5 := by
      dsimp only [Ops.ioW, Ty.io, atomicPureOps, atomicSig, AtomicSort.io, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval]
      omega
    refine ⟨⟨hbl, by dsimp only [rebOpHooks, rebOpVal, atomicPureOps, AtomicPureOp.eval]; rw [aEnc_bytes_length]⟩,
      hio, ?_⟩
    have hcost : AtomicPureOp.cost ℓ (.bytesLit m v) = m.val + v.length := rfl
    dsimp only [rebExcessW, rkPureOpW, compSz, rebOpCap, rebOpHooks]; omega
  | bytesEq m₁ m₂ =>
    rcases hc with ⟨hm1, hm2, ha1, ha2⟩
    have h1 : 9 * x.1.length + 1 ≤ a.1.2 := by
      have h := hsat.1.2; rw [aEnc_bytes_length] at h; exact h
    have h2 : 9 * x.2.length + 1 ≤ a.2.2 := by
      have h := hsat.2.2; rw [aEnc_bytes_length] at h; exact h
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq m₁ m₂) x ≤ 20 := by
      dsimp only [Ops.ioW, Ty.io, atomicPureOps, atomicSig, AtomicSort.io, AtomicPureOp.dom,
        AtomicPureOp.cod]
      omega
    have hrk := rkPureOpW_le_1600 ℓ Pt w (.bytesEq m₁ m₂) x
    have hdiv : min x.1.length x.2.length / w ≤ x.1.length :=
      (Nat.div_le_self _ _).trans (Nat.min_le_left _ _)
    refine ⟨trivial, hio, ?_⟩
    dsimp only [rebExcessW, rebOpCap, compSz, atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
      rebOpHooks] at hrk ⊢
    omega
  | _ => exact hc.elim

private abbrev rebExpr (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] (kemTrackT ℓ Pt) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let newV1 := Expr.snd .v0
  let mEp2 := Expr.fst (.fst .v1)
  let mSuf2 := b64Take48ToB32E emb (.snd (.fst .v1))
  let tr2 := Expr.fst .v2
  let q2 := Expr.fst (.snd .v2)
  let e2 := trE_e tr2
  let c2 := trE_c tr2
  let v1Pair' := pSet (trE_st tr2) q2 newV1
  let rest2 := Expr.snd (.snd (.snd tr2))
  let eNext := emb.pureE .u64Add (.pair e2 (emb.pureE (.u64Lit 1#64) .unit))
  let isNoneNext := Expr.and
    (emb.pureE .u64Eq (.pair mEp2 eNext))
    (emb.pureE (.bytesEq 32 32) (.pair mSuf2 (emb.pureE (.bytesLit 32 [0#8]) .unit)))
  let isBoth := Expr.caseSum c2 (.bool false) (.caseSum .v0 (.bool false) (.bool true))
  let advance := Expr.and isNoneNext isBoth
  .pair (.ite advance eNext e2) (.pair (.ite advance (.inl .unit) c2) (.pair v1Pair' rest2))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem rebExpr_pure : ExprOps IsPureE2EOp (rebExpr ℓ Pt MP) := by
  simp [b64Take48ToB32E, trE_st, trE_e, trE_c, pSet, Expr.v0, Expr.v1, Expr.v2, ExprOps,
    IsPureE2EOp]

private abbrev rebAdvE (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] .bool :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  let mEp2 := Expr.fst (.fst .v1)
  let mSuf2 := b64Take48ToB32E emb (.snd (.fst .v1))
  let tr2 := Expr.fst .v2
  let e2 := trE_e tr2
  let c2 := trE_c tr2
  let eNext := emb.pureE .u64Add (.pair e2 (emb.pureE (.u64Lit 1#64) .unit))
  let isNoneNext := Expr.and
    (emb.pureE .u64Eq (.pair mEp2 eNext))
    (emb.pureE (.bytesEq 32 32) (.pair mSuf2 (emb.pureE (.bytesLit 32 [0#8]) .unit)))
  let isBoth := Expr.caseSum c2 (.bool false) (.caseSum .v0 (.bool false) (.bool true))
  Expr.and isNoneNext isBoth

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem rebAdvE_pure : ExprOps IsPureE2EOp (rebAdvE ℓ Pt MP) := by
  simp [b64Take48ToB32E, trE_e, trE_c, Expr.v0, Expr.v1, Expr.v2, ExprOps, IsPureE2EOp]

private abbrev rebENextE (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] (U64 (ℓ := ℓ) (Pt := Pt)) :=
  let emb := e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  emb.pureE .u64Add (.pair (trE_e (.fst .v2)) (emb.pureE (.u64Lit 1#64) .unit))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem rebENextE_pure : ExprOps IsPureE2EOp (rebENextE ℓ Pt MP) := by
  simp [trE_e, Expr.v2, ExprOps, IsPureE2EOp]

private abbrev rebUB (ℓ : ℕ) : ℕ × ℕ := (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21)

private abbrev rebCU (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    AbsVal (kindBaseAbs ℓ Pt)
      (match kemTrackT ℓ Pt with | .prod _ (.prod c _) => c | t => t) :=
  (.any, (), (.any, rebUB ℓ, (rebUB ℓ, rebUB ℓ)))

private abbrev rebEnv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (capR0 capR1 j : ℕ)
    (restU : AbsVal (kindBaseAbs ℓ Pt)
      (match kemTrackT ℓ Pt with | .prod _ (.prod _ (.prod _ r)) => r | t => t)) :
    AbsEnv (kindBaseAbs ℓ Pt) [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] :=
  .cons ((.any, ((1, 64), (1, 256))), (capR0, capR1))
    (.cons ((rebUB ℓ, rebUB ℓ), rebUB ℓ)
      (.cons ((rebUB ℓ, (rebCU ℓ Pt, ((rebUB ℓ, rebUB ℓ), restU))),
        (BoolAbs.top, { cap := j })) .nil))

omit [DecidableEq Pt] [Zero Pt] in
private theorem rebAdv_auto (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (capR0 capR1 j : ℕ) (restU) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rebExcessW ℓ w Pt)
      (rebEnv ℓ Pt capR0 capR1 j restU) RelTrue
      (pureifyExpr (rebAdvE ℓ Pt MP) rebAdvE_pure) BoolAbs.top PostTrue 0 := by
  dsimp only [rebAdvE, b64Take48ToB32E, trE_e, trE_c, e2eEmbed, KemTrackOpEmbed.pureE,
    pureifyExpr, exprUnInl, Expr.v0, Expr.v1, Expr.v2, rebEnv, rebCU, rebUB]
  auto_expr_v2 (rebOpHooks ℓ Pt) (rebOpHooks_sound ℓ w Pt)
    join:= (dsimp only [AbsVal.join, BoolAbs.join, NatAbs.join, OptTag.join, SumTag.join,
      kindBaseAbs, shpBaseAbs])
    base:= (dsimp only [kindBaseAbs, shpBaseAbs, rebOpHooks, rebOpVal, rebOpIo, rebOpCond,
      PNat.val_ofNat])
    leaf:= (
      (try dsimp only [rebOpHooks, rebOpVal, rebOpIo, rebOpCond, List.length_singleton,
        PNat.val_ofNat])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega)

omit [DecidableEq Pt] [Zero Pt] in
private theorem rebENext_auto (hWin : RAMWordWindow w) (capR0 capR1 j : ℕ) (restU) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rebExcessW ℓ w Pt)
      (rebEnv ℓ Pt capR0 capR1 j restU) RelTrue
      (pureifyExpr (rebENextE ℓ Pt MP) rebENextE_pure) (rebUB ℓ) PostTrue 0 := by
  dsimp only [rebENextE, trE_e, e2eEmbed, KemTrackOpEmbed.pureE, pureifyExpr, exprUnInl,
    Expr.v2, rebEnv, rebCU, rebUB]
  auto_expr_v2 (rebOpHooks ℓ Pt) (rebOpHooks_sound ℓ w Pt)
    base:= (dsimp only [kindBaseAbs, shpBaseAbs, rebOpHooks, rebOpVal, rebOpIo, rebOpCond,
      PNat.val_ofNat])
    leaf:= (
      (try dsimp only [rebOpHooks, rebOpVal, rebOpIo, rebOpCond, PNat.val_ofNat])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_of_lt64 hWin; omega))

omit [DecidableEq Pt] [Zero Pt] in
private theorem reb_auto (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (capR0 capR1 j : ℕ) (restU) :
    let bOut : ℕ × ℕ := (max capR0 (2 * ℓ + 130000), max capR1 (18 * ℓ + 2 ^ 21))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rebExcessW ℓ w Pt)
      (rebEnv ℓ Pt capR0 capR1 j restU) RelTrue
      (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure)
      (rebUB ℓ, (rebCU ℓ Pt, ((bOut, bOut), restU))) PostTrue 0 := by
  intro bOut
  have hAdv := rebAdv_auto (MP := MP) hWin hℓ capR0 capR1 j restU
  have hEN := rebENext_auto (MP := MP) hWin capR0 capR1 j restU
  have hV2 := autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
    (B := kindBaseAbs ℓ Pt) (opW := rebExcessW ℓ w Pt)
    (ε := rebEnv ℓ Pt capR0 capR1 j restU) (R := RelTrue) (.succ (.succ Var.zero))
  have hTr := autoExprRel_fst hV2
  have hE := autoExprRel_ite_simple (bc := BoolAbs.top) (Pc := fun _ _ => True)
    (wc := 0) (wa := 0) (wb := 0) hAdv hEN (autoExprRel_fst hTr) le_rfl le_rfl
  have hC : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rebExcessW ℓ w Pt)
      (rebEnv ℓ Pt capR0 capR1 j restU) RelTrue
      (.ite (pureifyExpr (rebAdvE ℓ Pt MP) rebAdvE_pure) (.inl .unit)
        (.fst (.snd (.fst (.var (.succ (.succ .zero)))))))
      (rebCU ℓ Pt) PostTrue 0 :=
    autoExprRel_ite_simple (bc := BoolAbs.top) (Pc := fun _ _ => True)
      (wc := 0) (wa := 0) (wb := 0) hAdv
      (autoExprRel_inl_check (autoExprRel_unit (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rebExcessW ℓ w Pt)) trivial)
      (autoExprRel_fst (autoExprRel_snd hTr)) le_rfl le_rfl
  refine autoExprRel_pair (Pa := PostTrue) (wa := 0) (wb := 0) hE
    (autoExprRel_pair (Pa := PostTrue) (wa := 0) (wb := 0) hC
      (autoExprRel_pair (Pa := PostTrue) (wa := 0) (wb := 0) ?_
        (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd hTr))) le_rfl)
      le_rfl)
    le_rfl
  intro ρ _ hSat _
  rcases ρ with _ | ⟨r, _ | ⟨ent, _ | ⟨⟨tr, qB, j'⟩, ρ0⟩⟩⟩; cases ρ0
  have hr := hSat.1.2
  have hst := hSat.2.2.1.1.2.2.1
  refine ⟨by cases qB <;> simp [pSet, trE_st, exprUnInl, Expr.v0, Expr.v2, exprFitsW, Expr.eval],
    ?_, trivial, by cases qB <;> simp [pSet, trE_st, exprUnInl, Expr.v0, Expr.v2, exprWork]⟩
  cases qB
  · exact ⟨⟨hr.1.trans (le_max_left _ _), hr.2.trans (le_max_left _ _)⟩,
      ⟨hst.2.1.trans (le_max_right _ _), hst.2.2.trans (le_max_right _ _)⟩⟩
  · exact ⟨⟨hst.1.1.trans (le_max_right _ _), hst.1.2.trans (le_max_right _ _)⟩,
      ⟨hr.1.trans (le_max_left _ _), hr.2.trans (le_max_left _ _)⟩⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem rebExpr_cap_work
    (ρ : Env [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt]) :
    exprWork (fun o _ => rebOpCap ℓ o) (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure) ρ ≤
      dlRebC ℓ := by
  rcases ρ with _ | ⟨r, _ | ⟨ent, _ | ⟨⟨tr, qB, j⟩, ρ0⟩⟩⟩; cases ρ0
  let opC : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ := fun o _ => rebOpCap ℓ o
  let env : Env [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] :=
    .cons r (.cons ent (.cons (tr, qB, j) .nil))
  have hAdv : exprWork opC (pureifyExpr (rebAdvE ℓ Pt MP) rebAdvE_pure) env ≤
      1600 * (ℓ / 16 + 9000) := by
    simp only [opC, env, b64Take48ToB32E, trE_e, trE_c, pureifyExpr, exprUnInl, Expr.v0, Expr.v1,
      Expr.v2, exprWork, rebOpCap, Expr.eval, Env.get]
    cases tr.2.1 with
    | inl _ => simp only [Sum.elim_inl]; omega
    | inr c =>
      simp only [Sum.elim_inr]
      cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
  have hEN : exprWork opC (pureifyExpr (rebENextE ℓ Pt MP) rebENextE_pure) env ≤ 1600 * 400 := by
    simp only [opC, env, trE_e, pureifyExpr, exprUnInl, Expr.v2, exprWork, rebOpCap]
    omega
  have hPset : exprWork opC
      (pureifyExpr (pSet (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (trE_st (.fst .v2)) (.fst (.snd .v2)) (.snd .v0))
        (by simp [pSet, trE_st, Expr.v0, Expr.v2, ExprOps])) env = 0 := by
    cases qB <;> simp [opC, env, pSet, trE_st, pureifyExpr, exprUnInl, Expr.v0, Expr.v2, exprWork]
  change exprWork opC
      (.ite (pureifyExpr (rebAdvE ℓ Pt MP) rebAdvE_pure)
        (pureifyExpr (rebENextE ℓ Pt MP) rebENextE_pure) (.fst (.fst (.var (.succ (.succ .zero))))))
      env + (exprWork opC
      (.ite (pureifyExpr (rebAdvE ℓ Pt MP) rebAdvE_pure) (.inl .unit)
        (.fst (.snd (.fst (.var (.succ (.succ .zero))))))) env +
      ((exprWork opC
        (pureifyExpr (pSet (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (trE_st (.fst .v2)) (.fst (.snd .v2)) (.snd .v0))
          (by simp [pSet, trE_st, Expr.v0, Expr.v2, ExprOps])) env + 0))) ≤ dlRebC ℓ
  rw [hPset]
  dsimp only [exprWork, dlRebC]
  omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem rebExpr_workOps :
    Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => True)
      (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure) := by
  simp [b64Take48ToB32E, trE_st, trE_e, trE_c, pSet, pureifyExpr, exprUnInl, Expr.v0, Expr.v1,
    Expr.v2, Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps]

/-- Minimal-frame tracker rebuild. -/
theorem reb_min_keok (k : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1
          (envHd (envTl (envTl ρ))).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd (envTl ρ)))
      (let newV1 := Expr.snd .v0
       let mEp2 := Expr.fst (.fst .v1)
       let mSuf2 := b64Take48ToB32E EMB (.snd (.fst .v1))
       let tr2 := Expr.fst .v2
       let q2 := Expr.fst (.snd .v2)
       let e2 := trE_e tr2
       let c2 := trE_c tr2
       let v1Pair' := pSet (trE_st tr2) q2 newV1
       let rest2 := Expr.snd (.snd (.snd tr2))
       let eNext := (EMB).pureE .u64Add (.pair e2 ((EMB).pureE (.u64Lit 1#64) .unit))
       let isNoneNext := Expr.and
         ((EMB).pureE .u64Eq (.pair mEp2 eNext))
         ((EMB).pureE (.bytesEq 32 32) (.pair mSuf2 ((EMB).pureE (.bytesLit 32 [0#8]) .unit)))
       let isBoth := Expr.caseSum c2 (.bool false) (.caseSum .v0 (.bool false) (.bool true))
       let advance := Expr.and isNoneNext isBoth
       (.pair (.ite advance eNext e2)
         (.pair (.ite advance (.inl .unit) c2) (.pair v1Pair' rest2)) :
         AE [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt] (kemTrackT ℓ Pt)))
      (fun _ _ => True) (dlRebC ℓ) := by
  have _ : Nonempty (Decidable ((0 : Pt) = (0 : Pt))) := ⟨inferInstance⟩
  have _ := hPt
  have hSatR : ∀ r : (recvSomeT ℓ Pt).denote,
      Sat (aEnc ℓ Pt) (recvSomeT ℓ Pt)
        (((1, 64), (1, 256)), ((r.2.length + 31) / 32, (aEnc ℓ Pt (.bytes 32) r.2).length)) r := by
    rintro ⟨o, bs⟩
    refine ⟨?_, ⟨le_rfl, le_rfl⟩⟩
    cases o with
    | none => trivial
    | some p =>
      exact ⟨⟨le_rfl, by change (BitCodec.encode p.1).length ≤ 64; rw [encode_bv_length]⟩,
        ⟨le_rfl, by change (BitCodec.encode p.2).length ≤ 256; rw [encode_bv_length]⟩⟩
  have hAuto : ∀ ρ : Env [recvSomeT ℓ Pt, kemSentEntryT ℓ Pt, stepT ℓ Pt],
      (Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1
          (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd
            (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl
              (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl ρ))).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k)
          (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd
            (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl ρ))) →
      EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure) ρ ∧
        exprWork (rebExcessW ℓ w Pt) (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure) ρ ≤ 0 := by
    intro ρ hρ hF
    rcases ρ with _ | ⟨r, _ | ⟨ent, _ | ⟨⟨tr, qB, j⟩, ρ0⟩⟩⟩; cases ρ0
    have hA := reb_auto (MP := MP) hWin hℓ ((r.2.length + 31) / 32)
      (aEnc ℓ Pt (.bytes 32) r.2).length j
      (absValOfShp (enc := aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1).2.2.2
    have hR := hA _ hF ⟨sat_absValOfShp_of_natRange w _ _ _ (hSatR r),
      sat_absValOfShp_of_natRange w _ _ _ hρ.2,
      sat_absValOfShp_of_natRange w (stepT ℓ Pt) ((kindSessHShp (Pt := Pt) ℓ k).1, ((), j))
        (tr, qB, j) ⟨hρ.1, trivial, le_rfl⟩, trivial⟩ trivial
    exact ⟨hR.1, hR.2.2.2⟩
  refine KEOK.pure (rebExpr ℓ Pt MP) rebExpr_pure (fun ρ hρ hF => (hAuto ρ hρ hF).1)
    (fun _ _ _ => trivial) (fun ρ hρ hF => ?_)
  have h0 := (hAuto ρ hρ hF).2
  have hAdd := exprWork_le_add (P := fun _ => True)
    (f := rkPureOpW ℓ Pt w) (f₁ := rebExcessW ℓ w Pt) (f₂ := fun o _ => rebOpCap ℓ o)
    (fun o x _ => by dsimp only [rebExcessW]; omega)
    (pureifyExpr (rebExpr ℓ Pt MP) rebExpr_pure) (rebExpr_workOps (MP := MP)) ρ
  have hCap := rebExpr_cap_work (MP := MP) ρ
  omega

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK
