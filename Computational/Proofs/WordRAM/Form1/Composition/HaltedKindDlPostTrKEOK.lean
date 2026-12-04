/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `SpqrQryOK`, `kemOnDeliverPostAtomicE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
-- proof-setup: allow-public-import (`SpqrQryOK`, `bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK -- proof-setup: allow-public-import (`stepT`, `entShpK` in exported statements; `dlRebC` in exposed `dlPostB`)
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi

/-!
# Deliver-arm kem-fail tracker update (`HaltedKindDlPostTrKEOK`, #67 Dl)

Untrusted, proofs only. `kemOnDeliverPost_keok`: the `kemOnDeliverPostAtomicE` leaf of
`haltedDrDlArmC` (one tabled `spqrBraidRecv` plus op-free / pure glue) is `KEOK` at budget
`Bin + dlPostB ℓ q (BqBraid (dlBraidW ℓ))`, from the tracker shape `(kindSessHShp ℓ k).1`.

Structure: the case split on `(rrOpt, jOpt)` is structural (`KEOK.struct`); inside
`stepKemFailDeliverE` the `listNthOptB` lookup (op-free, zero work), the braid argument and the
tracker rebuild are pure leaves proved on minimal frames and transported with `KEOK.renExpr`; the
braid query is `KEOK.spqrTabledD` with the query length bound `dlBraidRecv_toQ_len`, and the
`.snd (.snd _)` scrutinee uses `KEOK.snd`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty Var atomicSig atomicE2EOps atomicPureOps B U64 BV256
  AtomicSpqrKemOp recvResultT)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindSessHShp
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq KEOK.renExpr
  KEOK.caseSum)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct KEOK.mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlBraidKEOK (dlBraidRecv_toQ_len
  KEOK.spqrTabledD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (shpOf sat_shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK (keok_pure_aExpr_dyn
  foldrX_le_of_mem)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT kemSentEntryT
  e2eEmbed listNthOptB trE_sentB trE_st trE_e trE_c pGet pSet b64Take48ToB32E
  stepKemFailDeliverE kemOnDeliverPostE)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK (dlRebC stepT recvSomeT
  entShpK reb_min_keok)

/-! ## Budget constants -/

/-- Braid query width parameter: `86 + bLen st + bLen suf ≤ dlBraidW ℓ + 2 ^ 21` for the
tracker's `B 32` state (`≤ 18ℓ + 2^21` bits) and the `b64Take48` suffix (`≤ 9·96 + 1` bits). -/
@[expose] def dlBraidW (ℓ : ℕ) : ℕ := 18 * ℓ + 951

/-- Static work of the braid argument (`b64Take48ToB32E` on the entry suffix; the
`spqrAssembleMsg` I/O scales with the suffix length `≤ 2ℓ + 233016` bytes). -/
@[expose] def dlArgC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)

/-- Total budget of `kemOnDeliverPostAtomicE` beyond its input (`q`-coefficient `0`: the
`listNthOptB` lookup is op-free). -/
@[expose] def dlPostB (ℓ q Bq : ℕ) : ℕ := dlArgC ℓ + Bq + dlRebC ℓ + 0 * q

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem foldr_snd_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ y acc, (g y acc).2 = some y ∨ (g y acc).2 = acc.2) (z : β × Option α) :
    ∀ (l : List α) (v : α), (l.foldr g z).2 = some v → v ∈ l ∨ z.2 = some v
  | [], v, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h
        rcases foldr_snd_mem g hg z l v h with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem a h2)
        · exact Or.inr h2

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem foldr_one_add_zero {α : Type} :
    ∀ l : List α, l.foldr (fun _ acc => 1 + acc) 0 = l.length
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, foldr_one_add_zero l, List.length_cons]; omega

omit [DecidableEq Pt] [Zero Pt] in
/-- Minimal-frame `listNthOptB` lookup: op-free, zero work; any hit is a `sentB` member. -/
theorem nth_min_keok (k q : ℕ)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd ρ).1)
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _)
      (fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x) 0 := by
  have hFle : ∀ m, m ≤ q + k + 2 ^ 33 → Fits w m := fun m hm => by
    unfold Fits at hFq ⊢; omega
  have h0 : ExprOps (fun _ => False)
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _) := by
    simp [listNthOptB, trE_sentB, ExprOps, Expr.v0, Expr.v1, Expr.v2]
  have hpure : ExprOps IsPureE2EOp
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _) :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ h0
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun ρ hp _ => ?_) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    rcases ρ with _ | ⟨⟨tr, qB, j⟩, ρ0⟩
    have hq' : Fits w q := hFle q (by omega)
    have h0' : Fits w 0 := hFle 0 (by omega)
    have h1' : Fits w 1 := hFle 1 (by omega)
    simp only [listNthOptB, trE_sentB, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
      foldr_one_add_zero, true_and, and_true, hq', h0', h1']
    refine ⟨fun j' x _ => hFle _ ?_, fun _ _ _ => ?_⟩
    · have := List.length_take_le q tr.2.2.2.1
      simp only [List.length_drop]; omega
    · split <;> trivial
  · intro x hx
    rcases ρ with _ | ⟨⟨tr, qB, j⟩, ρ0⟩
    simp only [listNthOptB, trE_sentB, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at hx
    rcases foldr_snd_mem _ (fun y acc => by dsimp only; split <;> simp) _ _ x hx with h | h
    · exact hp.2.2.2.1.2 x (List.mem_of_mem_take h)
    · simp at h
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprWork_eq_zero_of_noOps
      _ _ ρ (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprOps_noOps_pureifyExpr
        _ hpure h0)]

omit [DecidableEq Pt] [Zero Pt] in
/-- Minimal-frame braid argument. -/
theorem arg_min_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl ρ)).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd ρ))
      (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.pair (.fst (.fst .v0)) (b64Take48ToB32E EMB (.snd (.fst .v0)))) :
        AE [kemSentEntryT ℓ Pt, stepT ℓ Pt] (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv))
      (fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865) (dlArgC ℓ) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hF : ∀ n, n < 2 ^ 64 → Fits w n := fun n hn =>
    Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hw64)
  have hFio : ∀ X, X ≤ 2 ^ 40 →
      Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (X + 1)) := by
    intro X hX
    refine hF _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw192)
      (Nat.succ_le_succ hX)) ?_)
    simp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]; norm_num
  have hb3 : _root_.ReductionDsl.bits 3 = 2 := by
    simp only [_root_.ReductionDsl.bits, Nat.log_eq_of_pow_le_of_lt_pow (b := 2) (m := 1) (n := 3) (by norm_num) (by norm_num)]
  have hpure : ExprOps IsPureE2EOp
      (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.pair (.fst (.fst .v0)) (b64Take48ToB32E EMB (.snd (.fst .v0)))) :
        AE [kemSentEntryT ℓ Pt, stepT ℓ Pt] (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv)) := by
    simp [pGet, trE_st, b64Take48ToB32E, ExprOps, Expr.v0, Expr.v1, IsPureE2EOp]
  refine KEOK.pure _ hpure (fun ρ hp _ => ?_) (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    rcases ρ with _ | ⟨⟨⟨ep, suf⟩, idx⟩, _ | ⟨⟨tr, qB, j⟩, ρ0⟩⟩
    obtain ⟨_, ⟨⟨_, hsuf⟩, _⟩⟩ := hp
    simp only [entShpK, kindUniformShp, Sat, envHd] at hsuf
    have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 64 suf
    have hlen : suf.length ≤ 2 * ℓ + 233016 := by omega
    have hA : (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 :=
      List.length_take_le _ _
    have hD : ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length ≤ 96 := by
      rw [List.length_drop]; omega
    have hlD := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 32
      ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)
    have hlA := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 32
      (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf))
    simp only [pGet, trE_st, b64Take48ToB32E, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get,
      true_and, and_true]
    refine ⟨by split <;> trivial, ⟨hF 3 (by norm_num), ⟨⟨?v1, ?f1⟩, ?v2, ?f2⟩, ?v3, ?f3⟩, ?v4, ?f4⟩
    case v1 =>
      show Fits w (BitCodec.encode (0#64 : BitVec 64)).length
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; exact hF _ (by norm_num)
    case v2 =>
      show Fits w (BitCodec.encode (0#32 : BitVec 32)).length
      rw [Computational.Proofs.MainSecurity.BitCodecProofs.encode_bitVec_length]; exact hF _ (by norm_num)
    case f1 => exact hFio _ (by show 1 + 1 ≤ 2 ^ 40; norm_num)
    case f2 => exact hFio _ (by show 1 + 1 ≤ 2 ^ 40; norm_num)
    case v3 =>
      show Fits w (aEnc ℓ Pt (.bytes 32) (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf))).length
      exact hF _ (by omega)
    case v4 =>
      show Fits w (aEnc ℓ Pt (.bytes 32)
        ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)).length
      exact hF _ (by omega)
    case f3 =>
      refine hFio _ ?_
      show 1 + 1 + (1 + 1 + ((suf.length + 31) / 32 + 1)) +
        (((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1) ≤ 2 ^ 40
      omega
    case f4 =>
      refine hFio _ ?_
      show 1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
          (((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1) +
        ((((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length + 31) / 32 + 1)
          ≤ 2 ^ 40
      rw [hb3]; omega
  · rcases ρ with _ | ⟨⟨⟨ep, suf⟩, idx⟩, _ | ⟨⟨tr, qB, j⟩, ρ0⟩⟩
    obtain ⟨htr, _⟩ := hp
    simp only [kindSessHShp, kindUniformShp, Sat, envHd, envTl] at htr
    have hlD := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 32
      ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)
    have hA : (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 :=
      List.length_take_le _ _
    have hD : ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length ≤ 96 := by
      rw [List.length_drop]; omega
    refine ⟨?_, ?_⟩
    · show bLen ℓ Pt (if qB = true then tr.2.2.1.2 else tr.2.2.1.1) ≤ 18 * ℓ + 2 ^ 21
      split
      · exact htr.2.2.1.2.2
      · exact htr.2.2.1.1.2
    · show (aEnc ℓ Pt (.bytes 32)
        ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)).length ≤ 865
      omega
  · rcases ρ with _ | ⟨⟨⟨ep, suf⟩, idx⟩, _ | ⟨⟨tr, qB, j⟩, ρ0⟩⟩
    obtain ⟨_, ⟨⟨_, hsuf⟩, _⟩⟩ := hp
    simp only [entShpK, kindUniformShp, Sat, envHd] at hsuf
    have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_bytes_length ℓ Pt 64 suf
    have hlen : suf.length ≤ 2 * ℓ + 233016 := by omega
    have hA : (_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 :=
      List.length_take_le _ _
    have hD : ((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length ≤ 96 := by
      rw [List.length_drop]; omega
    simp only [pGet, trE_st, b64Take48ToB32E, Expr.v0, Expr.v1]
    dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
      exprWork]
    have hr1 : rkPureOpW ℓ Pt w (.u64Lit 0#64) () = 1600 * 2 + 1600 * (1 + 1) := rfl
    have hr2 : rkPureOpW ℓ Pt w (.u32Lit 0#32) () = 1600 * 1 + 1600 * (1 + 1) := rfl
    have hr3 : rkPureOpW ℓ Pt w .spqrAssembleMsg (0#64, 0#32, suf) =
        1600 * 6 + 1600 * (1 + 1 + (1 + 1 + ((suf.length + 31) / 32 + 1)) +
          (((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length
            + 31) / 32 + 1)) := rfl
    have hr4 : rkPureOpW ℓ Pt w (.bytesDrop 32)
        (3, _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)) =
        1600 * 33 + 1600 * (1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
          (((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length
            + 31) / 32 + 1) +
          ((((_root_.ReductionDsl.AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length
            + 31) / 32 + 1)) := rfl
    simp only [Expr.eval, Env.get, Nat.zero_add, Nat.add_zero, max_self]
    have he1 : _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.u64Lit 0#64) () = 0#64 := rfl
    have he2 : _root_.ReductionDsl.AtomicPureOp.eval ℓ Pt (.u32Lit 0#32) () = 0#32 := rfl
    rw [he1, he2, hr1, hr2, hr3, hr4, hb3]
    unfold dlArgC
    omega

/-! ## Prefix weakenings -/

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk1 {a : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a] u → Var (a :: Δ) u
  | _, .zero => .zero
  | _, .succ v => nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk2 {a b : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a, b] u → Var (a :: b :: Δ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ v) => nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk3 {a b c : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a, b, c] u → Var (a :: b :: c :: Δ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ .zero) => .succ (.succ .zero)
  | _, .succ (.succ (.succ v)) => nomatch v

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk1 {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a] → Prop} {e : AE [a] t} {Q0 : Env [a] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B)
    {P' : Env (a :: Δ) → Prop} {Q' : Env (a :: Δ) → t.denote → Prop}
    (hP : ∀ x ρ, P' (.cons x ρ) → P0 (.cons x .nil))
    (hQ : ∀ x ρ y, Q0 (.cons x .nil) y → Q' (.cons x ρ) y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk1 v) e) Q' B :=
  KEOK.renExpr (fun v => wk1 v) h fun ρ' hp' hρ' => by
    match ρ', hp', hρ' with
    | .cons x ρ, hp', hρ' =>
      refine ⟨.cons x .nil, hP x ρ hp', ⟨hρ'.1, trivial⟩, ?_, hQ x ρ⟩
      intro u v
      cases v with
      | zero => rfl
      | succ v => exact nomatch v

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk2 {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b] → Prop} {e : AE [a, b] t} {Q0 : Env [a, b] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B)
    {P' : Env (a :: b :: Δ) → Prop} {Q' : Env (a :: b :: Δ) → t.denote → Prop}
    (hP : ∀ x y ρ, P' (.cons x (.cons y ρ)) → P0 (.cons x (.cons y .nil)))
    (hQ : ∀ x y ρ z, Q0 (.cons x (.cons y .nil)) z → Q' (.cons x (.cons y ρ)) z) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk2 v) e) Q' B :=
  KEOK.renExpr (fun v => wk2 v) h fun ρ' hp' hρ' => by
    match ρ', hp', hρ' with
    | .cons x (.cons y ρ), hp', hρ' =>
      refine ⟨.cons x (.cons y .nil), hP x y ρ hp', ⟨hρ'.1, hρ'.2.1, trivial⟩, ?_, hQ x y ρ⟩
      intro u v
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => exact nomatch v

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk3 {Δ : List (Ty (atomicSig ℓ Pt))} {a b c t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b, c] → Prop} {e : AE [a, b, c] t} {Q0 : Env [a, b, c] → t.denote → Prop}
    {B : ℕ} (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B)
    {P' : Env (a :: b :: c :: Δ) → Prop} {Q' : Env (a :: b :: c :: Δ) → t.denote → Prop}
    (hP : ∀ x y z ρ, P' (.cons x (.cons y (.cons z ρ))) → P0 (.cons x (.cons y (.cons z .nil))))
    (hQ : ∀ x y z ρ r, Q0 (.cons x (.cons y (.cons z .nil))) r →
      Q' (.cons x (.cons y (.cons z ρ))) r) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk3 v) e) Q' B :=
  KEOK.renExpr (fun v => wk3 v) h fun ρ' hp' hρ' => by
    match ρ', hp', hρ' with
    | .cons x (.cons y (.cons z ρ)), hp', hρ' =>
      refine ⟨.cons x (.cons y (.cons z .nil)), hP x y z ρ hp',
        ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, trivial⟩, ?_, hQ x y z ρ⟩
      intro u v
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => exact nomatch v

/-! ## Post-tracker leaf -/

/-- **`kemOnDeliverPostAtomicE` is `KEOK`** within `Bin + dlPostB ℓ q Bq`, given the braid-receive
query premise at width `dlBraidW ℓ + 2^21`. Argument order after `hQry` matches `DlPostOK`
(minus the unused `k + 1 ≤ 2^144`). -/
theorem kemOnDeliverPost_keok (Bq : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq)
    (k q : ℕ) (hcap : cap ≤ 2 ^ 17) (hFq : Fits w (q + k + 2 ^ 33))
    (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (qBE : AE Γ .bool) (jOptE : AE Γ (.opt .nat))
    (rrOptE : AE Γ (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : AE Γ (kemTrackT ℓ Pt)) (Bin : ℕ)
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair qBE (.pair jOptE (.pair rrOptE trE)))
      (fun _ x => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.2.2.2) Bin) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q qBE jOptE rrOptE trE)
      (fun _ _ => True) (Bin + dlPostB ℓ q Bq) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KEOK.letE hin ?_
  -- rrOpt
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_)
    (by omega)
  -- accept / reject
  refine KEOK.mono (KEOK.caseSum (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_)
    (by omega)
  -- jOpt
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_)
    (by omega)
  -- stepKemFailDeliverE
  unfold stepKemFailDeliverE
  dsimp only
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := dlPostB ℓ q Bq)
    (a := stepT ℓ Pt)
    (Qa := fun _ (x : (stepT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.1)
    (KEOK.struct _ rfl fun ρ h => ?_) ?_) (by omega)
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩ => exact h
  -- listNthOptB
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq)
    (keok_wk1 (nth_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
      (Q_dom := Q_dom) k q hFq)
      (Q' := fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x)
      (fun _ _ h => h.2) (fun _ _ _ h => h))
    (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  -- braid receive
  have : Inhabited Pt := ⟨0⟩
  refine KEOK.mono (KEOK.caseOpt (Be := dlArgC ℓ + Bq) (Bbody := dlRebC ℓ)
    (KEOK.snd (KEOK.snd (KEOK.spqrTabledD hWin hℓ (by omega) .spqrBraidRecv hQry _
      (Q := fun _ _ => True)
      (keok_wk2 (arg_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
        (Q_dom := Q_dom) k hℓ)
        (Q' := fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865)
        (fun _ _ _ h => ⟨h.1.2, h.2 _ rfl⟩) (fun _ _ _ _ h => h))
      (fun _ x _ hx => by
        have h1 := dlBraidRecv_toQ_len S ℓ w Pt MP hWin x
        have h2 := hx.1
        have h3 := hx.2
        unfold dlBraidW
        omega)
      (fun _ _ _ _ _ _ => trivial))))
    (KEOK.struct _ rfl fun _ _ => trivial)
    (keok_wk3 (reb_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
      (Q_dom := Q_dom) k hPt hℓ)
      (fun _ _ _ _ h => ⟨h.1.1.2, h.1.2 _ rfl⟩) (fun _ _ _ _ _ h => h)))
    (by unfold dlPostB; omega)

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK
