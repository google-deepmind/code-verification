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
-- proof-setup: allow-public-import (`stepT`, `entShpK` in exported statements; `dlRebC` in exposed `dlPostB`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Deliver-arm kem-fail tracker update (`HaltedKindDlPostTrKEOK`, #67 Dl)

Untrusted, proofs only. `kemOnDeliverPost_keok`: `kemOnDeliverPostAtomicE` is `KEOK` at budget
`Bin + dlPostB ℓ q (BqBraid (dlBraidW ℓ))` from the tracker shape `(kindSessHShp ℓ k).1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp Env Expr Ty Var atomicE2EOps atomicSig
  recvResultT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (rkPureOpW_le_1600)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindSessHShp
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.caseSum KEOK.renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (bits_le_of_le_pow fits_of_lt64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Spqr (KEOK.spqrTabledD PureBnd
  dlBraidRecv_toQ_len)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (b64Take48ToB32E e2eEmbed
  kemOnDeliverPostE kemSentEntryT kemTrackT listNthOptB pGet stepKemFailDeliverE trE_sentB trE_st)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostRebKEOK (dlRebC entShpK
  reb_min_keok stepT)

/-- Braid query width parameter for `kemOnDeliverPostAtomicE`. -/
@[expose] def dlBraidW (ℓ : ℕ) : ℕ := 18 * ℓ + 951

/-- Static work of the braid argument (`b64Take48ToB32E` on the entry suffix). -/
@[expose] def dlArgC (ℓ : ℕ) : ℕ := 1600 * (2 * ℓ + 2 ^ 18)

/-- Total budget of `kemOnDeliverPostAtomicE` beyond its input. -/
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
  | [], _, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h
        exact (foldr_snd_mem g hg z l v h).imp (List.mem_cons_of_mem a) id

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem foldr_one_add_zero {α : Type} :
    ∀ l : List α, l.foldr (fun _ acc => 1 + acc) 0 = l.length
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, foldr_one_add_zero l, List.length_cons]; omega

omit [DecidableEq Pt] [Zero Pt] in
private theorem nth_min_keok (k q : ℕ) (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd ρ).1)
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _)
      (fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x) 0 := by
  have hFle : ∀ m, m ≤ q + k + 2 ^ 33 → Fits w m := fun m hm => lt_of_le_of_lt hm hFq
  have h0 : ExprOps (fun _ => False)
      (listNthOptB q (trE_sentB (.fst .v0)) (.snd (.snd .v0)) : AE [stepT ℓ Pt] _) := by
    simp [listNthOptB, trE_sentB, ExprOps, Expr.v0, Expr.v1, Expr.v2]
  have hpure : ExprOps IsPureE2EOp _ := ExprOps.mono (fun _ hf => hf.elim) _ h0
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun ρ hp _ => ?_) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]; rcases ρ with _ | ⟨⟨tr, _, _⟩, _⟩
    simp only [listNthOptB, trE_sentB, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
      foldr_one_add_zero, true_and, and_true, hFle q (by omega), hFle 0 (by omega), hFle 1 (by omega)]
    refine ⟨fun _ _ _ => hFle _ (by have := List.length_take_le q tr.2.2.2.1; simp only [List.length_drop]; omega),
      fun _ _ _ => by split <;> trivial⟩
  · intro x hx; rcases ρ with _ | ⟨⟨tr, _, _⟩, _⟩
    simp only [listNthOptB, trE_sentB, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at hx
    rcases foldr_snd_mem _ (fun _ _ => by dsimp only; split <;> simp) _ _ x hx with h | h
    · exact hp.2.2.2.1.2 x (List.mem_of_mem_take h)
    · cases h
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]

omit [DecidableEq Pt] [Zero Pt] in
private theorem arg_min_keok (k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := [kemSentEntryT ℓ Pt, stepT ℓ Pt])
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl ρ)).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd ρ))
      (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.pair (.fst (.fst .v0)) (b64Take48ToB32E EMB (.snd (.fst .v0)))) :
        AE [kemSentEntryT ℓ Pt, stepT ℓ Pt] (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv))
      (fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865) (dlArgC ℓ) := by
  have hA : ∀ suf : List (BitVec 8),
      (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length ≤ 96 :=
    fun _ => List.length_take_le _ _
  have hD : ∀ suf : List (BitVec 8),
      ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length ≤ 96 :=
    fun suf => by rw [List.length_drop]; have := hA suf; omega
  have hb3 : _root_.ReductionDsl.bits 3 ≤ 3 := bits_le_of_le_pow (k := 2) (by norm_num)
  have hpb : PureBnd ℓ w Pt MP
      (.pair (pGet (trE_st (.fst .v1)) (.fst (.snd .v1)))
        (.pair (.fst (.fst .v0)) (b64Take48ToB32E EMB (.snd (.fst .v0)))) :
        AE [kemSentEntryT ℓ Pt, stepT ℓ Pt] (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv))
      (fun ρ => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 (envHd (envTl ρ)).1 ∧
        Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) (envHd ρ)) (dlArgC ℓ) := by
    dsimp only [b64Take48ToB32E]
    refine (PureBnd.pair (PureBnd.ofStatic hWin _ rfl) (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
      (PureBnd.atomicOp hWin (Bo := 1600 * 60) (.bytesDrop 32) _
        (PureBnd.pair (PureBnd.ofStatic hWin _ rfl)
          (PureBnd.atomicOp hWin (Bo := 1600 * (2 * ℓ + 250000)) .spqrAssembleMsg _
            (PureBnd.ofStatic hWin _ rfl)
            (fun ρ _ => fits_of_lt64 hWin (by
              rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
              have := hA suf
              change (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf))).length < 2 ^ 64
              rw [aEnc_bytes_length]; omega))
            (fun ρ h => by
              rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
              have hl := aEnc_bytes_length ℓ Pt 64 suf
              have hs : 9 * suf.length + 1 ≤ 18 * ℓ + 2 ^ 21 := hl ▸ h.2.1.2.2
              have ha := hA suf
              change 1 + 1 + (1 + 1 + ((suf.length + 31) / 32 + 1)) +
                (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1) ≤ 2 ^ 40
              omega)
            (fun ρ h => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
              rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
              have hl := aEnc_bytes_length ℓ Pt 64 suf
              have hs : 9 * suf.length + 1 ≤ 18 * ℓ + 2 ^ 21 := hl ▸ h.2.1.2.2
              have ha := hA suf
              change 1600 * 6 + 1600 * (1 + 1 + (1 + 1 + ((suf.length + 31) / 32 + 1)) +
                (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1)) ≤ _
              omega))))
        (fun ρ _ => fits_of_lt64 hWin (by
          rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
          have := hD suf
          change (aEnc ℓ Pt (.bytes 32) ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)).length < 2 ^ 64
          rw [aEnc_bytes_length]; omega))
        (fun ρ _ => by
          rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
          have ha := hA suf; have hd := hD suf
          change 1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
            (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1) +
            ((((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length + 31) / 32 + 1)
            ≤ 2 ^ 40
          omega)
        (fun ρ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
          rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _⟩
          have ha := hA suf; have hd := hD suf
          change 1600 * 33 + 1600 * (1 + (_root_.ReductionDsl.bits 3 / 256 + 1) +
            (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).length + 31) / 32 + 1) +
            ((((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3).length + 31) / 32 + 1))
            ≤ _
          omega))))).mono (by unfold dlArgC; omega)
  exact hpb.toKEOK_post
    (Q := fun _ (x : (AtomicSpqrKemOp.dom ℓ Pt .spqrBraidRecv).denote) =>
      bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865) fun ρ h => by
    rcases ρ with _ | ⟨⟨⟨_, suf⟩, _⟩, _ | ⟨⟨tr, qB, _⟩, _⟩⟩
    refine ⟨?_, ?_⟩
    · dsimp only [pGet, trE_st, Expr.eval, Expr.v0, Expr.v1, Env.get, envHd, envTl]
      cases qB
      · exact h.1.2.2.1.1.2
      · exact h.1.2.2.1.2.2
    · dsimp only [b64Take48ToB32E, e2eEmbed, Expr.eval, Expr.v0, Expr.v1, Env.get, atomicE2EOps,
        _root_.ReductionDsl.atomicAdapterOps, _root_.ReductionDsl.Ops.sum, Sum.elim,
        _root_.ReductionDsl.atomicPureOps]
      change (aEnc ℓ Pt (.bytes 32) ((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg (0#64, 0#32, suf)).drop 3)).length ≤ 865
      rw [aEnc_bytes_length]; have := hD suf; omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk1 {a : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a] u → Var (a :: Δ) u
  | _, .zero => .zero | _, .succ v => nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk2 {a b : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a, b] u → Var (a :: b :: Δ) u
  | _, .zero => .zero | _, .succ .zero => .succ .zero | _, .succ (.succ v) => nomatch v

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private def wk3 {a b c : Ty (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u}, Var [a, b, c] u → Var (a :: b :: c :: Δ) u
  | _, .zero => .zero | _, .succ .zero => .succ .zero | _, .succ (.succ .zero) => .succ (.succ .zero)
  | _, .succ (.succ (.succ v)) => nomatch v

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk1 {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a] → Prop} {e : AE [a] t} {Q0 : Env [a] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: Δ) → Prop}
    {Q' : Env (a :: Δ) → t.denote → Prop} (hP : ∀ x ρ, P' (.cons x ρ) → P0 (.cons x .nil))
    (hQ : ∀ x ρ y, Q0 (.cons x .nil) y → Q' (.cons x ρ) y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk1 v) e) Q' B :=
  KEOK.renExpr (fun v => wk1 v) h fun (.cons x ρ) hp' hρ' =>
    ⟨.cons x .nil, hP x ρ hp', ⟨hρ'.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => exact nomatch v), hQ x ρ⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk2 {Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b] → Prop} {e : AE [a, b] t} {Q0 : Env [a, b] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: b :: Δ) → Prop}
    {Q' : Env (a :: b :: Δ) → t.denote → Prop}
    (hP : ∀ x y ρ, P' (.cons x (.cons y ρ)) → P0 (.cons x (.cons y .nil)))
    (hQ : ∀ x y ρ z, Q0 (.cons x (.cons y .nil)) z → Q' (.cons x (.cons y ρ)) z) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk2 v) e) Q' B :=
  KEOK.renExpr (fun v => wk2 v) h fun (.cons x (.cons y ρ)) hp' hρ' =>
    ⟨.cons x (.cons y .nil), hP x y ρ hp', ⟨hρ'.1, hρ'.2.1, trivial⟩,
      (fun _ v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => exact nomatch v),
      hQ x y ρ⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_wk3 {Δ : List (Ty (atomicSig ℓ Pt))} {a b c t : Ty (atomicSig ℓ Pt)}
    {P0 : Env [a, b, c] → Prop} {e : AE [a, b, c] t} {Q0 : Env [a, b, c] → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P0 e Q0 B) {P' : Env (a :: b :: c :: Δ) → Prop}
    {Q' : Env (a :: b :: c :: Δ) → t.denote → Prop}
    (hP : ∀ x y z ρ, P' (.cons x (.cons y (.cons z ρ))) → P0 (.cons x (.cons y (.cons z .nil))))
    (hQ : ∀ x y z ρ r, Q0 (.cons x (.cons y (.cons z .nil))) r → Q' (.cons x (.cons y (.cons z ρ))) r) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr (fun v => wk3 v) e) Q' B :=
  KEOK.renExpr (fun v => wk3 v) h fun (.cons x (.cons y (.cons z ρ))) hp' hρ' =>
    ⟨.cons x (.cons y (.cons z .nil)), hP x y z ρ hp', ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, trivial⟩,
      (fun _ v => by
        cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with | zero => rfl | succ v => exact nomatch v),
      hQ x y z ρ⟩

/-- **`kemOnDeliverPostAtomicE` is `KEOK`** within `Bin + dlPostB ℓ q Bq`. -/
theorem kemOnDeliverPost_keok (Bq : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq)
    (k q : ℕ) (hcap : cap ≤ 2 ^ 17) (hFq : Fits w (q + k + 2 ^ 33))
    (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (qBE : AE Γ .bool) (jOptE : AE Γ (.opt .nat))
    (rrOptE : AE Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : AE Γ (kemTrackT ℓ Pt)) (Bin : ℕ)
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair qBE (.pair jOptE (.pair rrOptE trE)))
      (fun _ x => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.2.2.2) Bin) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q qBE jOptE rrOptE trE)
      (fun _ _ => True) (Bin + dlPostB ℓ q Bq) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KEOK.letE hin ?_
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  refine KEOK.mono (KEOK.caseSum (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq) (Qe := fun _ _ => True)
    (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  unfold stepKemFailDeliverE; dsimp only
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := dlPostB ℓ q Bq) (a := stepT ℓ Pt)
    (Qa := fun _ (x : (stepT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kindSessHShp (Pt := Pt) ℓ k).1 x.1)
    (KEOK.struct _ rfl fun (.cons _ (.cons _ (.cons _ (.cons _ _)))) h => h.1.1.1.2) ?_) (by omega)
  refine KEOK.mono (KEOK.caseOpt (Be := 0) (Bbody := dlPostB ℓ q Bq)
    (keok_wk1 (nth_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k q hFq)
      (Q' := fun _ o => ∀ x, o = some x → Sat (aEnc ℓ Pt) (kemSentEntryT ℓ Pt) (entShpK ℓ Pt k) x)
      (fun _ _ h => h.2) (fun _ _ _ h => h))
    (KEOK.struct _ rfl fun _ _ => trivial) ?_) (by omega)
  have : Inhabited Pt := ⟨0⟩
  refine KEOK.mono (KEOK.caseOpt (Be := dlArgC ℓ + Bq) (Bbody := dlRebC ℓ)
    (KEOK.snd (KEOK.snd (KEOK.spqrTabledD hWin hℓ (by omega) .spqrBraidRecv hQry _ (Q := fun _ _ => True)
      (keok_wk2 (arg_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k hℓ)
        (Q' := fun _ x => bLen ℓ Pt x.1 ≤ 18 * ℓ + 2 ^ 21 ∧ bLen ℓ Pt x.2.2 ≤ 865)
        (fun _ _ _ h => ⟨h.1.2, h.2 _ rfl⟩) (fun _ _ _ _ h => h))
      (fun _ x _ hx => by have := dlBraidRecv_toQ_len S ℓ w Pt MP hWin x; unfold dlBraidW; omega)
      (fun _ _ _ _ _ _ => trivial))))
    (KEOK.struct _ rfl fun _ _ => trivial)
    (keok_wk3 (reb_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc) (Q_dom := Q_dom) k hPt hℓ)
      (fun _ _ _ _ h => ⟨h.1.1.2, h.1.2 _ rfl⟩) (fun _ _ _ _ _ h => h)))
    (by unfold dlPostB; omega)

end Leaves

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK
