/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred`, `hwPos`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`FinishSpkBodySemNF`, `FinishSpkBodyPost` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
-- proof-setup: allow-public-import (`KindReachSem`, `drvTy`, `sessHTy` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindReachSem signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExtra
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLiftRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody

/-!
# `finishStart_sem`: the outer `KESuppNF` walk of `finishStartSpkHaltedClampedE` (#66 P3a)

Untrusted, proofs only (`Computational/Proofs/`). Track B (semantic) half of the `hFin` hypothesis
of `AutoCompHaltedKindReachSem.kindHandleSemNF`.

* `finishStart_kindReachSem_le`: `HaltedKindFinishStartSem.finishStart_kindReachSem`
  generalised to a clamp `n' ≤ KindReach`'s `nInst` (the arm clamps with `bOn.q_total`) and stated
  directly on the body's `FinishSpkBodyPost`.
* `initV1_len` / `initKemTrack_v1`: every support point of the tracker initialiser has both V1
  states `≤ 2 ^ 17` bytes (from the `2 ^ 20` guard cap on `.spqrNegotiateInit` answers).
* `finishStart_sem_of_body`: the outer walk (`letE σH` → `liftLet1E` body → `caseOpt` guard /
  slot → clamped tracker snoc), with the lifted body's semantics (`FinishSpkBodySemNF`, proved by
  H-B's `finishSpkBody_sem`) as its only hypothesis besides the clamp premise `hbOn`.
* `finishStart_sem`: the `hFin` hypothesis of `kindHandleSemNF` (clamp premise
  `bOn.q_total ≤ min b.q_on b.q_total`), from `finishStart_sem_of_body` and
  `HaltedKindFinishStartBody.finishSpkBody_sem` at `epMax := qTot - m ≤ 2 ^ 144`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ty atomicE2EOps atomicSig keyIndRdec)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy drvBitE
  finishStartSpkHaltedClampedE initV1BraidStE2EE initKemTrackE2EE initKemFailSessionTrackE2EE
  snocAtomicE)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
  (FinishSpkBodyPost FinishSpkBodySemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem (kindReachSem_iff_M
  drvSem_mono mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (fsCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)

/-! ## 1. State-level post with a smaller clamp -/

section Clamp

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- **finishStart post, clamp `n' ≤ nInst`.** From `KindReachSem (m + 1) s` with `m < qTot`, the
body's driver post `FinishSpkBodyPost (qTot - m) n' s.1 d'` and a session list that is unchanged or
the `take (n' + 1)` snoc of a wire-free tracker with V1 bytes `≤ 2 ^ 17`, give
`KindReachSem m (d', ss')`, for every clamp `n'` below `KindReach`'s `nInst`. -/
theorem finishStart_kindReachSem_le {b : QueryBudget} {qStart qTot m n' : ℕ}
    (hn : n' ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hm : m < qTot)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPost S ℓ Pt (qTot - m) n' s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (n' + 1) (s.2 ++ [sh]) ∧
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) :
    KindReachSem S ℓ b qStart qTot m (d', ss') := by
  rw [kindReachSem_iff_M] at h ⊢
  obtain ⟨-, hD, hS⟩ := h
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine ⟨hm.le, ?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, hx⟩
    · exact drvSem_mono hk hD
    · refine ⟨(List.length_take_le _ _).trans (by omega),
        (List.length_take_le _ _).trans (by omega), ?_⟩
      intro y hy gs hgs
      rcases mem_take_snoc hy with hy | rfl
      · exact ⟨ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).1,
          ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).2⟩
      · exact hx gs hgs
  · rcases hs with rfl | ⟨sh, rfl, hv1, hw⟩
    · exact hS
    · refine ⟨(List.length_take_le _ _).trans (by omega), ?_⟩
      intro y hy
      rcases mem_take_snoc hy with hy | rfl
      · exact hS.2 y hy
      · exact ⟨hv1, fun e he => by rw [hw] at he; cases he⟩

end Clamp

/-! ## 2. The expression walk -/

section Walk

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
/-- Trivial post for any expression. -/
private theorem kET {hw : 0 < w}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **V1 state cap.** Every support point of `initV1BraidStE2EE` has `≤ 2 ^ 17` bytes: the
`.spqrNegotiateInit` answer's `B 32` payload is capped by its `2 ^ 20` guard; the fallback is `[]`. -/
theorem initV1_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (isAlice : Bool) (pqrKeyE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) isAlice pqrKeyE)
      (fun _ y => y.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE2EE
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun _ (o : (Ty.opt (Ty.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))).denote) => ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_ ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.snd
      (R := fun _ (o : (Ty.opt (Ty.opt (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32))).denote) => ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_
    refine HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrNegotiateInit)))) rfl _ (by trivial) (kET _) ?_
    intro ρ x _ _ y hy bs hbs
    have hsat := (hy rfl).2
    obtain ⟨y₁, y₂⟩ := y
    change y₂ = some (some bs) at hbs
    subst hbs
    exact v1_len_le_of_cap20 (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) bs hsat.2)
  · exact HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ' h => ?_
    cases ρ' with
    | cons o ρ =>
      cases o with
      | none => exact Nat.zero_le _
      | some bs => exact h.2 bs rfl

/-- **Tracker V1 caps.** Every support point of `initKemTrackE2EE` has both V1 states
`≤ 2 ^ 17` bytes. -/
theorem initKemTrack_v1 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (pqrKeyE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) pqrKeyE)
      (fun _ t => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17) := by
  unfold initKemTrackE2EE
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
    (Rb := fun _ (t : (Ty.prod _ (Ty.prod (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)) _)).denote) => t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17) (kET _) ?_
    fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
    (Rb := fun _ (t : (Ty.prod (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)) _).denote) => t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17) (kET _) ?_
    fun _ _ _ _ _ h => h
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (Ty.prod (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32)).denote) => t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17) (Rb := fun _ _ => True) ?_
    (kET _) fun _ _ _ _ h _ => h
  exact HaltedKindKSuppCong.KESuppNF.pair (initV1_len hWin true _) (initV1_len hWin false _)
    fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩

/-- **Session-tracker snoc.** The clamped `snocAtomicE n xs (initKemFailSessionTrackE2EE k)`
returns `take (n + 1) (xs ++ [sh])` for a wire-free tracker `sh` with V1 bytes `≤ 2 ^ 17`. -/
theorem snocTrack_sem (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (n : ℕ) (xsE : Expr KO Γ (.list (sessHTy ℓ Pt)))
    (hxs : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (_root_.SignalPqxdh.keyIndSpec S) MP)
      xsE = true)
    (kE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (snocAtomicE n xsE (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) kE))
      (fun ρ l => ∃ sh : (sessHTy ℓ Pt).denote, l = List.take (n + 1) (xsE.eval ρ ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) := by
  unfold snocAtomicE initKemFailSessionTrackE2EE
  have hTr := HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ (t : (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kemTrackT ℓ Pt).denote) => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17)
    (Rb := fun _ (l : (Ty.list (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.honestWireEntryT ℓ Pt)).denote) => l = [])
    (R := fun _ (sh : (sessHTy ℓ Pt).denote) =>
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
    (initKemTrack_v1 (S := S) (cap := cap) (P := P) hWin kE) (HaltedKindKSuppExtra.KESuppNF.nil (S := S))
    fun _ _ _ _ ha hb => ⟨ha, hb⟩
  have hCons := HaltedKindKSuppExtra.KESuppNF.cons hTr
    (HaltedKindKSuppExtra.KESuppNF.nil (S := S) (a := sessHTy ℓ Pt))
  refine HaltedKindKSupp.KESuppNF.conseq
    (HaltedKindKSuppExtra.KESuppNF.appendL (n + 1)
      (Ra := fun ρ l => l = xsE.eval ρ) (HaltedKindKSuppExpr.KESuppNF.of_qFree hxs fun _ _ => rfl)
      hCons) (fun _ h => h) ?_
  rintro ρ y _ ⟨_, _, rfl, ⟨sh, _, hsh, rfl, rfl⟩, rfl⟩
  exact ⟨sh, rfl, hsh⟩

/-- **`finishStart_sem` from the body semantics.** The `hFin` statement of
`AutoCompHaltedKindReachSem.kindHandleSemNF` (with the corrected clamp premise
`bOn.q_total ≤ min b.q_on b.q_total`), given the lifted body's `FinishSpkBodySemNF` at
`epMax := qTot - m`. -/
theorem finishStart_sem_of_body (hWin : RAMWordWindow w) (b bOn : QueryBudget)
    (qStart qTot m : ℕ)
    (hBody : FinishSpkBodySemNF S ℓ Pt MP w (hwPos hWin) cap (qTot - m) bOn qStart)
    (hbOn : bOn.q_total ≤ min b.q_on b.q_total) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) := by
  -- the state-level post, in the shape the three result branches need
  have key : ∀ (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote)
      (d' : (drvTy S ℓ Pt).denote), m < qTot → KindReachSem S ℓ b qStart qTot (m + 1) s →
      FinishSpkBodyPost S ℓ Pt (qTot - m) (min qStart (min bOn.q_total S.N_send_tot)) s.1 d' →
      ∀ ss', (ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
        ss' = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1) (s.2 ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) →
      KindReachSem S ℓ b qStart qTot m (d', ss') := fun s d' hm hK hd ss' hs =>
    finishStart_kindReachSem_le (by omega) hm hK hd ss' hs
  unfold finishStartSpkHaltedClampedE
  -- `letE σH`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  -- `letE (liftLet1E arg body)`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (r : (Ty.prod (Ty.prod _ _) _).denote) => FinishSpkBodyPost S ℓ Pt (qTot - m)
      (min qStart (min bOn.q_total S.N_send_tot)) (envHd ρ').1 r.1.2) ?_ ?_
  · refine HaltedKindKSuppLiftRen.KESuppNF.liftLet1E
      (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (Q := fun _ => True) ?_ hBody (fun _ _ _ _ => trivial) ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ' _ => ?_
      cases ρ' with
      | cons _ _ => rfl
    · intro ρ' x y _ hx hy
      have hy' : FinishSpkBodyPost S ℓ Pt (qTot - m) (min qStart (min bOn.q_total S.N_send_tot))
          x.2.1 y.1.2 := hy
      rw [hx] at hy'
      exact hy'
  -- guard failure / slot failure / tracker snoc
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ'' h => ?_
    cases ρ'' with
    | cons r ρ' =>
      cases ρ' with
      | cons s ρ =>
        obtain ⟨⟨⟨h0, hs⟩, hr⟩, -⟩ := h
        exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl)
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ3 h => ?_
    cases ρ3 with
    | cons _ ρ'' =>
      cases ρ'' with
      | cons r ρ' =>
        cases ρ' with
        | cons s ρ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ := h
          exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl)
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
    (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _))
      (y : (Ty.prod _ _).denote) => y.1 = (ρ4.get (.succ (.succ .zero))).1.2 ∧
      ∃ sh : (sessHTy ℓ Pt).denote,
        y.2 = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1)
          ((ρ4.get (.succ (.succ (.succ .zero)))).2 ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
    (kET _) ?_ ?_
  · exact HaltedKindKSuppCong.KESuppNF.pair
      (HaltedKindKSuppExpr.KESuppNF.of_qFree (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _)) d =>
        d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
      (snocTrack_sem hWin _ _ rfl _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩
  · intro ρ4
    cases ρ4 with
    | cons k ρ3 =>
      cases ρ3 with
      | cons n ρ'' =>
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons s ρ =>
            rintro x ⟨y₁, y₂⟩ ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ - ⟨hy₁, sh, hy₂, hv, hw⟩
            change y₁ = r.1.2 at hy₁
            change y₂ = List.take _ (s.2 ++ [sh]) at hy₂
            subst hy₁ hy₂
            exact key s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _
              (Or.inr ⟨sh, rfl, hv, hw⟩)

/-- **`finishStart_sem`** (P3a deliverable): the `hFin` hypothesis of
`AutoCompHaltedKindReachSem.kindHandleSemNF`, with clamp premise `bOn.q_total ≤ min b.q_on b.q_total`.
The only extra premise is `qTot ≤ 2 ^ 144`, which P6 supplies via `p6_qTot_lt144`. -/
theorem finishStart_sem (hWin : RAMWordWindow w) {b bOn : QueryBudget} {qStart qTot m : ℕ}
    (hq144 : qTot ≤ 2 ^ 144) :
    bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) := fun hbOn Γ' =>
  finishStart_sem_of_body hWin b bOn qStart qTot m
    (HaltedKindFinishStartBody.finishSpkBody_sem hWin (epMax := qTot - m)
      ((Nat.sub_le qTot m).trans hq144) bOn qStart) hbOn Γ'

end Walk

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
