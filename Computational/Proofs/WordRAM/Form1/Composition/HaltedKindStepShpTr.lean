/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`TrArmShp`, `gsShpK`, `GsWFW` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`liftE2EExpr` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`e2eEpMgmtE`, `e2eRecordE` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping

/-!
# Transmit-arm shape (`HaltedKindStepShpTr`, #66 P3b-1 / Track B)

Untrusted, proofs only. The game-state (`gs'`) half of `TrArmShp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTr

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Env Expr Ty atomicSig)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindUniformShp
  kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftCtx)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eEpMgmtE e2eLeakE e2eRecordE
  e2eGsMk e2eGsSt e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx e2eGsTL e2eGsTrans e2eGsChall e2eGsComp
  e2eGsMaxAcc e2eGsLeaks e2eGsCorrs)
open _root_.CryptoGames.SM (pGet pSet sendsInE maxOptE posTy posIdx)
open CryptoVerification.E2E.Costed (B PlainT GhostStT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eRecMk e2eRecPos e2eRecMsg e2eRecCt
  e2eRecComp)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- `gsShpK` is monotone in the step bound. -/
theorem gsShpK_mono {k k' : ℕ} (hk : k ≤ k') (s : (gsAtomicTy ℓ Pt).denote)
    (hs : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) s) : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k') s :=
  sat_mono (aEnc ℓ Pt) _ _ _ s
    (kindUniformShp_le (Nat.le_refl _) (Nat.le_refl _) hk (by omega) _) hs

theorem sat_prod {t u : Ty (atomicSig ℓ Pt)} (sh : Shp (.prod t u)) (v : (Ty.prod t u).denote) :
    Sat (aEnc ℓ Pt) (.prod t u) sh v = (Sat (aEnc ℓ Pt) t sh.1 v.1 ∧ Sat (aEnc ℓ Pt) u sh.2 v.2) :=
  rfl

/-- Uniform `gs`-cap monotonicity in the list / nat caps, for any component type. -/
theorem satU_mono {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {L L' N N' : ℕ} (hL : L ≤ L')
    (hN : N ≤ N')
    (h : Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N t) v) :
    Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L' N' t) v :=
  sat_mono (aEnc ℓ Pt) t _ _ v (kindUniformShp_le (Nat.le_refl _) (Nat.le_refl _) hL hN t) h

theorem cap_le_succ {x k C : ℕ} (h : x ≤ k + C) : x ≤ k + 1 + C := by omega

theorem cap_succ_le_succ {x k C : ℕ} (h : x ≤ k + C) : x + 1 ≤ k + 1 + C := by omega

theorem sat_cons_map_take {t : Ty (atomicSig ℓ Pt)} {L L' : ℕ} {sh : Shp t} (x : t.denote)
    (l : List t.denote) (f : t.denote → t.denote) (q : ℕ) (hx : Sat (aEnc ℓ Pt) t sh x)
    (hlen : l.length ≤ L) (hl : Sat (aEnc ℓ Pt) (.list t) (L', sh) l)
    (hf : ∀ y, Sat (aEnc ℓ Pt) t sh y → Sat (aEnc ℓ Pt) t sh (f y)) :
    Sat (aEnc ℓ Pt) (.list t) (L + 1, sh) (x :: (l.take q).map f) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_cons, List.length_map, List.length_take]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.min_le_right _ _) hlen)
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hf z (hl.2 z (List.mem_of_mem_take hz))

theorem sat_cons_le {t : Ty (atomicSig ℓ Pt)} {L L' : ℕ} {sh : Shp t} (x : t.denote)
    (l : List t.denote) (hx : Sat (aEnc ℓ Pt) t sh x)
    (hlen : l.length ≤ L) (hl : Sat (aEnc ℓ Pt) (.list t) (L', sh) l) :
    Sat (aEnc ℓ Pt) (.list t) (L + 1, sh) (x :: l) := by
  refine ⟨Nat.succ_le_succ hlen, ?_⟩
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl.2 y hy

theorem sat_le_len {t : Ty (atomicSig ℓ Pt)} {L L' : ℕ} {sh : Shp t}
    (l : List t.denote) (hlen : l.length ≤ L) (hl : Sat (aEnc ℓ Pt) (.list t) (L', sh) l) :
    Sat (aEnc ℓ Pt) (.list t) (L + 1, sh) l :=
  ⟨Nat.le_succ_of_le hlen, hl.2⟩

/-- Mid-stage game-state invariant (after epoch management, before recording): shape at `k + 1`,
with the message indices and the `trans` / `chall` / `comp` lengths still at their `k` bounds. -/
@[expose] def GsMid (k : ℕ) (s : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) s ∧
    (s.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s.2.2.2.2.2.2.1.length ≤ k ∧ s.2.2.2.2.2.2.2.1.length ≤ k ∧
    s.2.2.2.2.2.2.2.2.1.length ≤ k

theorem epMgmt_mid {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (Δ qep k : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ))
    (p bad : Expr (e2eOps ℓ P C K decT encT) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) ((liftE2EExpr s).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    GsMid k s1 := by
  unfold e2eEpMgmtE at h
  simp only [sendsInE, pGet, pSet, e2eLeakE, maxOptE, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, Expr.v0, Expr.v1, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
    Env.get] at h
  generalize (liftE2EExpr s).eval ρ = g at hs h
  generalize (liftE2EExpr p).eval ρ = pb at h
  obtain ⟨⟨stA, stB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tl, tr, ch, co, ma, lk, cr⟩ := g
  change ℕ at eA eB iA iB
  change Option ℕ at tl
  change List ℕ at lk
  dsimp only [gsShpK, gsAtomicTy, liftTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod] at hs
  obtain ⟨hst, -, -, hep, hidx, htl, htr, hch, hco, hma, hlk, hcr⟩ := hs
  simp only [Sat] at hep hidx
  obtain ⟨hepA, hepB⟩ := hep
  obtain ⟨hidxA, hidxB⟩ := hidx
  simp only at h
  cases pb <;> cases tl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  all_goals repeat' split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only [GsMid, gsShpK, gsAtomicTy, liftTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod]
  all_goals refine ⟨⟨hst, trivial, trivial, ?_, ?_, ?_, satU_mono (Nat.le_succ k) (by omega) htr,
    satU_mono (Nat.le_succ k) (by omega) hch, satU_mono (Nat.le_succ k) (by omega) hco,
    ⟨satU_mono (L := k) (L' := k + 1) (Nat.le_succ k) (by omega) hma.1,
      satU_mono (L := k) (L' := k + 1) (Nat.le_succ k) (by omega) hma.2⟩, ?_,
    satU_mono (Nat.le_succ k) (by omega) hcr⟩, ?_, htr.1, hch.1, hco.1⟩
  all_goals simp only [Sat, List.length_cons, List.mem_cons, forall_eq_or_imp] at hlk htl ⊢
  all_goals repeat' apply And.intro
  all_goals first
    | exact Nat.zero_le _
    | omega
    | (intro x hx; exact cap_le_succ (hlk.2 x hx))
    | exact cap_succ_le_succ hepA
    | exact cap_succ_le_succ hepB
    | exact cap_le_succ hepA | exact cap_le_succ hepB
    | exact cap_le_succ hidxA | exact cap_le_succ hidxB
    | exact cap_le_succ htl

/-- **Record step shape**: recording a non-challenge send on a `GsMid k` state yields the `k + 1`
shape, given the recorded position / message / ciphertext caps and the output ghost-slot shape. -/
theorem record_shp {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (q Δ k : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ))
    (p : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (st' : Expr (e2eOps ℓ P C K decT encT) Γ (GhostStT (ℓ := ℓ)))
    (pos : Expr (e2eOps ℓ P C K decT encT) Γ posTy)
    (msg : Expr (e2eOps ℓ P C K decT encT) Γ (PlainT (ℓ := ℓ)))
    (ct : Expr (e2eOps ℓ P C K decT encT) Γ (B (ℓ := ℓ) 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsMid k ((liftE2EExpr s).eval ρ))
    (hpos : Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 (k + 1 + 2 ^ 32) _)
      ((liftE2EExpr pos).eval ρ))
    (hmsg : Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 0 _)
      ((liftE2EExpr msg).eval ρ))
    (hct : Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 0 _)
      ((liftE2EExpr ct).eval ρ))
    (hst : Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) 0 0 _)
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct (.bool false))).eval ρ).1) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct (.bool false))).eval ρ) := by
  revert hst
  unfold e2eRecordE
  simp only [pSet, posIdx, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, e2eGsMk, e2eGsSt,
    e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp,
    e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
    Env.get]
  generalize (liftE2EExpr s).eval ρ = g at hs ⊢
  generalize (liftE2EExpr p).eval ρ = pb
  generalize (liftE2EExpr st').eval ρ = sv
  generalize (liftE2EExpr pos).eval ρ = pv at hpos ⊢
  generalize (liftE2EExpr msg).eval ρ = mv at hmsg ⊢
  generalize (liftE2EExpr ct).eval ρ = cv at hct ⊢
  intro hst
  obtain ⟨⟨stA, stB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tl, tr, ch, co, ma, lk, cr⟩ := g
  obtain ⟨ps, pe, pi⟩ := pv
  change ℕ at iA iB pe pi
  dsimp only [GsMid, gsShpK, gsAtomicTy, liftTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod] at hs
  obtain ⟨⟨-, hb, hw, hep, -, htl, htr, hch, hco, hma, hlk, hcr⟩, ⟨hiA, hiB⟩, htrL, hchL, hcoL⟩ := hs
  dsimp only [kindUniformShp, sat_prod, liftTy, posTy] at hpos
  obtain ⟨-, hpe, hpi⟩ := hpos
  dsimp only [kindUniformShp, liftTy, PlainT] at hmsg
  dsimp only [kindUniformShp, liftTy, B] at hct
  cases pb <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
  all_goals dsimp only [gsShpK, gsAtomicTy, liftTy,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy, kindUniformShp, sat_prod]
  all_goals dsimp only [kindUniformShp, sat_prod, liftTy, GhostStT] at hst
  all_goals refine ⟨hst, hb, hw, hep, ⟨?_, ?_⟩, htl,
    sat_cons_map_take _ _ _ _ ⟨⟨trivial, hpe, hpi⟩, hmsg, hct, trivial⟩ htrL htr
      (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, trivial⟩),
    sat_le_len _ hchL hch, ?_, hma, hlk, hcr⟩
  all_goals first
    | exact hpi
    | exact cap_le_succ hiA
    | exact cap_le_succ hiB
    | (split
       · exact sat_le_len _ hcoL hco
       · exact sat_cons_le _ _ ⟨trivial, hpe, hpi⟩ hcoL hco)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTr
