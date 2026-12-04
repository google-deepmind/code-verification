/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonAns
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# Honest outer→inner `gsupp` transfer on `canonAuTGdhR` (`AuthGdhHonTransfer`)

Untrusted, proof-side only.

The outer honest-wire guard on `kiSdJ w hw0` is
`honW tightWidths g x y ∧ auTGdhAns w hw0 g x y`, where `honW W g x y` says `y` is the
`ansBack` of a `SigDdhAnsHonest` answer to `(pqAuthSigDdhWireSecW W).toQ g x`.

§1 proves the generic `canonKiTruncQuery` leaf: an outer-guarded answer at the canonical tag
pulls back to an answer at the original tag satisfying any predicate `P` that follows from
`honW W` and is stable under `truncVal` on the truncated tags (conjoined with the native
length guard).

§2 lifts it through `reSampC f (canonKiTruncC W c)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface msgKeysT)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (canonAuthSigDdhQuery_gsupp_leafG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthPTagQuery canonAuthSigDdhQuery pqAuthSigDdhWireSecW widenPBE widenPBE_eval widenSigDom
  widenSpqrRecvDom widenDmkDom widenAeadDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (layEnc_truncVal_le_of_layNoNat
  truncE_eval_eq_truncVal truncVal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigDdhAnsHonest)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)

/-! ## 0. Generic helpers -/

open Classical in
/-- Guarded supports are monotone in the answer guard. -/
theorem gsupp_mono_ans {S : _root_.ReductionDsl.Sig} {ι' : Type} {T' : OracleSpec ι'}
    {J : _root_.ReductionDsl.Iface S T'}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α) :
    gsupp J A₁ oa ⊆ gsupp J A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q mx ih =>
    intro z hz
    rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz
      exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz
      refine ⟨y, hy, ?_⟩
      by_cases h1 : A₁ g x y
      · rw [ite_eq_left h1] at hmx
        rw [ite_eq_left (hA g x y h1)]
        exact ih y hmx
      · rw [ite_eq_right h1] at hmx
        simp at hmx

/-- Honest-wire answer predicate on `pqAuthSigAndDdhIface` at widths `W`: the answer is the
`ansBack` of a `SigDdhAnsHonest` wire answer. -/
@[expose] def honW (W : CanonWidths) : AnsPred pqAuthSigAndDdhIface := fun g x y =>
  ∃ a, SigDdhAnsHonest ((pqAuthSigDdhWireSecW W).toQ g x) a ∧
    (pqAuthSigDdhWireSecW W).ansBack g x a = y

private theorem widenSigDom_eval' {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32)
      (.prod (_root_.ReductionDsl.PB m) (_root_.ReductionDsl.PB 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval' {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB c)))
    (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenDmkDom_eval' {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32)
      (.opt (_root_.ReductionDsl.PB s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get]
    rcases e.eval ρ with ⟨k, _ | bs⟩
    · rfl
    · simp only [Expr.eval, Env.get, widenPBE_eval hs]

private theorem widenAeadDom_eval' {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT
      (.prod (_root_.ReductionDsl.PB a) (_root_.ReductionDsl.PB b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

/-! ## 1. Per-query honest pull-back -/

section Leaf

variable (W : CanonWidths) (Q : AnsPred pqAuthSigAndDdhIface)

/-- Outer honest guard (generic second conjunct `Q`). -/
@[expose] def honGuard : AnsPred pqAuthSigAndDdhIface := fun g x y => honW W g x y ∧ Q g x y

private theorem honW_of_query {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) (y)
    (hy : y ∈ gsupp pqAuthSigAndDdhIface (honGuard W Q) (wireEval (.query g e) ρ)) :
    honW W g (e.eval ρ) y :=
  (gsupp_query_inr_subset (I := pqAuthSigAndDdhIface) (honGuard W Q) g (e.eval ρ) hy).1

/-- **Canonical honest pull-back.** An outer-guarded answer of `canonAuthSigDdhQuery W g e` is an
honest-wire answer at the original tag `g` and argument `e.eval ρ`. -/
theorem canonAuthSigDdhQuery_honW {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) (y)
    (hy : y ∈ gsupp pqAuthSigAndDdhIface (honGuard W Q)
      (wireEval (canonAuthSigDdhQuery W g e) ρ)) :
    honW W g (e.eval ρ) y := by
  rcases g with t | (m | ⟨⟩)
  · rcases t with pt | ft
    · cases pt with
      | sigSign m =>
        have h := honW_of_query W Q (.inl (.inl (.sigSign W.sig))) (widenSigDom m W.sig e) ρ y hy
        rw [widenSigDom_eval' hg] at h
        obtain ⟨a, ha, hya⟩ := h
        exact ⟨a, ha, hya⟩
      | sigVerify m =>
        have h := honW_of_query W Q (.inl (.inl (.sigVerify W.sig))) (widenSigDom m W.sig e) ρ y
          hy
        rw [widenSigDom_eval' hg] at h
        obtain ⟨a, ha, hya⟩ := h
        exact ⟨a, ha, hya⟩
      | hkdfDerive96 m =>
        have h := honW_of_query W Q (.inl (.inl (.hkdfDerive96 W.hkdf))) (widenPBE m W.hkdf e) ρ y
          hy
        rw [widenPBE_eval hg] at h
        obtain ⟨a, ha, hya⟩ := h
        exact ⟨a, ha, hya⟩
      | x25519 => exact honW_of_query W Q (.inl (.inl .x25519)) e ρ y hy
      | x25519Base => exact honW_of_query W Q (.inl (.inl .x25519Base)) e ρ y hy
      | isCanonical => exact honW_of_query W Q (.inl (.inl .isCanonical)) e ρ y hy
      | pow8 => exact honW_of_query W Q (.inl (.inl .pow8)) e ρ y hy
      | sigPkGen => exact honW_of_query W Q (.inl (.inl .sigPkGen)) e ρ y hy
      | kemKeyGen => exact honW_of_query W Q (.inl (.inl .kemKeyGen)) e ρ y hy
      | kemEncaps => exact honW_of_query W Q (.inl (.inl .kemEncaps)) e ρ y hy
      | kemDecaps => exact honW_of_query W Q (.inl (.inl .kemDecaps)) e ρ y hy
    · cases ft with
      | rootCreateChain => exact honW_of_query W Q (.inl (.inr .rootCreateChain)) e ρ y hy
      | chainKdfSeed => exact honW_of_query W Q (.inl (.inr .chainKdfSeed)) e ρ y hy
      | chainKdfNext => exact honW_of_query W Q (.inl (.inr .chainKdfNext)) e ρ y hy
      | deriveMsgKeys s =>
        have h := honW_of_query W Q (.inl (.inr (.deriveMsgKeys W.dmk))) (widenDmkDom s W.dmk e)
          ρ y hy
        rw [widenDmkDom_eval' hg] at h
        obtain ⟨a, ha, hya⟩ := h
        exact ⟨a, ha, hya⟩
      | spqrInitSend p c =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · obtain ⟨rfl, rfl⟩ := h
          exact honW_of_query W Q (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) e ρ y hy
        · simp only [wireEval] at hy
          obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
          have hH := honW_of_query W Q (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) e ρ x hx
          have hval := mem_gsupp_pure hxy
          dsimp only [Expr.eval, Env.get] at hval
          obtain ⟨a, ha, hxa⟩ := hH
          refine ⟨a, ha, ?_⟩
          rw [hval]
          rcases x with _ | ⟨a', k?, b'⟩
          · exact hxa
          · simp only [widenPBE_eval hg.1, widenPBE_eval hg.2, Expr.eval, Env.get]
            exact hxa
      | spqrInitRecv p c =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · cases h
          have h := honW_of_query W Q (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (widenSpqrRecvDom c W.spqrRecvC e) ρ y hy
          rw [widenSpqrRecvDom_eval' hg.2] at h
          obtain ⟨a, ha, hya⟩ := h
          exact ⟨a, ha, hya⟩
        · simp only [wireEval] at hy
          obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
          have hH := honW_of_query W Q (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (widenSpqrRecvDom c W.spqrRecvC e) ρ x hx
          rw [widenSpqrRecvDom_eval' hg.2] at hH
          have hval := mem_gsupp_pure hxy
          dsimp only [Expr.eval, Env.get] at hval
          obtain ⟨a, ha, hxa⟩ := hH
          refine ⟨a, ha, ?_⟩
          rw [hval]
          rcases x with _ | ⟨a', k?⟩
          · exact hxa
          · simp only [widenPBE_eval hg.1, Expr.eval, Env.get]
            exact hxa
      | aeadEnc a m c =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · cases h
          have h := honW_of_query W Q (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))
            (widenAeadDom a m W.encA W.encM e) ρ y hy
          rw [widenAeadDom_eval' hg.1 hg.2.1] at h
          obtain ⟨a, ha, hya⟩ := h
          exact ⟨a, ha, hya⟩
        · simp only [wireEval] at hy
          obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
          have hH := honW_of_query W Q (.inl (.inr (.aeadEnc W.encA W.encM W.encC)))
            (widenAeadDom a m W.encA W.encM e) ρ x hx
          rw [widenAeadDom_eval' hg.1 hg.2.1] at hH
          have hval := mem_gsupp_pure hxy
          simp only [Expr.eval, Env.get, widenPBE_eval hg.2.2] at hval
          obtain ⟨a, ha, hxa⟩ := hH
          refine ⟨a, ha, ?_⟩
          rw [hval]
          exact hxa
      | aeadDec a c m =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · cases h
          have h := honW_of_query W Q (.inl (.inr (.aeadDec W.decA W.decC W.decM)))
            (widenAeadDom a c W.decA W.decC e) ρ y hy
          rw [widenAeadDom_eval' hg.1 hg.2.1] at h
          obtain ⟨a, ha, hya⟩ := h
          exact ⟨a, ha, hya⟩
        · simp only [wireEval] at hy
          obtain ⟨x, hx, hxy⟩ := mem_gsupp_bind hy
          have hH := honW_of_query W Q (.inl (.inr (.aeadDec W.decA W.decC W.decM)))
            (widenAeadDom a c W.decA W.decC e) ρ x hx
          rw [widenAeadDom_eval' hg.1 hg.2.1] at hH
          have hval := mem_gsupp_pure hxy
          dsimp only [Expr.eval, Env.get] at hval
          obtain ⟨a, ha, hxa⟩ := hH
          refine ⟨a, ha, ?_⟩
          rw [hval]
          rcases x with _ | bs
          · exact hxa
          · simp only [widenPBE_eval hg.2.2, Expr.eval, Env.get]
            exact hxa
  · have h := honW_of_query W Q (.inr (.inl W.sig)) (widenPBE m W.sig e) ρ y hy
    obtain ⟨a, ha, hya⟩ := h
    exact ⟨a, ha, hya⟩
  · exact honW_of_query W Q (.inr (.inr ())) e ρ y hy

end Leaf

/-! ## 2. `canonKiTruncQuery` leaf and the `reSampC ∘ canonKiTruncC` lift -/

section Lift

variable (W : CanonWidths) (capG : pqAuthSigAndDdhIface.Tag → ℕ)
  (P : AnsPred pqAuthSigAndDdhIface)

/-- Inner guard: `P` conjoined with the native per-tag length guard. -/
@[expose] def honInner : AnsPred pqAuthSigAndDdhIface := fun g x y =>
  P g x y ∧ nativeAnsAG pqAuthSigDdhAnsBridge capG g x y

private theorem boolLay_len :
    ∀ (L : Computational.Proofs.WordRAM.Native.Layout.Lay (S := pqAtomicSig) .bool)
      (b1 b2 : Bool),
      (Computational.Proofs.WordRAM.Native.Layout.layEnc
        (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc (S := pqAtomicSig)) L b1).length =
      (Computational.Proofs.WordRAM.Native.Layout.layEnc
        (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc (S := pqAtomicSig)) L b2).length
  | .bool, _, _ => by simp [Computational.Proofs.WordRAM.Native.Layout.layEnc]
  | .tag (.one L'), b1, b2 => by
      simp [Computational.Proofs.WordRAM.Native.Layout.layEnc,
        Computational.Proofs.WordRAM.Native.Layout.TagLay.idx,
        Computational.Proofs.WordRAM.Native.Layout.tagPay, boolLay_len L' b1 b2]

/-- **`canonAuTruncQuery` honest gsupp leaf** (all four tag classes). -/
theorem canonKiTruncQuery_gsupp_leafHon
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    (hP : ∀ g x y, honW W g x y → P g x y)
    (hPt : ∀ g x y, P g x y → P g x (truncVal (pqAuthSigAndDdhIface.cod g) y))
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
        (wireEval (canonAuTruncQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (honInner capG P) (wireEval (.query g e) ρ) := by
  have base : ∀ y, y ∈ gsupp pqAuthSigAndDdhIface
      (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
      (wireEval (canonAuthSigDdhQuery W g e) ρ) →
      honW W g (e.eval ρ) y ∧ nativeAnsAG pqAuthSigDdhAnsBridge capG g (e.eval ρ) y := by
    intro y hy
    refine ⟨canonAuthSigDdhQuery_honW W _ g hg e ρ y hy, ?_⟩
    have hN := canonAuthSigDdhQuery_gsupp_leafG W capG hCap g hg e ρ
      (gsupp_mono_ans (fun _ _ _ h => h.2) _ hy)
    exact gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) g (e.eval ρ) hN
  have plain : gsupp pqAuthSigAndDdhIface (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
        (wireEval (canonAuthSigDdhQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (honInner capG P) (wireEval (.query g e) ρ) := by
    intro y hy
    obtain ⟨hH, hN⟩ := base y hy
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (honInner capG P) g (e.eval ρ) y
      ⟨hP _ _ _ hH, hN⟩
  have trunc_sub : ∀ (_ : KiTruncTag g),
      gsupp pqAuthSigAndDdhIface (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
          (wireEval (truncQ (canonAuthSigDdhQuery W g e)) ρ) ⊆
        gsupp pqAuthSigAndDdhIface (honInner capG P) (wireEval (.query g e) ρ) := by
    intro _ z hz
    obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
    have hzeq : z = truncVal (pqAuthSigAndDdhIface.cod g) y := by
      have hp := mem_gsupp_pure hz'
      rw [truncE_eval_eq_truncVal] at hp
      exact hp
    subst hzeq
    obtain ⟨hH, hA⟩ := base y hy
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (honInner capG P) g (e.eval ρ) _
      ⟨hPt _ _ _ (hP _ _ _ hH),
        le_trans (layEnc_truncVal_le_of_layNoNat _ (pqAuthSigDdhAnsBridge.noNat g) y) hA⟩
  rcases g with (pt | ft) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
      intro z hz
      dsimp only [canonAuTruncQuery, wireEval] at hz
      obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
      obtain rfl := mem_gsupp_pure hx
      obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
      obtain rfl := mem_gsupp_pure hok
      obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
      obtain rfl := mem_gsupp_pure hz3
      let gCan : pqAuthSigAndDdhIface.Tag := Sum.inl (Sum.inl .isCanonical)
      obtain ⟨hH0, hN0⟩ := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
        (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG)) gCan _ hy0
      let okB : Bool :=
        ((Expr.op (O := pqAtomicOps) (.pbytesLen 32) .v0).eqN (.nat 32)).eval
          (.cons (e.eval ρ) ρ)
      have hokDef : okB = decide ((e.eval ρ : _root_.SignalPqxdh.Bytes).length = 32) := rfl
      have hNz : nativeAnsAG pqAuthSigDdhAnsBridge capG gCan (e.eval ρ) (okB && y0) :=
        le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gCan) (okB && y0) y0) hN0
      have hHz : honW W gCan (e.eval ρ) (okB && y0) := by
        by_cases hlen : (e.eval ρ : _root_.SignalPqxdh.Bytes).length = 32
        · have hokT : okB = true := hokDef.trans (decide_eq_true hlen)
          have harg : (Expr.ite .v0 .v1 (Expr.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)).eval
              (.cons okB (.cons (e.eval ρ) ρ)) = e.eval ρ := by
            change (if okB then e.eval ρ else []) = e.eval ρ
            rw [hokT]; rfl
          rw [hokT, Bool.true_and]
          rwa [harg] at hH0
        · have hokF : okB = false := hokDef.trans (decide_eq_false hlen)
          rw [hokF, Bool.false_and]
          obtain ⟨a0, ⟨Pr, hPr, hSp, _⟩, _⟩ := hH0
          have hfalse : Pr.isCanonical (e.eval ρ) = false := by
            rw [hPr.isCanonical_eq_isCanonicalRef]
            unfold _root_.SignalPqxdh.isCanonicalRef
            have hb : ((e.eval ρ).length == 32) = false := beq_false_of_ne hlen
            simp [hb]
          refine ⟨false, ⟨Pr, hPr, hSp, ?_⟩, rfl⟩
          change false ∈ support (pure (Pr.isCanonical (e.eval ρ)))
          simp [hfalse]
      exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (honInner capG P)
        gCan (e.eval ρ) (okB && y0) ⟨hP _ _ _ hHz, hNz⟩
    | _ => exact trunc_sub trivial
  · exact plain
  · exact trunc_sub trivial
  · intro z hz
    dsimp only [canonAuTruncQuery, wireEval] at hz
    obtain ⟨x, hx, hz1⟩ := mem_gsupp_bind hz
    obtain rfl := mem_gsupp_pure hx
    obtain ⟨ok, hok, hz2⟩ := mem_gsupp_bind hz1
    obtain rfl := mem_gsupp_pure hok
    obtain ⟨y0, hy0, hz3⟩ := mem_gsupp_bind hz2
    obtain rfl := mem_gsupp_pure hz3
    let gDdh : pqAuthSigAndDdhIface.Tag := Sum.inr (Sum.inr ())
    obtain ⟨_, hN0⟩ := gsupp_query_inr_subset (I := pqAuthSigAndDdhIface)
      (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG)) gDdh _ hy0
    have hNz : ∀ b : Bool,
        nativeAnsAG pqAuthSigDdhAnsBridge capG gDdh (e.eval ρ) b :=
      fun b => le_of_eq_of_le (boolLay_len (pqAuthSigDdhAnsBridge.codLay gDdh) b y0) hN0
    have hHz : ∀ b : Bool, honW W gDdh (e.eval ρ) b := fun b => ⟨b, trivial, rfl⟩
    exact mem_gsupp_query (I := pqAuthSigAndDdhIface) (honInner capG P)
      gDdh (e.eval ρ) _ ⟨hP _ _ _ (hHz _), hNz _⟩

/-- **Honest gsupp transfer through `reSampC f (canonAuTruncC W c)`.** -/
theorem gsupp_canonKiTruncReSamp_hon (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (hCap : ∀ g, capG (canonAuthSigDdhTag W g) ≤ capG g)
    (hP : ∀ g x y, honW W g x y → P g x y)
    (hPt : ∀ g x y, P g x y → P g x (truncVal (pqAuthSigAndDdhIface.cod g) y))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hR : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface f) (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
        (wireEval (reSampC f (canonAuTruncC W c)) ρ) ⊆
      gsupp pqAuthSigAndDdhIface (honInner capG P) (wireEval c ρ) := by
  refine (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer.gsupp_reSampC_subset f hfs
    _ (canonAuTruncC W c) ρ).trans ?_
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp.gsupp_mapQueryComp_subset_in
    (fun g e => canonAuTruncQuery W g e) (AuthSigDdhTagInRange W)
    (honInner capG P) (honGuard W (nativeAnsAG pqAuthSigDdhAnsBridge capG))
    (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafHon W capG P hCap hP hPt g hg e ρ') c hR ρ

end Lift

/-! ## 3. Instantiation at `auHonAnsP` on `canonAuTGdhR` -/

section Final

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (TyLev ValLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut (auHonAnsP)

/-- `ValLev` is stable under `truncVal` (each `pbytes` leaf only shrinks). -/
theorem valLev_truncVal {L1 L2 L3 L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) (v : t.denote),
      ValLev L1 L2 L3 L4 t sh v → ValLev L1 L2 L3 L4 t sh (truncVal t v)
  | .base s, sh, v, h => by
      cases s <;> first
        | exact h
        | exact le_trans (List.length_take_le' _ _) h
  | .unit, _, _, h | .bool, _, _, h | .nat, _, _, h => h
  | .opt _, _, none, h => h
  | .opt t, sh, some x, h => valLev_truncVal t sh x h
  | .prod t u, sh, v, h => ⟨valLev_truncVal t sh.1 v.1 h.1, valLev_truncVal u sh.2 v.2 h.2⟩
  | .sum _ _, _, _, h | .list _, _, _, h | .tbl _, _, _, h => h

theorem auHonAnsP_truncVal (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (y : (pqAuthSigAndDdhIface.cod g).denote)
    (h : auHonAnsP g x y) : auHonAnsP g x (truncVal (pqAuthSigAndDdhIface.cod g) y) :=
  valLev_truncVal _ _ _ h

set_option linter.style.haveILetI false in
/-- Outer honest-wire answer predicate on `kiSdJ w hw0`: the answer is the `ansBack` of a
`SigDdhAnsHonest` wire answer, and satisfies `auTGdhAns`. -/
@[expose] def auTGdhHonAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  fun g x y =>
    (∃ a, SigDdhAnsHonest ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) a ∧
      (kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩ a = y) ∧
    auTGdhAns w hw0 g x y

end Final

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer
