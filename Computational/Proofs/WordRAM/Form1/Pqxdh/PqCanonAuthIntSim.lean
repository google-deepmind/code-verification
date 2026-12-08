/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach

/-!
# Canonical `Auth.int` Core Predicates, Static Helpers, & Generic 2-Kind `Reach2` Builders (`PqCanonAuthIntSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot
  RAMWidthOK RAMWordWindow ShortAnsAt TransducerWireSpec evalRAMPhase stepFuel wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops Sig Ty foldML iterM
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (AuthPTag pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit gsupp_bind_elim phaseOKG_coup run_simulateQ_ansGuard_inl
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay boolLay unitLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG auPrfHmacCapG_le
  isVarAuthPTag nativeAnsAG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqChalAnsBudget pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqPrfHmac_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B isGameKindNonzeroB
  runRAMHandleLoop_coup2Kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK
  pqCanonFB pqCanonHB)

/-! ## §1. Public Answer/Domain Predicates & Dynamic Reachability Contracts (`AuHmDynReach`) -/

/-- Per-tag native answer guard on `auHmJ w hw0` (`2 ^ 23` on the 4 variable SPQR/AEAD tags,
`2 ^ 17` on all 15 fixed primitive tags and `.inr` HMAC tags). -/
@[expose] def auHmAns (w : ℕ) (hw0 : 0 < w) : AnsPred (auHmJ w hw0) :=
  nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w hw0))
    (auPrfHmacCapG authAnsCap)

set_option linter.style.haveILetI false in
/-- Conjoined `ShortAnsAt ... pqChalAnsBudget ∧ auHmAns` answer guard on `auHmJ w hw0`
(caps `.spqrInitSend (32B, 32B)` at `263,320` bits so `firstMsgADE` has `ad.length ≤ 30,000 ≤ 180,000`). -/
@[expose] def auHmShortAns (w : ℕ) (hw0 : 0 < w) : AnsPred (auHmJ w hw0) :=
  letI := (auHmWS w hw0).domCodec
  letI := (auHmWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (auHmJ w hw0))
      (pqChalAnsBudget ∘ (auHmWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
      auHmAns w hw0 g x y

/-- Variable-query argument bounds ensuring `pqPrimAnsBudget (t.enc x) ≤ authAnsCap` (`2 ^ 23`)
under `n ≤ ramWireMax = 2 ^ 20` (defined identically to `AuthMkIntRes.AuShortPTag`). -/
@[expose] def AuShortPTag : (t : AuthPTag) → t.dom.denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), ((ck, mk, iv), ad, pt) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ pt.length ≤ 131072
  | .inr (.aeadDec _ _ _), ((ck, mk, iv), ad, ct) =>
      ck.length ≤ 16384 ∧ mk.length ≤ 16384 ∧ iv.length ≤ 16384 ∧
      ad.length ≤ 180000 ∧ ct.length ≤ 131072
  | _, _ => True

/-- Domain predicate on `pqPrfHmacIface` (definitionally identical to `AuthMkIntRes.AuHmShortDom`). -/
@[expose] def AuHmShortDom : (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuShortPTag t x
  | .inr _, _ => True

/-- Boolean discriminator for the 4 variable-length SPQR/AEAD primitive tags on `pqPrfHmacIface`. -/
@[expose] def isVarHmTag : pqPrfHmacIface.Tag → Bool
  | .inl t => isVarAuthPTag t
  | .inr _ => false

/-- Width, setup, and wire-minimum side condition for `canonAuHmR` **without** `n ≤ ramWireMax`
(satisfied at BOTH Regime A `w = 64, n = 2 ^ 20` and Regime B `w = 192, n = 2 ^ 130`). -/
@[expose] def AuIntSide (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop :=
  RAMWordWindow w ∧
  authWireMin ≤ n ∧
  SetupFits32 S ∧
  RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)

theorem AuIntSide.of_unboundedAuthSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) : AuIntSide S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2⟩


/-! ## §2. Static `compQFit`, `GsuppFiniteAll`, Layout, `InOK`, Deserializer/Serializer, & Fuel Lemmas -/

section StaticHelpers

private theorem gsupp_mem_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (x : α) {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (g x)) :
    y ∈ gsupp I A (oa >>= g) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

/-- Monotonicity of `gsupp` in the answer predicate `A`. -/
theorem gsupp_mono_ans {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    gsupp I A₁ oa ⊆ gsupp I A₂ oa :=
  AutoPqCanonMiscRen.gsupp_mono_ans hImp oa

private theorem iterM_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α : Type} (step : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (j : ℕ) (a₀ : α), gsupp I A₁ (iterM step j a₀) ⊆ gsupp I A₂ (iterM step j a₀)
  | 0, a₀ => gsupp_mono_ans hImp (pure a₀)
  | j + 1, a₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step a₀ >>= fun a₁ => iterM step j a₁) at hv
      obtain ⟨a₁, ha₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ a₁ (gsupp_mono_ans hImp _ ha₁)
        (iterM_gsupp_mono hImp step j a₁ hv₁)

private theorem foldML_gsupp_mono {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₁ A₂ : AnsPred I} (hImp : ∀ g x y, A₁ g x y → A₂ g x y)
    {α β : Type} (step : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (z₀ : β), gsupp I A₁ (foldML step z₀ xs) ⊆ gsupp I A₂ (foldML step z₀ xs)
  | [], z₀ => gsupp_mono_ans hImp (pure z₀)
  | x :: xs, z₀ => by
      intro v hv
      change v ∈ gsupp I A₁ (step x z₀ >>= fun z₁ => foldML step z₁ xs) at hv
      obtain ⟨z₁, hz₁, hv₁⟩ := gsupp_bind_elim hv
      exact gsupp_mem_bind A₂ _ _ z₁ (gsupp_mono_ans hImp _ hz₁)
        (foldML_gsupp_mono hImp step xs z₁ hv₁)

/-- **`compQFit` is antitone in `A` (`A₁ ⊆ A₂`) and monotone in `Q` (`Q₁ ⊆ Q₂`)!** -/
theorem compQFit_mono_ans_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A₁ A₂ : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hQ : ∀ g x, Q₁ g x → Q₂ g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A₂ Q₁ cm ρ → compQFit A₁ Q₂ cm ρ := by
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ ⟨hc, hk⟩
      exact ⟨ihc ρ hc, fun x hx => ihk (.cons x ρ) (hk x (gsupp_mono_ans hA _ hx))⟩
  | ite b c d ihc ihd =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      split_ifs at h ⊢
      · exact ihc ρ h
      · exact ihd ρ h
  | caseOpt e n s ihn ihs =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihn ρ h
      · exact ihs _ h
  | caseSum e l r ihl ihr =>
      intro ρ h
      dsimp only [compQFit] at h ⊢
      cases he : e.eval ρ <;> rw [he] at h
      · exact ihl _ h
      · exact ihr _ h
  | iter m e body ihb =>
      intro ρ h j hj a ha
      exact ihb (.cons a ρ) (h j hj a (iterM_gsupp_mono hA _ j (e.eval ρ) ha))
  | findM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | anyM K l p ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | mapM K l fn ihf =>
      intro ρ h x hx; exact ihf (.cons x ρ) (h x hx)
  | consumeFirstM K l p _ ihp =>
      intro ρ h x hx; exact ihp (.cons x ρ) (h x hx)
  | foldM K l z fn ihf =>
      intro ρ h j hj x hx acc hacc
      exact ihf (.cons x (.cons acc ρ))
        (h j hj x hx acc (foldML_gsupp_mono hA _ ((l.eval ρ).take j) (z.eval ρ) hacc))

/-- `AuHmShortDom` refines `AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` (`131072 = 2 ^ 17`). -/
theorem auHmShortDom_to_authHmDomShort (g : pqPrfHmacIface.Tag)
    (x : (pqPrfHmacIface.dom g).denote) (h : AuHmShortDom g x) :
    AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t0 | t0) | _
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ => exact h
    | spqrInitRecv _ _ => exact ⟨h.1, h.2⟩
    | aeadEnc _ _ _ => exact h.2.2.2.2
    | aeadDec _ _ _ => exact h.2.2.2.2
    | _ => trivial
  · trivial


private theorem auShortPTag_of_not_var (t : AuthPTag) (x : t.dom.denote)
    (h : isVarAuthPTag t = false) : AuShortPTag t x := by
  rcases t with t0 | t0
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases h
    | _ => trivial

/-- `AuHmShortDom` holds unconditionally on all non-variable tags (`isVarHmTag g = false`). -/
theorem auHmShortDom_of_not_var (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (h : isVarHmTag g = false) : AuHmShortDom g x := by
  rcases g with t | _
  · exact auShortPTag_of_not_var t x h
  · trivial

/-- `AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)` holds unconditionally on all non-variable tags. -/
theorem authHmDomShort_of_not_var (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (h : isVarHmTag g = false) : AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x :=
  auHmShortDom_to_authHmDomShort g x (auHmShortDom_of_not_var g x h)


/-- **`GsuppFiniteAll` for `auHmAns w hw0`**: immediate from `pqPrfHmac_gsuppFiniteAll` and
`auPrfHmacCapG authAnsCap g ≤ authAnsCap`. -/
theorem auHmAns_gsuppFiniteAll (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (auHmJ w hw0) (auHmAns w hw0) := by
  intro α oa
  refine (pqPrfHmac_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
    (gsupp_mono_ans (fun g _ y hy => ?_) oa)
  exact le_trans hy (auPrfHmacCapG_le (by unfold authAnsCap; decide) g)

/-- `CompXB` for `exactX` on any `auHmJ w hw0` computation under `auHmAns w hw0`. -/
theorem auHm_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (auHmJ w hw0) Γ t) :
    CompXB (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cm
      (exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cm) :=
  compXB_exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    (auHmAns_gsuppFiniteAll w hw0) cm


private theorem wordsFor_mono_len {w a b : ℕ} (hw : 0 < w) (hab : a ≤ b) :
    wordsFor w a ≤ wordsFor w b := by
  have hw0 : w ≠ 0 := by omega
  simp only [wordsFor, hw0, ↓reduceIte]
  exact Nat.div_le_div_right (by omega)

/-- `InOK w (pqCanonHB w nIO) bs` for any bitstring `bs` with `bs.length ≤ nIO` under `RAMWidthOK`. -/
theorem inOK_pqCanonHB_of_len_le {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hw0 : 0 < w) (hw : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {bs : List Bool} (hbs : bs.length ≤ nIO) :
    InOK w (pqCanonHB w nIO) bs := by
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hw
  have hn_lt : bs.length < 2 ^ w := by
    unfold canonSpace at hsp
    omega
  refine ⟨hn_lt, ?_⟩
  rw [packBits_length hw0]
  have hwf := wordsFor_mono_len hw0 hbs
  dsimp only [pqCanonHB, pqCanonFB]
  omega

/-- Deserializer `ndesSlopeTD` bounds for `unitLay`, `boolLay`, and `authQLay` (`w ≤ 192`). -/
theorem unitLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD unitLay w ([] : List Bool).length ≤ 70 * (nIO + 1) + 30000 := by
  simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]
  omega

theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]
  simp only [boolLay, ndesSlopeTD, laySlope, layConst]
  omega

theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h0 : (BitCodec.encode t).length ≤ n := ht
  have h1 := authQ_ndesSlopeTD_le (w := w) t h0
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000
  omega

/-- `(authGame S).kind t` is `0` or `1`, matching `(authQueryKind t).val`. -/
theorem authGame_kind_Zero_or_One (S : Setup) (t : AuthQuery S) :
    ((authGame S).kind t = 0 ↔ authQueryKind t = 0) ∧
    ((authGame S).kind t ≠ 0 ↔ (authGame S).kind t = 1 ∧ authQueryKind t = 1) := by
  have hlt : (authQueryKind t).val < 2 := (authQueryKind t).isLt
  have hkeq : (authGame S).kind t = (authQueryKind t).val := rfl
  rcases h : authQueryKind t with ⟨_ | _ | k, hk⟩
  · simp [hkeq, h]
  · simp [hkeq, h]
  · omega

end StaticHelpers

/-! ## §4. 2-Kind `KernelSim1` & `CanonDom1` Builders + `#20` Simulation Exports -/

section SimExports

/-- **Guarded wire-kernel equality at 2-kind `(c0, c1)` reachability (`Reach2 c0 c1 s`)**:
upgrades `PqCanonAuthChalLeaf.kernel_eq_phasesR_2kind` so `hRstep`, `hstep`, and `hfin` receive
exact 2-kind `(c0, c1)` bounds (`c0 ≤ m0`, `c1 ≤ m1`, `kind = 0 → c0 < m0`, `kind ≠ 0 → c1 < m1`). -/
theorem kernel_eq_phasesR_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : ℕ) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ) (ks : List ℕ)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Inv : ℕ → ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
          (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
    (hinit : PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv 0 0 p.2 q.2))
    (hstep : ∀ c0 c1 t snap s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A handleP (stepFuel w tStep ks ws.game t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧
          Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
            (c1 + if ws.game.kind t = 0 then 0 else 1) p.2 v.2))
    (hfin : ∀ c0 c1 snap s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hQ0 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKind0B ws.game q = true) m0)
    (hQ1 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKindNonzeroB ws.game q = true) m1)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl
        ((withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks).evalKernel
          w M ws Adv x qFuel) = simulateQ impl (wireRedR R Adv x) := by
  let Rram := withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks
  have hK : simulateQ (liftImpl impl) (Rram.evalKernel w M ws Adv x qFuel) =
      simulateQ (liftImpl impl) (wireRed (wireEval R.init (.cons x .nil))
        (wireHandlerImpl R.handle) (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCi : Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv 0 0 p.2 q.2 ∧ Reach2 0 0 q.2))
        (simulateQ (liftImpl impl)
          (evalRAMPhase (spec := wireSpec I) w M Rram.initP Rram.tInit
            (RAMSnapshot.empty numRegs) (ws.cIn.encode x)))
        (simulateQ (liftImpl impl) (wireEval R.init (.cons x .nil))) := by
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hinit impl hA
      have hC1 := coup_restrict_map impl A hA _ _ id
        (fun q : aIn.denote × R.σ.denote => Reach2 0 0 q.2) (fun v hv => hRinit v hv) hC0
      rw [id_map] at hC1
      exact hC1.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    refine hCi.bind fun p q hpq => ?_
    rw [hpq.1]
    dsimp only [Rram, withKindFuels, mkTransducer]
    refine (runRAMHandleLoop_coup2Kind w M handleP
      (stepFuel w tStep ks ws.game) ws.game ws.cAOut (liftImpl impl)
      (wireHandlerImpl R.handle) Q_in
      (fun c0 c1 snap s => Inv c0 c1 snap s ∧ Reach2 c0 c1 s) qFuel m0 m1 (fun _ => rfl)
      (fun c0 c1 n' t snap s hsum hc0 hc1 hk0 hk1 ht ⟨hinv, hR⟩ => by
        have hklt : c0 + c1 < qFuel := by omega
        have hP := hstep c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hinv hR
        have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA
        have hC1 := coup_restrict_map impl A hA _
          (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote =>
            Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
              (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
          (fun v hv => hRstep c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv) hC0
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id)
          (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p' : List Bool × RAMSnapshot numRegs) (q' : G.Range t × R.σ.denote) =>
            ws.game.decR t p'.1 = q'.1 ∧
              (Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) p'.2 q'.2 ∧
               Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) q'.2))
          (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
        rw [id_map, ← simulateQ_map] at hC2
        simpa only [wireHandlerImpl, StateT.run_mk] using hC2)
      (Adv q.1) qFuel 0 0 m0 m1 p.2 q.2 (by omega) (by omega) (by omega)
      (hQ q.1) (hQ0 q.1) (hQ1 q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    rw [← bind_pure (simulateQ (liftImpl impl) (wireEval R.finish (.cons q'.2 (.cons q'.1 .nil))))]
    obtain ⟨c0', c1', hc0', hc1', hsum', hInv', hR'⟩ := hpq'.2
    have hPf := hfin c0' c1' p'.2 q'.2 q'.1 hc0' hc1' hsum' hInv' hR'
    have hCf := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPf impl hA
    rw [id_map] at hCf
    exact hCf.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK
  exact optionT_lift_inj ws.cOut.defaultVal hK

/-- **2-kind `wireHandlerImpl` `GuardedQueriesWithin` (`wt = 0`) + `Reach2` induction!** -/
theorem wireHandlerImpl_reach2_and_queries_zero {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (qFuel m0 m1 : ℕ)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (n c0 c1 r0 r1 : ℕ) (s : R.σ.denote),
      c0 + c1 + n = qFuel → c0 + r0 = m0 → c1 + r1 = m1 →
      IsQueryBoundP oa (fun q => q.isRight = true) n →
      IsQueryBoundP oa (fun q => isGameKind0B game q = true) r0 →
      IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) r1 →
      AllGameQueries Q_in oa → Reach2 c0 c1 s →
      GuardedQueriesWithin I A Q (fun _ => 0) 0
        ((simulateQ (wireHandlerImpl R.handle) oa).run s) ∧
      (∀ r ∈ gsupp I A ((simulateQ (wireHandlerImpl R.handle) oa).run s),
        ∃ c0' c1', c0' ≤ m0 ∧ c1' ≤ m1 ∧ c0' + c1' ≤ qFuel ∧ Reach2 c0' c1' r.2) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 _ _ _ _ hR
      simp only [simulateQ_pure, StateT.run_pure]
      refine ⟨GuardedQueriesWithin.pure _ _, fun r hr => ?_⟩
      simp only [gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure,
        Set.mem_singleton_iff, Option.some.injEq] at hr
      subst hr
      exact ⟨c0, c1, by omega, by omega, by omega, hR⟩
  | query_bind q mx ih =>
      intro n c0 c1 r0 r1 s hsum hc0 hc1 hb hb0 hb1 hG hR
      rw [isQueryBoundP_query_bind_iff] at hb hb0 hb1
      simp only [AllGameQueries, construct_query_bind] at hG
      rcases q with u | t
      · have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s) =
            liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
              fun v => (simulateQ (wireHandlerImpl R.handle) (mx v)).run s := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hb' := fun v => hb.2 v
        have hb0' := fun v => hb0.2 v
        have hb1' := fun v => hb1.2 v
        dsimp only [isGameKind0B, isGameKindNonzeroB, Sum.isRight] at hb' hb0' hb1'
        simp only [Bool.false_eq_true, ↓reduceIte] at hb' hb0' hb1'
        refine ⟨?_, ?_⟩
        · unfold GuardedQueriesWithin
          rw [run_simulateQ_ansGuard_inl]
          simp only [WireQueriesWithin, construct_query_bind]
          exact fun v => (ih v n c0 c1 r0 r1 s hsum hc0 hc1 (hb' v) (hb0' v) (hb1' v) (hG v) hR).1
        · intro r hr
          simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
            mem_support_bind_iff] at hr
          obtain ⟨v, -, hrv⟩ := hr
          exact (ih v n c0 c1 r0 r1 s hsum hc0 hc1 (hb' v) (hb0' v) (hb1' v) (hG v) hR).2 r hrv
      · obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
        have hklt : c0 + c1 < qFuel := by omega
        have hrun : ((simulateQ (wireHandlerImpl R.handle)
            (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s) =
            wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil)) >>= fun v =>
              (simulateQ (wireHandlerImpl R.handle) (mx (Cd.rdec t v.1))).run v.2 := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hrun]
        have hqz : R.handle.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.handle
        by_cases hki : game.kind t = 0
        · have hk0t : isGameKind0B game (.inr t) = true := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = false := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr0 : 0 < r0 := hb0.1
          have hStepQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _
            (hQstep c0 c1 t s hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR)
          rw [hqz] at hStepQ
          refine ⟨(GuardedQueriesWithin.bind hStepQ (n₂ := 0) fun v hv => ?_).mono (by omega), ?_⟩
          · have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' (c0 + 1) c1 (r0 - 1) r1 v.2
              (by omega) (by omega) hc1 (by simpa using hb.2 _) (hb0.2 _) (hb1 _)
              (hG.2 _) hRv).1
          · intro r hr
            obtain ⟨v, hv, hrv⟩ := gsupp_bind_elim hr
            have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun _ => by omega)
              (fun h => absurd hki h) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' (c0 + 1) c1 (r0 - 1) r1 v.2
              (by omega) (by omega) hc1 (by simpa using hb.2 _) (hb0.2 _) (hb1 _)
              (hG.2 _) hRv).2 r hrv
        · have hk0t : isGameKind0B game (.inr t) = false := by simp [isGameKind0B, hki]
          have hk1t : isGameKindNonzeroB game (.inr t) = true := by simp [isGameKindNonzeroB, hki]
          rw [hk0t] at hb0; rw [hk1t] at hb1
          simp only [↓reduceIte, not_true_eq_false, false_or, Bool.false_eq_true, not_false_eq_true,
            true_or, true_and] at hb0 hb1
          have hr1 : 0 < r1 := hb1.1
          have hStepQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.handle _
            (hQstep c0 c1 t s hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR)
          rw [hqz] at hStepQ
          refine ⟨(GuardedQueriesWithin.bind hStepQ (n₂ := 0) fun v hv => ?_).mono (by omega), ?_⟩
          · have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' c0 (c1 + 1) r0 (r1 - 1) v.2
              (by omega) hc0 (by omega) (by simpa using hb.2 _) (hb0 _) (hb1.2 _)
              (hG.2 _) hRv).1
          · intro r hr
            obtain ⟨v, hv, hrv⟩ := gsupp_bind_elim hr
            have hRv := hRstep c0 c1 s t hklt (by omega) (by omega) (fun h => absurd h hki)
              (fun _ => by omega) hG.1 hR v hv
            simp only [hki, ↓reduceIte, Nat.add_zero] at hRv
            exact (ih (Cd.rdec t v.1) n' c0 (c1 + 1) r0 (r1 - 1) v.2
              (by omega) hc0 (by omega) (by simpa using hb.2 _) (hb0 _) (hb1.2 _)
              (hG.2 _) hRv).2 r hrv

/-- **One-stop 2-kind `GuardedQueriesWithin` (`wt = 0`) builder on `wireRedR`!** -/
theorem wireRedR_queriesWithin_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (game : GameWireCodec G)
    (Q_in : G.Domain → Prop) (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if game.kind t = 0 then 1 else 0)
          (c1 + if game.kind t = 0 then 0 else 1) v.2)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ c0 c1 t s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (game.kind t = 0 → c0 < m0) → (game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ c0 c1 s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Reach2 c0 c1 s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (oa : OracleComp (unifSpec + G) aOut.denote)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B game q = true) m0)
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB game q = true) m1)
    (hG : AllGameQueries Q_in oa) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireRedR R (fun _ => oa) x) := by
  unfold wireRedR wireRed
  have hqi : R.init.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.init
  have hqf : R.finish.queries (fun _ => 0) (fun _ => 0) = 0 := queries_zero R.finish
  have hInitQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.init _ hQinit
  rw [hqi] at hInitQ
  refine (GuardedQueriesWithin.bind hInitQ (n₂ := 0) fun p hp => ?_).mono (by omega)
  have hloop := wireHandlerImpl_reach2_and_queries_zero A Q R game Q_in Reach2 qFuel m0 m1
    hRstep hQstep oa qFuel 0 0 m0 m1 p.2 (by omega) (by omega) (by omega) hQ hQ0 hQ1 hG
    (hRinit p hp)
  refine (GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r hr => ?_).mono (by omega)
  obtain ⟨c0', c1', hc0', hc1', hsum', hR'⟩ := hloop.2 r hr
  have hFinQ := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) R.finish _
    (hQfin c0' c1' r.2 r.1 hc0' hc1' hsum' hR')
  rwa [hqf] at hFinQ

end SimExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim
