/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim

/-!
# Phase Bundle, Touched-Address, Output-Canonicality, & `compQFit` Closers (`AuthCkSimRes`, `#17`)

Untrusted proof module (`std3` axioms only). Assembles `auCkPhaseFacts`, the `< canonSpace`
touched-address closers (`auCk_init_touched_lt`, `auCk_step_touched_lt`, `auCk_fin_touched_lt`),
output canonicality / decode closers (`auCk_step_out_canon`, `auCk_fin_out_dec`), and `AuCkShortDom`
per-phase `compQFit` closers (`auCk_step_qfit`, `auCk_fin_qfit`) from `AuthCkSimCore` and
`AuthCkSimBase5`.
-/

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimRes

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMCfg RAMMacros RAMSnapshot ShortAnsAt ramRunPhase stepFuel)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCkKindFinishC
  prfCkKindHandleC prfCkKindInitC)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit compileRedB)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (AuCkPhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap canonAuCkNatRC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanonHB wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (AuCkShortDom0
  UnboundedAuthSide.toParam)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a (AuCkReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase5 (canonAuCk_finish_ok
  canonAuCk_handle_ok canonAuCk_init_qfit_reach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (compQFit_mono_ans_dom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkShortDom auCkAns auCkDelta0
  auCkDelta1 auCkDeltaInit auCkDynReach_of auCkHm auCk_fin_core auCk_init_core auCk_step_core)

attribute [local irreducible] prfCkKindInitC prfCkKindHandleC prfCkKindFinishC

private theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

private theorem ckIn_len_le_of_encode {S : Setup} {n : ℕ} (hn20 : n ≤ 2 ^ 20) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20 := by
  have henc : (ckWire (authGame S)).cIn.encode x = BitCodec.encode x.1 ++ BitCodec.encode x.2 := rfl
  rw [henc, List.length_append] at hx
  have h1 := bytes_encode_length x.1
  have h2 := bytes_encode_length x.2
  unfold authNIO at hx
  omega

private theorem auCkShortDom0_imp (g : AuthPTag) (x : g.dom.denote) (h : AuCkShortDom0 g x) :
    AuCkShortDom g x := by
  rcases g with t | t <;> cases t <;> exact h

@[expose] def auCkInv {S : Setup} {b : QueryBudget} {w n : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuCkR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (auCkDeltaInit S b w hw0 n)
    (auCkDelta0 S b n) (auCkDelta1 S b n)
    (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) (auCkHm S b n)
    (canonAuCkR S b w hw0).σ snap s

@[expose] def auCkReach {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) (q_cap : ℕ)
    (k : ℕ) (rem : Fin 2 → ℕ)
    (s : (canonAuCkR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ authKindCounts b 0 ∧
  rem 1 ≤ authKindCounts b 1 ∧
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
  AuCkReach S b q_cap ((authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1)) s

private theorem rem_step_counts {S : Setup} (b : QueryBudget) {k : ℕ} {rem : Fin 2 → ℕ}
    {t : AuthQuery S} {kk : Fin 2} (hkind : (authGame S).kind t = kk.val) (hrem : 0 < rem kk)
    (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1)
    (hsum : (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + (k + 1) ≤ b.q_total) :
    let c0 := authKindCounts b 0 - rem 0
    let c1 := authKindCounts b 1 - rem 1
    let rem' := Function.update rem kk (rem kk - 1)
    c0 + c1 < b.q_total ∧
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) ∧
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) ∧
    rem' 0 ≤ authKindCounts b 0 ∧
    rem' 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem' 0) + (authKindCounts b 1 - rem' 1) + k ≤ b.q_total ∧
    authKindCounts b 0 - rem' 0 = c0 + (if (authGame S).kind t = 0 then 1 else 0) ∧
    authKindCounts b 1 - rem' 1 = c1 + (if (authGame S).kind t = 0 then 0 else 1) := by
  fin_cases kk
  · simp only [Fin.zero_eta] at hkind hrem ⊢
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hu0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self 0 _ rem
    have hu1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 :=
      Function.update_of_ne h01.symm _ rem
    rw [hu0, hu1]
    have hkind0 : (authGame S).kind t = 0 := hkind
    simp only [hkind0, ↓reduceIte]
    refine ⟨by omega, fun _ => by omega, fun hne => absurd rfl hne, by omega, hr1, by omega,
      by omega, by omega⟩
  · simp only [Fin.mk_one] at hkind hrem ⊢
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hu1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self 1 _ rem
    have hu0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 :=
      Function.update_of_ne h10.symm _ rem
    rw [hu0, hu1]
    have hne : (authGame S).kind t ≠ 0 := by
      have : (authGame S).kind t = 1 := hkind
      omega
    simp only [hne, ↓reduceIte]
    refine ⟨by omega, False.elim, fun _ => by omega, hr0, by omega, by omega,
      by omega, by omega⟩

/-- Bundled `AuCkPhaseFacts` for canonical `Auth.ck` under `UnboundedAuthSide`. -/
@[expose] noncomputable def auCkPhaseFacts (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    AuCkPhaseFacts S b hs.1.1 n sEnc (auCkAns w (by have := hs.1.1; omega)) :=
  let hSide := UnboundedAuthSide.toParam hs
  let D := auCkDynReach_of hs
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  { Inv := auCkInv (S := S) (b := b) (n := n) hw0
    Reach := auCkReach (S := S) (b := b) hw0 n
    init := fun x hx => by
      have hI := (auCk_init_core hSide x hx (ckIn_len_le_of_encode hs.2.2.1 x hx)).1
      exact phaseOKG_mono_rel (Rel₂ := fun p q =>
          ((ckWire (authGame S)).withBridge (wireBridgeT (kiPrJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
            auCkInv (S := S) (b := b) (n := n) hw0 b.q_total (authKindCounts b) p.2 q.2)
        hI fun _ _ ⟨hd, hinv⟩ =>
          ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩
    reachInit := fun x _ v hv =>
      ⟨le_rfl, le_rfl, by simp,
        by simpa only [Nat.sub_self, Nat.add_zero] using
          (canonAuCk_init_qfit_reach hSide x).2 n v hv⟩
    step := fun k rem snap s t kk hk hrem hlen hInv hRc => by
      obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      have hS := (auCk_step_core hSide D snap s t (Nat.sub_le _ _) (Nat.sub_le _ _)
        hlt hk0 hk1 hlen hN hR2).1
      exact phaseOKG_mono_rel (Rel₂ := fun p v =>
          (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
            auCkInv (S := S) (b := b) (n := n) hw0 k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        hS fun _ _ ⟨hd, hN'⟩ =>
          ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩
    reachStep := fun k rem s t kk hk hrem hlen hRc v hv => by
      obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
      obtain ⟨hlt, _, _, hr0', hr1', hsum', he0, he1⟩ :=
        rem_step_counts b hk hrem hr0 hr1 hsum
      refine ⟨hr0', hr1', hsum', ?_⟩
      rw [he0, he1]
      have h1 := ((canonAuCk_handle_ok hSide le_rfl hlt hR2 t hlen).2.2.1 v hv).2.1
      have heq : (authKindCounts b 0 - rem 0 + if (authGame S).kind t = 0 then 1 else 0) +
          (authKindCounts b 1 - rem 1 + if (authGame S).kind t = 0 then 0 else 1) =
          (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + 1 := by
        split_ifs <;> omega
      rwa [heq]
    fin := fun k rem snap s c₀ _ hInv hRc => by
      obtain ⟨_, _, hsum, hN⟩ := hInv
      obtain ⟨_, _, _, hR2⟩ := hRc
      exact (auCk_fin_core hSide D snap s c₀ (Nat.sub_le _ _) (Nat.sub_le _ _)
        (by omega) hN hR2).1 }

theorem auCk_init_touched_lt (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : ((ckWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let R0 := compileRedB 35 w (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) (canonAuCkR S b w hw0)
      (canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((ckWire (authGame S)).cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) :=
  (auCk_init_core (UnboundedAuthSide.toParam hs) x hx (ckIn_len_le_of_encode hs.2.2.1 x hx)).2

theorem auCk_step_touched_lt (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    let rc := canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n)
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuCkR S b w hw0).σ.denote) (t : AuthQuery S) (kk : Fin 2),
      (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((ckWire (authGame S)).game.encQ t).length ≤ n →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step
              (canonAuCkR S b w hw0).handle)
            (stepFuel w (phaseFuel 35 rc.step (canonAuCkR S b w hw0).handle)
              (canonAuthHeadlineFuels S b n).ckKs (ckWire (authGame S)).game t)
            snap ((ckWire (authGame S)).game.encQ t)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) := by
  dsimp only
  intro k rem snap s t kk hk hrem hlen hTch hInv hRc out c_end ho
  obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  obtain ⟨hlt, hk0, hk1, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
  exact (auCk_step_core (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) snap s t
    (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2).2.1 hTch ho

theorem auCk_step_out_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    let rc := canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n)
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuCkR S b w hw0).σ.denote) (t : AuthQuery S) (kk : Fin 2),
      (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((ckWire (authGame S)).game.encQ t).length ≤ n →
      P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc.step
              (canonAuCkR S b w hw0).handle)
            (stepFuel w (phaseFuel 35 rc.step (canonAuCkR S b w hw0).handle)
              (canonAuthHeadlineFuels S b n).ckKs (ckWire (authGame S)).game t)
            snap ((ckWire (authGame S)).game.encQ t)) →
        out = BitCodec.encode ((ckWire (authGame S)).game.decR t out) := by
  dsimp only
  intro k rem snap s t kk hk hrem hlen hInv hRc out c_end ho
  obtain ⟨hr0, hr1, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  obtain ⟨hlt, hk0, hk1, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
  exact (auCk_step_core (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) snap s t
    (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hN hR2).2.2 ho

theorem auCk_fin_touched_lt (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    let R0 := compileRedB 35 w (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) (canonAuCkR S b w hw0)
      (canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuCkR S b w hw0).σ.denote) (c₀ : (Ty.bool (S := pqAtomicSig)).denote),
      ((ckWire (authGame S)).cAOut.encode c₀).length ≤ n →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      P.Inv k rem snap s → P.Reach k rem s →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin
            snap ((ckWire (authGame S)).cAOut.encode c₀)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) := by
  dsimp only
  intro k rem snap s c₀ _ hTch hInv hRc out c_end ho
  obtain ⟨_, _, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  exact (auCk_fin_core (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) snap s c₀
    (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hN hR2).2.1 hTch ho

theorem auCk_fin_out_dec (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    let R0 := compileRedB 35 w (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) (canonAuCkR S b w hw0)
      (canonAuCkNatRC S b hs.1.1 n (canonAuthHeadlineFuels S b n))
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
      (s : (canonAuCkR S b w hw0).σ.denote) (c₀ : (Ty.bool (S := pqAtomicSig)).denote),
      ((ckWire (authGame S)).cAOut.encode c₀).length ≤ n →
      P.Inv k rem snap s → P.Reach k rem s →
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auCkAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none R0.finishP R0.tFin
            snap ((ckWire (authGame S)).cAOut.encode c₀)) →
        ∃ o' tail, (ckWire (authGame S)).cOut.decode out = some (o', tail) := by
  dsimp only
  intro k rem snap s c₀ _ hInv hRc out c_end ho
  obtain ⟨_, _, hsum, hN⟩ := hInv
  obtain ⟨_, _, _, hR2⟩ := hRc
  exact (auCk_fin_core (UnboundedAuthSide.toParam hs) (auCkDynReach_of hs) snap s c₀
    (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hN hR2).2.2 ho

theorem auCk_step_qfit (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuCkR S b w hw0).σ.denote)
      (t : AuthQuery S) (kk : Fin 2),
      (ckWire (authGame S)).game.kind t = kk.val → 0 < rem kk →
      ((ckWire (authGame S)).game.encQ t).length ≤ n →
      P.Reach (k + 1) rem s →
      compQFit
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            auCkAns w hw0 g x y)
        AuCkShortDom
        (canonAuCkR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  intro hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  intro P k rem s t kk hk hrem hlen hRc
  obtain ⟨hr0, hr1, hsum, hR2⟩ := hRc
  obtain ⟨hlt, _, _, _, _, _, _, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
  exact compQFit_mono_ans_dom (I := kiPrJ w hw0) (fun _ _ _ h => h) auCkShortDom0_imp
    (canonAuCkR S b w hw0).handle _
    (((canonAuCk_handle_ok (UnboundedAuthSide.toParam hs) le_rfl hlt hR2 t hlen).2.2.2 hs.2.2.1).2)

theorem auCk_fin_qfit (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let P := auCkPhaseFacts S b hs
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : (canonAuCkR S b w hw0).σ.denote)
      (c₀ : (Ty.bool (S := pqAtomicSig)).denote),
      P.Reach k rem s →
      compQFit
        (fun g x y =>
          ShortAnsAt (wireSpec (kiPrJ w hw0))
            (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
            auCkAns w hw0 g x y)
        AuCkShortDom
        (canonAuCkR S b w hw0).finish (.cons s (.cons c₀ .nil)) := by
  intro hw0
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  intro P k rem s c₀ hRc
  obtain ⟨_, _, _, hR2⟩ := hRc
  exact compQFit_mono_ans_dom (I := kiPrJ w hw0) (fun _ _ _ h => h) auCkShortDom0_imp
    (canonAuCkR S b w hw0).finish _
    (((canonAuCk_finish_ok (UnboundedAuthSide.toParam hs) le_rfl hR2 c₀).2.2 hs.2.2.1).2)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimRes
