/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainFromPhases2  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: restricted two-stage chain halting from `CodecHoles2PWNYB`

Untrusted. The two-stage analogue of `T1Phases.chainHaltsWhere_of_codecHolesRB`: instantiates
`ChainFromPhases2.chain2Where_of_phasesR` for `compileRed2B B w E EC R (codecRC2PW …)` with the
word-bounded two-stage codec holes `CodecHoles2PWNYB`, per input `x`.

The trusted continuation facts need decode *success* at the init output (`cAIn`), at the
challenge bits of a `handlePre` exit (`cCh`, after the word shift), at the `chDone` output (`cCh`)
and at the finish output (`cOut`). The holes' `serInit` / `serPre` / `serCD` / `serFin` facts only
record `decodeOut`, so the "D" variants `serInitD` / `serPreD` / `serCDD` / `serFinD` restate them
with decode success in place of the `decodeOut` equation. The phase relations here only carry
decode success and the heap invariants (`Inv1N` / `Inv2N` / `InvPN`); the response/challenge
`decodeOut` equations are not needed for halting.

The `resume` serializer obligation of the holes is indexed by a game query `t` with `Q_in t`; the
response decoder is irrelevant for halting, so any such `t` will do (`hQne`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.T2Phases

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot TwoStageWireSpec wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Phase (SerOK Hmax InvN)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode desSerOK_init)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP phaseOKG_of_genOKC
  desSerOKG_of_desSerOK desSerOK_handle_gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V
  desSerOK_cdVR desSerOK_resV desSerOK_fin2VR)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (CodecHoles2PWNYB codecRC2PW
  desSerOK_preVWR)
open Computational.Proofs.WordRAM.Form1.ChainHalts2Where (Chain2HaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.ChainFromPhases2 (chain2Where_of_phasesR)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted two-stage chain halting for `compileRed2B … (codecRC2PW …)` from per-input
`CodecHoles2PWNYB`**, plus the decode-success ("D") restatements of the four serializer holes
whose outputs the trusted chain decodes. -/
theorem chain2HaltsWhere_of_codecHoles2PW {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S) (FB HB dst xI xP xC xR xO xF Δ Kw : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Reach1 Reach2 : rIn.denote → Nat → R.σ.denote → Prop)
    (ReachP : rIn.denote → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ n steps₁ steps₂ : Nat) (hw2 : 2 ≤ w)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hQ : ∀ t : G.Domain, (ws.game.encQ t).length ≤ n → Q_in t)
    (hY : ∀ y : rIn2.denote, (ws.cIn₂.encode y).length ≤ n → YOK y)
    (hQne : ∃ t, Q_in t)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hT₁ : (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tInit +
      q₁ * (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tPre +
      (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tCD ≤ steps₁)
    (hT₂ : (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tRes +
      q₂ * (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tPost +
      (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).tFin ≤ steps₂)
    (h : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      CodecHoles2PWNYB B w M enc A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR
        xO xF Δ Kw ws (Reach1 x) (Reach2 x) (ReachP x) q₁ q₂ x)
    (serInitD : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∃ Out : List Bool → aIn.denote → Prop,
        SerOK (spec := wireSpec I) w M enc
          (compilePhase w E EC
            (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).init R.init)
          (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
          (Hmax HB Δ (q₁ + q₂ + 1)) ccI.tS aIn Out ∧
        ∀ bs r, Out bs r → (ws.cAIn.decode bs).isSome = true)
    (serPreD : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k t s, Q_in t → k < q₁ → Reach1 x (k + 1) s →
      ∃ (P_out : (Ty.sum Cd.R ch).denote → Prop) (Out : List Bool → (Ty.sum Cd.R ch).denote → Prop),
        (∀ r s', Sum.inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))
          → P_out (.inl r)) ∧
        (∀ c pv s', Sum.inr (c, pv, s') ∈
            gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) → P_out (.inr c)) ∧
        SerOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC
            (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).pre
              R.handlePre)
          (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2) (ccP.serLen (.sum Cd.R ch)) HB
          (Hmax HB Δ (q₁ + q₂ + 1)) ccP.tS (.sum Cd.R ch) P_out Out ∧
        (∀ bs r s', Sum.inl (r, s') ∈
            gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          Out bs (.inl r) → ∃ resp, bs = wordBits w 0 ++ resp) ∧
        (∀ bs c pv s', Sum.inr (c, pv, s') ∈
            gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
          Out bs (.inr c) →
          ∃ chBits, bs = wordBits w 1 ++ chBits ∧
            (ws.cCh.decode (chBits ++ List.replicate (w - 1) false)).isSome = true) ∧
        (∀ v (us : List Nat), P_out v → Out (us.flatMap (wordBits w)) v → us.length ≤ Kw))
    (serCDD : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k s b, k ≤ q₁ → Reach1 x k s →
      ∃ (P_out : ch.denote → Prop) (Out : List Bool → ch.denote → Prop),
        (∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), P_out v) ∧
        SerOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC
            (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).cd R.chDone)
          (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) (ccC.serLen ch) HB
          (Hmax HB Δ (q₁ + q₂ + 1)) ccC.tS ch P_out Out ∧
        ∀ bs v, v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))) →
          Out bs v → (ws.cCh.decode bs).isSome = true)
    (serFinD : ∀ x : rIn.denote, (ws.cIn₁.encode x).length ≤ n →
      ∀ k s b y, YOK y → k ≤ q₂ → Reach2 x k s →
      ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
        (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))), P_out v) ∧
        SerOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC
            (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw).fin R.finish)
          (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (ccF.serLen out) HB
          (Hmax HB Δ (q₁ + q₂ + 1)) ccF.tS out P_out Out ∧
        ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))) →
          Out bs v → (ws.cOut.decode bs).isSome = true) :
    Chain2HaltsWithinWhere P P ws
      (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw))
      w M q₁ q₂ n (steps₁ + steps₂ + n + 2) := by
  obtain ⟨t₀, ht₀⟩ := hQne
  refine chain2Where_of_phasesR R w M enc A _ _ _ _ _ _ _ _ _ _ _ _ ws
    (fun _ k snap s => Inv1N w enc HB Δ q₁ q₂ R.σ k snap s)
    (fun _ k snap s => Inv2N w enc HB Δ q₁ q₂ R.σ k snap s)
    (fun _ snap pv s => InvPN w enc HB Δ q₁ q₂ R.π R.σ snap pv s)
    Reach1 Reach2 ReachP q₁ q₂ n steps₁ steps₂ hw2 P hPA hT₁ hT₂
    -- init
    (fun v : aIn.denote × R.σ.denote => ((fun _ => true) v.1, v.2))
    (fun _ (p : List Bool × RAMSnapshot numRegs) (z : Bool × R.σ.denote) =>
      (fun bs => (ws.cAIn.decode bs).isSome) p.1 = z.1 ∧
        InvN w enc HB Δ (q₁ + q₂ + 1) R.σ (q₁ + q₂ + 1) p.2 z.2) ?_
    -- handlePre
    (fun _ => id)
    (fun _ k _ (p : List Bool × RAMSnapshot numRegs)
        (o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) =>
      match o with
      | .inl (v, s') =>
          ∃ resp, p.1 = false :: resp ∧ (fun _ => ()) resp = (fun _ => ()) v ∧
            InvN w enc HB Δ (q₁ + q₂ + 1) R.σ (k + q₂ + 1) p.2 s'
      | .inr (c, pv, s') =>
          ∃ chBits, p.1 = true :: chBits ∧
            (fun bs (_ : ch.denote) => (ws.cCh.decode bs).isSome = true) chBits c ∧
            InvN w enc HB Δ (q₁ + q₂ + 1) (.prod R.π R.σ) (q₂ + 1) p.2 (pv, s')) ?_
    -- chDone
    id
    (fun _ s (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
      (fun bs (_ : ch.denote) => (ws.cCh.decode bs).isSome = true) p.1 c ∧
        InvN w enc HB Δ (q₁ + q₂ + 1) R.σ q₂ p.2 s) ?_
    -- resume
    (fun v : Cd.R.denote × R.σ.denote => ((fun _ => ()) v.1, v.2))
    (fun _ (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
      (fun _ => ()) p.1 = z.1 ∧ InvN w enc HB Δ (q₁ + q₂ + 1) R.σ q₂ p.2 z.2)
    (fun _ _ _ hr => hr.2)
    -- handlePost
    (fun _ => id)
    (fun _ k _ (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
      (fun _ => ()) p.1 = (fun _ => ()) v.1 ∧ InvN w enc HB Δ (q₁ + q₂ + 1) R.σ k p.2 v.2)
    (fun _ _ _ _ _ hr => hr.2)
    -- finish
    id
    (fun _ (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
      (fun bs (_ : out.denote) => (ws.cOut.decode bs).isSome = true) p.1 o) ?_
    -- reachability
    (fun x hx => (h x hx).reach.rInit)
    (fun x hx k s hk hR t ht => (h x hx).reach.rPre k s hk hR t (hQ t ht))
    (fun x hx => (h x hx).reach.rCD)
    (fun x hx pv s hR y hy => (h x hx).reach.rRes pv s hR y (hY y hy))
    (fun x hx k s hk hR t ht => (h x hx).reach.rPost k s hk hR t (hQ t ht))
    ?_ ?_ ?_ ?_ ?_ ?_
  -- relation → continuation facts
  · rintro x p v ⟨hd, hinv⟩
    refine ⟨?_, hinv⟩
    obtain ⟨⟨a, rem⟩, he⟩ := Option.isSome_iff_exists.mp hd
    exact ⟨a, rem, he⟩
  · rintro x k t p (⟨r, s'⟩ | ⟨c, pv, s'⟩) hr
    · obtain ⟨resp, h1, -, hinv⟩ := hr
      exact ⟨⟨resp, h1⟩, hinv⟩
    · obtain ⟨chBits, h1, hd, hinv⟩ := hr
      obtain ⟨⟨c', rem⟩, he⟩ := Option.isSome_iff_exists.mp hd
      exact ⟨⟨chBits, h1, c', rem, he⟩, hinv⟩
  · rintro x s p c ⟨hd, hinv⟩
    obtain ⟨⟨c', rem⟩, he⟩ := Option.isSome_iff_exists.mp hd
    exact ⟨⟨c', rem, he⟩, hinv⟩
  · rintro x p o hd
    obtain ⟨⟨y, rem⟩, he⟩ := Option.isSome_iff_exists.mp hd
    exact ⟨y, rem, he⟩
  -- init
  · intro x hx
    have hh := h x hx
    obtain ⟨XI, hXI, hXIb⟩ := hh.xInit
    have gI := (hh.gen hB hw).init hXI
    obtain ⟨DI, hDI, hDIx, hIIx⟩ := hh.desInit
    obtain ⟨OI, hOI, hOIo⟩ := serInitD x hx
    exact phaseOKG_of_genOKC gI _ (le_refl _) _ _ _ hXIb _ _
      (desSerOKG_of_desSerOK
        (desSerOK_init w M enc ccI FB HB dst _ Δ (q₁ + q₂ + 1) xI _ _ _ (gI.1 _ _ _) DI
          (fun bs => (ws.cAIn.decode bs).isSome) (fun _ => true) OI hh.widthI hh.layInit
          hh.ΔInit hDI hOI hOIo _ x hIIx hDIx))
      hh.fitsInit
  -- handlePre
  · intro x hx k t snap s hk ht hinv hR
    have hh := h x hx
    have hQt := hQ t ht
    obtain ⟨XP, hXP, hXPb⟩ := hh.xPre
    have gP := (hh.gen hB hw).handlePre hXP
    obtain ⟨DP, hDP, hDPt⟩ := hh.desPre
    obtain ⟨PP, OP, hPL, hPR, hOP, hOPL, hOPR, hK⟩ := serPreD x hx k t s hQt hk hR
    have hV := desSerOK_preVWR w M enc ccP FB HB dst _ Δ (q₁ + q₂ + 1) xP _ _ Kw (π := R.π) _
      (gP.1 _ _ _) DP (fun _ => ()) (fun _ => ())
      (fun bs (_ : ch.denote) => (ws.cCh.decode bs).isSome = true) OP PP _ hPL hPR hh.widthP
      hh.layPre hh.ΔPre hDP hOP hh.hKw hK
      (fun bs r s' hg ho => by
        obtain ⟨resp, h1⟩ := hOPL bs r s' hg ho
        exact ⟨resp, h1, rfl⟩)
      hOPR ((k + 1) + q₂ + 1) (k + q₂ + 1) (q₂ + 1) (by omega) (by omega) (by omega) snap s
      hinv _ _ (hDPt t hQt).2 (hDPt t hQt).1
    refine phaseOKG_of_genOKC gP _ (le_refl _) _ _ _ (hXPb k t snap s hQt hk hinv hR) _ _
      (desSerOKG_of_V (A := A) (cm := R.handlePre) (Eq.mp ?_ hV))
      (hh.fitsPre k t snap s hQt hk hinv hR)
    congr 1
    funext p o
    rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩ <;> rfl
  -- chDone
  · intro x hx k snap s b hk hb hinv hR
    have hh := h x hx
    obtain ⟨XC, hXC, hXCb⟩ := hh.xCD
    have gC := (hh.gen hB hw).chDone hXC
    obtain ⟨DC, hDC, hDCb⟩ := hh.desCD
    obtain ⟨PC, OC, hPC, hOC, hOCo⟩ := serCDD x hx k s b hk hR
    exact phaseOKG_of_genOKC gC _ (le_refl _) _ _ _ (hXCb k snap s b hk hinv hR) _ _
      (desSerOKG_of_V (A := A) (cm := R.chDone)
        (desSerOK_cdVR w M enc ccC FB HB dst _ Δ (q₁ + q₂ + 1) xC _ _ _ (gC.1 _ _ _) DC
          (fun bs (_ : ch.denote) => (ws.cCh.decode bs).isSome = true) OC PC _ hPC hh.widthC
          hh.layCD hh.ΔCD hDC hOC hOCo (k + q₂ + 1) q₂ (by omega) (by omega) snap s hinv _ b
          (hDCb b).2 (hDCb b).1))
      (hh.fitsCD k snap s b hk hinv hR)
  -- resume
  · intro x hx snap pv s y hy hinv hR
    have hh := h x hx
    have hYy := hY y hy
    obtain ⟨XR, hXR, hXRb⟩ := hh.xRes
    have gR := (hh.gen hB hw).resume hXR
    obtain ⟨DR, hDR, hDRy⟩ := hh.desRes
    obtain ⟨PR, OR, hPR, hOR, -⟩ := hh.serRes pv s t₀ y ht₀ hYy hR
    exact phaseOKG_of_genOKC gR _ (le_refl _) _ _ _ (hXRb snap pv s y hYy hinv hR) _ _
      (desSerOKG_of_V (A := A) (cm := R.resume)
        (desSerOK_resV w M enc ccR FB HB dst _ Δ (q₁ + q₂ + 1) xR _ _ _ (gR.1 _ _ _) DR
          (fun _ => ()) (fun _ => ()) OR PR _ hPR hh.widthR hh.layRes hh.hdst hh.ΔRes hDR hOR
          (fun _ _ _ _ => rfl) (q₂ + 1) q₂ (by omega) (by omega) snap pv s hinv _ y
          (hDRy y hYy).2 (hDRy y hYy).1))
      (hh.fitsRes snap pv s y hYy hinv hR)
  -- handlePost
  · intro x hx k t snap s hk ht hinv hR
    have hh := h x hx
    have hQt := hQ t ht
    obtain ⟨XO, hXO, hXOb⟩ := hh.xPost
    have gO := (hh.gen hB hw).handlePost hXO
    obtain ⟨DO, hDO, hDOt⟩ := hh.desPost
    obtain ⟨PO, OO, hPO, hOO, -⟩ := hh.serPost k t s hQt hk hR
    exact phaseOKG_of_genOKC gO _ (le_refl _) _ _ _ (hXOb k t snap s hQt hk hinv hR) _ _
      (desSerOK_handle_gsupp w M enc A ccO FB HB dst _ Δ (q₁ + q₂ + 1) xO _ _ R.handlePost _
        (gO.1 _ _ _) DO (fun _ => ()) (fun _ => ()) PO OO hh.widthO hh.layPost hh.ΔPost hDO k
        (by omega) snap s hinv _ _ (hDOt t hQt).2 (hDOt t hQt).1 hPO hOO (fun _ _ _ _ => rfl))
      (hh.fitsPost k t snap s hQt hk hinv hR)
  -- finish
  · intro x hx k snap s b y hk hb hy hinv hR
    have hh := h x hx
    have hYy := hY y hy
    obtain ⟨XF, hXF, hXFb⟩ := hh.xFin
    have gF := (hh.gen hB hw).finish hXF
    obtain ⟨DF, hDF, hDFby⟩ := hh.desFin
    obtain ⟨PF, OF, hPF, hOF, hOFo⟩ := serFinD x hx k s b y hYy hk hR
    exact phaseOKG_of_genOKC gF _ (le_refl _) _ _ _ (hXFb k snap s b y hYy hk hinv hR) _ _
      (desSerOKG_of_V (A := A) (cm := R.finish)
        (desSerOK_fin2VR w M enc ccF FB HB dst _ Δ (q₁ + q₂ + 1) xF _ _ _ (gF.1 _ _ _) DF
          (fun bs (_ : out.denote) => (ws.cOut.decode bs).isSome = true) OF PF _ hPF hh.widthF
          hh.layFin hh.hdst hh.ΔFin hDF hOF hOFo k (by omega) snap s hinv _ b y
          (hDFby b y hYy).2 (hDFby b y hYy).1))
      (hh.fitsFin k snap s b y hYy hk hinv hR)

end Computational.Proofs.WordRAM.Form1.T2Phases
