/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.LeafAllWalk

/-!
# `canonAuTGdhR` handle step lemmas (`AuthGdhDynXStep`)

Untrusted, proof-side only.

Packages the `AuthGdhDynXArms` handle facts (stated for an abstract encoded query `x` with explicit
levels) at the real encoded query `(authCodec S).qenc t`, using `AuthGdhQencLev` to discharge the
query-side `ValLev` / `NatLN` premises from the caller's `encQ` length bound.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdhN0 auTGdhD
  auTGdhSetupSum AuTGdhStOK auTGdh_stStep_of)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (auTGdh_qencLev auTGdh_qencLN)

/-- `q_cap + auTGdhSetupSum S ≤ auTGdhN0 S b q_cap`. -/
theorem qcap_setup_le_N0 (S : Setup) (b : QueryBudget) (q_cap : ℕ) :
    q_cap + auTGdhSetupSum S ≤ auTGdhN0 S b q_cap := by
  unfold auTGdhN0; omega

/-- **State step** for `canonAuTGdhR`: from `AuTGdhStOK … N s` (with `N₀ ≤ N`) and the caller's
`encQ` bound, every guarded successor state is `AuTGdhStOK … (N + D)`. -/
theorem auTGdh_stStep (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap)
    {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhStOK S b q_cap (N + auTGdhD S b) v.2 := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  exact auTGdh_stStep_of S b hw0 hL hsum hxV hxN hN0 hs

/-! ## `AuthSigDdhDomShort` across `canonKiTruncQuery` -/

section QShort

open _root_.ReductionDsl (Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths PBT canonAuthPTagQuery canonAuthSigDdhQuery tightWidths widenAeadDom widenPBE_eval
  widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)

private theorem widenSpqrRecvDom_eval_eq' {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenAeadDom_eval_eq' {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

/-- `canonAuthSigDdhQuery W` preserves `AuthSigDdhDomShort` on every in-range tag. -/
theorem compQFit_canonAuthSigDdhQuery_domShort (W : CanonWidths)
    (A : AnsPred pqAuthSigAndDdhIface) (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hdom : AuthSigDdhDomShort B_spqr B_pt B_ct g (e.eval ρ)) :
    compQFit A (AuthSigDdhDomShort B_spqr B_pt B_ct) (canonAuthSigDdhQuery W g e) ρ := by
  rcases g with t | (m | ⟨⟩)
  · have ht : AuthPTagInRange W t := hg
    have hdom' : AuthDomShort B_spqr B_pt B_ct t (e.eval ρ) := hdom
    rcases t with t | t
    · cases t <;> exact trivial
    · cases t with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact trivial
      | spqrInitSend p c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; exact hdom'
          · exact ⟨hdom', fun _ _ => trivial⟩
      | spqrInitRecv p c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hp
          · subst hp
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
            rw [widenSpqrRecvDom_eval_eq' ht.2]; exact hdom'
          · refine ⟨?_, fun _ _ => trivial⟩
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
              ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ)
            rw [widenSpqrRecvDom_eval_eq' ht.2]; exact hdom'
      | aeadEnc a m c =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hc
          · subst hc
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadEnc W.encA W.encM W.encC)))
              ((widenAeadDom a m W.encA W.encM e).eval ρ)
            rw [widenAeadDom_eval_eq' ht.1 ht.2.1]; exact hdom'
          · refine ⟨?_, fun _ _ => trivial⟩
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadEnc W.encA W.encM W.encC)))
              ((widenAeadDom a m W.encA W.encM e).eval ρ)
            rw [widenAeadDom_eval_eq' ht.1 ht.2.1]; exact hdom'
      | aeadDec a c m =>
          simp only [canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with hm
          · subst hm
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadDec W.decA W.decC W.decM)))
              ((widenAeadDom a c W.decA W.decC e).eval ρ)
            rw [widenAeadDom_eval_eq' ht.1 ht.2.1]; exact hdom'
          · refine ⟨?_, fun _ _ => trivial⟩
            change (AuthDomShort B_spqr B_pt B_ct (.inr (.aeadDec W.decA W.decC W.decM)))
              ((widenAeadDom a c W.decA W.decC e).eval ρ)
            rw [widenAeadDom_eval_eq' ht.1 ht.2.1]; exact hdom'
  · exact trivial
  · exact trivial

/-- `canonAuTruncQuery W` preserves `AuthSigDdhDomShort` on every in-range tag. -/
theorem compQFit_canonKiTruncQuery_domShort (W : CanonWidths)
    (A : AnsPred pqAuthSigAndDdhIface) (B_spqr B_pt B_ct : ℕ) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hdom : AuthSigDdhDomShort B_spqr B_pt B_ct g (e.eval ρ)) :
    compQFit A (AuthSigDdhDomShort B_spqr B_pt B_ct) (canonAuTruncQuery W g e) ρ := by
  have h := compQFit_canonAuthSigDdhQuery_domShort W A B_spqr B_pt B_ct g hg e ρ hdom
  rcases g with (t | t) | (m | ⟨⟩)
  · cases t with
    | isCanonical => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
    | _ => exact ⟨h, fun _ _ => trivial⟩
  · exact h
  · exact ⟨h, fun _ _ => trivial⟩
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩

end QShort

/-! ## `qShortStep` and `fitsStep` -/

section StepFits

open _root_.MainSecurity (Fits)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths AuthSigDdhTagInRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv auAuthSigDdhCapG_canon_eq
  sumCapsComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdh_handle_post auGdh_handle_sound
  auGdh_handle_truncArgLen canonKiTruncQuery_gsupp_leafG checkPostGen_truncArgLen
  compFitsW_canonKiTruncReSamp_authG pqBaseSampFn_support_subsetG)

private theorem hN_of_N0 {S : Setup} {b : QueryBudget} {q_cap N : ℕ}
    (hN0 : auTGdhN0 S b q_cap ≤ N) :
    9000000000 + 10 * (q_cap / 9) + sumCapsComp (clampIn1 (a1g2KindProgH S b)).handle ≤ N := by
  unfold auTGdhN0 at hN0; omega

/-- **Query shortness step**: every query issued by the `canonAuTGdhR` handle satisfies
`AuthSigDdhDomShort (2 ^ 17)³`, provided the per-query wire cap satisfies `q_cap / 9 ≤ 2 ^ 17`. -/
theorem auTGdh_qShortStep (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hq17 : q_cap / 9 ≤ 2 ^ 17) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s) :
    compQFit (auTGdhAns w hw0) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have hq := (auGdh_handle_post S b hsum (hq17.trans (by norm_num)) hs.1 hxV (hN_of_N0 hN0)
    hs.2 hxN).2
  exact (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.compQFit_reSampC_iff
    (pqBaseSampFn w hw0)
    (fun s x => OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) _ _ _ _).mpr
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort.compQFit_mapQueryComp_in
      (fun g e => canonAuTruncQuery tightWidths g e) (AuthSigDdhTagInRange tightWidths)
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuSigQArgInv (q_cap / 9) false) (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (fun g hg e ρ' => canonKiTruncQuery_gsupp_leafG tightWidths _
        (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) g hg e ρ')
      (fun g hg e ρ' h => compQFit_canonKiTruncQuery_domShort tightWidths _ _ _ _ g hg e ρ'
        (h.2.2.1 hq17))
      _ (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _ hq)

/-- **Fits step** for `canonAuTGdhR` at the real word width `w`, from the `CheckPostGen.sound`
width premises (`hbFits`, `hioFits`) and the index fit `hNF : Fits w (N + D + 1)`. -/
theorem auTGdh_fitsStep_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ q_cap) {s : (a1g2KindProgH S b).σ.denote}
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  obtain ⟨L1, L2, L3, hsum, hxV⟩ := auTGdh_qencLev S t ht
  have hxN := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono
    ((qcap_setup_le_N0 S b q_cap).trans hN0) _ (auTGdh_qencLN S t ht)
  have H := auGdh_handle_sound S b hsum hL hs.1 hxV (hN_of_N0 hN0) hs.2 hxN hbFits hioFits hNF
  have hQ := auGdh_handle_truncArgLen S b hsum hL hs.1 hxV
  have hwr : WidenRoom w (4000000 + 10 * (q_cap / 9)) := by
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩
    · omega
    · omega
  have hcap : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 := fun g =>
    auAuthSigDdhCapG_le (by norm_num [authAnsCap]) g
  have hcapW : ∀ g, WidenRoom w (auAuthSigDdhCapG authAnsCap g / 9) := fun g => by
    have hg := hcap g
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩
    · omega
    · omega
  have hcapF : ∀ g, Fits w (auAuthSigDdhCapG authAnsCap g) := fun g => by
    have hg := hcap g
    exact lt_of_le_of_lt (by omega) hbFits
  exact compFitsW_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG authAnsCap)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) (by omega) hwr
    (fun _ => hcapW _) (fun g _ => hcapF g) (fun g _ => hcapW g) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).handle _ hQ H.2.2

theorem auGdh_compLNOk_finish (S : Setup) (b : QueryBudget) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.compLNOk
      (clampIn1 (a1g2KindProgH S b)).finish = true := by
  kernel_rfl

theorem auGdh_compDelta_finish (S : Setup) (b : QueryBudget) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.compDelta
      (clampIn1 (a1g2KindProgH S b)).finish = 0 := by
  kernel_rfl

theorem auGdh_envLevCapOk_finish :
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.envLevCapOk
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.EnvLevShp.cons
        Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.auGdhStShp
        (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.EnvLevShp.cons (t := .bool) ()
          .nil)) = true := by
  kernel_rfl

/-- **Fits at finish** for `canonAuTGdhR` at the real word width `w`. -/
theorem auTGdh_fitsFin_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) {s : (a1g2KindProgH S b).σ.denote} (bv : Bool)
    (hN0 : auTGdhN0 S b q_cap ≤ N) (hs : AuTGdhStOK S b q_cap N s)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).finish (.cons s (.cons bv .nil)) := by
  have hqN : 9000000000 + 10 * (q_cap / 9) + q_cap +
      sumCapsComp (clampIn1 (a1g2KindProgH S b)).finish ≤ N := by
    have := hN0; unfold auTGdhN0 at this; omega
  have hqF : 9000000000 + 10 * (q_cap / 9) +
      sumCapsComp (clampIn1 (a1g2KindProgH S b)).finish ≤ N := by omega
  have hNF' : Fits w (N + Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.compDelta
      (clampIn1 (a1g2KindProgH S b)).finish + 1) := by
    rw [auGdh_compDelta_finish]; exact lt_of_le_of_lt (by omega) hNF
  have H := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.CheckPostGen.sound
    (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL
    (by omega) (by omega) (by omega) le_rfl (by omega) hbFits hioFits false
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.auGdh_capSend (fun _ => le_rfl)
    (.leaf (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.auGdh_cert_finish S b))
    (.cons s (.cons bv .nil)) N (by exact hqF) hNF' auGdh_envLevCapOk_finish
    ⟨hs.1, trivial, trivial⟩ ⟨hs.2, trivial, trivial⟩ (auGdh_compLNOk_finish S b)
  have hQ := (checkPostGen_truncArgLen
    (L1 := 0) (L2 := 0) (L3 := 0) (L := q_cap / 9) (L4 := q_cap / 9) (by norm_num) hL
    (by omega) (by omega) (by omega) le_rfl (by omega) false
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.auGdh_capSend (fun _ => le_rfl)
    (.leaf (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms.auGdh_cert_finish S b))
    (.cons s (.cons bv .nil)) auGdh_envLevCapOk_finish ⟨hs.1, trivial, trivial⟩).2
  have hwr : WidenRoom w (4000000 + 10 * (q_cap / 9)) := by
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩
    · omega
    · omega
  have hcap : ∀ g, auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 := fun g =>
    auAuthSigDdhCapG_le (by norm_num [authAnsCap]) g
  have hcapW : ∀ g, WidenRoom w (auAuthSigDdhCapG authAnsCap g / 9) := fun g => by
    have hg := hcap g
    refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hioFits, lt_of_le_of_lt ?_ hbFits⟩
    · omega
    · omega
  have hcapF : ∀ g, Fits w (auAuthSigDdhCapG authAnsCap g) := fun g => by
    have hg := hcap g
    exact lt_of_le_of_lt (by omega) hbFits
  exact compFitsW_canonKiTruncReSamp_authG tightWidths (auAuthSigDdhCapG authAnsCap)
    (pqBaseSampFn w hw0) (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) (by omega) hwr
    (fun _ => hcapW _) (fun g _ => hcapF g) (fun g _ => hcapW g) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).finish _ hQ H.2.2

end StepFits

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep
