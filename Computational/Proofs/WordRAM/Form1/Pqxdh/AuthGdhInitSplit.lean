/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXStep  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.LeafAllWalk

/-!
# `canonAuTGdhR` init lemmas (`AuthGdhInitSplit`)

Untrusted, proof-side only.

`compLNOk` rejects the clamped `Auth.gdh` init as a whole: the role-sampling prefix
(`sampleRole2C` / `bernoulliRatioC`) samples from `.add (.add y1 y2) 1`. So we split it.

* §1 `PostOK` is the `CheckPostGen.sound` conclusion as a composable predicate. It has `bind` /
  `letExpr` / `ite` combinators and a hand-proved bernoulli block (`postOK_bernBlock`).
* §2 `auGdh_init_postOK` applies these to the clamped init: it case-splits on the five `Setup`
  ifs, closes each `compLNOk`-accepted leaf by `CheckPostGen.sound` (`kernel_rfl` certs), and
  proves the bernoulli prefix by hand.
* §3 consumers for `canonAuTGdhR`:
  * `auTGdh_stInit` (state invariant at `auTGdhN0`, at every input; the clamp makes it irrelevant)
  * `auTGdh_qShortInit` (the init issues no queries)
  * `auTGdh_fitsInit_of` (word fits at the real width `w`, from the same explicit `Fits`
    premises as `auTGdh_fitsFin_of`, for `GdhInHonest` inputs).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset mem_gsupp_bind
  mem_gsupp_pure)
open _root_.ReductionDsl (UniformSamplerTag)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv CheckPostGen EnvLN
  EnvLN.mono EnvLN_cons EnvLev EnvLev_cons EnvLevShp NatLN NatLN.mono TyLev ValLev compDelta
  compLNOk envLevCapOk envLevCapOk_cons evalExprLev evalExprLev_capOk evalExprLev_sound exprDelta
  exprLNOk exprLN_fitsW_sound sampIdxCap sample_natLN_fitsW sumCapsComp tyLevCapOk
  valLev_natLN_valFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdh_capSend)

/-! ## 1. `PostOK`: the `CheckPostGen.sound` conclusion, composable with hand-proved pieces -/

section PostOK

/-- Answer predicate of the raw `Auth.gdh` T-arm. -/
abbrev gdhA := nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap)

/-- The conclusion of `CheckPostGen.sound` (at `L1 = L2 = L3 = 0`, `L4 = L`, `tight = false`) as a
predicate on `(sh, c, post)`, so that `compLNOk`-certified pieces can be composed with hand-proved
ones. -/
@[expose] def PostOK (w L : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ)
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (post : TyLev t) : Prop :=
  ∀ (ρ : Env Γ) (N : ℕ), 9000000000 + 10 * L + sumCapsComp c ≤ N → Fits w (N + compDelta c + 1) →
    envLevCapOk sh = true → EnvLev 0 0 0 L sh ρ → EnvLN N ρ →
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA (wireEval c ρ),
      ValLev 0 0 0 L t post v ∧ NatLN (N + compDelta c) t v) ∧
    compQFit gdhA (AuSigQArgInv L false) c ρ ∧ compFitsW w sEnc gdhA c ρ

variable {w L : ℕ}

theorem postOK_of_gen (hL : L ≤ 2 ^ 192) (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (h : CheckPostGen 932068 false sh c post) (hok : compLNOk c = true) :
    PostOK w L sh c post := fun ρ N hB hNF hcap hlev hln =>
  CheckPostGen.sound (L1 := 0) (L2 := 0) (L3 := 0) (L4 := L) (L := L) (by norm_num) hL
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl (by omega) hbFits hioFits false
    auGdh_capSend (fun _ => le_rfl) h ρ N hB hNF hcap hlev hln hok

theorem postOK_bind (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t0}
    {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t} {mid : TyLev t0} {post : TyLev t}
    (hcm : tyLevCapOk t0 mid = true) (hc : PostOK w L sh c mid)
    (hk : PostOK w L (.cons mid sh) k post) :
    PostOK w L sh (.bind c k) post := by
  intro ρ N hB hNF hcap hlev hln
  dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
  obtain ⟨hrc, hqc, hfc⟩ := hc ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln
  have step := fun x hx =>
    hk (.cons x ρ) (N + compDelta c) (by omega) (fits_mono (by omega) hNF)
      (envLevCapOk_cons hcm hcap) (EnvLev_cons (hrc x hx).1 hlev)
      (EnvLN_cons (hrc x hx).2 (EnvLN.mono (by omega) hln))
  refine ⟨fun v hv => ?_, ⟨hqc, fun x hx => (step x hx).2.1⟩,
    ⟨hfc, fun x hx => ⟨valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF)
      (Nat.zero_le L) (Nat.zero_le L) (Nat.zero_le L) le_rfl hcm (hrc x hx).1 (hrc x hx).2,
      (step x hx).2.2⟩⟩⟩
  obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
  obtain ⟨hvpost, hvn⟩ := (step x hx).1 v hv'
  exact ⟨hvpost, NatLN.mono (by omega) _ hvn⟩

theorem postOK_letExpr (hL : L ≤ 2 ^ 192) (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
    {e : Expr pqAtomicOps Γ t0} {se : TyLev t0}
    {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t} {post : TyLev t}
    (he : evalExprLev sh e = some se) (heok : exprLNOk e = true)
    (hk : PostOK w L (.cons se sh) k post) :
    PostOK w L sh (.bind (.ret e) k) post := by
  have hL200 : 0 + 0 + 0 + L ≤ 2 ^ 194 := by omega
  intro ρ N hB hNF hcap hlev hln
  dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
  obtain ⟨hne, hfe⟩ := exprLN_fitsW_sound hL (Nat.zero_le L) (Nat.zero_le L) (Nat.zero_le L)
    le_rfl (by omega) hbFits hioFits _ _ ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln
    he heok
  have hve := evalExprLev_sound hL200 (by omega) _ _ ρ he hlev
  have hce := evalExprLev_capOk _ _ hcap he
  have hvfits := valLev_natLN_valFitsW hbFits (fits_mono (by omega) hNF)
    (Nat.zero_le L) (Nat.zero_le L) (Nat.zero_le L) le_rfl hce hve hne
  obtain ⟨hrk, hqk, hfk⟩ := hk (.cons (Expr.eval _ ρ) ρ) (N + exprDelta e)
    (by omega) (fits_mono (by omega) hNF)
    (envLevCapOk_cons hce hcap) (EnvLev_cons hve hlev)
    (EnvLN_cons hne (EnvLN.mono (by omega) hln))
  refine ⟨fun v hv => ?_, ⟨trivial, fun x hx => ?_⟩, ⟨hfe, fun x hx => ?_⟩⟩
  · obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    rw [mem_gsupp_pure hx] at hv'
    obtain ⟨hvpost, hvn⟩ := hrk v hv'
    exact ⟨hvpost, NatLN.mono (by omega) _ hvn⟩
  · rw [mem_gsupp_pure hx]; exact hqk
  · rw [mem_gsupp_pure hx]; exact ⟨hvfits, hfk⟩

theorem postOK_ite (hL : L ≤ 2 ^ 192) (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t}
    {post : TyLev t}
    (hb : evalExprLev sh b = some ()) (hbok : exprLNOk b = true)
    (hc : PostOK w L sh c post) (hd : PostOK w L sh d post) :
    PostOK w L sh (.ite b c d) post := by
  intro ρ N hB hNF hcap hlev hln
  dsimp only [sumCapsComp, compDelta] at hB hNF ⊢
  obtain ⟨_, hfb⟩ := exprLN_fitsW_sound hL (Nat.zero_le L) (Nat.zero_le L) (Nat.zero_le L)
    le_rfl (by omega) hbFits hioFits _ _ ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln
    hb hbok
  simp only [wireEval, compQFit, compFitsW]
  cases hbv : Expr.eval _ ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hr, hq, hf⟩ := hd ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln
    exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩
  · simp only [↓reduceIte]
    obtain ⟨hr, hq, hf⟩ := hc ρ N (by omega) (fits_mono (by omega) hNF) hcap hlev hln
    exact ⟨fun v hv => ⟨(hr v hv).1, NatLN.mono (by omega) _ (hr v hv).2⟩, hq, hfb, hf⟩

/-- Uniform index sample `< K` (or `0` when `K = 0`) at type `.nat`. -/
abbrev sampIdx {Γ : List (Ty pqAtomicSig)} (K : ℕ) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ .nat :=
  Comp.sample (O := pqAtomicOps) (I := pqAuthSigAndDdhIface) (Γ := Γ)
    (UniformSamplerTag.index K : pqAuthSigAndDdhIface.smp.Samp) .unit

/-- Hand-proved `PostOK` for the 3-sample block of `bernoulliRatioC` (whose final
`.add (.add (v y1) (v y2)) (.litNat 1)` is outside `exprLNOk`): the two inner samples are `≤ K1`,
so their sum fits from `K1 + K1 ≤ sumCapsComp ≤ N`. -/
theorem postOK_bernBlock (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    {Γ : List (Ty pqAtomicSig)} {sh : EnvLevShp Γ} (K0 K1 : ℕ)
    (f : Expr pqAtomicOps (.nat :: .nat :: .nat :: Γ) .bool)
    (hf : ∀ (ρ : Env Γ) (x y1 y2 : ℕ), y1 ≤ K1 → y2 ≤ K1 → Fits w (K1 + K1 + 1) →
      exprFitsW w sEnc f (.cons y2 (.cons y1 (.cons x ρ)))) :
    PostOK w L sh
      (.bind (sampIdx K0) (.bind (sampIdx K1) (.bind (sampIdx K1) (.ret f)))) () := by
  intro ρ N hB hNF _ _ _
  simp only [sumCapsComp, compDelta, sampIdxCap] at hB hNF
  have hb0 : Fits w (9 * 4000000 + 512) := fits_mono (by omega) hbFits
  have hsamp : ∀ K, K ≤ N → ∀ x (v : ℕ),
      v ∈ support (pqAuthSigAndDdhIface.smp.samp (UniformSamplerTag.index K) x) →
      v ≤ K ∧ Fits w v := fun K hK x v hv =>
    sample_natLN_fitsW (N := K) hb0 (fits_mono (by omega) hNF) (UniformSamplerTag.index K) x
      (le_refl K) v hv
  refine ⟨fun _ _ => ⟨trivial, trivial⟩,
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩, ?_⟩
  refine ⟨⟨trivial, fun v hv => (hsamp K0 (by omega) _ v hv).2⟩, fun x hx => ?_⟩
  have hx' := hsamp K0 (by omega) _ x (gsupp_coins_subset gdhA _ hx)
  refine ⟨hx'.2, ⟨trivial, fun v hv => (hsamp K1 (by omega) _ v hv).2⟩, fun y1 hy1 => ?_⟩
  have hy1' := hsamp K1 (by omega) _ y1 (gsupp_coins_subset gdhA _ hy1)
  refine ⟨hy1'.2, ⟨trivial, fun v hv => (hsamp K1 (by omega) _ v hv).2⟩, fun y2 hy2 => ?_⟩
  have hy2' := hsamp K1 (by omega) _ y2 (gsupp_coins_subset gdhA _ hy2)
  exact ⟨hy2'.2, hf ρ x y1 y2 hy1'.1 hy2'.1 (fits_mono (by omega) hNF)⟩

end PostOK

/-! ## 2. `PostOK` for the clamped `a1g2KindProgH` init -/

section Init

open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl bernoulliRatioC fgInit2Dsl sampleRole2C
  sampleSpkPair2C)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdhInShp auGdhStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen checkCompPost tyLevConst)

set_option maxRecDepth 8000 in
/-- `PostOK` for `(clampIn1 (a1g2KindProgH S b)).init`: the five `Setup` case splits of
`auGdh_cert_init`; cases without the full `bernoulliRatioC` block are one `CheckPostGen` leaf, the
others compose leaves around `postOK_bernBlock`. -/
theorem auGdh_init_postOK {w L : ℕ} (S : Setup) (b : QueryBudget) (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    PostOK w L auGdhInShp (clampIn1 (a1g2KindProgH S b)).init ((), auGdhStShp) := by
  have lf := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
      (h : checkCompPost 932068 false sh c post = true) (hok : compLNOk c = true) =>
    postOK_of_gen (w := w) hL hbFits hioFits (CheckPostGen.leaf h) hok
  -- No full `bernoulliRatioC` block: the whole init is one `CheckPostGen` leaf.
  have leafCase : ∀ (_ : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0),
      PostOK w L auGdhInShp (clampIn1 (a1g2KindProgH S b)).init ((), auGdhStShp) := by
    intro h0
    by_cases h1 : S.N_id = 0 <;> by_cases h2 : S.N_recv = 0 <;>
      by_cases h3 : S.N_send_opk = 0 <;> by_cases h4 : S.N_send_no_opk = 0 <;>
      first
      | (exfalso; omega)
      | (simp only [clampIn1, a1g2KindProgH, a1g2KindInit, a1g2InitDsl, fgInit2Dsl, sampleRole2C,
          sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
          Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, or_self, or_false,
          or_true, ↓reduceIte]
         exact lf (by kernel_rfl) (by kernel_rfl))
  by_cases h0 : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0
  · exact leafCase h0
  obtain ⟨h1, h3, h4⟩ : ¬S.N_id = 0 ∧ ¬S.N_send_opk = 0 ∧ ¬S.N_send_no_opk = 0 := by omega
  by_cases h2 : S.N_recv = 0 <;> by_cases h5 : S.N_send_opk ≤ S.N_send_no_opk <;>
    simp only [clampIn1, a1g2KindProgH, a1g2KindInit, a1g2InitDsl, fgInit2Dsl, sampleRole2C,
      sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
      Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, h5, or_self, or_true,
      ↓reduceIte] <;>
    first
    | refine postOK_letExpr (se := tyLevConst (BLen.const 32) _) hL hbFits hioFits
        (by kernel_rfl) (by kernel_rfl) ?_
      refine postOK_bind (mid := ((), auGdhStShp.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := ((), auGdhStShp.1.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := tyLevConst (BLen.const 0) _) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := false) hbFits rfl (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_bind (mid := false) hbFits rfl (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_ite hL hbFits hioFits (by kernel_rfl) (by kernel_rfl)
        (lf (by kernel_rfl) (by kernel_rfl)) ?_
      refine postOK_bind (mid := ()) hbFits rfl ?_ (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bernBlock hbFits _ _ _ fun ρ x y1 y2 hy1 hy2 hF => ?_
      have hs1 := fits_mono (show y1 + y2 ≤ _ by omega) hF
      have hs2 := fits_mono (show 1 ≤ _ by omega) hF
      have hs3 := fits_mono (show y1 + y2 + 1 ≤ _ by omega) hF
      exact ⟨trivial, ⟨⟨trivial, trivial, hs1⟩, hs2, hs3⟩⟩

end Init

/-! ## 3. Consumer-facing init lemmas for `canonAuTGdhR` -/

section Consumers

open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded clampFixedVal
  clampFixedVal_bounded clampFixedVal_eq_self clampFixedBounded_gdh clampFixedE_eval
  clampFixedVal_of_not_needsClamp clampIn1 clampPhase1 needsClamp renClamp1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (AuTruncArgLen auGdhInShp auGdhStShp
  auTGdhAns auTGdhN0 auTGdhD AuTGdhStOK valLev_mono exists_bigW gsupp_canonKiTruncReSamp_authG
  compFitsW_canonKiTruncReSamp_authG pqBaseSampFn_support_subsetG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen auAuthSigDdhCapG_canon_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl bernoulliRatioC fgInit2Dsl sampleRole2C
  sampleSpkPair2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (noQB queriesIn_false_of_noQB)

/-- `wireEval` of `clampPhase1 c` runs `c` on the clamped input. -/
theorem wireEval_clampPhase1 {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    wireEval (clampPhase1 c) (.cons x .nil) = wireEval c (.cons (clampFixedVal rIn x) .nil) := by
  unfold clampPhase1
  by_cases hn : needsClamp rIn = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c renClamp1
      (.cons (clampFixedVal rIn x) .nil) (.cons (clampFixedVal rIn x) (.cons x .nil)) fun v => by
        cases v with
        | zero => rfl
        | succ v' => cases v'
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn x]

/-- `clampPhase1` sees the same computation on `x` and on `clampFixedVal x`. -/
theorem wireEval_clampPhase1_clamp {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    wireEval (clampPhase1 c) (.cons x .nil) =
      wireEval (clampPhase1 c) (.cons (clampFixedVal rIn x) .nil) := by
  rw [wireEval_clampPhase1, wireEval_clampPhase1,
    clampFixedVal_eq_self (clampFixedVal_bounded rIn x)]

theorem auGdh_envLevCapOk_init : envLevCapOk auGdhInShp = true := by kernel_rfl

theorem auGdh_envLev_init (L : ℕ) {x : (Ty.prod (_root_.ReductionDsl.PB 32)
    (_root_.ReductionDsl.PB 32)).denote}
    (hx : clampFixedBounded (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) x) :
    EnvLev 0 0 0 L auGdhInShp (.cons x .nil) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨⟨?_, ?_⟩, trivial⟩
  · change x.1.length ≤ 200000 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * L
    exact le_trans h1 (by norm_num; omega)
  · change x.2.length ≤ 200000 + 0 * 0 + 0 * 0 + 0 * 0 + 1 * L
    exact le_trans h2 (by norm_num; omega)

/-- The raw clamped init at a clamped input: `CheckPostGen.sound`-shaped conclusion. -/
theorem auGdh_init_core (S : Setup) (b : QueryBudget) {w L : ℕ} (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {x : (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote}
    (hx : clampFixedBounded (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) x)
    (hNF : Fits w (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil)),
      ValLev 0 0 0 L _ ((), auGdhStShp) v ∧
        NatLN (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
          compDelta (clampIn1 (a1g2KindProgH S b)).init) _ v) ∧
      compQFit gdhA (AuSigQArgInv L false) (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil) ∧
      compFitsW w sEnc gdhA (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil) :=
  auGdh_init_postOK S b hL hbFits hioFits (.cons x .nil) _ le_rfl hNF auGdh_envLevCapOk_init
    (auGdh_envLev_init L hx) ⟨⟨trivial, trivial⟩, trivial⟩

/-- gsupp of the canonicalized init lies in the gsupp of the raw clamped init. -/
theorem auTGdh_init_gsupp_raw (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)) ⊆
      gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons uv .nil)) :=
  gsupp_canonKiTruncReSamp_authG tightWidths _ (pqBaseSampFn w hw0)
    (pqBaseSampFn_support_subsetG w hw0)
    (fun g => (auAuthSigDdhCapG_canon_eq tightWidths authAnsCap g).le) _
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).init _

/-- The clamped init only sees the clamped input. -/
theorem auGdh_init_wireEval_clamp (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons uv .nil) =
      wireEval (clampIn1 (a1g2KindProgH S b)).init
        (.cons (clampFixedVal (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) uv)
          .nil) :=
  wireEval_clampPhase1_clamp (a1g2KindProgH S b).init uv

/-- State at init for the raw clamped init (any input `uv`; the clamp makes it irrelevant). -/
theorem auGdh_init_st_raw (S : Setup) (b : QueryBudget) {q_cap : ℕ} (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons uv .nil)),
      AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap) v.2 := by
  intro v hv
  rw [auGdh_init_wireEval_clamp] at hv
  obtain ⟨w', hM, hio⟩ := exists_bigW
    (9 * (4000000 + 10 * 0) + 512 +
      (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
        compDelta (clampIn1 (a1g2KindProgH S b)).init + 1) + (4000000 + 10 * 0 + 16))
  have hio' : opFitsK * w' * (16 * (w' + 4000000 + 10 * 0 + 16) + 1) < 2 ^ w' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hio
  have hb' : Fits w' (9 * (4000000 + 10 * 0) + 512) := lt_of_le_of_lt (by omega) hM
  have hN' : Fits w' (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init + 1) := lt_of_le_of_lt (by omega) hM
  -- Destructure first: elaborating `(auGdh_init_core ..).1 v hv` inline times out in `whnf`.
  obtain ⟨H1, -, -⟩ := auGdh_init_core S b (w := w') (L := 0) (by norm_num) hb' hio'
    (clampFixedVal_bounded _ uv) hN'
  have H := H1 v hv
  have hV : ValLev 0 0 0 0 a1g2ShadowStTy auGdhStShp v.2 := H.1.2
  have hNL : NatLN (9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init) a1g2ShadowStTy v.2 := H.2.2
  have hle : 9000000000 + 10 * 0 + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init ≤ auTGdhN0 S b q_cap := by
    unfold auTGdhN0; omega
  exact ⟨valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le (q_cap / 9)) a1g2ShadowStTy auGdhStShp hV,
    NatLN.mono hle a1g2ShadowStTy hNL⟩

/-- **State at init** for `canonAuTGdhR` (any input `uv`; the clamp makes it irrelevant). -/
theorem auTGdh_stInit (S : Setup) (b : QueryBudget) {w q_cap : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhStOK S b q_cap (auTGdhN0 S b q_cap) v.2 := fun v hv =>
  auGdh_init_st_raw S b uv v (auTGdh_init_gsupp_raw S b hw0 uv hv)

/-- **Fits at init** for `canonAuTGdhR` at the real word width `w`, from the `CheckPostGen.sound`
width premises and the index fit `hNF : Fits w (N + D + 1)` (as in `auTGdh_fitsStep_of`). -/
theorem auTGdh_fitsInit_of (S : Setup) (b : QueryBudget) {w q_cap N : ℕ} (hw0 : 0 < w)
    (hL : q_cap / 9 ≤ 2 ^ 192) (uv : Bytes × Bytes) (hUV : GdhInHonest uv)
    (hN0 : auTGdhN0 S b q_cap ≤ N)
    (hbFits : Fits w (9 * (4000000 + 10 * (q_cap / 9)) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * (q_cap / 9) + 16) + 1)))
    (hNF : Fits w (N + auTGdhD S b + 1)) :
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).init (.cons uv .nil) := by
  have hnoQ : noQB (clampIn1 (a1g2KindProgH S b)).init = true := by
    by_cases h1 : S.N_id = 0 <;> by_cases h2 : S.N_recv = 0 <;>
      by_cases h3 : S.N_send_opk = 0 <;> by_cases h4 : S.N_send_no_opk = 0 <;>
      by_cases h5 : S.N_send_opk ≤ S.N_send_no_opk <;>
      simp only [clampIn1, a1g2KindProgH, a1g2KindInit, a1g2InitDsl, fgInit2Dsl, sampleRole2C,
        sampleSpkPair2C, bernoulliRatioC, Setup.N_spk_tot, Setup.N_send_opk_tot,
        Setup.N_send_no_opk_tot, Nat.mul_eq_zero, h1, h2, h3, h4, h5, or_self, or_false,
        or_true, ↓reduceIte] <;>
      kernel_rfl
  have hqN : 9000000000 + 10 * (q_cap / 9) + q_cap +
      sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init ≤ N := by
    have := hN0; unfold auTGdhN0 at this; omega
  have H := auGdh_init_core S b hL hbFits hioFits (clampFixedBounded_gdh hUV)
    (lt_of_le_of_lt (by omega) hNF)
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
    (redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)).init _
    (Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.compQFit_of_queriesNone _
      (AuTruncArgLen (4000000 + 10 * (q_cap / 9))) _ (queriesIn_false_of_noQB _ hnoQ) _)
    H.2.2

end Consumers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
