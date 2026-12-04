/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit  -- proof-setup: allow-public-import

/-!
# `canonAuTGdhR` init at the tight state shape (`AuthGdhTightInit`)

Untrusted, proof-side only.

This is `AuthGdhInitSplit`'s init argument re-run at the tight state shape `auGdhTightStShp`
(`AuthGdhRespStep`):

* `auGdhTight_init_postOK` is `auGdh_init_postOK` with post `((), auGdhTightStShp)`.
* `auTGdh_tightInit`: every state reachable from the `canonAuTGdhR` init satisfies
  `ValLev 0 0 0 L4 a1g2ShadowStTy auGdhTightStShp` for any input and any `L4`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTightInit

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BLen CheckPostGen EnvLevShp NatLN TyLev
  ValLev checkCompPost compDelta compLNOk sumCapsComp tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (PostOK gdhA postOK_of_gen
  postOK_bind postOK_letExpr postOK_ite postOK_bernBlock auGdh_envLevCapOk_init auGdh_envLev_init
  auGdh_init_wireEval_clamp auTGdh_init_gsupp_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhRespStep (auGdhTightStShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auGdhInShp auTGdhAns exists_bigW
  valLev_mono)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit
  a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl bernoulliRatioC fgInit2Dsl sampleRole2C
  sampleSpkPair2C)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded
  clampFixedVal_bounded clampIn1)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (AuSigQArgInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)

set_option maxRecDepth 8000 in
/-- `auGdh_init_postOK` at the tight state shape `auGdhTightStShp`. -/
theorem auGdhTight_init_postOK {w L : ℕ} (S : Setup) (b : QueryBudget) (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1))) :
    PostOK w L auGdhInShp (clampIn1 (a1g2KindProgH S b)).init ((), auGdhTightStShp) := by
  have lf := fun {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
      (h : checkCompPost 932068 false sh c post = true) (hok : compLNOk c = true) =>
    postOK_of_gen (w := w) hL hbFits hioFits (CheckPostGen.leaf h) hok
  have leafCase : ∀ (_ : S.N_id = 0 ∨ S.N_send_opk = 0 ∨ S.N_send_no_opk = 0),
      PostOK w L auGdhInShp (clampIn1 (a1g2KindProgH S b)).init ((), auGdhTightStShp) := by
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
      refine postOK_bind (mid := ((), auGdhTightStShp.1)) hbFits (by kernel_rfl) ?_
        (lf (by kernel_rfl) (by kernel_rfl))
      refine postOK_bind (mid := ((), auGdhTightStShp.1.1)) hbFits (by kernel_rfl) ?_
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

/-- The raw clamped init at a clamped input, at the tight state shape. -/
theorem auGdhTight_init_core (S : Setup) (b : QueryBudget) {w L : ℕ} (hL : L ≤ 2 ^ 192)
    (hbFits : Fits w (9 * (4000000 + 10 * L) + 512))
    (hioFits : Fits w (opFitsK * w * (16 * (w + 4000000 + 10 * L + 16) + 1)))
    {x : (Ty.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)).denote}
    (hx : clampFixedBounded (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) x)
    (hNF : Fits w (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
      compDelta (clampIn1 (a1g2KindProgH S b)).init + 1)) :
    (∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
        (wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil)),
      ValLev 0 0 0 L _ ((), auGdhTightStShp) v ∧
        NatLN (9000000000 + 10 * L + sumCapsComp (clampIn1 (a1g2KindProgH S b)).init +
          compDelta (clampIn1 (a1g2KindProgH S b)).init) _ v) ∧
      compQFit gdhA (AuSigQArgInv L false) (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil) ∧
      compFitsW w sEnc gdhA (clampIn1 (a1g2KindProgH S b)).init (.cons x .nil) :=
  auGdhTight_init_postOK S b hL hbFits hioFits (.cons x .nil) _ le_rfl hNF
    auGdh_envLevCapOk_init (auGdh_envLev_init L hx) ⟨⟨trivial, trivial⟩, trivial⟩

/-- Tight state at init for the raw clamped init, at `L4 = 0` (any input `uv`). -/
theorem auGdh_tightInit_raw (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface gdhA
      (wireEval (clampIn1 (a1g2KindProgH S b)).init (.cons uv .nil)),
      ValLev 0 0 0 0 a1g2ShadowStTy auGdhTightStShp v.2 := by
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
  -- Destructure first (as in `auGdh_init_st_raw`): inline projection times out in `whnf`.
  obtain ⟨H1, -, -⟩ := auGdhTight_init_core S b (w := w') (L := 0) (by norm_num) hb' hio'
    (clampFixedVal_bounded _ uv) hN'
  have H := H1 v hv
  exact H.1.2

/-- **Tight state at init** for `canonAuTGdhR` (any input `uv`, any `L4`). -/
theorem auTGdh_tightInit (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) (L4 : ℕ) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      ValLev 0 0 0 L4 a1g2ShadowStTy auGdhTightStShp v.2 := fun v hv =>
  valLev_mono le_rfl le_rfl le_rfl (Nat.zero_le L4) a1g2ShadowStTy auGdhTightStShp
    (auGdh_tightInit_raw S b uv v (auTGdh_init_gsupp_raw S b hw0 uv hv))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTightInit
