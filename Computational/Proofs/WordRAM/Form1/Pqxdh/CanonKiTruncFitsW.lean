/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.BlobLenReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# `compFitsW` transfer through `canonKiTruncC` & ready-to-plug `KeyInd` T-arm `fitsInit`/`fitsStep`/`fitsFin` (`CanonKiTruncFitsW`)

Untrusted, proof-side only. Disjoint from `PqCanonKiSigForgery.lean` (`ki-sig`) and
`CanonKiTPhase.lean` (`ki-gdh`).

Transports `compFitsW` through `reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))` (mirroring
`CanonSigDdhLeafOK.compFitsW_canonSigDdhReSamp_of` while accounting for the post-query
`CanonTruncE.truncE` truncation added by `CanonKiTrunc.truncQ` on `KiTruncTag` tags):

1. **Truncation word-width preservation (§1):** `truncVal`, `MaxLeafLen`, `exprFitsW_truncE`
   (under `WidenRoom w B`, requiring **zero** extra headroom beyond `WidenRoom w B`), and
   `layNoNat` layout bridges (`maxLeafLen_of_layNoNat`, `layEnc_truncVal_le_of_layNoNat`).
2. **`WidenRoom` monotonicity in `w` and Regime A/B witnesses (§2):** `widenRoom_mono_w` yields
   `WidenRoom w (2 ^ 18)`, `WidenRoom w (keyIndAnsCap / 9)`, and `Fits w keyIndAnsCap` for
   **every** `w ≥ 64` (in particular Regime A `w = 64` and Regime B `w = 192`).
3. **Generic `compFitsW` transfer for `canonKiTruncC` (§3):** via `CompSim.fitsW_args` in
   **three** guard strengths against **any** `keyIndNativeSigDdhAns cap`,
   `pqAuthSigDdhAnsBridge.nativeAnsA cap`, or per-tag `nativeAnsAG pqAuthSigDdhAnsBridge capG`:
   - **Strongest (`kiCodShortAns` on raw `c`):** raw `compFitsW` only needs `KiCodShort`
     (`DeclLe` — directly matching `KiCodShortFits`!), discharged unconditionally at every
     `KiTruncTag` leaf because `truncQ` cuts oracle outputs to declared widths (`DeclLe`).
   - **Combined (`kiSigDdhDeclNativeAns cap` on raw `c`):** `authPullA (keyIndNativeSigDdhAns cap) ∧ KiCodShort`.
   - **Standard (`authPullA (keyIndNativeSigDdhAns cap)` / `pqAuthSigDdhAnsBridge.nativeAnsA cap` on raw `c`):**
     mirroring `CanonSigDdhLeafOK.compFitsW_canonSigDdhReSamp`.
4. **Instantiations for `canonKiTSigR` (#11) and `canonKiTGdhR` (#12) (§4–§5):** plugs in the
   dual-approved `KiSigDdhArgLenBOps` (`6c5953c0aa`) argument-length proofs to export ready-to-use
   `fitsInit` / `fitsStep` / `fitsFin` transport theorems in both `keyIndNativeSigDdhAns` and
   `pqAuthSigDdhAnsBridge.nativeAnsA` forms (parametric ONLY in `sigTargetPk` / `gdhTargetV` and
   pre-B5 `keyIndQBundleLen`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface PTag PB Ty pqAtomicOps
  pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthSigDdhTag
  nativeAnsAG_reSamp_eq widenRoom_64_2pow17_div9 widenRoom_64_2pow18)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthPTag canonAuthSigDdhQuery tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (compFitsW_reSampC
  gsupp_coins_eq pqSigDdhToAuthC_leafOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncC
  canonKiTruncQuery canonKiTruncR truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen CanonGuardInv
  CompSim.fitsW_args WidenRoom compQFit_pqSigDdhToAuthC compSim_mapQueryComp_inL
  exprFitsW_widenPBE exprFitsW_widenSigDom keyIndNativeSigDdhAns_canonGuardInv queriesIn_and
  sigDdhPullQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe declLe_truncE_eval truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (CodShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps (gdhKH_finish_compArgsIn gdhKH_handle_compArgsIn gdhKH_init_compArgsIn gdhTargetV kiArgLenPre sigKH_finish_compArgsIn sigKH_handle_compArgsIn sigKH_init_compArgsIn sigTargetPk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenCtx (AnsLBOK ansLBOK_keyIndSigDdh
  keyIndQBundleLen keyIndSigDdhAnsLB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampFixedVal_of_not_needsClamp clampIn1 clampPhase1 needsClamp
  pqSigDdhToAuthC_clampPhase1 queriesIn_clampPhase1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename_eval liftRen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdh_nativeAnsAG_eq
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_opt_none layEnc_opt_some)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layNoNat pqAuthSigDdhAnsBridge
  valFitsW_of_layNoNat)

/-! ## 1. Value-level truncation, `MaxLeafLen`, `exprFitsW_truncE`, and `Lay` bounds -/

/-- Pure semantic counterpart of `CanonTruncE.truncE`: truncates every `pbytes k` leaf of `v`
to its declared width `k`. -/
@[expose] def truncVal : (t : Ty pqAtomicSig) → t.denote → t.denote
  | .base (.pbytes k), v => v.take k
  | .prod a b, v => (truncVal a v.1, truncVal b v.2)
  | .opt a, v => match v with | none => none | some x => some (truncVal a x)
  | _, v => v

theorem truncE_eval_eq_truncVal {Γ : List (Ty pqAtomicSig)} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      (truncE t e).eval ρ = truncVal t (e.eval ρ)
  | .base b, e, ρ => by cases b <;> rfl
  | .prod a b, e, ρ => by
      change ((truncE a (.fst e)).eval ρ, (truncE b (.snd e)).eval ρ) =
        (truncVal a (e.eval ρ).1, truncVal b (e.eval ρ).2)
      rw [truncE_eval_eq_truncVal a (.fst e) ρ, truncE_eval_eq_truncVal b (.snd e) ρ]
      rfl
  | .opt a, e, ρ => by
      rcases hv : e.eval ρ with _ | x
      · simp only [truncE, Expr.eval, hv, truncVal]
      · simp only [truncE, Expr.eval, hv, truncVal, truncE_eval_eq_truncVal a (.var .zero)]
        rfl
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .nat, _, _ => rfl
  | .sum _ _, _, _ => rfl
  | .list _, _, _ => rfl
  | .tbl _, _, _ => rfl

theorem declLe_truncVal (t : Ty pqAtomicSig) (v : t.denote) : DeclLe t (truncVal t v) := by
  have h := declLe_truncE_eval t (.var .zero : Expr pqAtomicOps [t] t) (.cons v .nil)
  rwa [truncE_eval_eq_truncVal] at h

/-- Every `pbytes _` leaf of `v : t.denote` has byte length at most `B`. -/
@[expose] def MaxLeafLen (B : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes _), v => List.length (α := UInt8) v ≤ B
  | .prod a b, v => MaxLeafLen B a v.1 ∧ MaxLeafLen B b v.2
  | .opt a, v => ∀ x, v = some x → MaxLeafLen B a x
  | _, _ => True

theorem MaxLeafLen.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, MaxLeafLen B₁ t v → MaxLeafLen B₂ t v
  | .base b, v, hv => by
      cases b
      case pbytes => exact le_trans hv hB
      all_goals trivial
  | .prod a b, v, hv => ⟨MaxLeafLen.mono hB hv.1, MaxLeafLen.mono hB hv.2⟩
  | .opt a, v, hv => fun x hx => MaxLeafLen.mono hB (hv x hx)
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, _ => trivial
  | .sum _ _, _, _ => trivial
  | .list _, _, _ => trivial
  | .tbl _, _, _ => trivial

/-- **`exprFitsW` preservation across `CanonTruncE.truncE`**: if every `pbytes` leaf of
`e.eval ρ` has byte length `≤ B` and `WidenRoom w B` holds, then `truncE t e` fits `w` bits.
Requires zero extra headroom beyond `WidenRoom w B`. -/
theorem exprFitsW_truncE {w B : ℕ} (hB : WidenRoom w B) {Γ : List (Ty pqAtomicSig)} :
    ∀ (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprFitsW w sEnc e ρ → MaxLeafLen B t (e.eval ρ) →
      exprFitsW w sEnc (truncE t e) ρ
  | .base b, e, ρ, he, hl => by
      cases b with
      | pbytes k =>
        change exprFitsW w sEnc (.op (O := pqAtomicOps) (.pbytesTakeK k k) e) ρ
        refine ⟨he, ?_, ?_⟩
        · show Fits w (sEnc (S := pqAtomicSig) (.pbytes k) ((e.eval ρ).take k)).length
          rw [sEnc_pbytes_length]
          have htk : ((e.eval ρ).take k).length ≤ (e.eval ρ).length := List.length_take_le' _ _
          have hle : (e.eval ρ).length ≤ B := hl
          exact lt_of_le_of_lt (by omega) hB.2
        · refine lt_of_le_of_lt ?_ hB.1
          apply Nat.mul_le_mul_left
          change ((e.eval ρ).length + 31) / 32 + 1 +
              (((e.eval ρ).take k).length + 31) / 32 + 1 + 1 ≤
            2 * ((B + 31) / 32 + 1) + 1
          have htk : ((e.eval ρ).take k).length ≤ (e.eval ρ).length := List.length_take_le' _ _
          have hle : (e.eval ρ).length ≤ B := hl
          have hd1 : ((e.eval ρ).length + 31) / 32 ≤ (B + 31) / 32 :=
            Nat.div_le_div_right (by omega)
          have hd2 : (((e.eval ρ).take k).length + 31) / 32 ≤ (B + 31) / 32 :=
            Nat.div_le_div_right (by omega)
          omega
      | _ => exact he
  | .prod a b, e, ρ, he, hl =>
      ⟨exprFitsW_truncE hB a (.fst e) ρ he hl.1, exprFitsW_truncE hB b (.snd e) ρ he hl.2⟩
  | .opt a, e, ρ, he, hl => by
      refine ⟨he, ?_⟩
      rcases hv : e.eval ρ with _ | x
      · trivial
      · exact exprFitsW_truncE hB a (.var .zero) (.cons x ρ) trivial (hl x hv)
  | .unit, _, _, he, _ => he
  | .bool, _, _, he, _ => he
  | .nat, _, _, he, _ => he
  | .sum _ _, _, _, he, _ => he
  | .list _, _, _, he, _ => he
  | .tbl _, _, _, he, _ => he

/-- On any `layNoNat` layout, a bit-length cap `(layEnc sEnc L v).length ≤ cap` implies every
`pbytes` leaf of `v` has byte length `≤ cap / 9`. -/
theorem maxLeafLen_of_layNoNat :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layNoNat L = true →
      ∀ (v : t.denote) {cap : ℕ}, (layEnc sEnc L v).length ≤ cap → MaxLeafLen (cap / 9) t v
  | _, .unit, _, _, _, _ => trivial
  | _, .bool, _, _, _, _ => trivial
  | _, .base b _, _, v, cap, hcap => by
      cases b with
      | pbytes k =>
        simp only [layEnc] at hcap
        rw [sEnc_pbytes_length] at hcap
        change List.length (α := UInt8) v ≤ cap / 9
        omega
      | _ => trivial
  | _, .opt L, hno, v, cap, hcap => by
      intro x hx
      subst hx
      have hlen : (layEnc sEnc L x).length ≤ (layEnc sEnc (.opt L) (some x)).length := by
        rw [layEnc_opt_some]; simp [List.length_cons]
      exact maxLeafLen_of_layNoNat L hno x (le_trans hlen hcap)
  | _, .prod L M, hno, v, cap, hcap => by
      have ⟨hL, hM⟩ := Bool.and_eq_true_iff.1 hno
      simp only [layEnc, List.length_append] at hcap
      exact ⟨maxLeafLen_of_layNoNat L hL v.1 (by omega),
        maxLeafLen_of_layNoNat M hM v.2 (by omega)⟩
  | _, .sum _ _, _, _, _, _ => trivial

/-- Truncating every `pbytes k` leaf does not increase native `layEnc` bit length on any
`layNoNat` layout. -/
theorem layEnc_truncVal_le_of_layNoNat :
    ∀ {t : Ty pqAtomicSig} (L : Lay t), layNoNat L = true →
      ∀ (v : t.denote), (layEnc sEnc L (truncVal t v)).length ≤ (layEnc sEnc L v).length
  | _, .unit, _, _ => le_rfl
  | _, .bool, _, _ => le_rfl
  | _, .base b _, _, v => by
      cases b with
      | pbytes k =>
        simp only [layEnc, truncVal, sEnc_pbytes_length]
        have htk : (v.take k).length ≤ v.length := List.length_take_le' _ _
        omega
      | _ => exact le_rfl
  | _, .opt L, hno, none => by
      rw [truncVal, layEnc_opt_none]
  | _, .opt L, hno, some a => by
      simp only [truncVal, layEnc_opt_some, List.length_cons]
      exact Nat.add_le_add_right (layEnc_truncVal_le_of_layNoNat L hno a) 1
  | _, .prod L M, hno, v => by
      have ⟨hL, hM⟩ := Bool.and_eq_true_iff.1 hno
      simp only [truncVal, layEnc, List.length_append]
      exact Nat.add_le_add (layEnc_truncVal_le_of_layNoNat L hL v.1)
        (layEnc_truncVal_le_of_layNoNat M hM v.2)
  | _, .sum _ _, _, _ => le_rfl

/-! ## 2. `WidenRoom` word-width monotonicity & Regime A/B witnesses -/

/-- `WidenRoom w N` is upward-closed in `w` for all `w ≥ 1` (since `(k + 1) ≤ 2 · k`). -/
theorem widenRoom_mono_w {w w' N : ℕ} (hw : 1 ≤ w) (hle : w ≤ w') (h : WidenRoom w N) :
    WidenRoom w' N := by
  induction hle with
  | refl => exact h
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans hw hm
    refine ⟨?_, lt_of_lt_of_le ih.2 (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩
    show opFitsK * (m + 1) * (2 * ((N + 31) / 32 + 1) + 1) < 2 ^ (m + 1)
    have hmul : opFitsK * (m + 1) * (2 * ((N + 31) / 32 + 1) + 1) ≤
        2 * (opFitsK * m * (2 * ((N + 31) / 32 + 1) + 1)) := by
      have : m + 1 ≤ 2 * m := by omega
      calc
        opFitsK * (m + 1) * (2 * ((N + 31) / 32 + 1) + 1)
            ≤ opFitsK * (2 * m) * (2 * ((N + 31) / 32 + 1) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        _ = 2 * (opFitsK * m * (2 * ((N + 31) / 32 + 1) + 1)) := by ring
    have hstep : 2 * (opFitsK * m * (2 * ((N + 31) / 32 + 1) + 1)) < 2 * 2 ^ m :=
      Nat.mul_lt_mul_of_pos_left ih.1 (by omega)
    rw [pow_succ']
    exact lt_of_le_of_lt hmul hstep

/-- `WidenRoom w (2 ^ 18)` holds for every word width `w ≥ 64` (covers Regime A `w = 64`,
Regime B `w = 192`, and all `w ∈ [64, 192]`). -/
theorem widenRoom_of_ge64_2pow18 {w : ℕ} (hw : 64 ≤ w) : WidenRoom w (2 ^ 18) :=
  widenRoom_mono_w (by omega) hw widenRoom_64_2pow18

/-- `WidenRoom w (keyIndAnsCap / 9)` (`keyIndAnsCap = 2 ^ 17 = 131,072`, `div 9 = 14,563`)
holds for every word width `w ≥ 64`. -/
theorem widenRoom_of_ge64_keyIndAnsCap_div9 {w : ℕ} (hw : 64 ≤ w) :
    WidenRoom w (keyIndAnsCap / 9) :=
  widenRoom_mono_w (by omega) hw widenRoom_64_2pow17_div9

/-- `Fits w keyIndAnsCap` (`2 ^ 17 < 2 ^ w`) holds for every word width `w ≥ 64`. -/
theorem fits_of_ge64_keyIndAnsCap {w : ℕ} (hw : 64 ≤ w) : Fits w keyIndAnsCap := by
  change (2 ^ 17 : ℕ) < 2 ^ w
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-! ## 3. Guard predicates & generic `compFitsW` transfer through `canonKiTruncC` -/

/-- **Short `KeyInd` sig / gdh answers**: every `pbytes n` component has at most `n` bytes. -/
@[expose] def KiCodShort : (g : pqSigAndDdhIface.Tag) → (pqSigAndDdhIface.cod g).denote → Prop
  | .inl t, v => CodShort t v
  | .inr (.inl _), v => List.length (α := UInt8) v ≤ 64
  | .inr (.inr ()), _ => True

/-- Pure declared-width answer guard on `pqSigAndDdhIface`. -/
@[expose] def kiCodShortAns : AnsPred pqSigAndDdhIface :=
  fun g _ y => KiCodShort g y

/-- Declared-width answer guard on `pqAuthSigAndDdhIface`: requires `DeclLe` on `KiTruncTag`. -/
@[expose] def authDeclAns : AnsPred pqAuthSigAndDdhIface :=
  fun g _ y => KiTruncTag g → DeclLe (pqAuthSigAndDdhIface.cod g) y

/-- Combined native + declared-width answer guard on `pqAuthSigAndDdhIface`. -/
@[expose] def authDeclNativeAns (A : AnsPred pqAuthSigAndDdhIface) :
    AnsPred pqAuthSigAndDdhIface :=
  fun g x y => A g x y ∧ (KiTruncTag g → DeclLe (pqAuthSigAndDdhIface.cod g) y)

/-- `kiCodShortAns` unconditionally satisfies `AnsLBOK (keyIndSigDdhAnsLB mDh mKem)` whenever
`32 ≤ mDh` and `1568 ≤ mKem` (in particular at `kiArgLenPre = 2 ^ 18 - 1`). -/
theorem ansLBOK_kiCodShortAns {mDh mKem : ℕ} (hDh : 32 ≤ mDh) (hKem : 1568 ≤ mKem) :
    AnsLBOK (keyIndSigDdhAnsLB mDh mKem) kiCodShortAns :=
  ansLBOK_keyIndSigDdh mDh mKem kiCodShortAns
    (fun _ _ hy => le_trans hy hDh)
    (fun _ _ hy => le_trans hy.1 hKem)

/-- Leaf-side conditions allowing `compFitsW` to transfer from a (potentially stronger) raw
guard `A_raw` on `pqAuthSigAndDdhIface` to a (potentially weaker) compiled guard `A_out` across
`canonKiTruncC W`. Uses `CanonGuardInv W A_out` to move between widened and original tags with
zero casts. -/
structure KiTruncLeafHyp (W : CanonWidths) (w : ℕ)
    (A_raw A_out : AnsPred pqAuthSigAndDdhIface) : Prop where
  inv : CanonGuardInv W A_out
  trunc_pres : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∀ x y, A_out g x y → A_raw g x (truncVal (pqAuthSigAndDdhIface.cod g) y)
  ddh_pres : ∀ x y, A_out (.inr (.inr ())) x y → A_raw (.inr (.inr ())) x y
  val_fits : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∀ x y, A_out g x y → ValFitsW w sEnc (pqAuthSigAndDdhIface.cod g) y
  leaf_room : ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g →
    ∃ B, WidenRoom w B ∧
      ∀ x y, A_out g x y → MaxLeafLen B (pqAuthSigAndDdhIface.cod g) y

private theorem canonQuery_ans_of_inv (W : CanonWidths) (A_out : AnsPred pqAuthSigAndDdhIface)
    (hInv : CanonGuardInv W A_out) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    {y : (pqAuthSigAndDdhIface.cod g).denote}
    (hy : y ∈ gsupp pqAuthSigAndDdhIface A_out (wireEval (canonAuthSigDdhQuery W g e) ρ)) :
    A_out g (e.eval ρ) y := by
  rcases g with (pt | _) | (m | ⟨⟩)
  · cases pt with
    | sigSign m => exact hInv.sigSign m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | sigVerify m => exact hInv.sigVerify m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | hkdfDerive96 m => exact hInv.hkdf m _ _ y (gsupp_query_inr_subset _ _ _ hy)
    | x25519 | x25519Base | pow8 | sigPkGen | isCanonical | kemKeyGen | kemEncaps | kemDecaps =>
      exact gsupp_query_inr_subset _ _ _ hy
  · exact hg.elim
  · exact hInv.sign m _ _ y (gsupp_query_inr_subset _ _ _ hy)
  · exact hg.elim

private theorem truncQ_gsupp_subset {Γ : List (Ty pqAtomicSig)}
    (W : CanonWidths) {w : ℕ} (A_raw A_out : AnsPred pqAuthSigAndDdhIface)
    (hH : KiTruncLeafHyp W w A_raw A_out)
    (g : pqAuthSigAndDdhIface.Tag) (hg : NonRootSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface A_out (wireEval (canonKiTruncQuery W g e) ρ) ⊆
      gsupp pqAuthSigAndDdhIface A_raw (wireEval (.query g e) ρ) := by
  intro z hz
  rcases g with (pt | _) | (m | ⟨⟩)
  · obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
    have hzeq : z = truncVal (pqAuthSigAndDdhIface.cod (.inl (.inl pt))) y := by
      have hp := mem_gsupp_pure hz'
      rw [truncE_eval_eq_truncVal] at hp
      exact hp
    subst hzeq
    exact mem_gsupp_query _ _ _ _
      (hH.trunc_pres (.inl (.inl pt)) trivial (e.eval ρ) y
        (canonQuery_ans_of_inv W A_out hH.inv (.inl (.inl pt)) trivial e ρ hy))
  · exact hg.elim
  · obtain ⟨y, hy, hz'⟩ := mem_gsupp_bind hz
    have hzeq : z = truncVal (pqAuthSigAndDdhIface.cod (.inr (.inl m))) y := by
      have hp := mem_gsupp_pure hz'
      rw [truncE_eval_eq_truncVal] at hp
      exact hp
    subst hzeq
    exact mem_gsupp_query _ _ _ _
      (hH.trunc_pres (.inr (.inl m)) trivial (e.eval ρ) y
        (canonQuery_ans_of_inv W A_out hH.inv (.inr (.inl m)) trivial e ρ hy))
  · exact mem_gsupp_query _ _ _ z (hH.ddh_pres (e.eval ρ) z (gsupp_query_inr_subset _ _ _ hz))

private theorem canonKiTruncQuery_fitsW_gen {W : CanonWidths} {w N : ℕ}
    {A_raw A_out : AnsPred pqAuthSigAndDdhIface}
    (hH : KiTruncLeafHyp W w A_raw A_out) (hN : WidenRoom w N)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g ∧ NonRootSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ)
    (hq : AuthSigDdhArgLen N g (e.eval ρ))
    (hf : compFitsW w sEnc A_raw (.query g e) ρ) :
    compFitsW w sEnc A_out (canonKiTruncQuery W g e) ρ := by
  have trunc_step : ∀ (hk : KiTruncTag g)
      (hC : compFitsW w sEnc A_out (canonAuthSigDdhQuery W g e) ρ),
      compFitsW w sEnc A_out (truncQ (canonAuthSigDdhQuery W g e)) ρ := by
    intro hk hC
    obtain ⟨B, hB, hM⟩ := hH.leaf_room g hk
    refine ⟨hC, fun y hy => ?_⟩
    have hyA : A_out g (e.eval ρ) y := canonQuery_ans_of_inv W A_out hH.inv g hk e ρ hy
    exact ⟨hH.val_fits g hk _ y hyA,
      exprFitsW_truncE hB _ (.var .zero) (.cons y ρ) trivial (hM _ y hyA)⟩
  rcases g with (pt | _) | (m | ⟨⟩)
  · refine trunc_step trivial ?_
    cases pt with
    | sigSign m =>
      exact ⟨exprFitsW_widenSigDom hN hg.1 e ρ hf.1 hq,
        fun y hy => hH.val_fits (.inl (.inl (.sigSign m))) trivial (e.eval ρ) y
          (hH.inv.sigSign m (e.eval ρ) _ y hy)⟩
    | sigVerify m =>
      exact ⟨exprFitsW_widenSigDom hN hg.1 e ρ hf.1 hq,
        fun y hy => hH.val_fits (.inl (.inl (.sigVerify m))) trivial (e.eval ρ) y
          (hH.inv.sigVerify m (e.eval ρ) _ y hy)⟩
    | hkdfDerive96 m =>
      exact ⟨exprFitsW_widenPBE hN hg.1 e ρ hf.1 hq,
        fun y hy => hH.val_fits (.inl (.inl (.hkdfDerive96 m))) trivial (e.eval ρ) y
          (hH.inv.hkdf m (e.eval ρ) _ y hy)⟩
    | x25519 => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .x25519)) trivial _ y hy⟩
    | x25519Base => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .x25519Base)) trivial _ y hy⟩
    | pow8 => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .pow8)) trivial _ y hy⟩
    | sigPkGen => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .sigPkGen)) trivial _ y hy⟩
    | isCanonical =>
      exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .isCanonical)) trivial _ y hy⟩
    | kemKeyGen => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .kemKeyGen)) trivial _ y hy⟩
    | kemEncaps => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .kemEncaps)) trivial _ y hy⟩
    | kemDecaps => exact ⟨hf.1, fun y hy => hH.val_fits (.inl (.inl .kemDecaps)) trivial _ y hy⟩
  · exact hg.2.elim
  · refine trunc_step trivial ?_
    exact ⟨exprFitsW_widenPBE hN hg.1 e ρ hf.1 hq,
      fun y hy => hH.val_fits (.inr (.inl m)) trivial (e.eval ρ) y
        (hH.inv.sign m (e.eval ρ) _ y hy)⟩
  · exact ⟨hf.1, fun y hy => hf.2 y (hH.ddh_pres _ y hy)⟩

/-- **Generic `compFitsW` transfer through `reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))`**,
parameterized by arbitrary raw guard `A_raw` and compiled guard `A_out` satisfying
`KiTruncLeafHyp W w A_raw A_out`. -/
theorem compFitsW_canonKiTruncReSamp_gen (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) {w N : ℕ} (A_raw A_out : AnsPred pqAuthSigAndDdhIface)
    (hH : KiTruncLeafHyp W w A_raw A_out) (hN : WidenRoom w N)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange W) (pqSigDdhToAuthC c)) (ρ : Env Γ)
    (hq : compQFit (authPullA A_raw) (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ)
    (hc : compFitsW w sEnc (authPullA A_raw) c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc A_out
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) ρ := by
  have h1 : compFitsW w sEnc A_raw (pqSigDdhToAuthC c) ρ :=
    (pqSigDdhToAuthC_leafOK w sEnc (authPullA A_raw) A_raw
      (fun g e => ⟨fun ρ' y hy => by
        rcases g with t0 | (m | ⟨⟩) <;>
          exact mem_gsupp_query _ _ _ y (gsupp_query_inr_subset _ _ _ hy),
        fun ρ' hf => by rcases g with t0 | (m | ⟨⟩) <;> exact hf⟩) c).2 ρ hc
  have h2 : compQFit A_raw (AuthSigDdhArgLen N) (pqSigDdhToAuthC c) ρ :=
    compQFit_pqSigDdhToAuthC A_raw _ c ρ hq
  have hU := queriesIn_and _ hR (pqSigDdhToAuthC_queriesIn_nonRoot c)
  have h3 : compFitsW w sEnc A_out (canonKiTruncC W (pqSigDdhToAuthC c)) ρ :=
    CompSim.fitsW_args
      (L := fun {Γ'} {t'} (c₁ c₂ : Comp pqAtomicOps pqAuthSigAndDdhIface Γ' t') =>
        (∀ ρ' : Env Γ', gsupp pqAuthSigAndDdhIface A_out (wireEval c₂ ρ') ⊆
          gsupp pqAuthSigAndDdhIface A_raw (wireEval c₁ ρ')) ∧
        (∀ ρ' : Env Γ', compQFit A_raw (AuthSigDdhArgLen N) c₁ ρ' →
          compFitsW w sEnc A_raw c₁ ρ' → compFitsW w sEnc A_out c₂ ρ'))
      w sEnc A_raw A_out (AuthSigDdhArgLen N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
      (compSim_mapQueryComp_inL (fun g e => canonKiTruncQuery W g e) _
        (fun s e => ⟨fun ρ' y hy => by
            have h1 := gsupp_coins_eq A_out (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ'))
            have h2 := gsupp_coins_eq A_raw (pqAuthSigAndDdhIface.smp.samp s (e.eval ρ'))
            simp only [wireEval] at hy ⊢
            rw [h2]; rw [h1] at hy; exact hy,
          fun _ _ hf => hf⟩)
        (fun g hg e =>
          ⟨fun ρ' => truncQ_gsupp_subset W A_raw A_out hH g hg.2 e ρ',
           fun ρ' hq' hf' => canonKiTruncQuery_fitsW_gen hH hN g hg e ρ' hq' hf'⟩)
        _ hU) ρ h2 h1
  exact compFitsW_reSampC f hfs w sEnc A_out _ ρ h3

/-! ### `KiTruncLeafHyp` constructors for `nativeAnsA`, `keyIndNativeSigDdhAns`, and `nativeAnsAG` -/

private theorem codLay_noNat (g : pqAuthSigAndDdhIface.Tag) :
    layNoNat (pqAuthSigDdhAnsBridge.codLay g) = true :=
  pqAuthSigDdhAnsBridge.noNat g

private theorem keyIndNativeSigDdhAns_to_layLen {cap : ℕ} {g : pqAuthSigAndDdhIface.Tag}
    (hg : KiTruncTag g) {x : (pqAuthSigAndDdhIface.dom g).denote}
    {y : (pqAuthSigAndDdhIface.cod g).denote}
    (hy : keyIndNativeSigDdhAns cap g x y) :
    (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ cap := by
  rcases g with (pt | _) | (m | ⟨⟩)
  · exact hy
  · exact hg.elim
  · exact hy
  · exact hg.elim

private theorem keyIndNativeSigDdhAns_of_layLen {cap : ℕ} {g : pqAuthSigAndDdhIface.Tag}
    (hg : KiTruncTag g) {x : (pqAuthSigAndDdhIface.dom g).denote}
    {y : (pqAuthSigAndDdhIface.cod g).denote}
    (hy : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ cap) :
    keyIndNativeSigDdhAns cap g x y := by
  rcases g with (pt | _) | (m | ⟨⟩)
  · exact hy
  · exact hg.elim
  · exact hy
  · exact hg.elim

/-- `KiTruncLeafHyp` with **`A_out := keyIndNativeSigDdhAns cap`** and strongest raw guard
**`A_raw := authDeclNativeAns (keyIndNativeSigDdhAns cap)`** (combines native length cap with
`DeclLe` / `KiCodShort`!). -/
theorem kiTruncLeafHyp_keyIndNative_decl (W : CanonWidths) {w cap : ℕ}
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) :
    KiTruncLeafHyp W w
      (authDeclNativeAns (keyIndNativeSigDdhAns cap)) (keyIndNativeSigDdhAns cap) where
  inv := keyIndNativeSigDdhAns_canonGuardInv W cap
  trunc_pres g hg _ y hy :=
    ⟨keyIndNativeSigDdhAns_of_layLen hg
        (le_trans (layEnc_truncVal_le_of_layNoNat _ (codLay_noNat g) y)
          (keyIndNativeSigDdhAns_to_layLen hg hy)),
      fun _ => declLe_truncVal _ y⟩
  ddh_pres _ _ hy := ⟨hy, fun h => h.elim⟩
  val_fits g hg _ y hy :=
    valFitsW_of_layNoNat (pqAuthSigDdhAnsBridge.codLay g) (codLay_noNat g) y
      (lt_of_le_of_lt (keyIndNativeSigDdhAns_to_layLen hg hy) hcapF)
  leaf_room g hg := ⟨cap / 9, hcapR, fun _ y hy =>
    maxLeafLen_of_layNoNat (pqAuthSigDdhAnsBridge.codLay g) (codLay_noNat g) y
      (keyIndNativeSigDdhAns_to_layLen hg hy)⟩

/-- `KiTruncLeafHyp` with **`A_out := keyIndNativeSigDdhAns cap`** and pure **`A_raw := authDeclAns`**
(`authPullA authDeclAns = kiCodShortAns`!). -/
theorem kiTruncLeafHyp_keyIndNative_short (W : CanonWidths) {w cap : ℕ}
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) :
    KiTruncLeafHyp W w authDeclAns (keyIndNativeSigDdhAns cap) :=
  let H := kiTruncLeafHyp_keyIndNative_decl W hcapF hcapR
  { inv := H.inv
    trunc_pres := fun g hg x y hy => (H.trunc_pres g hg x y hy).2
    ddh_pres := fun x y hy => (H.ddh_pres x y hy).2
    val_fits := H.val_fits
    leaf_room := H.leaf_room }

/-- `KiTruncLeafHyp` for per-tag **`nativeAnsAG pqAuthSigDdhAnsBridge capG`** against
`authDeclNativeAns (nativeAnsAG pqAuthSigDdhAnsBridge capG)`. -/
theorem kiTruncLeafHyp_nativeAnsAG_decl (W : CanonWidths) {w : ℕ}
    (capG : pqAuthSigAndDdhIface.Tag → ℕ)
    (hCap : ∀ g, KiTruncTag g → capG (canonAuthSigDdhTag W g) ≤ capG g)
    (hCapF : ∀ g, KiTruncTag g → Fits w (capG g))
    (hCapR : ∀ g, KiTruncTag g → WidenRoom w (capG g / 9)) :
    KiTruncLeafHyp W w
      (authDeclNativeAns (nativeAnsAG pqAuthSigDdhAnsBridge capG))
      (nativeAnsAG pqAuthSigDdhAnsBridge capG) where
  inv :=
    { sigSign := fun m _ _ _ hy => le_trans hy (hCap (.inl (.inl (.sigSign m))) trivial)
      sigVerify := fun m _ _ _ hy => le_trans hy (hCap (.inl (.inl (.sigVerify m))) trivial)
      hkdf := fun m _ _ _ hy => le_trans hy (hCap (.inl (.inl (.hkdfDerive96 m))) trivial)
      sign := fun m _ _ _ hy => le_trans hy (hCap (.inr (.inl m)) trivial) }
  trunc_pres g _ _ y hy :=
    ⟨le_trans (layEnc_truncVal_le_of_layNoNat _ (codLay_noNat g) y) hy,
      fun _ => declLe_truncVal _ y⟩
  ddh_pres _ _ hy := ⟨hy, fun h => h.elim⟩
  val_fits g hg _ y hy :=
    valFitsW_of_layNoNat (pqAuthSigDdhAnsBridge.codLay g) (codLay_noNat g) y
      (lt_of_le_of_lt hy (hCapF g hg))
  leaf_room g hg := ⟨capG g / 9, hCapR g hg, fun _ y hy =>
    maxLeafLen_of_layNoNat (pqAuthSigDdhAnsBridge.codLay g) (codLay_noNat g) y hy⟩

private theorem authPullA_authDeclAns_eq :
    authPullA authDeclAns = kiCodShortAns := by
  funext g x y
  rcases g with pt | (m | ⟨⟩)
  · cases pt <;> simp [authPullA, authDeclAns, kiCodShortAns, KiCodShort, KiTruncTag,
      DeclLe, Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.CodShort]
  · change ((True → List.length y ≤ 64) = (List.length y ≤ 64)); simp
  · simp [authPullA, authDeclAns, kiCodShortAns, KiCodShort, KiTruncTag]

/-! ### Ready-to-use `compFitsW_canonKiTruncReSamp*` entry points -/

/-- **Strongest `compFitsW` transfer (`kiCodShortAns` on raw `c`!)**: from `compFitsW` and
`compQFit` on raw `c` under the *declared-width* guard **`kiCodShortAns`** (`KiCodShort`),
conclude `compFitsW` on `reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))` under the weaker
native bit-cap guard **`keyIndNativeSigDdhAns cap`**. -/
theorem compFitsW_canonKiTruncReSamp_of_short (f : SampFn pqAuthSigAndDdhIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x))
    (W : CanonWidths) {w cap N : ℕ}
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w N)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hR : QueriesIn (AuthSigDdhTagInRange W) (pqSigDdhToAuthC c)) (ρ : Env Γ)
    (hq : compQFit kiCodShortAns (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ)
    (hc : compFitsW w sEnc kiCodShortAns c ρ) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface f) w sEnc (keyIndNativeSigDdhAns cap)
      (reSampC f (canonKiTruncC W (pqSigDdhToAuthC c))) ρ := by
  refine compFitsW_canonKiTruncReSamp_gen f hfs W authDeclAns (keyIndNativeSigDdhAns cap)
    (kiTruncLeafHyp_keyIndNative_short W hcapF hcapR) hN c hR ρ ?_ ?_
  · rwa [authPullA_authDeclAns_eq]
  · rwa [authPullA_authDeclAns_eq]

/-! ## 4. Generic reduction-level `fitsInit` / `fitsStep` / `fitsFin` transport -/

private theorem pqBaseSampFn_support_subset' (w : ℕ) (hw : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw s x) ⊆ support (pqAuthSigAndDdhIface.smp.samp s x) :=
  fun s x => (support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)).subset

section GenericRed

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

end GenericRed

/-! ## 5. Instantiated `canonKiTSigR` (#11) and `canonKiTGdhR` (#12) phase transports -/

private theorem liftRen_get {S₀ : _root_.ReductionDsl.Sig} {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    (ξ : ∀ {u}, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) {ρ : Env Γ} {ρ' : Env Δ}
    (hρ : ∀ {u} (v : ReductionDsl.Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ {u} (v : ReductionDsl.Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hρ v

private theorem iterM_congr_eq {α : Type} {m : Type → Type} [Monad m] (f g : α → m α)
    (hf : ∀ a, f a = g a) : ∀ (n : ℕ) (a : α),
      ReductionDsl.iterM f n a = ReductionDsl.iterM g n a
  | 0, _ => rfl
  | n + 1, a => by
      dsimp only [ReductionDsl.iterM]
      rw [hf a]
      exact congrArg (g a >>= ·) (funext fun b => iterM_congr_eq f g hf n b)

private theorem foldML_congr_eq {α β : Type} {m : Type → Type} [Monad m]
    (f g : α → β → m β) (hf : ∀ x b, f x b = g x b) :
    ∀ (z : β) (xs : List α), ReductionDsl.foldML f z xs = ReductionDsl.foldML g z xs
  | _, [] => rfl
  | z, x :: xs => by
      dsimp only [ReductionDsl.foldML]
      rw [hf x z]
      exact congrArg (g x z >>= ·) (funext fun b => foldML_congr_eq f g hf b xs)

private theorem compQFit_compRename {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S₀)} (ξ : ∀ {u}, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {u} (v : ReductionDsl.Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      compQFit A Q c ρ → compQFit A Q (compRename ξ c) ρ' := by
  induction c with
  | ret _ | sample _ _ => intro _ _ _ _ _ _; trivial
  | query g e =>
      intro Δ ξ ρ ρ' hρ hq
      dsimp only [compRename, compQFit] at hq ⊢
      rwa [exprRename_eval e ξ ρ ρ' hρ]
  | bind c k ihc ihk =>
      intro Δ ξ ρ ρ' hρ ⟨hc, hk⟩
      refine ⟨ihc ξ ρ ρ' hρ hc, fun x hx => ?_⟩
      rw [wireEval_rename c ξ ρ ρ' hρ] at hx
      exact ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get ξ hρ x) (hk x hx)
  | ite b c d ihc ihd =>
      intro Δ ξ ρ ρ' hρ
      dsimp only [compRename, compQFit]
      rw [exprRename_eval b ξ ρ ρ' hρ]
      cases b.eval ρ <;> intro hq
      · exact ihd ξ ρ ρ' hρ hq
      · exact ihc ξ ρ ρ' hρ hq
  | caseOpt e n s ihn ihs =>
      intro Δ ξ ρ ρ' hρ
      dsimp only [compRename, compQFit]
      rw [exprRename_eval e ξ ρ ρ' hρ]
      rcases e.eval ρ with _ | x <;> intro hq
      · exact ihn ξ ρ ρ' hρ hq
      · exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get ξ hρ x) hq
  | caseSum e l r ihl ihr =>
      intro Δ ξ ρ ρ' hρ
      dsimp only [compRename, compQFit]
      rw [exprRename_eval e ξ ρ ρ' hρ]
      rcases e.eval ρ with x | y <;> intro hq
      · exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get ξ hρ x) hq
      · exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (liftRen_get ξ hρ y) hq
  | iter n e body ih =>
      intro Δ ξ ρ ρ' hρ hq j hj a ha
      dsimp only [compRename, compQFit] at hq
      simp only [exprRename_eval e ξ ρ ρ' hρ] at ha
      rw [iterM_congr_eq _ _ (fun a' => wireEval_rename body (liftRen ξ) (.cons a' ρ)
        (.cons a' ρ') (liftRen_get ξ hρ a'))] at ha
      exact ih (liftRen ξ) (.cons a ρ) (.cons a ρ') (liftRen_get ξ hρ a) (hq j hj a ha)
  | findM K l p ih | anyM K l p ih | mapM K l p ih | consumeFirstM K l p _ ih =>
      intro Δ ξ ρ ρ' hρ hq x hx
      dsimp only [compRename, compQFit] at hq
      simp only [exprRename_eval l ξ ρ ρ' hρ] at hx
      exact ih (liftRen ξ) (.cons x ρ) (.cons x ρ') (liftRen_get ξ hρ x) (hq x hx)
  | foldM K l z f ih =>
      intro Δ ξ ρ ρ' hρ hq j hj x hx acc hacc
      dsimp only [compRename, compQFit] at hq
      simp only [exprRename_eval l ξ ρ ρ' hρ] at hx hacc
      simp only [exprRename_eval z ξ ρ ρ' hρ] at hacc
      rw [foldML_congr_eq _ _ (fun x' b' => wireEval_rename f (liftRen (liftRen ξ))
        (.cons x' (.cons b' ρ)) (.cons x' (.cons b' ρ'))
        (liftRen_get (liftRen ξ) (liftRen_get ξ hρ b') x'))] at hacc
      exact ih (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
        (liftRen_get (liftRen ξ) (liftRen_get ξ hρ acc) x) (hq j hj x hx acc hacc)

private theorem compQFit_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote)
    (hq : compQFit A Q c (.cons (clampFixedVal rIn x) .nil)) :
    compQFit A Q (clampPhase1 c) (.cons x .nil) := by
  unfold clampPhase1
  by_cases hn : needsClamp rIn = true
  · simp only [hn, ↓reduceIte, compQFit, true_and]
    intro y hy
    have hy' : y = clampFixedVal rIn x := by
      have hp := mem_gsupp_pure hy
      simpa [clampFixedE_eval, Expr.eval, Env.get] using hp
    subst hy'
    exact compQFit_compRename A Q c renClamp1 (.cons (clampFixedVal rIn x) .nil)
      (.cons (clampFixedVal rIn x) (.cons x .nil))
      (fun v => by cases v with | zero => rfl | succ v' => cases v') hq
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    rwa [clampFixedVal_of_not_needsClamp hn x] at hq

section KeyIndSigArm

/-- **`canonKiTSigR` (#11) `fitsInit` (unconditional argument bound, `kiCodShortAns`-raw)**:
plugs `KiSigDdhArgLenBOps.sigKH_init_compArgsIn` at `N = 2 ^ 18`. Parametric in `w`, `cap`. -/
theorem canonKiTSig_fitsInit_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (pk : (PB (ℓ := 0) (Pt := Empty) 32).denote)
    (hc : compFitsW w sEnc kiCodShortAns
      (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init (.cons pk .nil)) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTSigR S b w hw).init (.cons pk .nil) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init
    (by dsimp only [clampIn1]; rw [pqSigDdhToAuthC_clampPhase1]; exact (queriesIn_clampPhase1 _ _).mpr (sigKH_toAuth_inRange S b).init) _
    (compQFit_clampPhase1 _ _ _ pk (sigKH_init_compArgsIn S b kiCodShortAns le_rfl _)) hc

/-- **`canonKiTSigR` (#11) `fitsStep` (`kiCodShortAns`-raw, parametric ONLY in `hPk` & pre-B5 `hQ`)**:
plugs `KiSigDdhArgLenBOps.sigKH_handle_compArgsIn` at `N = 2 ^ 18` via `ansLBOK_kiCodShortAns`
(requires NO `cap / 9 ≤ kiArgLenPre` side condition!). -/
theorem canonKiTSig_fitsStep_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (s : (sigKeyInd1KeyKindAtomicProgH S b).σ.denote) (q : (keyIndSpec S).Domain)
    (hPk : (sigTargetPk s).length ≤ kiArgLenPre)
    (hQ : keyIndQBundleLen S kiArgLenPre kiArgLenPre ((pqKeyIndCodec S).qenc q))
    (hc : compFitsW w sEnc kiCodShortAns (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil))) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTSigR S b w hw).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil)) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (sigKeyInd1KeyKindAtomicProgH S b).handle
    (sigKH_toAuth_inRange S b).handle _
    (sigKH_handle_compArgsIn S b kiCodShortAns
      (ansLBOK_kiCodShortAns (by decide) (by decide)) le_rfl s _ hPk hQ) hc

/-- **`canonKiTSigR` (#11) `fitsFin` (`kiCodShortAns`-raw, unconditional argument bound)**. -/
theorem canonKiTSig_fitsFin_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (s : (sigKeyInd1KeyKindAtomicProgH S b).σ.denote) (b' : Bool)
    (hc : compFitsW w sEnc kiCodShortAns (sigKeyInd1KeyKindAtomicProgH S b).finish
      (.cons s (.cons b' .nil))) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTSigR S b w hw).finish (.cons s (.cons b' .nil)) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (sigKeyInd1KeyKindAtomicProgH S b).finish
    (sigKH_toAuth_inRange S b).finish _
    (sigKH_finish_compArgsIn S b kiCodShortAns le_rfl _) hc

end KeyIndSigArm

section KeyIndGdhArm

/-- **`canonKiTGdhR` (#12) `fitsInit` (unconditional argument bound, `kiCodShortAns`-raw)**. -/
theorem canonKiTGdh_fitsInit_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (uv : (Ty.prod (PB (ℓ := 0) (Pt := Empty) 32) (PB (ℓ := 0) (Pt := Empty) 32)).denote)
    (hc : compFitsW w sEnc kiCodShortAns
      (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init (.cons uv .nil)) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTGdhR S b w hw).init (.cons uv .nil) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init
    (by dsimp only [clampIn1]; rw [pqSigDdhToAuthC_clampPhase1]; exact (queriesIn_clampPhase1 _ _).mpr (gdhKH_toAuth_inRange S b).init) _
    (compQFit_clampPhase1 _ _ _ uv (gdhKH_init_compArgsIn S b kiCodShortAns le_rfl _)) hc

/-- **`canonKiTGdhR` (#12) `fitsStep` (`kiCodShortAns`-raw, parametric ONLY in `hV` & pre-B5 `hQ`)**. -/
theorem canonKiTGdh_fitsStep_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (s : (fgKeyInd1KeyGapDhKindAtomicProgH S b).σ.denote) (q : (keyIndSpec S).Domain)
    (hV : (gdhTargetV s).length ≤ kiArgLenPre)
    (hQ : keyIndQBundleLen S kiArgLenPre kiArgLenPre ((pqKeyIndCodec S).qenc q))
    (hc : compFitsW w sEnc kiCodShortAns (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil))) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTGdhR S b w hw).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil)) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
    (gdhKH_toAuth_inRange S b).handle _
    (gdhKH_handle_compArgsIn S b kiCodShortAns
      (ansLBOK_kiCodShortAns (by decide) (by decide)) le_rfl s _ hV hQ) hc

/-- **`canonKiTGdhR` (#12) `fitsFin` (`kiCodShortAns`-raw, unconditional argument bound)**. -/
theorem canonKiTGdh_fitsFin_of_short (S : Setup) (b : QueryBudget) {w cap : ℕ} (hw : 0 < w)
    (hcapF : Fits w cap) (hcapR : WidenRoom w (cap / 9)) (hN : WidenRoom w (2 ^ 18))
    (s : (fgKeyInd1KeyGapDhKindAtomicProgH S b).σ.denote) (b' : Bool)
    (hc : compFitsW w sEnc kiCodShortAns (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish
      (.cons s (.cons b' .nil))) :
    compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) w sEnc
      (keyIndNativeSigDdhAns cap) (canonKiTGdhR S b w hw).finish (.cons s (.cons b' .nil)) :=
  compFitsW_canonKiTruncReSamp_of_short (pqBaseSampFn w hw) (pqBaseSampFn_support_subset' w hw)
    tightWidths hcapF hcapR hN (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish
    (gdhKH_toAuth_inRange S b).finish _
    (gdhKH_finish_compArgsIn S b kiCodShortAns le_rfl _) hc

end KeyIndGdhArm

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
