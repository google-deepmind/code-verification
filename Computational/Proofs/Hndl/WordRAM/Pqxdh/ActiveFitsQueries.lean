/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Word-Size Fits (`compFitsW`), Guarded Query Caps, & Exact `IsQueryBoundP` Bounds (`ActiveFitsQueries`)

Untrusted, proof-side only (`std3` axioms only). Establishes the three remaining dynamic safety
obligations for `hndlKemCcaClampedRed` and `hndlHkdfPrfActiveRed`:

1. **`compFitsW` across `init`, `handle`, `finish` & `reSampC` transfer (§1):**
   - Uniform `ValB M_nat M_len M_b` value bound and syntactic `exprSafeB` / `compSafeB`
     deciders (certified once per arm via `kernel_rfl`, independent of symbolic `S, b`), proving
     `compFitsW w sEnc` for every phase of both reductions under `SetupFits32 S`, `RAMWordWindow w`,
     `RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO`, `HndlStateInv`, and wire-bounded
     inputs `|encode q| ≤ n ≤ nIO`.
2. **Per-phase & per-kind `GuardedQueriesWithin` (§2):**
   - `init` (`0`), `finish` (`0`), `handle` kind 0 (`activeMSend S b + 12 ≤ pqCanonQKind 0`),
     and `handle` kind 1 (`1 ≤ pqCanonQKind 1` via `dispatchKeyIndQ` projection onto `roQueryArm`),
     plus exact preservation under `reSampC (pqBaseSampFn w hw0)`.
3. **End-to-end `IsQueryBoundP` bounds on `R.eval` (§3):**
   - `q_prim ≤ primQueryBudget S b` for both reductions via `CostedReduction.queryBound_eval`.
   - `q_dec ≤ hndlKemDecQueryBudget S b` on `hndlKemCcaClampedRed.eval` (unconditionally for every
     adversary `A`, via `vRemChal st` potential induction).
   - `q_prf ≤ hndlHkdfPrfQueryBudget S b` on `hndlHkdfPrfActiveRed.eval` (unconditionally for every
     adversary `A`, via `vRemChal st` potential induction).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort Comp CostedReduction Env Expr FinT
  Iface Ops PB PU32 Sig Ty UniformSamplerTag Var bits handlerImpl isGameQuery pqAtomicOps
  pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec
  kyberCtLen kyberPkLen primQueryBudget)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Hndl (hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget kemCcaSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetRAM_decomp
  stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns
  hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (acceptCoreC activeMId activeMOn activeMOpk
  activeMRecv activeMSend activeMSpk bindV caseOptV compConstsLe corruptIKArm deriveRealHkdfC
  evalSlotKdfPrfC exprConstsLe genChalSlotsC genNormalSlotsC genOPKArm genSpkArm guardOnline
  hkdfPrfDecPlug hkdfPrfInitPlug hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_constsLe
  hndlHkdfPrfHandleC hndlHkdfPrfInitC hndlKemCcaHandleC hndlMaxConst hndlStateT incOnState
  initPrinArm initiateCoreC kemCcaDecPlug kemCcaInitPlug letV mkState registerKeyArm
  revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm sampBool sampIndex
  testSessionArm)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlStateInv
  KeyIndQBytesLe PartnerKeysLenLe hndlKemCcaClampedInitC hndlKemCcaClampedRed
  hndlKemCcaClampedRed_constsLe hkdfPrfAnsByteBound_of_native kemCcaAnsByteBound_of_native
  keyIndQ_bytes_le_of_encQ_le ramWidthOK_hndl_fits vAdv vBStar vChalIn vInitSess vOnCnt vOpks
  vPrfCache vPrins vRecvCnt vRemChal vRespSess vSStar vSecb vSeenTriples vSendCnt vSpkCnt vSpks
  vUsedNoOpk vUsedOpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv (compFitsW_reSampC_hkdfPrf_iff
  compFitsW_reSampC_kemCca_iff gsupp_reSampC_hkdfPrf_eq gsupp_reSampC_kemCca_eq)

/-! ## §1. Syntactic Value-Bound & `compFitsW` Soundness Engine -/

section FitsEngine

/-- Uniform value bound on `pqAtomicSig` values: all `Nat`/`.fin` leaves `≤ M_nat`, all list
lengths `≤ M_len`, and all `pbytes` payloads `≤ M_b` (no `.tbl` or unused sorts). -/
@[expose] def ValB (M_nat M_len M_b : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes _), bs => bs.length ≤ M_b
  | .base (.fin _), k => k.val ≤ M_nat
  | .base .pu32, _ | .base .bv128, _ | .base .bv256, _ | .base .bv512, _ => True
  | .base _, _ => False
  | .unit, _ | .bool, _ => True
  | .nat, n => n ≤ M_nat
  | .opt _, none => True
  | .opt t, some a => ValB M_nat M_len M_b t a
  | .prod t u, (a, b) => ValB M_nat M_len M_b t a ∧ ValB M_nat M_len M_b u b
  | .sum t _, .inl a => ValB M_nat M_len M_b t a
  | .sum _ u, .inr b => ValB M_nat M_len M_b u b
  | .list t, l => l.length ≤ M_len ∧ ∀ x ∈ l, ValB M_nat M_len M_b t x
  | .tbl _, _ => False

/-- Environment-level `ValB`. -/
@[expose] def EnvB (M_nat M_len M_b : ℕ) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => ValB M_nat M_len M_b t v ∧ EnvB M_nat M_len M_b ρ

theorem EnvB.nil {N L B : ℕ} : EnvB N L B .nil := trivial

theorem EnvB.cons {N L B : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {v : t.denote} {ρ : Env Γ} (hv : ValB N L B t v) (hρ : EnvB N L B ρ) :
    EnvB N L B (.cons v ρ) := ⟨hv, hρ⟩

theorem ValB.mono {N₁ N₂ L₁ L₂ B₁ B₂ : ℕ} (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, ValB N₁ L₁ B₁ t v → ValB N₂ L₂ B₂ t v := by
  intro t
  induction t with
  | base s =>
      cases s <;> intro v h
      all_goals try exact le_trans h hB
      all_goals try exact le_trans h hN
      all_goals try exact trivial
      all_goals exact h
  | unit | bool => intro _ _; exact trivial
  | nat => intro _ h; exact le_trans h hN
  | opt t ih =>
      intro v h
      cases v with
      | none => exact trivial
      | some a => exact ih h
  | prod t u iht ihu =>
      intro v h
      exact ⟨iht h.1, ihu h.2⟩
  | sum t u iht ihu =>
      intro v h
      cases v with
      | inl a => exact iht h
      | inr b => exact ihu h
  | list t ih =>
      intro l h
      exact ⟨le_trans h.1 hL, fun x hx => ih (h.2 x hx)⟩
  | tbl _ => intro _ h; exact h

theorem EnvB.mono {N₁ N₂ L₁ L₂ B₁ B₂ : ℕ} (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) :
    ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ}, EnvB N₁ L₁ B₁ ρ → EnvB N₂ L₂ B₂ ρ
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨ValB.mono hN hL hB h.1, EnvB.mono hN hL hB h.2⟩

theorem EnvB.get {N L B : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {ρ : Env Γ} (v : Var Γ t),
      EnvB N L B ρ → ValB N L B t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ _, .succ v, h => EnvB.get v h.2

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits
  have hlt : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

private theorem bits_le_w_of_fits {w x : ℕ} (hw : 1 ≤ w) (hx : Fits w x) : bits x ≤ w := by
  unfold bits
  by_cases h0 : x = 0
  · subst h0; simp; omega
  · have hlg := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hx
    omega

private theorem fits_of_le {w a b : ℕ} (hle : a ≤ b) (hb : Fits w b) : Fits w a :=
  lt_of_le_of_lt hle hb

private theorem valFitsW_of_valB {w N L B : ℕ} (hw : 64 ≤ w)
    (hN : Fits w (2 * N + 4)) (hL : Fits w L) (hB : Fits w (9 * B + 1)) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, ValB N L B t v → ValFitsW w sEnc t v := by
  intro t
  induction t with
  | base s =>
      cases s with
      | pbytes m =>
          intro bs h
          dsimp only [ValB] at h
          dsimp only [ValFitsW]; rw [sEnc_pbytes_length m bs]; unfold Fits at hB ⊢; omega
      | fin n =>
          intro k h
          dsimp only [ValB] at h
          dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) (.fin n) k).length ≤ 2 * bits k.val + 2 :=
            encode_nat_length_le k.val
          have h2 := bits_le_succ k.val
          unfold Fits at hN ⊢; omega
      | pu32 =>
          intro x _
          dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) .pu32 x).length = 32 := encode_bitVec_length x.toBitVec
          rw [h1]; unfold Fits
          exact lt_of_lt_of_le (by decide : 32 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
      | bv128 =>
          intro x _
          dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) .bv128 x).length = 128 := encode_bitVec_length x
          rw [h1]; unfold Fits
          exact lt_of_lt_of_le (by decide : 128 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
      | bv256 =>
          intro x _
          dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) .bv256 x).length = 256 := encode_bitVec_length x
          rw [h1]; unfold Fits
          exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
      | bv512 =>
          intro x _
          dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) .bv512 x).length = 512 := encode_bitVec_length x
          rw [h1]; unfold Fits
          exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
      | bytes _ | u8 | u32 | u64 | pk | idKey | plain | pt | ghostSt | binSt =>
          intro _ h; exact h.elim
  | unit | bool => intro _ _; exact trivial
  | nat =>
      intro n h
      exact fits_of_le (Nat.le_trans h (by omega)) hN
  | opt t ih =>
      intro v h
      cases v with
      | none => exact trivial
      | some a => exact ih h
  | prod t u iht ihu =>
      intro v h
      exact ⟨iht h.1, ihu h.2⟩
  | sum t u iht ihu =>
      intro v h
      cases v with
      | inl a => exact iht h
      | inr b => exact ihu h
  | list t ih =>
      intro l h
      exact ⟨by unfold Fits at hL ⊢; have := h.1; omega, fun x hx => ih (h.2 x hx)⟩
  | tbl _ => intro _ h; exact h.elim

@[expose] def isNatOne {Γ : List (Ty pqAtomicSig)} :
    {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, .nat 1 => true
  | _, _ => false

private theorem isNatOne_spec {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (h : isNatOne e = true) :
    ∃ (heq : t = .nat), heq ▸ e = .nat 1 := by
  cases e with
  | nat k =>
      cases k with
      | zero => simp [isNatOne] at h
      | succ m =>
          cases m with
          | zero => exact ⟨rfl, rfl⟩
          | succ _ => simp [isNatOne] at h
  | _ => simp [isNatOne] at h

private theorem isNatOne_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    isNatOne (exprRename ξ e) = isNatOne e := by
  cases e with
  | nat k =>
      cases k with
      | zero => rfl
      | succ m => cases m <;> rfl
  | _ => rfl

/-- Syntactic shape checker for `Expr pqAtomicOps` (independent of symbolic `S, b`):
- `cmpMode = true`: inside a `.lt` / `.eqN` comparison, allowing `.mulK`, `.add` (up to `dAdd`),
  and `.pbytesLen` (output is `.bool`, no value escape).
- `cmpMode = false`: value-producing mode, allowing at most `dAdd` `+ 1` increments, `dCat`
  doublings of `pbytes` length (`≤ 2 ^ dCat * B`), and `dCons` `.cons` increments (`≤ L + dCons`). -/
@[expose] def exprSafeB (cmpMode : Bool) (dAdd dCat dCons : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b =>
      if cmpMode then
        decide (0 < dAdd) && exprSafeB true (dAdd - 1) dCat dCons a &&
          exprSafeB false 0 dCat dCons b
      else
        isNatOne b && decide (0 < dAdd) && exprSafeB false (dAdd - 1) dCat dCons a
  | _, _, .sub a b => exprSafeB false 0 dCat dCons a && exprSafeB false 0 dCat dCons b
  | _, _, .mulK _ a => cmpMode && exprSafeB false 0 dCat dCons a
  | _, _, .divK _ _ | _, _, .modK _ _ => false
  | _, _, .lt a b | _, _, .eqN a b => exprSafeB true 2 5 0 a && exprSafeB true 2 5 0 b
  | _, _, .not a => exprSafeB false 0 5 0 a
  | _, _, .and a b => exprSafeB false 0 5 0 a && exprSafeB false 0 5 0 b
  | _, _, .ite c a b =>
      exprSafeB false 0 5 0 c && exprSafeB cmpMode dAdd dCat dCons a &&
        exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .pair a b => exprSafeB cmpMode dAdd dCat dCons a && exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a =>
      exprSafeB cmpMode dAdd dCat dCons a
  | _, _, .len a => exprSafeB false 0 0 dCons a
  | _, _, .caseOpt e n s =>
      exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons n &&
        exprSafeB cmpMode dAdd dCat dCons s
  | _, _, .caseSum e l r =>
      exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons l &&
        exprSafeB cmpMode dAdd dCat dCons r
  | _, _, .letE e b => exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .op o a =>
      match o with
      | .pbytesLit _ v => decide (v.length ≤ 32) && exprSafeB false 0 0 0 a
      | .pbytesWiden _ _ => exprSafeB false 0 dCat 0 a
      | .pbytesCons _ _ => decide (0 < dCat) && exprSafeB false 0 (dCat - 1) 0 a
      | .pbytesCat _ _ => decide (0 < dCat) && exprSafeB false 0 (dCat - 1) 0 a
      | .pbytesLen _ => cmpMode && exprSafeB false 0 5 0 a
      | .pbytesEq _ _ => exprSafeB false 0 5 0 a
      | .pu32Eq | .finEq _ | .pu32OfNat | .finVal _ | .bv256ToPbytes32 =>
          exprSafeB false 0 0 0 a
      | .pbytesToBv256 => exprSafeB false 0 5 0 a
      | _ => false
  | _, _, .cons x l =>
      decide (0 < dCons) && exprSafeB false 0 0 0 x && exprSafeB false 0 0 (dCons - 1) l
  | _, _, .take n l => exprSafeB false 0 0 0 n && exprSafeB false 0 0 dCons l
  | _, _, .findB _ l p | _, _, .anyB _ l p =>
      exprSafeB false 0 0 0 l && exprSafeB false 0 5 0 p
  | _, _, .mapB _ l f => exprSafeB false 0 0 0 l && exprSafeB false 0 0 0 f
  | _, _, .foldrB _ l z f =>
      exprSafeB false 0 0 0 l && exprSafeB false 0 0 0 z && exprSafeB false 0 0 0 f
  | _, _, .appendL _ _ _ | _, _, .tconst _ | _, _, .tget _ _ | _, _, .tset _ _ _ => false

/-- Ambient arithmetic headroom hypothesis for `exprSafeB` soundness. -/
structure FitsCtx (w M_c N L B : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  h1Mc : 1 ≤ M_c
  h32B : 32 ≤ B
  hMcN : M_c ≤ N
  hLN : L + 1 ≤ N
  hQuad : Fits w (M_c * N + 2 * N + 32 * B + 2)
  hN2 : Fits w (2 * N + 4)
  hL1 : Fits w (L + 1)
  hB32 : Fits w (9 * (32 * B) + 1)
  hOpIo : Fits w (opFitsK * w * (4 * B + 20))

private theorem fitsCtx_mono {w M_c N₁ N₂ L₁ L₂ B₁ B₂ : ℕ}
    (ctx : FitsCtx w M_c N₂ L₂ B₂) (h32 : 32 ≤ B₁) (hMc : M_c ≤ N₁) (hLN : L₁ + 1 ≤ N₁)
    (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) : FitsCtx w M_c N₁ L₁ B₁ where
  hw64 := ctx.hw64
  hw192 := ctx.hw192
  h1Mc := ctx.h1Mc
  h32B := h32
  hMcN := hMc
  hLN := hLN
  hQuad := fits_of_le (by have := Nat.mul_le_mul_left M_c hN; omega) ctx.hQuad
  hN2 := fits_of_le (by omega) ctx.hN2
  hL1 := fits_of_le (by omega) ctx.hL1
  hB32 := fits_of_le (by omega) ctx.hB32
  hOpIo := fits_of_le (Nat.mul_le_mul_left (opFitsK * w) (by omega)) ctx.hOpIo

private def exprOutN (M_c N B : ℕ) (cmpMode : Bool) (dAdd : ℕ) : ℕ :=
  if cmpMode then M_c * N + dAdd * N + 32 * B else N + dAdd

private theorem le_exprOutN {M_c N B : ℕ} (h1 : 1 ≤ M_c) (cmpMode : Bool) (dAdd : ℕ) :
    N ≤ exprOutN M_c N B cmpMode dAdd := by
  cases cmpMode <;> simp only [exprOutN, Bool.false_eq_true, ↓reduceIte]
  · omega
  · have := Nat.le_mul_of_pos_left N h1; omega

private def opSafeInput (N L B : ℕ) (cmpMode : Bool) (dCat : ℕ) :
    (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Prop
  | .pbytesLit _ v, _ => v.length ≤ 32
  | .pbytesWiden _ _, x => ValB N L (2 ^ dCat * B) _ x
  | .pbytesCons _ _, x => 0 < dCat ∧ ValB N L (2 ^ (dCat - 1) * B) _ x
  | .pbytesCat _ _, x => 0 < dCat ∧ ValB N L (2 ^ (dCat - 1) * B) _ x
  | .pbytesLen _, x => cmpMode = true ∧ ValB N L (32 * B) _ x
  | .pbytesEq _ _, x => ValB N L (32 * B) _ x
  | .pu32Eq, x | .finEq _, x | .pu32OfNat, x | .finVal _, x | .bv256ToPbytes32, x =>
      ValB N L B _ x
  | .pbytesToBv256, x => ValB N L (32 * B) _ x
  | _, _ => False

private theorem op_fits_of_safe {w M_c N L B : ℕ} (ctx : FitsCtx w M_c N L B)
    (cmpMode : Bool) (dAdd dCat : ℕ) (hdC : dCat ≤ 5)
    (o : AtomicPureOp) (x : (pqAtomicOps.dom o).denote)
    (hSafe : opSafeInput N L B cmpMode dCat o x) :
    ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x) ∧
    Fits w (opFitsK * w * (pqAtomicOps.ioW o x + 1)) ∧
    ValB (exprOutN M_c N B cmpMode dAdd) L (2 ^ dCat * B)
      (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have hPow32 : 2 ^ dCat ≤ 32 := Nat.pow_le_pow_right (by decide) hdC
  have hPowB : 2 ^ dCat * B ≤ 32 * B := Nat.mul_le_mul_right B hPow32
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hIo : ∀ n, n + 1 ≤ 4 * B + 20 → Fits w (opFitsK * w * (n + 1)) := fun n hn =>
    fits_of_le (Nat.mul_le_mul_left (opFitsK * w) hn) ctx.hOpIo
  have hBitsDiv0 : ∀ k, k ≤ N → bits k / 256 = 0 := fun k hk => by
    have hb : bits k ≤ w := bits_le_w_of_fits (by have := ctx.hw64; omega)
      (fits_of_le (by omega) ctx.hN2)
    have := ctx.hw192; omega
  have hB32N : Fits w (32 * B) := fits_of_le (by omega) ctx.hB32
  cases o with
  | pbytesLit m v =>
      have hv : v.length ≤ 32 := hSafe
      have hvB : v.length ≤ 2 ^ dCat * B :=
        le_trans hv (le_trans ctx.h32B (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)))
      refine ⟨?_, hIo _ ?_, hvB⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        rw [sEnc_pbytes_length m v]
        exact fits_of_le (by omega) ctx.hB32
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have := ctx.h32B; omega
  | pbytesWiden m d =>
      have hx : x.length ≤ 2 ^ dCat * B := hSafe
      refine ⟨?_, hIo _ ?_, hx⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        rw [sEnc_pbytes_length (m + d) x]
        exact fits_of_le (by omega) ctx.hB32
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have h32 : x.length ≤ 32 * B := le_trans hx hPowB
        have := ctx.h32B; omega
  | pbytesCons b m =>
      obtain ⟨hd0, hx⟩ := hSafe
      dsimp only [ValB] at hx
      have hPowSplit : 2 ^ dCat = 2 ^ (dCat - 1) + 2 ^ (dCat - 1) := by
        cases dCat with
        | zero => omega
        | succ k => rw [Nat.pow_succ, Nat.mul_two]; rfl
      have hlen : (b :: x).length ≤ 2 ^ dCat * B := by
        rw [List.length_cons, hPowSplit, Nat.add_mul]
        have hpos : 1 ≤ 2 ^ (dCat - 1) * B :=
          Nat.mul_pos (Nat.two_pow_pos _) (by have := ctx.h32B; omega)
        omega
      refine ⟨?_, hIo _ ?_, hlen⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        rw [sEnc_pbytes_length (m + 1) (b :: x)]
        exact fits_of_le (by omega) ctx.hB32
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io, List.length_cons]
        have h32 : x.length + 1 ≤ 32 * B := le_trans (by simpa using hlen) hPowB
        have := ctx.h32B; omega
  | pbytesCat m n =>
      obtain ⟨hd0, hx1, hx2⟩ := hSafe
      dsimp only [ValB] at hx1 hx2
      have hPowSplit : 2 ^ dCat = 2 ^ (dCat - 1) + 2 ^ (dCat - 1) := by
        cases dCat with
        | zero => omega
        | succ k => rw [Nat.pow_succ, Nat.mul_two]; rfl
      have hlen : (x.1 ++ x.2).length ≤ 2 ^ dCat * B := by
        rw [List.length_append, hPowSplit, Nat.add_mul]; omega
      refine ⟨?_, hIo _ ?_, hlen⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        rw [sEnc_pbytes_length (m + n) (x.1 ++ x.2)]
        exact fits_of_le (by omega) ctx.hB32
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io, List.length_append]
        have h16 : 2 ^ (dCat - 1) ≤ 16 :=
          Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (by omega : dCat - 1 ≤ 4)
        have h1 : x.1.length ≤ 16 * B := le_trans hx1 (Nat.mul_le_mul_right B h16)
        have h2 : x.2.length ≤ 16 * B := le_trans hx2 (Nat.mul_le_mul_right B h16)
        have := ctx.h32B; omega
  | pbytesLen m =>
      obtain ⟨hcmp, hx⟩ := hSafe
      dsimp only [ValB] at hx
      subst hcmp
      have hbl0 : bits x.length / 256 = 0 := by
        have hb : bits x.length ≤ w :=
          bits_le_w_of_fits (by have := ctx.hw64; omega) (fits_of_le hx hB32N)
        have := ctx.hw192; omega
      refine ⟨fits_of_le hx hB32N, hIo _ ?_, ?_⟩
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have := ctx.h32B; omega
      · change x.length ≤ exprOutN M_c N B true dAdd
        simp only [exprOutN, ↓reduceIte]; omega
  | pbytesEq m n =>
      obtain ⟨hx1, hx2⟩ := hSafe
      dsimp only [ValB] at hx1 hx2
      refine ⟨trivial, hIo _ ?_, trivial⟩
      dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
      have := ctx.h32B; omega
  | pu32Eq =>
      refine ⟨trivial, hIo _ ?_, trivial⟩
      dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
      have := ctx.h32B; omega
  | finEq n =>
      obtain ⟨hx1, hx2⟩ := hSafe
      dsimp only [ValB] at hx1 hx2
      have hb1 := hBitsDiv0 x.1.val hx1
      have hb2 := hBitsDiv0 x.2.val hx2
      refine ⟨trivial, hIo _ ?_, trivial⟩
      dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
        Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
      have := ctx.h32B; omega
  | pu32OfNat =>
      have hx : x ≤ N := hSafe
      have hb := hBitsDiv0 x hx
      refine ⟨?_, hIo _ ?_, trivial⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        have h1 : (sEnc (S := pqAtomicSig) .pu32 (UInt32.ofNat x)).length = 32 :=
          encode_bitVec_length (UInt32.ofNat x).toBitVec
        rw [h1]; exact lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow64
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have := ctx.h32B; omega
  | finVal n =>
      have hx : x.val ≤ N := hSafe
      have hb := hBitsDiv0 x.val hx
      refine ⟨fits_of_le (by dsimp only [pqAtomicOps, AtomicPureOp.eval]; omega) ctx.hN2,
        hIo _ ?_, ?_⟩
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have := ctx.h32B; omega
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValB]
        exact le_trans hx (le_exprOutN ctx.h1Mc cmpMode dAdd)
  | bv256ToPbytes32 =>
      have hlen : (SignalPqxdh.word256ToBytes x).length = 32 := by
        simp [SignalPqxdh.word256ToBytes]
      have h32B : 32 ≤ 2 ^ dCat * B :=
        le_trans ctx.h32B (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat))
      refine ⟨?_, hIo _ ?_, by change (SignalPqxdh.word256ToBytes x).length ≤ _; omega⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        rw [sEnc_pbytes_length 32 _, hlen]
        exact fits_of_le (by have := ctx.h32B; omega) ctx.hB32
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        rw [hlen]; have := ctx.h32B; omega
  | pbytesToBv256 =>
      have hx : x.length ≤ 32 * B := hSafe
      refine ⟨?_, hIo _ ?_, trivial⟩
      · dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
        have h1 : (sEnc (S := pqAtomicSig) .bv256 (pqAtomicOps.eval .pbytesToBv256 x)).length = 256 :=
          encode_bitVec_length _
        change (sEnc (S := pqAtomicSig) .bv256 (pqAtomicOps.eval .pbytesToBv256 x)).length < 2 ^ w
        rw [h1]; exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) h2pow64
      · dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io]
        have := ctx.h32B; omega
  | _ => exact hSafe.elim

private theorem foldr_valB {α β : Type} (P : α → Prop) (Q : β → Prop) (f : α → β → β)
    (hf : ∀ a b, P a → Q b → Q (f a b)) :
    ∀ (l : List α) (z : β), (∀ a ∈ l, P a) → Q z → Q (l.foldr f z)
  | [], _, _, hz => hz
  | a :: l, z, hall, hz =>
      hf a _ (hall a List.mem_cons_self)
        (foldr_valB P Q f hf l z (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hz)

private theorem exprSafeB_sound {w M_c N L B : ℕ} (ctx : FitsCtx w M_c N L B) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (cmpMode : Bool) (dAdd dCat dCons : ℕ),
      dAdd ≤ 2 → dCat ≤ 5 → dCons ≤ 1 →
      exprSafeB cmpMode dAdd dCat dCons e = true →
      exprConstsLe M_c e →
      ∀ {ρ : Env Γ}, EnvB N L B ρ →
        exprFitsW w sEnc e ρ ∧
        ValB (exprOutN M_c N B cmpMode dAdd) (L + dCons) (2 ^ dCat * B) t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v =>
      intro cmpMode dAdd dCat dCons _ _ _ _ _ ρ hρ
      exact ⟨trivial, ValB.mono (le_exprOutN ctx.h1Mc cmpMode dAdd) (Nat.le_add_right L dCons)
        (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (EnvB.get v hρ)⟩
  | unit | bool _ | none =>
      intro _ _ _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _
      exact ⟨trivial, Nat.zero_le _, fun _ h => nomatch h⟩
  | nat k =>
      intro cmpMode dAdd _ _ _ _ _ _ hk _ _
      have hkN : k ≤ N := le_trans hk ctx.hMcN
      exact ⟨fits_of_le (by omega) ctx.hN2,
        le_trans hkN (le_exprOutN ctx.h1Mc cmpMode dAdd)⟩
  | add a b iha ihb =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      cases cmpMode with
      | true =>
          simp only [exprSafeB, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨hd0, hsa⟩, hsb⟩ := hs
          obtain ⟨hfa, hva⟩ := iha true (dAdd - 1) dCat dCons (by omega) hdC hdL hsa hc.1 hρ
          obtain ⟨hfb, hvb⟩ := ihb false 0 dCat dCons (by omega) hdC hdL hsb hc.2 hρ
          have hva' : (a.eval ρ : ℕ) ≤ M_c * N + (dAdd - 1) * N + 32 * B := by
            simpa [ValB, exprOutN] using hva
          have hvb' : (b.eval ρ : ℕ) ≤ N := by
            simpa [ValB, exprOutN] using hvb
          have hdEq : (dAdd - 1) * N + N = dAdd * N := by
            cases dAdd with
            | zero => omega
            | succ k => simp [Nat.succ_mul]
          have hsum : (a.eval ρ : ℕ) + (b.eval ρ : ℕ) ≤ M_c * N + dAdd * N + 32 * B := by
            have h1 := Nat.add_le_add hva' hvb'
            have h2 : M_c * N + (dAdd - 1) * N + 32 * B + N = M_c * N + dAdd * N + 32 * B := by
              rw [Nat.add_right_comm _ (32 * B) N, Nat.add_assoc (M_c * N), hdEq]
            rwa [h2] at h1
          have hmul : dAdd * N ≤ 2 * N := Nat.mul_le_mul_right N hdA
          have hQuadLe : (a.eval ρ : ℕ) + (b.eval ρ : ℕ) ≤ M_c * N + 2 * N + 32 * B + 2 :=
            le_trans hsum
              (le_trans (Nat.add_le_add_right (Nat.add_le_add_left hmul (M_c * N)) (32 * B))
                (Nat.le_add_right _ _))
          exact ⟨⟨hfa, hfb, fits_of_le hQuadLe ctx.hQuad⟩, hsum⟩
      | false =>
          simp only [exprSafeB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hs
          obtain ⟨⟨hOne, hd0⟩, hsa⟩ := hs
          obtain ⟨_, rfl⟩ := isNatOne_spec b hOne
          obtain ⟨hfa, hva⟩ := iha false (dAdd - 1) dCat dCons (by omega) hdC hdL hsa hc.1 hρ
          set x : ℕ := a.eval ρ
          have hva' : x ≤ N + (dAdd - 1) := by
            simpa [x, ValB, exprOutN] using hva
          have h1 : x + 1 ≤ N + dAdd := by omega
          have h2 : x + 1 ≤ 2 * N + 4 := by omega
          refine ⟨⟨hfa, fits_of_le (by have := ctx.h1Mc; have := ctx.hMcN; omega) ctx.hN2,
            fits_of_le h2 ctx.hN2⟩, h1⟩
  | sub a b iha ihb =>
      intro cmpMode dAdd dCat dCons _ hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfa, hva⟩ := iha false 0 dCat dCons (by omega) hdC hdL hs.1 hc.1 hρ
      obtain ⟨hfb, _⟩ := ihb false 0 dCat dCons (by omega) hdC hdL hs.2 hc.2 hρ
      have hva' : a.eval ρ ≤ N := by
        simpa [ValB, exprOutN] using hva
      refine ⟨⟨hfa, hfb⟩, ?_⟩
      exact le_trans (le_trans (Nat.sub_le _ _) hva') (le_exprOutN ctx.h1Mc cmpMode dAdd)
  | mulK k a iha =>
      intro cmpMode dAdd dCat dCons _ hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hcmp, hsa⟩ := hs; subst hcmp
      obtain ⟨hfa, hva⟩ := iha false 0 dCat dCons (by omega) hdC hdL hsa hc.2 hρ
      change a.eval ρ ≤ exprOutN M_c N B false 0 at hva
      simp only [exprOutN, Bool.false_eq_true, ↓reduceIte] at hva
      have hkN : k ≤ N := le_trans hc.1 ctx.hMcN
      have hprod : k * a.eval ρ ≤ M_c * N := Nat.mul_le_mul hc.1 (by omega)
      refine ⟨⟨fits_of_le (by omega) ctx.hN2, hfa, fits_of_le (by omega) ctx.hQuad⟩, ?_⟩
      change k * a.eval ρ ≤ exprOutN M_c N B true dAdd
      simp only [exprOutN, ↓reduceIte]; omega
  | divK _ _ | modK _ _ | appendL _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro _ _ _ _ _ _ _ hs; simp [exprSafeB] at hs
  | lt a b iha ihb | eqN a b iha ihb =>
      intro _ _ _ _ _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfa, _⟩ := iha true 2 5 0 le_rfl le_rfl (by omega) hs.1 hc.1 hρ
      obtain ⟨hfb, _⟩ := ihb true 2 5 0 le_rfl le_rfl (by omega) hs.2 hc.2 hρ
      exact ⟨⟨hfa, hfb⟩, trivial⟩
  | not a iha =>
      intro _ _ _ _ _ _ _ hs hc ρ hρ
      exact ⟨(iha false 0 5 0 (by omega) le_rfl (by omega) hs hc hρ).1, trivial⟩
  | and a b iha ihb =>
      intro _ _ _ _ _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      exact ⟨⟨(iha false 0 5 0 (by omega) le_rfl (by omega) hs.1 hc.1 hρ).1,
        (ihb false 0 5 0 (by omega) le_rfl (by omega) hs.2 hc.2 hρ).1⟩, trivial⟩
  | ite c a b ihc iha ihb =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨⟨hsc, hsa⟩, hsb⟩ := hs
      have hfc := (ihc false 0 5 0 (by omega) le_rfl (by omega) hsc hc.1 hρ).1
      cases hcv : c.eval ρ with
      | false =>
          obtain ⟨hfb, hvb⟩ := ihb cmpMode dAdd dCat dCons hdA hdC hdL hsb hc.2.2 hρ
          exact ⟨⟨hfc, by simp [hcv, hfb]⟩, by simp [Expr.eval, hcv, hvb]⟩
      | true =>
          obtain ⟨hfa, hva⟩ := iha cmpMode dAdd dCat dCons hdA hdC hdL hsa hc.2.1 hρ
          exact ⟨⟨hfc, by simp [hcv, hfa]⟩, by simp [Expr.eval, hcv, hva]⟩
  | pair a b iha ihb =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfa, hva⟩ := iha cmpMode dAdd dCat dCons hdA hdC hdL hs.1 hc.1 hρ
      obtain ⟨hfb, hvb⟩ := ihb cmpMode dAdd dCat dCons hdA hdC hdL hs.2 hc.2 hρ
      exact ⟨⟨hfa, hfb⟩, ⟨hva, hvb⟩⟩
  | fst a iha =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      obtain ⟨hfa, hva⟩ := iha cmpMode dAdd dCat dCons hdA hdC hdL hs hc hρ
      exact ⟨hfa, hva.1⟩
  | snd a iha =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      obtain ⟨hfa, hva⟩ := iha cmpMode dAdd dCat dCons hdA hdC hdL hs hc hρ
      exact ⟨hfa, hva.2⟩
  | inl a iha | inr a iha | some a iha =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      exact iha cmpMode dAdd dCat dCons hdA hdC hdL hs hc hρ
  | len a iha =>
      intro cmpMode dAdd _ dCons _ _ hdL hs hc ρ hρ
      obtain ⟨hfa, hva⟩ := iha false 0 0 dCons (by omega) (by omega) hdL hs hc hρ
      have hlen : (a.eval ρ).length ≤ N := le_trans hva.1 (by have := ctx.hLN; omega)
      exact ⟨hfa, le_trans hlen (le_exprOutN ctx.h1Mc cmpMode dAdd)⟩
  | caseOpt e n s ihe ihn ihs =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨⟨hse, hsn⟩, hss⟩ := hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by omega) (by omega) (by omega) hse hc.1 hρ
      dsimp only [exprFitsW, Expr.eval]
      cases hev : e.eval ρ with
      | none =>
          obtain ⟨hfn, hvn⟩ := ihn cmpMode dAdd dCat dCons hdA hdC hdL hsn hc.2.1 hρ
          exact ⟨⟨hfe, hfn⟩, hvn⟩
      | some x =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hxv : ValB N L B _ x := by simpa [exprOutN] using hve
          obtain ⟨hfs, hvs⟩ := ihs cmpMode dAdd dCat dCons hdA hdC hdL hss hc.2.2 (EnvB.cons hxv hρ)
          exact ⟨⟨hfe, hfs⟩, hvs⟩
  | caseSum e l r ihe ihl ihr =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨⟨hse, hsl⟩, hsr⟩ := hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by omega) (by omega) (by omega) hse hc.1 hρ
      dsimp only [exprFitsW, Expr.eval]
      cases hev : e.eval ρ with
      | inl x =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hxv : ValB N L B _ x := by simpa [exprOutN] using hve
          obtain ⟨hfl, hvl⟩ := ihl cmpMode dAdd dCat dCons hdA hdC hdL hsl hc.2.1 (EnvB.cons hxv hρ)
          exact ⟨⟨hfe, hfl⟩, hvl⟩
      | inr y =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hyv : ValB N L B _ y := by simpa [exprOutN] using hve
          obtain ⟨hfr, hvr⟩ := ihr cmpMode dAdd dCat dCons hdA hdC hdL hsr hc.2.2 (EnvB.cons hyv hρ)
          exact ⟨⟨hfe, hfr⟩, hvr⟩
  | letE e b ihe ihb =>
      intro cmpMode dAdd dCat dCons hdA hdC hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by omega) (by omega) (by omega) hs.1 hc.1 hρ
      have hxv : ValB N L B _ (e.eval ρ) := by simpa [exprOutN] using hve
      obtain ⟨hfb, hvb⟩ := ihb cmpMode dAdd dCat dCons hdA hdC hdL hs.2 hc.2 (EnvB.cons hxv hρ)
      exact ⟨⟨hfe, hfb⟩, hvb⟩
  | op o a iha =>
      intro cmpMode dAdd dCat dCons _ hdC _ hs hc ρ hρ
      cases o with
      | pbytesLit m v =>
          simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hfa, _⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs.2 hc hρ
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesLit m v) (a.eval ρ) hs.1
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesWiden m d =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 dCat 0 (by omega) hdC (by omega) hs hc hρ
          have hva' : ValB N L (2 ^ dCat * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesWiden m d) (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesCons b m =>
          simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 (dCat - 1) 0 (by omega) (by omega) (by omega) hs.2 hc hρ
          have hva' : ValB N L (2 ^ (dCat - 1) * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesCons b m) (a.eval ρ) ⟨hs.1, hva'⟩
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesCat m n =>
          simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 (dCat - 1) 0 (by omega) (by omega) (by omega) hs.2 hc hρ
          have hva' : ValB N L (2 ^ (dCat - 1) * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesCat m n) (a.eval ρ) ⟨hs.1, hva'⟩
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesLen m =>
          simp only [exprSafeB, Bool.and_eq_true] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 5 0 (by omega) le_rfl (by omega) hs.2 hc hρ
          have hva' : ValB N L (32 * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesLen m) (a.eval ρ) ⟨hs.1, hva'⟩
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesEq m n =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 5 0 (by omega) le_rfl (by omega) hs hc hρ
          have hva' : ValB N L (32 * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.pbytesEq m n) (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pu32Eq =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ
          have hva' : ValB N L B _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC .pu32Eq (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | finEq n =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ
          have hva' : ValB N L B _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.finEq n) (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pu32OfNat =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ
          have hva' : ValB N L B _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC .pu32OfNat (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | finVal n =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ
          have hva' : ValB N L B _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC (.finVal n) (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | bv256ToPbytes32 =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ
          have hva' : ValB N L B _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC .bv256ToPbytes32 (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | pbytesToBv256 =>
          dsimp only [exprSafeB] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 5 0 (by omega) le_rfl (by omega) hs hc hρ
          have hva' : ValB N L (32 * B) _ (a.eval ρ) := by simpa [exprOutN] using hva
          obtain ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cmpMode dAdd dCat hdC .pbytesToBv256 (a.eval ρ) hva'
          exact ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dCons) le_rfl hvb⟩
      | _ => simp [exprSafeB] at hs
  | cons x l ihx ihl =>
      intro cmpMode dAdd dCat dCons _ _ hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨hd0, hsx⟩, hsl⟩ := hs
      obtain ⟨hfx, hvx⟩ := ihx false 0 0 0 (by omega) (by omega) (by omega) hsx hc.1 hρ
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 (dCons - 1) (by omega) (by omega) (by omega) hsl hc.2 hρ
      have hlen : (l.eval ρ).length + 1 ≤ L + dCons := by have := hvl.1; omega
      have hNle := le_exprOutN (N := N) (B := B) ctx.h1Mc cmpMode dAdd
      refine ⟨⟨hfx, hfl, fits_of_le (by omega) ctx.hL1⟩, ?_⟩
      dsimp only [Expr.eval, ValB]
      refine ⟨by rw [List.length_cons]; exact hlen, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hOld
      · exact ValB.mono hNle (Nat.le_add_right L dCons)
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (by simpa [exprOutN] using hvx)
      · exact ValB.mono hNle (by omega : L + (dCons - 1) ≤ L + dCons)
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (by simpa [exprOutN] using hvl.2 y hOld)
  | take n l ihn ihl =>
      intro cmpMode dAdd dCat dCons _ _ hdL hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfn, _⟩ := ihn false 0 0 0 (by omega) (by omega) (by omega) hs.1 hc.1 hρ
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 dCons (by omega) (by omega) hdL hs.2 hc.2 hρ
      have hNle := le_exprOutN (N := N) (B := B) ctx.h1Mc cmpMode dAdd
      refine ⟨⟨hfn, hfl⟩, ?_⟩
      dsimp only [Expr.eval, ValB]
      exact ⟨le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) hvl.1,
        fun y hy => ValB.mono hNle le_rfl (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat))
          (by simpa [exprOutN] using hvl.2 y (List.mem_of_mem_take hy))⟩
  | findB K l p ihl ihp =>
      intro cmpMode dAdd dCat dCons _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by omega) (by omega) (by omega) hs.1 hc.2.1 hρ
      have hK : Fits w K := fits_of_le (by have := hc.1; have := ctx.hMcN; omega) ctx.hN2
      have hNle := le_exprOutN (N := N) (B := B) ctx.h1Mc cmpMode dAdd
      refine ⟨⟨hK, hfl, fun x hx => ?_⟩, ?_⟩
      · have hxv : ValB N L B _ x := by simpa [exprOutN] using hvl.2 x (List.mem_of_mem_take hx)
        exact (ihp false 0 5 0 (by omega) le_rfl (by omega) hs.2 hc.2.2 (EnvB.cons hxv hρ)).1
      · dsimp only [Expr.eval]
        cases hF : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
        | none => trivial
        | some x =>
            dsimp only [ValB]
            have hx : x ∈ l.eval ρ := List.mem_of_mem_take (List.mem_of_find?_eq_some hF)
            exact ValB.mono hNle (Nat.le_add_right L dCons)
              (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (by simpa [exprOutN] using hvl.2 x hx)
  | anyB K l p ihl ihp =>
      intro _ _ _ _ _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by omega) (by omega) (by omega) hs.1 hc.2.1 hρ
      have hK : Fits w K := fits_of_le (by have := hc.1; have := ctx.hMcN; omega) ctx.hN2
      refine ⟨⟨hK, hfl, fun x hx => ?_⟩, trivial⟩
      have hxv : ValB N L B _ x := by simpa [exprOutN] using hvl.2 x (List.mem_of_mem_take hx)
      exact (ihp false 0 5 0 (by omega) le_rfl (by omega) hs.2 hc.2.2 (EnvB.cons hxv hρ)).1
  | mapB K l f ihl ihf =>
      intro cmpMode dAdd dCat dCons _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by omega) (by omega) (by omega) hs.1 hc.2.1 hρ
      have hK : Fits w K := fits_of_le (by have := hc.1; have := ctx.hMcN; omega) ctx.hN2
      have hNle := le_exprOutN (N := N) (B := B) ctx.h1Mc cmpMode dAdd
      refine ⟨⟨hK, hfl, fun x hx => ?_⟩, ?_⟩
      · have hxv : ValB N L B _ x := by simpa [exprOutN] using hvl.2 x (List.mem_of_mem_take hx)
        exact (ihf false 0 0 0 (by omega) (by omega) (by omega) hs.2 hc.2.2 (EnvB.cons hxv hρ)).1
      · dsimp only [Expr.eval, ValB]
        refine ⟨by rw [List.length_map, List.length_take]; have := hvl.1; omega, fun y hy => ?_⟩
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxv : ValB N L B _ x := by simpa [exprOutN] using hvl.2 x (List.mem_of_mem_take hx)
        have hfv := (ihf false 0 0 0 (by omega) (by omega) (by omega) hs.2 hc.2.2 (EnvB.cons hxv hρ)).2
        exact ValB.mono hNle (Nat.le_add_right L dCons)
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (by simpa [exprOutN] using hfv)
  | foldrB K l z f ihl ihz ihf =>
      intro cmpMode dAdd dCat dCons _ _ _ hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨⟨hsl, hsz⟩, hsf⟩ := hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by omega) (by omega) (by omega) hsl hc.2.1 hρ
      obtain ⟨hfz, hvz⟩ := ihz false 0 0 0 (by omega) (by omega) (by omega) hsz hc.2.2.1 hρ
      have hK : Fits w K := fits_of_le (by have := hc.1; have := ctx.hMcN; omega) ctx.hN2
      have hEl : ∀ x ∈ (l.eval ρ).take K, ValB N L B _ x := fun x hx => by
        simpa [exprOutN] using hvl.2 x (List.mem_of_mem_take hx)
      have hZv : ValB N L B _ (z.eval ρ) := by simpa [exprOutN] using hvz
      have hStep : ∀ x acc, ValB N L B _ x → ValB N L B _ acc →
          exprFitsW w sEnc f (.cons x (.cons acc ρ)) ∧
          ValB N L B _ (f.eval (.cons x (.cons acc ρ))) := fun x acc hx hacc => by
        obtain ⟨h1, h2⟩ := ihf false 0 0 0 (by omega) (by omega) (by omega) hsf hc.2.2.2
          (EnvB.cons hx (EnvB.cons hacc hρ))
        exact ⟨h1, by simpa [exprOutN] using h2⟩
      have hFold : ∀ ys : List _, (∀ x ∈ ys, ValB N L B _ x) →
          ValB N L B _ (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) :=
        fun ys hys => foldr_valB (ValB N L B _) (ValB N L B _) _
          (fun x acc hx hacc => (hStep x acc hx hacc).2) ys (z.eval ρ) hys hZv
      have hNle := le_exprOutN (N := N) (B := B) ctx.h1Mc cmpMode dAdd
      refine ⟨⟨hK, hfl, hfz, fun j x hj => ?_⟩,
        ValB.mono hNle (Nat.le_add_right L dCons)
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)) (hFold _ hEl)⟩
      have hx : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hj
      have hDrop : ∀ y ∈ ((l.eval ρ).take K).drop (j + 1), ValB N L B _ y :=
        fun y hy => hEl y (List.mem_of_mem_drop hy)
      exact (hStep x _ (hEl x hx) (hFold _ hDrop)).1

/-- Boolean predicate excluding unused `FirstMsgPTag` oracle tags. -/
@[expose] def isValidHndlTagB {C : ChallengerOracle} : (pqAuthChalIface C).Tag → Bool
  | .inl (.inr _) => false
  | _ => true

/-- Sampler index bound predicate (factored out to avoid dependent `match` capture). -/
private def sampTagLe (M : ℕ) : UniformSamplerTag AtomicBaseUnif → Prop
  | .index K => K ≤ M
  | .bool | .base _ => True

/-- Bottom-up syntactic safety/growth analyzer for `Comp pqAtomicOps`:
returns `(ok, hasIter, uN, uL, uC)`:
- when `hasIter = false`, output satisfies `ValB (N + uN) (L + uL) (2 ^ uC * B)`;
- when `hasIter = true`, output satisfies `ValB (N + uN * M_c) (L + uL * M_c) (2 ^ uC * B)`. -/
@[expose] def compSafeB {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool × Bool × ℕ × ℕ × ℕ
  | _, _, .ret e =>
      if exprSafeB false 0 0 0 e then (true, false, 0, 0, 0)
      else if exprSafeB false 0 1 0 e then (true, false, 0, 0, 1)
      else if exprSafeB false 1 0 1 e then (true, false, 1, 1, 0)
      else (false, false, 0, 0, 0)
  | _, _, .bind c k =>
      let (oc, ic, nc, lc, cc) := compSafeB c
      let (ok, ik, nk, lk, ck) := compSafeB k
      (oc && ok, ic || ik, nc + nk, lc + lk, cc + ck)
  | _, _, .ite b c d =>
      let (oc, ic, nc, lc, cc) := compSafeB c
      let (od, id_, nd, ld, cd) := compSafeB d
      (exprSafeB false 0 5 0 b && oc && od, ic || id_, max nc nd, max lc ld, max cc cd)
  | _, _, .caseOpt e n s =>
      let (on_, in_, nn, ln, cn) := compSafeB n
      let (os, is_, ns, ls, cs) := compSafeB s
      (exprSafeB false 0 0 0 e && on_ && os, in_ || is_, max nn ns, max ln ls, max cn cs)
  | _, _, .caseSum e l r =>
      let (ol, il, nl, ll, cl) := compSafeB l
      let (or_, ir, nr, lr, cr) := compSafeB r
      (exprSafeB false 0 0 0 e && ol && or_, il || ir, max nl nr, max ll lr, max cl cr)
  | _, _, .sample _ e => (exprSafeB false 0 0 0 e, false, 0, 0, 0)
  | _, _, .query g e => (isValidHndlTagB g && exprSafeB false 0 5 0 e, false, 0, 0, 0)
  | _, _, .iter _ e body =>
      let (ob, ib, nb, lb, cb) := compSafeB body
      (exprSafeB false 0 0 0 e && ob && (!ib) && decide (nb ≤ 1) && decide (lb ≤ 1) && decide (cb = 0),
        true, 1, 1, 0)
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => (false, false, 0, 0, 0)

private def stepMul (hasIter : Bool) (M_c : ℕ) : ℕ := if hasIter then M_c else 1

private theorem stepMul_le_mc (hasIter : Bool) {M_c : ℕ} (h1 : 1 ≤ M_c) :
    stepMul hasIter M_c ≤ M_c := by
  cases hasIter <;> simp [stepMul, h1]

private theorem compSafeB_uL_le_uN {C : ChallengerOracle} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t),
      (compSafeB c).2.2.2.1 ≤ (compSafeB c).2.2.1 := by
  intro Γ t c
  induction c with
  | ret e =>
      dsimp only [compSafeB]
      split_ifs <;> decide
  | bind c k ih1 ih2 =>
      dsimp only [compSafeB]
      rcases h1 : compSafeB c with ⟨oc, ic, nc, lc, cc⟩
      rcases h2 : compSafeB k with ⟨ok, ik, nk, lk, ck⟩
      rw [h1] at ih1; rw [h2] at ih2; dsimp only at ih1 ih2 ⊢; omega
  | ite _ c d ih1 ih2 | caseOpt _ c d ih1 ih2 | caseSum _ c d ih1 ih2 =>
      dsimp only [compSafeB]
      rcases h1 : compSafeB c with ⟨oc, ic, nc, lc, cc⟩
      rcases h2 : compSafeB d with ⟨od, id_, nd, ld, cd⟩
      rw [h1] at ih1; rw [h2] at ih2; dsimp only at ih1 ih2 ⊢; omega
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      dsimp only [compSafeB]; decide

private def compSampLe {C : ChallengerOracle} (M : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .sample s _ => sampTagLe M s
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSampLe M c ∧ compSampLe M k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSampLe M b

private def compNoIdxB {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool
  | _, _, .ret _ | _, _, .query _ _ => true
  | _, _, .sample s _ => match s with
      | .index _ => false
      | .bool | .base _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compNoIdxB c && compNoIdxB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoIdxB b

private theorem compSampLe_of_noIdx {C : ChallengerOracle} (M : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t),
      compNoIdxB c = true → compSampLe M c
  | _, _, .ret _, _ | _, _, .query _ _, _ => trivial
  | _, _, .sample s _, h => by cases s <;> simp [compNoIdxB, compSampLe, sampTagLe] at h ⊢
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compNoIdxB, Bool.and_eq_true] at h
      exact ⟨compSampLe_of_noIdx M c h.1, compSampLe_of_noIdx M k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => compSampLe_of_noIdx M b h

private theorem compNoIdxB_rename {C : ChallengerOracle}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    compNoIdxB (compRename ξ c) = compNoIdxB c := by
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => cases s <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compNoIdxB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [compRename, compNoIdxB, ih]

private theorem samp_valB {C : ChallengerOracle} {M_c N L B : ℕ} (hMcN : M_c ≤ N)
    (s : (pqAuthChalIface C).smp.Samp) (x : ((pqAuthChalIface C).smp.sDom s).denote)
    (hs : sampTagLe M_c s) :
    ∀ y ∈ support ((pqAuthChalIface C).smp.samp s x), ValB N L B _ y := by
  cases s with
  | bool => intro _ _; trivial
  | base b => cases b <;> intro _ _ <;> trivial
  | index K =>
      intro y hy
      dsimp only [pqAuthChalIface, _root_.ReductionDsl.atomicBaseSamplers,
        _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.sampleIndex] at hy
      split_ifs at hy with h0
      · rw [mem_support_bind_iff] at hy
        rcases hy with ⟨f, -, hf⟩
        rw [mem_support_pure_iff] at hf; subst hf
        exact le_trans (Nat.le_of_lt f.isLt) (le_trans hs hMcN)
      · rw [mem_support_pure_iff] at hy; subst hy
        exact Nat.zero_le _

private theorem compSafeB_sound {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {w M_c Nmax Lmax Bmax : ℕ} (ctxMax : FitsCtx w M_c Nmax Lmax Bmax)
    (hA : ∀ g x y, isValidHndlTagB g = true →
      A g x y → ValB Nmax Lmax Bmax ((pqAuthChalIface C).cod g) y)
    (hA0 : ∀ {N L B}, 14563 ≤ B → ∀ g x y, isValidHndlTagB g = true →
      A g x y → ValB N L B ((pqAuthChalIface C).cod g) y) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
      {N L B : ℕ},
      14563 ≤ B → M_c ≤ N → L + 1 ≤ N →
      (compSafeB c).1 = true →
      compConstsLe M_c c →
      compSampLe M_c c →
      N + (compSafeB c).2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Nmax →
      L + (compSafeB c).2.2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Lmax →
      2 ^ (compSafeB c).2.2.2.2 * B ≤ Bmax →
      ∀ {ρ : Env Γ}, EnvB N L B ρ →
        compFitsW w sEnc A c ρ ∧
        ∀ v ∈ gsupp (pqAuthChalIface C) A (wireEval c ρ),
          ValB (N + (compSafeB c).2.2.1 * stepMul (compSafeB c).2.1 M_c)
               (L + (compSafeB c).2.2.2.1 * stepMul (compSafeB c).2.1 M_c)
               (2 ^ (compSafeB c).2.2.2.2 * B) t v := by
  intro Γ t c
  induction c with
  | ret e =>
      intro N L B h14B hMcN hLN hs hc _ hNle hLle hBle ρ hρ
      have hctx : FitsCtx w M_c N L B :=
        fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega)
          (le_trans (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hBle)
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      by_cases h0 : exprSafeB false 0 0 0 e = true
      · simp only [h0, ↓reduceIte, stepMul, Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul] at hNle hLle hBle ⊢
        obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 0 0 (by omega) (by omega) (by omega) h0 hc hρ
        refine ⟨hfe, fun v hv => ?_⟩
        rw [mem_gsupp_pure hv]; simpa [exprOutN] using hve
      · by_cases h1 : exprSafeB false 0 1 0 e = true
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, h1, stepMul, Nat.zero_mul, Nat.add_zero,
            Nat.pow_one] at hNle hLle hBle ⊢
          obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 1 0 (by omega) (by omega) (by omega) h1 hc hρ
          refine ⟨hfe, fun v hv => ?_⟩
          rw [mem_gsupp_pure hv]; simpa [exprOutN] using hve
        · by_cases h2 : exprSafeB false 1 0 1 e = true
          · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, h2, stepMul, Nat.one_mul,
              Nat.pow_zero] at hNle hLle hBle ⊢
            obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 1 0 1 (by omega) (by omega) (by omega) h2 hc hρ
            refine ⟨hfe, fun v hv => ?_⟩
            rw [mem_gsupp_pure hv]; simpa [exprOutN] using hve
          · simp [h0, h1, h2] at hs
  | bind c k ihc ihk =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrc : compSafeB c with ⟨oc, ic, nc, lc, cc⟩
      rcases hrk : compSafeB k with ⟨ok, ik, nk, lk, ck⟩
      simp only [hrc, hrk, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hm1 : stepMul ic M_c ≤ stepMul (ic || ik) M_c := by
        cases ic <;> cases ik <;> simp [stepMul, ctxMax.h1Mc]
      have hm2 : stepMul ik M_c ≤ stepMul (ic || ik) M_c := by
        cases ic <;> cases ik <;> simp [stepMul, ctxMax.h1Mc]
      have hN1_step : nc * stepMul ic M_c ≤ (nc + nk) * stepMul (ic || ik) M_c :=
        le_trans (Nat.mul_le_mul_left nc hm1) (Nat.mul_le_mul_right _ (Nat.le_add_right nc nk))
      have hL1_step : lc * stepMul ic M_c ≤ (lc + lk) * stepMul (ic || ik) M_c :=
        le_trans (Nat.mul_le_mul_left lc hm1) (Nat.mul_le_mul_right _ (Nat.le_add_right lc lk))
      have hB1 : 2 ^ cc * B ≤ Bmax :=
        le_trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right cc ck))) hBle
      obtain ⟨hfc, hvc⟩ := ihc h14B hMcN hLN (by rw [hrc]; exact hs.1) hc.1 hsmp.1
        (by rw [hrc]; dsimp only; omega) (by rw [hrc]; dsimp only; omega)
        (by rw [hrc]; exact hB1) hρ
      rw [hrc] at hvc; dsimp only at hvc
      set N1 := N + nc * stepMul ic M_c
      set L1 := L + lc * stepMul ic M_c
      set B1 := 2 ^ cc * B
      have h14B1 : 14563 ≤ B1 := le_trans h14B (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _))
      have hlc_nc : lc ≤ nc := by
        have h := compSafeB_uL_le_uN c; rw [hrc] at h; exact h
      have hLN1 : L1 + 1 ≤ N1 := by
        have := Nat.mul_le_mul_right (stepMul ic M_c) hlc_nc; omega
      have hN_sum : nc * stepMul ic M_c + nk * stepMul ik M_c ≤ (nc + nk) * stepMul (ic || ik) M_c := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left nc hm1) (Nat.mul_le_mul_left nk hm2)
      have hL_sum : lc * stepMul ic M_c + lk * stepMul ik M_c ≤ (lc + lk) * stepMul (ic || ik) M_c := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left lc hm1) (Nat.mul_le_mul_left lk hm2)
      have hB2 : 2 ^ ck * B1 ≤ Bmax := by
        have : 2 ^ ck * (2 ^ cc * B) = 2 ^ (cc + ck) * B := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ ck), ← Nat.pow_add]
        rw [this]; exact hBle
      have hStepK : ∀ x ∈ gsupp (pqAuthChalIface C) A (wireEval c ρ),
          ValFitsW w sEnc _ x ∧ compFitsW w sEnc A k (.cons x ρ) ∧
          ∀ v ∈ gsupp (pqAuthChalIface C) A (wireEval k (.cons x ρ)),
            ValB (N + (nc + nk) * stepMul (ic || ik) M_c)
                 (L + (lc + lk) * stepMul (ic || ik) M_c)
                 (2 ^ (cc + ck) * B) _ v := by
        intro x hx
        have hxv := hvc x hx
        have hρ1 : EnvB N1 L1 B1 (.cons x ρ) :=
          EnvB.cons hxv (EnvB.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hρ)
        obtain ⟨hfk, hvk⟩ := ihk h14B1 (le_trans hMcN (Nat.le_add_right _ _)) hLN1
          (by rw [hrk]; exact hs.2) hc.2 hsmp.2
          (by rw [hrk]; dsimp only; omega) (by rw [hrk]; dsimp only; omega)
          (by rw [hrk]; exact hB2) hρ1
        rw [hrk] at hvk; dsimp only at hvk
        refine ⟨valFitsW_of_valB ctxMax.hw64
          (fits_of_le (by omega) ctxMax.hN2)
          (fits_of_le (by omega) ctxMax.hL1)
          (fits_of_le (by omega) ctxMax.hB32) hxv, hfk, fun v hv => ?_⟩
        refine ValB.mono (by omega) (by omega) ?_ (hvk v hv)
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ ck), ← Nat.pow_add]
      refine ⟨⟨hfc, fun x hx => ⟨(hStepK x hx).1, (hStepK x hx).2.1⟩⟩, fun v hv => ?_⟩
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact (hStepK x hx).2.2 v hv'
  | ite b c d ihc ihd =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrc : compSafeB c with ⟨oc, ic, nc, lc, cc⟩
      rcases hrd : compSafeB d with ⟨od, id_, nd, ld, cd⟩
      simp only [hrc, hrd, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hctx : FitsCtx w M_c N L B :=
        fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega)
          (le_trans (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hBle)
      have hfb := (exprSafeB_sound hctx b false 0 5 0 (by omega) le_rfl (by omega) hs.1.1 hc.1 hρ).1
      have hmc : stepMul ic M_c ≤ stepMul (ic || id_) M_c := by
        cases ic <;> cases id_ <;> simp [stepMul, ctxMax.h1Mc]
      have hmd : stepMul id_ M_c ≤ stepMul (ic || id_) M_c := by
        cases ic <;> cases id_ <;> simp [stepMul, ctxMax.h1Mc]
      have hNc := Nat.mul_le_mul (le_max_left nc nd) hmc
      have hNd := Nat.mul_le_mul (le_max_right nc nd) hmd
      have hLc := Nat.mul_le_mul (le_max_left lc ld) hmc
      have hLd := Nat.mul_le_mul (le_max_right lc ld) hmd
      have hBc := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left cc cd))
      have hBd := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right cc cd))
      cases hbv : b.eval ρ with
      | false =>
          obtain ⟨hfd, hvd⟩ := ihd h14B hMcN hLN (by rw [hrd]; exact hs.2) hc.2.2 hsmp.2
            (by rw [hrd]; dsimp only; omega) (by rw [hrd]; dsimp only; omega)
            (by rw [hrd]; exact le_trans hBd hBle) hρ
          rw [hrd] at hvd; dsimp only at hvd
          exact ⟨⟨hfb, by simp [hbv, hfd]⟩, fun v hv => by
            simp only [wireEval, hbv, Bool.false_eq_true, ↓reduceIte] at hv
            exact ValB.mono (by omega) (by omega) hBd (hvd v hv)⟩
      | true =>
          obtain ⟨hfc, hvc⟩ := ihc h14B hMcN hLN (by rw [hrc]; exact hs.1.2) hc.2.1 hsmp.1
            (by rw [hrc]; dsimp only; omega) (by rw [hrc]; dsimp only; omega)
            (by rw [hrc]; exact le_trans hBc hBle) hρ
          rw [hrc] at hvc; dsimp only at hvc
          exact ⟨⟨hfb, by simp [hbv, hfc]⟩, fun v hv => by
            simp only [wireEval, hbv, ↓reduceIte] at hv
            exact ValB.mono (by omega) (by omega) hBc (hvc v hv)⟩
  | caseOpt e n s ihn ihs =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrn : compSafeB n with ⟨on_, in_, nn, ln, cn⟩
      rcases hrs : compSafeB s with ⟨os, is_, ns, ls, cs⟩
      simp only [hrn, hrs, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hctx : FitsCtx w M_c N L B :=
        fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega)
          (le_trans (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hBle)
      obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 0 0 (by omega) (by omega) (by omega) hs.1.1 hc.1 hρ
      have hmn : stepMul in_ M_c ≤ stepMul (in_ || is_) M_c := by
        cases in_ <;> cases is_ <;> simp [stepMul, ctxMax.h1Mc]
      have hms : stepMul is_ M_c ≤ stepMul (in_ || is_) M_c := by
        cases in_ <;> cases is_ <;> simp [stepMul, ctxMax.h1Mc]
      have hNn := Nat.mul_le_mul (le_max_left nn ns) hmn
      have hNs := Nat.mul_le_mul (le_max_right nn ns) hms
      have hLn := Nat.mul_le_mul (le_max_left ln ls) hmn
      have hLs := Nat.mul_le_mul (le_max_right ln ls) hms
      have hBn := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left cn cs))
      have hBs := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right cn cs))
      dsimp only [compFitsW, wireEval]
      cases hev : e.eval ρ with
      | none =>
          obtain ⟨hfn, hvn⟩ := ihn h14B hMcN hLN (by rw [hrn]; exact hs.1.2) hc.2.1 hsmp.1
            (by rw [hrn]; dsimp only; omega) (by rw [hrn]; dsimp only; omega)
            (by rw [hrn]; exact le_trans hBn hBle) hρ
          rw [hrn] at hvn; dsimp only at hvn
          exact ⟨⟨hfe, hfn⟩, fun v hv => ValB.mono (by omega) (by omega) hBn (hvn v hv)⟩
      | some x =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hxv : ValB N L B _ x := by simpa [exprOutN] using hve
          obtain ⟨hfs, hvs⟩ := ihs h14B hMcN hLN (by rw [hrs]; exact hs.2) hc.2.2 hsmp.2
            (by rw [hrs]; dsimp only; omega) (by rw [hrs]; dsimp only; omega)
            (by rw [hrs]; exact le_trans hBs hBle) (EnvB.cons hxv hρ)
          rw [hrs] at hvs; dsimp only at hvs
          exact ⟨⟨hfe, hfs⟩, fun v hv => ValB.mono (by omega) (by omega) hBs (hvs v hv)⟩
  | caseSum e l r ihl ihr =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrl : compSafeB l with ⟨ol, il, nl, ll, cl⟩
      rcases hrr : compSafeB r with ⟨or_, ir, nr, lr, cr⟩
      simp only [hrl, hrr, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hctx : FitsCtx w M_c N L B :=
        fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega)
          (le_trans (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hBle)
      obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 0 0 (by omega) (by omega) (by omega) hs.1.1 hc.1 hρ
      have hml : stepMul il M_c ≤ stepMul (il || ir) M_c := by
        cases il <;> cases ir <;> simp [stepMul, ctxMax.h1Mc]
      have hmr : stepMul ir M_c ≤ stepMul (il || ir) M_c := by
        cases il <;> cases ir <;> simp [stepMul, ctxMax.h1Mc]
      have hNl := Nat.mul_le_mul (le_max_left nl nr) hml
      have hNr := Nat.mul_le_mul (le_max_right nl nr) hmr
      have hLl := Nat.mul_le_mul (le_max_left ll lr) hml
      have hLr := Nat.mul_le_mul (le_max_right ll lr) hmr
      have hBl := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left cl cr))
      have hBr := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right cl cr))
      dsimp only [compFitsW, wireEval]
      cases hev : e.eval ρ with
      | inl x =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hxv : ValB N L B _ x := by simpa [exprOutN] using hve
          obtain ⟨hfl, hvl⟩ := ihl h14B hMcN hLN (by rw [hrl]; exact hs.1.2) hc.2.1 hsmp.1
            (by rw [hrl]; dsimp only; omega) (by rw [hrl]; dsimp only; omega)
            (by rw [hrl]; exact le_trans hBl hBle) (EnvB.cons hxv hρ)
          rw [hrl] at hvl; dsimp only at hvl
          exact ⟨⟨hfe, hfl⟩, fun v hv => ValB.mono (by omega) (by omega) hBl (hvl v hv)⟩
      | inr y =>
          rw [hev] at hve
          dsimp only [ValB] at hve
          have hyv : ValB N L B _ y := by simpa [exprOutN] using hve
          obtain ⟨hfr, hvr⟩ := ihr h14B hMcN hLN (by rw [hrr]; exact hs.2) hc.2.2 hsmp.2
            (by rw [hrr]; dsimp only; omega) (by rw [hrr]; dsimp only; omega)
            (by rw [hrr]; exact le_trans hBr hBle) (EnvB.cons hyv hρ)
          rw [hrr] at hvr; dsimp only at hvr
          exact ⟨⟨hfe, hfr⟩, fun v hv => ValB.mono (by omega) (by omega) hBr (hvr v hv)⟩
  | sample s e =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB, stepMul] at hs hNle hLle hBle ⊢
      simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul] at hNle hLle hBle ⊢
      have hsmp' : sampTagLe M_c s := hsmp
      have hctx : FitsCtx w M_c N L B := fitsCtx_mono ctxMax (by omega) hMcN hLN hNle hLle hBle
      have hfe := (exprSafeB_sound hctx e false 0 0 0 (by omega) (by omega) (by omega) hs hc hρ).1
      refine ⟨⟨hfe, fun y hy => valFitsW_of_valB (N := N) (L := L) (B := B) ctxMax.hw64
        (fits_of_le (by omega) ctxMax.hN2) (fits_of_le (by omega) ctxMax.hL1)
        (fits_of_le (by omega) ctxMax.hB32) (samp_valB hMcN s (e.eval ρ) hsmp' y hy)⟩,
        fun v hv => samp_valB hMcN s (e.eval ρ) hsmp' v (gsupp_coins_subset A _ hv)⟩
  | query g e =>
      intro N L B h14B hMcN hLN hs hc _ hNle hLle hBle ρ hρ
      dsimp only [compSafeB, stepMul] at hs hNle hLle hBle ⊢
      simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hctx : FitsCtx w M_c N L B := fitsCtx_mono ctxMax (by omega) hMcN hLN hNle hLle hBle
      have hfe := (exprSafeB_sound hctx e false 0 5 0 (by omega) le_rfl (by omega) hs.2 hc hρ).1
      refine ⟨⟨hfe, fun y hy => valFitsW_of_valB ctxMax.hw64
        ctxMax.hN2 (fits_of_le (by omega) ctxMax.hL1) (fits_of_le (by omega) ctxMax.hB32)
        (hA g (e.eval ρ) y hs.1 hy)⟩,
        fun v hv => hA0 h14B g (e.eval ρ) v hs.1 (gsupp_query_inr_subset A g (e.eval ρ) hv)⟩
  | iter n e body ihb =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB, stepMul] at hs hNle hLle hBle ⊢
      rcases hrb : compSafeB body with ⟨ob, ib, nb, lb, cb⟩
      simp only [hrb, ↓reduceIte, Nat.one_mul, Nat.pow_zero, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hs hNle hLle hBle ⊢
      obtain ⟨⟨⟨⟨⟨hse, hsb⟩, hib⟩, hnb⟩, hlb⟩, hcb⟩ := hs
      subst hib; subst hcb
      have hctx : FitsCtx w M_c N L B := fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega) hBle
      obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 0 0 (by omega) (by omega) (by omega) hse hc.2.1 hρ
      have hve' : ValB N L B _ (e.eval ρ) := by simpa [exprOutN] using hve
      have hnFits : Fits w n := fits_of_le (by have := hc.1; omega) ctxMax.hN2
      have hIter : ∀ j ≤ n,
          ∀ a ∈ gsupp (pqAuthChalIface C) A
            (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
            ValB (N + j) (L + j) B _ a := by
        intro j
        induction j with
        | zero =>
            intro _ a ha
            have haEq : a = e.eval ρ := by simpa [_root_.ReductionDsl.iterM] using ha
            subst haEq; simpa using hve'
        | succ k ihk =>
            intro hk a ha
            rw [iterM_succ_right] at ha
            obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
            have ha0B := ihk (by omega) a0 ha0
            have hρk : EnvB (N + k) (L + k) B (.cons a0 ρ) :=
              EnvB.cons ha0B (EnvB.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _) le_rfl hρ)
            obtain ⟨_, hvb⟩ := ihb h14B (by omega) (by omega) (by rw [hrb]; exact hsb) hc.2.2 hsmp
              (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
              (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
              (by rw [hrb]; simpa using hBle) hρk
            rw [hrb] at hvb; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hvb
            exact ValB.mono (by omega) (by omega) (by simp) (hvb a ha1)
      refine ⟨⟨hnFits, hfe, fun j hj a ha => ?_⟩, fun v hv => ?_⟩
      · have haB := hIter j (Nat.le_of_lt hj) a ha
        have hρj : EnvB (N + j) (L + j) B (.cons a ρ) :=
          EnvB.cons haB (EnvB.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _) le_rfl hρ)
        have hfb := (ihb h14B (by omega) (by omega) (by rw [hrb]; exact hsb) hc.2.2 hsmp
          (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
          (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
          (by rw [hrb]; simpa using hBle) hρj).1
        exact ⟨valFitsW_of_valB ctxMax.hw64
          (fits_of_le (by have := hc.1; omega) ctxMax.hN2)
          (fits_of_le (by have := hc.1; omega) ctxMax.hL1)
          (fits_of_le (by omega) ctxMax.hB32) haB, hfb⟩
      · exact ValB.mono (by have := hc.1; omega) (by have := hc.1; omega) le_rfl (hIter n le_rfl v hv)
  | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro _ _ _ _ _ _ hs; simp [compSafeB] at hs

/-! ### 1.1. `kernel_rfl` Static `compSafeB` Certificates (Per-Arm) -/

private theorem exprSafeB_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cmpMode : Bool) (dAdd dCat dCons : ℕ) (e : Expr pqAtomicOps Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    exprSafeB cmpMode dAdd dCat dCons (exprRename ξ e) = exprSafeB cmpMode dAdd dCat dCons e := by
  induction e generalizing Δ cmpMode dAdd dCat dCons with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
      cases cmpMode with
      | true => simp [exprRename, exprSafeB, iha, ihb]
      | false => simp [exprRename, exprSafeB, isNatOne_rename, iha]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | cons _ _ iha ihb | take _ _ iha ihb => simp [exprRename, exprSafeB, iha, ihb]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      simp [exprRename, exprSafeB, iha]
  | ite _ _ _ ihc iha ihb => simp [exprRename, exprSafeB, ihc, iha, ihb]
  | caseOpt _ _ _ ihe ihn ihs | caseSum _ _ _ ihe ihn ihs =>
      simp [exprRename, exprSafeB, ihe, ihn, ihs]
  | letE _ _ ihe ihb => simp [exprRename, exprSafeB, ihe, ihb]
  | op o _ iha => cases o <;> simp [exprRename, exprSafeB, iha]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      simp [exprRename, exprSafeB, ihl, ihp]
  | foldrB _ _ _ _ ihl ihz ihf => simp [exprRename, exprSafeB, ihl, ihz, ihf]
  | appendL _ _ _ | tget _ _ | tset _ _ _ => rfl

private theorem compSafeB_rename {C : ChallengerOracle}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    compSafeB (compRename ξ c) = compSafeB c := by
  induction c generalizing Δ with
  | ret e => simp [compRename, compSafeB, exprSafeB_rename]
  | bind _ _ ihc ihk => simp [compRename, compSafeB, ihc, ihk]
  | ite _ _ _ ihc ihd => simp [compRename, compSafeB, exprSafeB_rename, ihc, ihd]
  | caseOpt _ _ _ ihn ihs | caseSum _ _ _ ihn ihs =>
      simp [compRename, compSafeB, exprSafeB_rename, ihn, ihs]
  | sample _ _ | query _ _ => simp [compRename, compSafeB, exprSafeB_rename]
  | iter _ _ _ ihb => simp [compRename, compSafeB, exprSafeB_rename, ihb]
  | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl

private def compSafeLe (maxN maxL maxC : ℕ) (r : Bool × Bool × ℕ × ℕ × ℕ) : Prop :=
  r.1 = true ∧ r.2.2.1 ≤ maxN ∧ r.2.2.2.1 ≤ maxL ∧ r.2.2.2.2 ≤ maxC

private def compSafeOk (r : Bool × Bool × ℕ × ℕ × ℕ) : Bool :=
  r.1 && decide (r.2.2.1 ≤ 3) && decide (r.2.2.2.1 ≤ 3) && decide (r.2.2.2.2 ≤ 3)

private theorem compSafeLe_dispatchKeyIndQ {C : ChallengerOracle}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ (pqKeyIndCodec S).Q}
    (hqE : exprSafeB false 0 0 0 qE = true) {maxN maxL maxC : ℕ}
    {a1 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a2 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a3 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a4 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a5 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a6 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a7 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a8 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a9 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a10 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a11 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a12 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    {a13 : Comp pqAtomicOps (pqAuthChalIface C) _ R} {a14 : Comp pqAtomicOps (pqAuthChalIface C) _ R}
    (h1 : compSafeLe maxN maxL maxC (compSafeB a1))
    (h2 : compSafeLe maxN maxL maxC (compSafeB a2))
    (h3 : compSafeLe maxN maxL maxC (compSafeB a3))
    (h4 : compSafeLe maxN maxL maxC (compSafeB a4))
    (h5 : compSafeLe maxN maxL maxC (compSafeB a5))
    (h6 : compSafeLe maxN maxL maxC (compSafeB a6))
    (h7 : compSafeLe maxN maxL maxC (compSafeB a7))
    (h8 : compSafeLe maxN maxL maxC (compSafeB a8))
    (h9 : compSafeLe maxN maxL maxC (compSafeB a9))
    (h10 : compSafeLe maxN maxL maxC (compSafeB a10))
    (h11 : compSafeLe maxN maxL maxC (compSafeB a11))
    (h12 : compSafeLe maxN maxL maxC (compSafeB a12))
    (h13 : compSafeLe maxN maxL maxC (compSafeB a13))
    (h14 : compSafeLe maxN maxL maxC (compSafeB a14)) :
    compSafeLe maxN maxL maxC
      (compSafeB (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) := by
  simp only [dispatchKeyIndQ, compSafeB, Expr.v0, exprSafeB, hqE, compSafeB_rename, compSafeLe] at *
  refine ⟨by simp [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1,
    h13.1, h14.1], ?_, ?_, ?_⟩
  · simp only [Nat.max_le]
    exact ⟨h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1, h8.2.1, h9.2.1, h10.2.1,
      h11.2.1, h12.2.1, h13.2.1, h14.2.1⟩
  · simp only [Nat.max_le]
    exact ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1, h4.2.2.1, h5.2.2.1, h6.2.2.1, h7.2.2.1, h8.2.2.1,
      h9.2.2.1, h10.2.2.1, h11.2.2.1, h12.2.2.1, h13.2.2.1, h14.2.2.1⟩
  · simp only [Nat.max_le]
    exact ⟨h1.2.2.2, h2.2.2.2, h3.2.2.2, h4.2.2.2, h5.2.2.2, h6.2.2.2, h7.2.2.2, h8.2.2.2,
      h9.2.2.2, h10.2.2.2, h11.2.2.2, h12.2.2.2, h13.2.2.2, h14.2.2.2⟩

private theorem safeB_kemInit (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (hndlKemCcaClampedInitC S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_hkdfInit (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (hndlHkdfPrfInitC S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_finish {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compSafeOk (compSafeB (hndlFinishC (C := C) S b hybridCheck)) = true := by
  cases hybridCheck <;> (as_aux_lemma => kernel_rfl)

private theorem safeB_arm0 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (initPrinArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm1 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (corruptIKArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm2 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (useChal : Bool) :
    compSafeOk (compSafeB (genSpkArm (C := C) S b useChal)) = true := by
  cases useChal <;> (as_aux_lemma => kernel_rfl)

private theorem safeB_arm3 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (genOPKArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm8 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (testSessionArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm9 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (revealSessionKeyArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm10 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (revealSpkSkArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm11 {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (allowRevealDh : Bool) :
    compSafeOk (compSafeB (revealDhSecretsArm (C := C) S b allowRevealDh)) = true := by
  cases allowRevealDh <;> (as_aux_lemma => kernel_rfl)

private theorem safeB_arm12 {C : ChallengerOracle} (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (registerKeyArm (C := C) S b)) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_arm13 {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    compSafeOk (compSafeB (roQueryArm (C := C) S roMode)) = true := by
  cases roMode <;> (as_aux_lemma => kernel_rfl)

private theorem safeB_kem_arm4 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (initiateCoreC S b true
      (fun e => .inl (.pair (.fst e) (.fst (.snd e)))) (fun e => .fst e) (fun e => .snd (.snd e))
      (fun st bu d1 d2 d3 d4? => kemCcaInitPlug S b st bu d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_kem_arm5 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (initiateCoreC S b false
      (fun e => .inr (.inl (.pair (.fst e) (.fst (.snd e))))) (fun e => .fst e) (fun e => .snd (.snd e))
      (fun st bu d1 d2 d3 d4? => kemCcaInitPlug S b st bu d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_kem_arm6 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (acceptCoreC S b true
      (fun e => .inr (.inr (.inl (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
      (fun e => .fst e) (fun e => .fst (.snd e))
      (fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (fun e => .snd (.snd (.snd e)))
      (fun st bE hdr d1 d2 d3 d4? => kemCcaDecPlug S b st bE hdr d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_kem_arm7 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (acceptCoreC S b false
      (fun e => .inr (.inr (.inr (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
      (fun e => .fst e) (fun e => .fst (.snd e))
      (fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (fun e => .snd (.snd (.snd e)))
      (fun st bE hdr d1 d2 d3 d4? => kemCcaDecPlug S b st bE hdr d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_hkdf_arm4 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (initiateCoreC S b true
      (fun e => .inl (.pair (.fst e) (.fst (.snd e)))) (fun e => .fst e) (fun e => .snd (.snd e))
      (fun st bu d1 d2 d3 d4? => hkdfPrfInitPlug S b st bu d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_hkdf_arm5 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (initiateCoreC S b false
      (fun e => .inr (.inl (.pair (.fst e) (.fst (.snd e))))) (fun e => .fst e) (fun e => .snd (.snd e))
      (fun st bu d1 d2 d3 d4? => hkdfPrfInitPlug S b st bu d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_hkdf_arm6 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (acceptCoreC S b true
      (fun e => .inr (.inr (.inl (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
      (fun e => .fst e) (fun e => .fst (.snd e))
      (fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (fun e => .snd (.snd (.snd e)))
      (fun st bE hdr d1 d2 d3 d4? => hkdfPrfDecPlug S b st bE hdr d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem safeB_hkdf_arm7 (S : Setup) (b : QueryBudget) :
    compSafeOk (compSafeB (acceptCoreC S b false
      (fun e => .inr (.inr (.inr (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
      (fun e => .fst e) (fun e => .fst (.snd e))
      (fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (fun e => .snd (.snd (.snd e)))
      (fun st bE hdr d1 d2 d3 d4? => hkdfPrfDecPlug S b st bE hdr d1 d2 d3 d4?))) = true := by
  as_aux_lemma => kernel_rfl

private theorem compSafeLe_of_bool {r : Bool × Bool × ℕ × ℕ × ℕ} (h : compSafeOk r = true) :
    compSafeLe 3 3 3 r := by
  simp only [compSafeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem hndlKemCcaClampedInitC_sampLe (S : Setup) (b : QueryBudget) :
    compSampLe (hndlMaxConst S b) (hndlKemCcaClampedInitC S b) := by
  simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, compSampLe, sampTagLe,
    hndlMaxConst, activeMSpk, activeMSend, activeMOn]
  refine ⟨trivial, trivial, by omega, by omega, trivial⟩

private theorem hndlHkdfPrfInitC_sampLe (S : Setup) (b : QueryBudget) :
    compSampLe (hndlMaxConst S b) (hndlHkdfPrfInitC S b) := by
  simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, compSampLe, sampTagLe, hndlMaxConst,
    activeMSpk, activeMSend, activeMOn]
  refine ⟨trivial, by omega, by omega, trivial⟩

private theorem hndlFinishC_sampLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compSampLe (hndlMaxConst S b) (hndlFinishC (C := C) S b hybridCheck) :=
  compSampLe_of_noIdx _ _ (by cases hybridCheck <;> (as_aux_lemma => kernel_rfl))

private theorem hndlKemCcaHandleC_sampLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compSampLe (hndlMaxConst S b) (hndlKemCcaHandleC S b roMode allowRevealDh) := by
  refine compSampLe_of_noIdx _ _ ?_
  cases roMode <;> cases allowRevealDh <;> (as_aux_lemma => kernel_rfl)

private theorem hndlHkdfPrfHandleC_sampLe (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh : Bool) :
    compSampLe (hndlMaxConst S b) (hndlHkdfPrfHandleC S b roMode allowRevealDh) := by
  refine compSampLe_of_noIdx _ _ ?_
  cases roMode <;> cases allowRevealDh <;> (as_aux_lemma => kernel_rfl)

private theorem hndlKemCcaHandleC_safeLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compSafeLe 3 3 3 (compSafeB (hndlKemCcaHandleC S b roMode allowRevealDh)) :=
  compSafeLe_dispatchKeyIndQ S (by rfl)
    (compSafeLe_of_bool (safeB_arm0 S b)) (compSafeLe_of_bool (safeB_arm1 S b))
    (compSafeLe_of_bool (safeB_arm2 S b true)) (compSafeLe_of_bool (safeB_arm3 S b))
    (compSafeLe_of_bool (safeB_kem_arm4 S b)) (compSafeLe_of_bool (safeB_kem_arm5 S b))
    (compSafeLe_of_bool (safeB_kem_arm6 S b)) (compSafeLe_of_bool (safeB_kem_arm7 S b))
    (compSafeLe_of_bool (safeB_arm8 S b)) (compSafeLe_of_bool (safeB_arm13 S roMode))
    (compSafeLe_of_bool (safeB_arm11 S b allowRevealDh)) (compSafeLe_of_bool (safeB_arm9 S b))
    (compSafeLe_of_bool (safeB_arm12 S b)) (compSafeLe_of_bool (safeB_arm10 S b))

private theorem hndlHkdfPrfHandleC_safeLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compSafeLe 3 3 3 (compSafeB (hndlHkdfPrfHandleC S b roMode allowRevealDh)) :=
  compSafeLe_dispatchKeyIndQ S (by rfl)
    (compSafeLe_of_bool (safeB_arm0 S b)) (compSafeLe_of_bool (safeB_arm1 S b))
    (compSafeLe_of_bool (safeB_arm2 S b false)) (compSafeLe_of_bool (safeB_arm3 S b))
    (compSafeLe_of_bool (safeB_hkdf_arm4 S b)) (compSafeLe_of_bool (safeB_hkdf_arm5 S b))
    (compSafeLe_of_bool (safeB_hkdf_arm6 S b)) (compSafeLe_of_bool (safeB_hkdf_arm7 S b))
    (compSafeLe_of_bool (safeB_arm8 S b)) (compSafeLe_of_bool (safeB_arm13 S roMode))
    (compSafeLe_of_bool (safeB_arm11 S b allowRevealDh)) (compSafeLe_of_bool (safeB_arm9 S b))
    (compSafeLe_of_bool (safeB_arm12 S b)) (compSafeLe_of_bool (safeB_arm10 S b))

/-! ### 1.2. Arithmetic Headroom (`FitsCtx`), Input `ValB`, & Native-Answer `ValB` -/

private theorem ramWidthOK_io_1000 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    Fits w (1000 * w * (nIO + 2 ^ 25)) := by
  have hU0 : 587776 ≤ _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    have := stepCostBudgetRAM_decomp S b; omega
  have hS0 : 587776 ≤ _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off := by
    have := stepCostBudgetSplitRAM_decomp S b q_off; omega
  have hT1 : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqCanonTUnif S b nIO := by
    unfold pqCanonTUnif
    have h1 : 1000 * 2 ^ 25 ≤ 2 * (32000 * 587776) := by decide
    have h2 : 2 * (32000 * 587776) ≤ 2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 32000 hU0)
    have h3 : 1000 * nIO ≤ 2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by
      have hm := Nat.mul_le_mul_left 1000
        (le_trans (Nat.le_succ nIO) (Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos b.q_total)))
      have heq : 1000 * ((b.q_total + 1) * (nIO + 1)) =
          2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by ring
      rwa [heq] at hm
    have heq1 : 1000 * (nIO + 2 ^ 25) = 1000 * 2 ^ 25 + 1000 * nIO := by ring
    have heq2 : 2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b +
        500 * ((b.q_total + 1) * (nIO + 1))) =
        2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetRAM S b) +
        2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by ring
    rw [heq1, heq2]; exact Nat.add_le_add (le_trans h1 h2) h3
  have hT2 : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqCanonTSplit S b q_off nIO := by
    unfold pqCanonTSplit
    have h1 : 1000 * 2 ^ 25 ≤ 2 * (32000 * 587776) := by decide
    have h2 : 2 * (32000 * 587776) ≤ 2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 32000 hS0)
    have h3 : 1000 * nIO ≤ 2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by
      have hm := Nat.mul_le_mul_left 1000
        (le_trans (Nat.le_succ nIO) (Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos b.q_total)))
      have heq : 1000 * ((b.q_total + 1) * (nIO + 1)) =
          2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by ring
      rwa [heq] at hm
    have heq1 : 1000 * (nIO + 2 ^ 25) = 1000 * 2 ^ 25 + 1000 * nIO := by ring
    have heq2 : 2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off +
        500 * ((b.q_total + 1) * (nIO + 1))) =
        2 * (32000 * _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off) +
        2 * (500 * ((b.q_total + 1) * (nIO + 1))) := by ring
    rw [heq1, heq2]; exact Nat.add_le_add (le_trans h1 h2) h3
  have hU' : pqCanonTUnif S b nIO ≤ _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO := by
    unfold pqCanonTUnif _root_.SignalPqxdh.Security.RAM.pqxdhRAMTime
      _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramTime0
      _root_.MainSecurity.RAMBound.ramTimeK _root_.MainSecurity.RAMBound.ramQueryIOK
    exact le_trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 32000 ≤ 65536))
        (Nat.mul_le_mul_right _ (by decide : 500 ≤ 1024)))
      (Nat.le_add_right _ _)
  have hS' : pqCanonTSplit S b q_off nIO ≤
      _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO := by
    unfold pqCanonTSplit _root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit
      _root_.MainSecurity.RAMBound.ramTime _root_.MainSecurity.RAMBound.ramTime0
      _root_.MainSecurity.RAMBound.ramTimeK _root_.MainSecurity.RAMBound.ramQueryIOK
    exact le_trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 32000 ≤ 65536))
        (Nat.mul_le_mul_right _ (by decide : 500 ≤ 1024)))
      (Nat.le_add_right _ _)
  have hTimeGe : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqxdhRAMTimeMin S b q_off nIO := by
    change 1000 * (nIO + 2 ^ 25) ≤ 2 * min _ _
    rcases Nat.le_total (_root_.SignalPqxdh.Security.RAM.pqxdhRAMTime S b nIO)
      (_root_.SignalPqxdh.Security.RAM.pqxdhRAMTimeSplit S b q_off nIO) with hle | hle
    · rw [min_eq_left hle]; exact le_trans hT1 (Nat.mul_le_mul_left 2 hU')
    · rw [min_eq_right hle]; exact le_trans hT2 (Nat.mul_le_mul_left 2 hS')
  have hmul' : 1000 * (nIO + 2 ^ 25) * w ≤ (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul
      (le_trans hTimeGe (le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 1)))
      (Nat.le_succ w)
  have hcomm : 1000 * w * (nIO + 2 ^ 25) = 1000 * (nIO + 2 ^ 25) * w := by
    rw [Nat.mul_assoc, Nat.mul_comm w (nIO + 2 ^ 25), ← Nat.mul_assoc]
  unfold Fits; rw [hcomm]; unfold RAMWidthOK at hOK
  exact lt_of_le_of_lt hmul'
    (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hOK))

private theorem fitsCtx_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    FitsCtx w (hndlMaxConst S b) (2 * activeMOn S b + 2 ^ 32 + 3 * hndlMaxConst S b)
      (activeMOn S b + 1 + 3 * hndlMaxConst S b) (8 * max 14563 (nIO / 9)) := by
  set M_c := hndlMaxConst S b
  set N0 := 2 * activeMOn S b + 2 ^ 32
  set L0 := activeMOn S b + 1
  set B0 := max 14563 (nIO / 9)
  have hIO1000 := ramWidthOK_io_1000 hOK
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have hU : 587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776 ≤
      _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    have hd := stepCostBudgetRAM_decomp S b
    have hm : activeMOn S b ≤ b.q_total := Nat.min_le_right _ _
    have hmul : activeMOn S b * (activeMOn S b + 1) ≤ b.q_total * (b.q_total + 1) :=
      Nat.mul_le_mul hm (Nat.add_le_add_right hm 1)
    omega
  have hS : 587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776 ≤
      _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off := by
    have hd := stepCostBudgetSplitRAM_decomp S b q_off
    dsimp only at hd
    change 587776 * (min b.q_on b.q_total * (min b.q_on b.q_total + 1)) + 587776 ≤ _
    omega
  have hMinQuad : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) < 2 ^ w := by
    have h1 : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
        pqCanonTUnif S b nIO := by
      unfold pqCanonTUnif; exact le_trans (Nat.mul_le_mul_left 32000 hU) (Nat.le_add_right _ _)
    have h2 : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
        pqCanonTSplit S b q_off nIO := by
      unfold pqCanonTSplit; exact le_trans (Nat.mul_le_mul_left 32000 hS) (Nat.le_add_right _ _)
    have h3 : 32000 * (587776 * (activeMOn S b * (activeMOn S b + 1)) + 587776) ≤
        canonSpace S b q_off nIO := by
      unfold canonSpace
      exact le_trans (le_min h1 h2) (le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 2))
    exact lt_of_le_of_lt h3 hsp
  have hIO_64k : 64000 * (nIO + 2 ^ 25) < 2 ^ w := by
    have h1 : 64000 * (nIO + 2 ^ 25) ≤ 1000 * w * (nIO + 2 ^ 25) :=
      Nat.mul_le_mul_right _ (by have := hWin.1; omega)
    exact lt_of_le_of_lt h1 hIO1000
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMcGe : 1568 ≤ M_c := Nat.le_max_left _ _
  have hMcLe : M_c ≤ 2 * activeMOn S b + 1568 := by
    dsimp only [M_c, hndlMaxConst]; omega
  have hQuadMain : M_c * (N0 + 3 * M_c) + 2 * (N0 + 3 * M_c) + 2 < 2 ^ (w - 1) := by
    by_cases hSmall : activeMOn S b ≤ 2 ^ 20
    · have hMcS : M_c ≤ 2 ^ 21 + 1568 := by dsimp only [M_c, hndlMaxConst]; omega
      have hNS : N0 + 3 * M_c ≤ 2 ^ 33 := by dsimp only [N0]; omega
      have hProd : M_c * (N0 + 3 * M_c) ≤ (2 ^ 21 + 1568) * 2 ^ 33 := Nat.mul_le_mul hMcS hNS
      have h63 : 2 ^ 63 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)
      omega
    · have hMcE : M_c = 2 * activeMOn S b := by dsimp only [M_c, hndlMaxConst]; omega
      have h32 : 2 ^ 32 ≤ 4096 * activeMOn S b := by omega
      have hNLe : N0 + 3 * M_c ≤ 4104 * activeMOn S b := by dsimp only [N0]; omega
      have hProd : M_c * (N0 + 3 * M_c) ≤ 8208 * (activeMOn S b * (activeMOn S b + 1)) := by
        rw [hMcE]
        calc (2 * activeMOn S b) * (N0 + 3 * (2 * activeMOn S b))
            ≤ (2 * activeMOn S b) * (4104 * activeMOn S b) :=
              Nat.mul_le_mul_left _ (by rw [← hMcE]; exact hNLe)
          _ = 8208 * (activeMOn S b * activeMOn S b) := by ring
          _ ≤ 8208 * (activeMOn S b * (activeMOn S b + 1)) :=
              Nat.mul_le_mul_left 8208 (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have hOnSq : activeMOn S b ≤ activeMOn S b * (activeMOn S b + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hHalf : 2 * 2 ^ (w - 1) = 2 ^ w := by
        cases w with
        | zero => have := hWin.1; omega
        | succ k => simp [Nat.pow_succ, Nat.mul_comm]
      omega
  have hB32Half : 9 * (32 * (8 * B0)) + 1 < 2 ^ (w - 1) := by
    have hB0 : B0 ≤ nIO / 9 + 14563 := by dsimp only [B0]; omega
    have hHalf : 2 * 2 ^ (w - 1) = 2 ^ w := by
      cases w with
      | zero => have := hWin.1; omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    omega
  have hHalfSum : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    cases w with
    | zero => have := hWin.1; omega
    | succ k => simp [Nat.pow_succ, Nat.mul_two]
  refine {
    hw64 := hWin.1, hw192 := hWin.2, h1Mc := by omega, h32B := by dsimp only [B0]; omega,
    hMcN := by dsimp only [N0]; omega,
    hLN := by dsimp only [N0, L0]; omega,
    hQuad := by unfold Fits; omega,
    hN2 := by
      have hNle : N0 + 3 * M_c ≤ M_c * (N0 + 3 * M_c) := Nat.le_mul_of_pos_left _ (by omega)
      unfold Fits; omega,
    hL1 := by
      have hLle : L0 + 3 * M_c + 1 ≤ N0 + 3 * M_c := by dsimp only [N0, L0]; omega
      have hNle : N0 + 3 * M_c ≤ M_c * (N0 + 3 * M_c) := Nat.le_mul_of_pos_left _ (by omega)
      unfold Fits; omega,
    hB32 := by unfold Fits; omega,
    hOpIo := by
      have hB0 : B0 ≤ nIO / 9 + 14563 := by dsimp only [B0]; omega
      have h16 : opFitsK * (4 * (8 * B0) + 20) ≤ 1000 * (nIO + 2 ^ 25) := by
        unfold opFitsK; omega
      have hMul : opFitsK * w * (4 * (8 * B0) + 20) ≤ 1000 * w * (nIO + 2 ^ 25) := by
        have e1 : opFitsK * w * (4 * (8 * B0) + 20) = w * (opFitsK * (4 * (8 * B0) + 20)) := by ring
        have e2 : 1000 * w * (nIO + 2 ^ 25) = w * (1000 * (nIO + 2 ^ 25)) := by ring
        rw [e1, e2]; exact Nat.mul_le_mul_left w h16
      exact fits_of_le hMul hIO1000 }

private theorem kemCcaNativeAns_valB {N L B : ℕ} (hB : 14563 ≤ B) :
    ∀ g x y, isValidHndlTagB (C := Wire.kemCcaOracle) g = true →
      hndlKemCcaNativeAns keyIndAnsCap g x y →
      ValB N L B ((pqAuthChalIface Wire.kemCcaOracle).cod g) y := by
  intro g x y hg h
  have hb := kemCcaAnsByteBound_of_native h
  rcases g with (t | fm) | ⟨⟩
  · cases t with
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact le_trans hb hB
    | isCanonical | sigVerify _ => trivial
    | kemKeyGen => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
    | kemEncaps =>
        cases y with
        | none => trivial
        | some p => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
    | kemDecaps =>
        cases y with
        | none => trivial
        | some ss => exact le_trans hb hB
    | hkdfDerive96 _ => exact ⟨le_trans hb.1 hB, le_trans hb.2.1 hB, le_trans hb.2.2 hB⟩
  · simp [isValidHndlTagB] at hg
  · cases y with
    | none => trivial
    | some ss => exact le_trans hb hB

private theorem hkdfPrfNativeAns_valB {N L B : ℕ} (hB : 14563 ≤ B) :
    ∀ g x y, isValidHndlTagB (C := Wire.hkdfPrfOracle) g = true →
      hndlHkdfPrfNativeAns keyIndAnsCap g x y →
      ValB N L B ((pqAuthChalIface Wire.hkdfPrfOracle).cod g) y := by
  intro g x y hg h
  have hb := hkdfPrfAnsByteBound_of_native h
  rcases g with (t | fm) | c
  · cases t with
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact le_trans hb hB
    | isCanonical | sigVerify _ => trivial
    | kemKeyGen => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
    | kemEncaps =>
        cases y with
        | none => trivial
        | some p => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
    | kemDecaps =>
        cases y with
        | none => trivial
        | some ss => exact le_trans hb hB
    | hkdfDerive96 _ => exact ⟨le_trans hb.1 hB, le_trans hb.2.1 hB, le_trans hb.2.2 hB⟩
  · simp [isValidHndlTagB] at hg
  · cases c <;> exact ⟨le_trans hb.1 hB, le_trans hb.2.1 hB, le_trans hb.2.2 hB⟩

private theorem partnerKeys_valB {N L B B0 : ℕ} (hB : B0 ≤ B) {pk : ActiveProgs.partnerKeysT.denote}
    (h : PartnerKeysLenLe B0 pk) : ValB N L B ActiveProgs.partnerKeysT pk := by
  refine ⟨le_trans h.1 hB, le_trans h.2.1 hB, le_trans h.2.2.1 hB, ?_,
    le_trans h.2.2.2.2.1 hB, le_trans h.2.2.2.2.2.1 hB, le_trans h.2.2.2.2.2.2 hB⟩
  cases hOp : pk.2.2.2.1 with
  | none => trivial
  | some x => exact le_trans (h.2.2.2.1 x hOp) hB

private theorem drKey_valB {N L B B0 : ℕ} (hB : B0 ≤ B) {dk : (_root_.ReductionDsl.drKeyT : Ty pqAtomicSig).denote}
    (h : DrKeyLenLe B0 dk) : ValB N L B _root_.ReductionDsl.drKeyT dk :=
  ⟨le_trans h.1 hB, le_trans h.2.1 hB, le_trans h.2.2 hB⟩

private theorem sid_valB {S : Setup} {N L B : ℕ} (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N)
    (sid : (_root_.ReductionDsl.sidT S).denote) : ValB N L B (_root_.ReductionDsl.sidT S) sid := by
  rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · exact ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
      le_trans (le_of_lt i.isLt) (le_trans hS.2.2.2.2.1 hN)⟩
  · exact ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
      le_trans (le_of_lt i.isLt) (le_trans hS.2.2.2.2.2 hN)⟩
  · exact ⟨le_trans (le_of_lt k.isLt) (le_trans hS.1 hN),
      le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN),
      le_trans (le_of_lt o.isLt) (le_trans hS.2.2.1 hN)⟩
  · exact ⟨le_trans (le_of_lt k.isLt) (le_trans hS.1 hN),
      le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN),
      le_trans (le_of_lt l.isLt) (le_trans hS.2.2.2.1 hN)⟩

private theorem hndlStateInv_valB {S : Setup} {b : QueryBudget} {maxChal B0 N L B : ℕ}
    (hS : SetupFits32 S) (hOnN : activeMOn S b + 2 ^ 32 ≤ N) (hChalN : maxChal ≤ N)
    (hOnL : activeMOn S b ≤ L) (hB0 : B0 ≤ B) (h32B : 32 ≤ B) (h1568B : kyberPkLen ≤ B)
    {st : (hndlStateT S).denote} (h : HndlStateInv S b maxChal B0 st) :
    ValB N L B (hndlStateT S) st := by
  have hOnN' : activeMOn S b ≤ N := by omega
  have h232N : 2 ^ 32 ≤ N := by omega
  have hMId : activeMId S b ≤ L := le_trans (Nat.min_le_left _ _) hOnL
  have hMSpk : activeMSpk S b ≤ L := le_trans (Nat.min_le_left _ _) hOnL
  have hMOpk : activeMOpk S b ≤ L := le_trans (Nat.min_le_left _ _) hOnL
  have hMSend : activeMSend S b ≤ L := le_trans (Nat.min_le_left _ _) hOnL
  have hMRecv : activeMRecv S b ≤ L := le_trans (Nat.min_le_left _ _) hOnL
  have hMSpkN : activeMSpk S b ≤ N := le_trans (Nat.min_le_left _ _) hOnN'
  have hMSendN : activeMSend S b ≤ N := le_trans (Nat.min_le_left _ _) hOnN'
  have hMRecvN : activeMRecv S b ≤ N := le_trans (Nat.min_le_left _ _) hOnN'
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨?_, ?_, ?_⟩,
     ⟨trivial, le_trans h.bStarLe hMSpkN, le_trans h.sStarLe hMSendN,
      ⟨le_trans h.chalLen.1 h1568B, le_trans h.chalLen.2.1 h1568B, le_trans h.chalLen.2.2 h32B⟩,
      ⟨le_trans h.onLe hOnN', le_trans h.spkLe hMSpkN, le_trans h.sendLe hMSendN,
       le_trans h.recvLe hMRecvN, le_trans h.remLe hChalN⟩, ?_⟩⟩⟩
  · exact ⟨le_trans h.prinsLen hMId, fun e he =>
      let w := h.prinsWf e he
      ⟨le_trans w.1 (le_trans hS.1 h232N), le_trans (le_of_eq w.2.1) h32B,
       le_trans w.2.2.1 hB0, le_trans w.2.2.2 hB0, trivial⟩⟩
  · exact ⟨le_trans h.spksLen (le_trans h.spkLe hMSpk), fun e he =>
      let w := h.spksWf e he
      ⟨⟨le_trans w.1 (le_trans hS.1 h232N), le_trans w.2.1 (le_trans hS.2.1 h232N)⟩,
       ⟨le_trans w.2.2.1 hMSpkN, le_trans (le_of_eq w.2.2.2.1) h32B,
        le_trans w.2.2.2.2.1 hB0, le_trans w.2.2.2.2.2.1 hB0⟩,
       le_trans w.2.2.2.2.2.2.1 hB0, le_trans w.2.2.2.2.2.2.2.1 hB0, trivial,
       le_trans w.2.2.2.2.2.2.2.2.1 hMSend, fun sl hsl =>
         let ws := w.2.2.2.2.2.2.2.2.2 sl hsl
         ⟨le_trans ws.1 hMSendN, le_trans ws.2.1 hB0, le_trans ws.2.2.1 hB0, le_trans ws.2.2.2 hB0⟩⟩⟩
  · exact ⟨le_trans h.opksLen hMOpk, fun e he =>
      let w := h.opksWf e he
      ⟨⟨le_trans w.1 (le_trans hS.1 h232N), le_trans w.2.1 (le_trans hS.2.1 h232N),
        le_trans w.2.2.1 (le_trans hS.2.2.1 h232N)⟩,
       le_trans (le_of_eq w.2.2.2.1) h32B, le_trans w.2.2.2.2.1 hB0, le_trans w.2.2.2.2.2 hB0, trivial⟩⟩
  · exact ⟨le_trans h.advLen (le_trans h.onLe hOnL), fun p hp => le_trans (h.advWf p hp) hB0⟩
  · exact ⟨le_trans h.initLen (le_trans h.sendLe hMSend), fun s hs =>
      let w := h.initWf s hs
      ⟨⟨sid_valB hS h232N s.1.1, trivial, trivial, trivial, trivial, trivial, trivial⟩,
       partnerKeys_valB hB0 w.1, le_trans (le_of_eq w.2.1) h32B, drKey_valB hB0 w.2.2.1,
       drKey_valB hB0 w.2.2.2⟩⟩
  · exact ⟨le_trans h.respLen (le_trans h.recvLe hMRecv), fun r hr =>
      let w := h.respWf r hr
      ⟨⟨sid_valB hS h232N r.1.1, trivial, trivial, trivial⟩,
       partnerKeys_valB hB0 w.1, drKey_valB hB0 w.2.1, drKey_valB hB0 w.2.2⟩⟩
  · exact ⟨le_trans h.uOpkLen (le_trans h.recvLe hMRecv), fun k hk =>
      let w := h.uOpkWf k hk
      ⟨le_trans w.1 (le_trans hS.1 h232N), le_trans w.2.1 (le_trans hS.2.1 h232N),
       le_trans w.2.2 (le_trans hS.2.2.1 h232N)⟩⟩
  · exact ⟨le_trans h.uNoOpkLen (le_trans h.recvLe hMRecv), fun k hk =>
      let w := h.uNoOpkWf k hk
      ⟨le_trans w.1 (le_trans hS.1 h232N), le_trans w.2.1 (le_trans hS.2.1 h232N),
       le_trans w.2.2 (le_trans hS.2.2.2.1 h232N)⟩⟩
  · exact ⟨le_trans h.seenLen (le_trans h.recvLe hMRecv), fun t ht =>
      let w := h.seenWf t ht
      ⟨le_trans w.1 (le_trans hS.1 h232N), trivial, trivial, le_trans w.2 h32B⟩⟩
  · exact ⟨le_trans h.prfLen (le_trans h.sessSum (le_trans h.onLe hOnL)), fun e he =>
      let w := h.prfWf e he
      ⟨⟨le_trans w.1 hMSpkN, le_trans w.2.1 hMSendN⟩,
       ⟨le_trans w.2.2.1 hB0, le_trans w.2.2.2.1 hB0, le_trans w.2.2.2.2.1 hB0,
        by
          cases h4 : e.2.1.2.2.2 with
          | none => trivial
          | some x => exact le_trans (w.2.2.2.2.2.1 x h4) hB0⟩,
       drKey_valB hB0 w.2.2.2.2.2.2⟩⟩

private theorem keyIndQ_valB {S : Setup} {N L B Bq : ℕ} (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N)
    (hB : Bq ≤ B) {q : KeyIndQuery S} (hq : KeyIndQBytesLe Bq q) :
    ValB N L B (_root_.ReductionDsl.keyIndQT S) ((pqKeyIndCodec S).qenc q) := by
  cases q with
  | initPrin u | corruptIK u =>
      exact le_trans (le_of_lt u.isLt) (le_trans hS.1 hN)
  | genSPK u j =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN)⟩
  | genOPK u j o =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN),
        le_trans (le_of_lt o.isLt) (le_trans hS.2.2.1 hN)⟩
  | initiateOPK u i bu =>
      refine ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt i.isLt) (le_trans hS.2.2.2.2.1 hN),
        le_trans hq.1 hB, trivial, le_trans hq.2.1 hB, le_trans hq.2.2.1 hB, ?_,
        trivial, le_trans hq.2.2.2.1 hB, le_trans hq.2.2.2.2.1 hB⟩
      cases hOp : bu.opkB? with
      | none => trivial
      | some p => exact ⟨trivial, le_trans (hq.2.2.2.2.2 p hOp) hB⟩
  | initiateNoOPK u i bu =>
      refine ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt i.isLt) (le_trans hS.2.2.2.2.2 hN),
        le_trans hq.1 hB, trivial, le_trans hq.2.1 hB, le_trans hq.2.2.1 hB, ?_,
        trivial, le_trans hq.2.2.2.1 hB, le_trans hq.2.2.2.2.1 hB⟩
      cases hOp : bu.opkB? with
      | none => trivial
      | some p => exact ⟨trivial, le_trans (hq.2.2.2.2.2 p hOp) hB⟩
  | acceptOPK k j o hdr =>
      exact ⟨le_trans (le_of_lt k.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN),
        le_trans (le_of_lt o.isLt) (le_trans hS.2.2.1 hN),
        le_trans hq.1 hB, le_trans hq.2.1 hB, trivial,
        by cases hdr.opkId? <;> trivial, trivial, le_trans hq.2.2 hB⟩
  | acceptNoOPK k j l hdr =>
      exact ⟨le_trans (le_of_lt k.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN),
        le_trans (le_of_lt l.isLt) (le_trans hS.2.2.2.1 hN),
        le_trans hq.1 hB, le_trans hq.2.1 hB, trivial,
        by cases hdr.opkId? <;> trivial, trivial, le_trans hq.2.2 hB⟩
  | testSession sid | revealSessionKey sid =>
      dsimp only [pqKeyIndCodec]
      exact sid_valB hS hN _
  | revealSpkSk u j =>
      exact ⟨le_trans (le_of_lt u.isLt) (le_trans hS.1 hN),
        le_trans (le_of_lt j.isLt) (le_trans hS.2.1 hN)⟩
  | revealDhSecrets => trivial
  | registerKey sk | roQuery sec => exact le_trans hq hB

/-! ### 1.3. Exported `compFitsW` Theorems (Base & `reSampC`) -/

theorem hndlKemCcaClampedInitC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    (x : Bytes × Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ nIO) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap) (hndlKemCcaClampedInitC S b) (.cons x .nil) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := compSafeLe_of_bool (safeB_kemInit S b)
  have hC := (hndlKemCcaClampedRed_constsLe S b false false false).1
  have hXLen : x.1.length ≤ nIO / 9 ∧ x.2.1.length ≤ nIO / 9 ∧ x.2.2.length ≤ nIO / 9 := by
    rcases x with ⟨a, c, d⟩
    rw [encode_prod_length, encode_prod_length, bytes_encode_length, bytes_encode_length,
      bytes_encode_length] at hx
    exact ⟨by omega, by omega, by omega⟩
  have hEnv : EnvB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (.cons (t := ActiveProgs.kemChalInT) x .nil) :=
    EnvB.cons ⟨le_trans hXLen.1 (le_max_right _ _), le_trans hXLen.2.1 (le_max_right _ _),
      le_trans hXLen.2.2 (le_max_right _ _)⟩ EnvB.nil
  exact (compSafeB_sound (C := Wire.kemCcaOracle) (A := hndlKemCcaNativeAns keyIndAnsCap) hctx
    (kemCcaNativeAns_valB (by omega)) (fun hB => kemCcaNativeAns_valB hB)
    (hndlKemCcaClampedInitC S b) (le_max_left _ _) (by dsimp only [hndlMaxConst]; omega) (by omega)
    hSafe.1 hC (hndlKemCcaClampedInitC_sampLe S b)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2)) hEnv).1

theorem hndlHkdfPrfInitC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) (hndlHkdfPrfInitC S b) (.cons () .nil) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := compSafeLe_of_bool (safeB_hkdfInit S b)
  have hC := (hndlHkdfPrfActiveRed_constsLe S b false false false).1
  exact (compSafeB_sound (C := Wire.hkdfPrfOracle) (A := hndlHkdfPrfNativeAns keyIndAnsCap) hctx
    (hkdfPrfNativeAns_valB (by omega)) (fun hB => hkdfPrfNativeAns_valB hB)
    (hndlHkdfPrfInitC S b) (le_max_left _ _) (by dsimp only [hndlMaxConst]; omega) (by omega)
    hSafe.1 hC (hndlHkdfPrfInitC_sampLe S b)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2))
    (EnvB.cons (N := 2 * activeMOn S b + 2 ^ 32) (L := activeMOn S b + 1)
      (B := max 14563 (nIO / 9)) (t := .unit) trivial EnvB.nil)).1

theorem hndlKemCcaHandleC_compFitsW {S : Setup} {b : QueryBudget} {w q_off n nIO : ℕ}
    (roMode allowRevealDh : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlKemCcaHandleC S b roMode allowRevealDh)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := hndlKemCcaHandleC_safeLe S b roMode allowRevealDh
  have hC := (hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh false).2.1
  have hChalN : hndlKemDecQueryBudget S b ≤ 2 * activeMOn S b + 2 ^ 32 := by
    unfold hndlKemDecQueryBudget activeMOn; omega
  have hStB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (hndlStateT S) st :=
    hndlStateInv_valB hS (by omega) hChalN (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt
  have hQB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (_root_.ReductionDsl.keyIndQT S) ((pqKeyIndCodec S).qenc q) :=
    keyIndQ_valB hS (by omega)
      (le_trans (Nat.div_le_div_right hn) (le_max_right _ _))
      (keyIndQ_bytes_le_of_encQ_le hq)
  exact (compSafeB_sound (C := Wire.kemCcaOracle) (A := hndlKemCcaNativeAns keyIndAnsCap) hctx
    (kemCcaNativeAns_valB (by omega)) (fun hB => kemCcaNativeAns_valB hB)
    (hndlKemCcaHandleC S b roMode allowRevealDh) (le_max_left _ _) (by dsimp only [hndlMaxConst]; omega)
    (by omega) hSafe.1 hC (hndlKemCcaHandleC_sampLe S b roMode allowRevealDh)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2))
    (EnvB.cons hStB (EnvB.cons hQB EnvB.nil))).1

theorem hndlHkdfPrfHandleC_compFitsW {S : Setup} {b : QueryBudget} {w q_off n nIO : ℕ}
    (roMode allowRevealDh : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlHkdfPrfHandleC S b roMode allowRevealDh)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := hndlHkdfPrfHandleC_safeLe S b roMode allowRevealDh
  have hC := (hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh false).2.1
  have hChalN : hndlHkdfPrfQueryBudget S b ≤ 2 * activeMOn S b + 2 ^ 32 := by
    unfold hndlHkdfPrfQueryBudget activeMOn; omega
  have hStB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (hndlStateT S) st :=
    hndlStateInv_valB hS (by omega) hChalN (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt
  have hQB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (_root_.ReductionDsl.keyIndQT S) ((pqKeyIndCodec S).qenc q) :=
    keyIndQ_valB hS (by omega)
      (le_trans (Nat.div_le_div_right hn) (le_max_right _ _))
      (keyIndQ_bytes_le_of_encQ_le hq)
  exact (compSafeB_sound (C := Wire.hkdfPrfOracle) (A := hndlHkdfPrfNativeAns keyIndAnsCap) hctx
    (hkdfPrfNativeAns_valB (by omega)) (fun hB => hkdfPrfNativeAns_valB hB)
    (hndlHkdfPrfHandleC S b roMode allowRevealDh) (le_max_left _ _) (by dsimp only [hndlMaxConst]; omega)
    (by omega) hSafe.1 hC (hndlHkdfPrfHandleC_sampLe S b roMode allowRevealDh)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2))
    (EnvB.cons hStB (EnvB.cons hQB EnvB.nil))).1

theorem hndlKemCcaFinishC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck) (.cons st (.cons b' .nil)) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := compSafeLe_of_bool (safeB_finish (C := Wire.kemCcaOracle) S b hybridCheck)
  have hC := (hndlKemCcaClampedRed_constsLe S b false false hybridCheck).2.2
  have hChalN : hndlKemDecQueryBudget S b ≤ 2 * activeMOn S b + 2 ^ 32 := by
    unfold hndlKemDecQueryBudget activeMOn; omega
  have hStB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (hndlStateT S) st :=
    hndlStateInv_valB hS (by omega) hChalN (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt
  exact (compSafeB_sound (C := Wire.kemCcaOracle) (A := hndlKemCcaNativeAns keyIndAnsCap) hctx
    (kemCcaNativeAns_valB (by omega)) (fun hB => kemCcaNativeAns_valB hB)
    (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck) (le_max_left _ _)
    (by dsimp only [hndlMaxConst]; omega) (by omega) hSafe.1 hC
    (hndlFinishC_sampLe S b hybridCheck)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2))
    (EnvB.cons hStB (EnvB.cons (t := .bool) trivial EnvB.nil))).1

theorem hndlHkdfPrfFinishC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck) (.cons st (.cons b' .nil)) := by
  have hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  have hSafe := compSafeLe_of_bool (safeB_finish (C := Wire.hkdfPrfOracle) S b hybridCheck)
  have hC := (hndlHkdfPrfActiveRed_constsLe S b false false hybridCheck).2.2
  have hChalN : hndlHkdfPrfQueryBudget S b ≤ 2 * activeMOn S b + 2 ^ 32 := by
    unfold hndlHkdfPrfQueryBudget activeMOn; omega
  have hStB : ValB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9))
      (hndlStateT S) st :=
    hndlStateInv_valB hS (by omega) hChalN (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt
  exact (compSafeB_sound (C := Wire.hkdfPrfOracle) (A := hndlHkdfPrfNativeAns keyIndAnsCap) hctx
    (hkdfPrfNativeAns_valB (by omega)) (fun hB => hkdfPrfNativeAns_valB hB)
    (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck) (le_max_left _ _)
    (by dsimp only [hndlMaxConst]; omega) (by omega) hSafe.1 hC
    (hndlFinishC_sampLe S b hybridCheck)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2))
    (EnvB.cons hStB (EnvB.cons (t := .bool) trivial EnvB.nil))).1

end FitsEngine

/-! ## §2. Per-Phase & Per-Kind `GuardedQueriesWithin` -/

section GuardedQueries

private theorem compQFit_true_loc {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => intro _; trivial
  | bind _ _ ihc ihk => intro ρ; exact ⟨ihc ρ, fun x _ => ihk (.cons x ρ)⟩
  | ite b _ _ ihc ihd => intro ρ; dsimp only [compQFit]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter _ _ _ ihb => intro ρ _ _ a _; exact ihb (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ x _; exact ih (.cons x ρ)
  | foldM _ _ _ _ ih => intro ρ _ _ x _ acc _; exact ih (.cons x (.cons acc ρ))

private theorem comp_queries_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (wt : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Comp.queries (I := reSampI I f) wt (fun _ => 0) (reSampC f c) = c.queries wt (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [reSampC, Comp.queries, comp_queries_reSampC f wt c, comp_queries_reSampC f wt k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [reSampC, Comp.queries, comp_queries_reSampC f wt c, comp_queries_reSampC f wt d]
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => by
      simp only [reSampC, Comp.queries, comp_queries_reSampC f wt body]

private theorem comp_queries_rename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a),
      (compRename ξ c).queries wt ws = c.queries wt ws
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, ξ => by
      simp only [compRename, Comp.queries, comp_queries_rename wt ws c, comp_queries_rename wt ws k]
  | _, _, _, .ite _ c d, ξ | _, _, _, .caseOpt _ c d, ξ | _, _, _, .caseSum _ c d, ξ => by
      simp only [compRename, Comp.queries, comp_queries_rename wt ws c, comp_queries_rename wt ws d]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ | _, _, _, .foldM _ _ _ b, ξ => by
      simp only [compRename, Comp.queries, comp_queries_rename wt ws b]

private theorem comp_queries_mono_wt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₁ w₂ : I.Tag → ℕ} (hw : ∀ g, w₁ g ≤ w₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      c.queries w₁ (fun _ => 0) ≤ c.queries w₂ (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => le_rfl
  | _, _, .query g _ => hw g
  | _, _, .bind c k => Nat.add_le_add (comp_queries_mono_wt hw c) (comp_queries_mono_wt hw k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      max_le_max (comp_queries_mono_wt hw c) (comp_queries_mono_wt hw d)
  | _, _, .iter n _ b | _, _, .findM n _ b | _, _, .anyM n _ b | _, _, .mapM n _ b
  | _, _, .consumeFirstM n _ b _ | _, _, .foldM n _ _ b =>
      Nat.mul_le_mul_left n (comp_queries_mono_wt hw b)

theorem hndlKemCcaClampedInitC_queries_zero (S : Setup) (b : QueryBudget) :
    (hndlKemCcaClampedInitC S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, Comp.queries]

theorem hndlHkdfPrfInitC_queries_zero (S : Setup) (b : QueryBudget) :
    (hndlHkdfPrfInitC S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, Comp.queries]

theorem hndlFinishC_queries_zero {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishC (C := C) S b hybridCheck).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [hndlFinishC, sampBool, Comp.queries]

theorem roQueryArm_queries_le_one {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    (roQueryArm (C := C) S roMode).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  cases roMode <;> simp [roQueryArm, bindV, ActiveProgs.qPrim, Comp.queries]

private theorem genNormalSlotsC_queries {C : ChallengerOracle} (M : ℕ)
    {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ] (pqPk : Var Γ₀ (PB 1568)) :
    (genNormalSlotsC (C := C) M pqPk (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = M := by
  simp [genNormalSlotsC, bindV, caseOptV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, Comp.queries]

private theorem genChalSlotsC_queries {C : ChallengerOracle} (M : ℕ)
    {Γ₀ Γ : List (Ty pqAtomicSig)} [ActiveProgs.HExt Γ₀ Γ]
    (pkStar ctStar : Var Γ₀ (PB 1568)) (ssStar : Var Γ₀ (PB 32)) (sStar : Var Γ₀ .nat) :
    (genChalSlotsC (C := C) M pkStar ctStar ssStar sStar (Γ := Γ)).queries (fun _ => 1) (fun _ => 0) = M := by
  simp [genChalSlotsC, bindV, caseOptV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, Comp.queries]

private theorem deriveRealHkdfC_queries {C : ChallengerOracle} {Γ₀ Γ : List (Ty pqAtomicSig)}
    [ActiveProgs.HExt Γ₀ Γ]
    (d1 d2 d3 ss : Var Γ₀ (PB 32)) (d4? : Var Γ₀ (.opt (PB 32))) :
    (deriveRealHkdfC (C := C) (Γ := Γ) d1 d2 d3 ss d4?).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, Comp.queries]

private theorem evalSlotKdfPrfC_queries (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bIdx sMin : Var Δ .nat)
    (d1 d2 d3 ss : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    (evalSlotKdfPrfC S b st bIdx sMin d1 d2 d3 ss d4?).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [evalSlotKdfPrfC, deriveRealHkdfC, caseOptV, letV, bindV, ActiveProgs.qPrim,
    ActiveProgs.sampDRKey96, ActiveProgs.sampBytes32, Comp.queries]

private theorem kemCcaInitPlug_queries (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ _root_.ReductionDsl.bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    (kemCcaInitPlug S b st bu d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [kemCcaInitPlug, deriveRealHkdfC, caseOptV, bindV, letV, ActiveProgs.sampBytes32,
    ActiveProgs.qPrim, Comp.queries]

private theorem kemCcaDecPlug_queries (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bE : Var Δ ActiveProgs.spkEntryT) (hdr : Var Δ _root_.ReductionDsl.hdrT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    (kemCcaDecPlug S b st bE hdr d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [kemCcaDecPlug, deriveRealHkdfC, caseOptV, letV, bindV, ActiveProgs.qPrim, Comp.queries]

private theorem hkdfPrfInitPlug_queries (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bu : Var Δ _root_.ReductionDsl.bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    (hkdfPrfInitPlug S b st bu d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [hkdfPrfInitPlug, deriveRealHkdfC, caseOptV, bindV, letV, ActiveProgs.sampBytes32,
    ActiveProgs.qPrim, evalSlotKdfPrfC_queries, Comp.queries]

private theorem hkdfPrfDecPlug_queries (S : Setup) (b : QueryBudget) {Δ : List (Ty pqAtomicSig)}
    (st : Var Δ (hndlStateT S)) (bE : Var Δ ActiveProgs.spkEntryT) (hdr : Var Δ _root_.ReductionDsl.hdrT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) :
    (hkdfPrfDecPlug S b st bE hdr d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [hkdfPrfDecPlug, deriveRealHkdfC, caseOptV, letV, bindV, ActiveProgs.qPrim,
    evalSlotKdfPrfC_queries, Comp.queries]

private theorem initiateCoreC_queries_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S)}
    {getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.bundleT}
    {plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod _root_.ReductionDsl.drKeyT (.prod .nat (.list ActiveProgs.prfCacheEntryT)))))}
    (hP : ∀ {Δ} st bu d1 d2 d3 d4?,
      (plug (Δ := Δ) st bu d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) ≤ 2) :
    (initiateCoreC S b isOpk mkSid getU getBu plug).queries (fun _ => 1) (fun _ => 0) ≤ 12 := by
  simp only [initiateCoreC, guardOnline, letV, bindV, caseOptV, ActiveProgs.qPrim,
    ActiveProgs.sampBytes32, ActiveProgs.sampDRKey96, Comp.queries,
    Nat.add_zero, Nat.zero_add, max_self, Nat.zero_max, Nat.max_zero, ← Nat.add_assoc]
  exact le_trans (Nat.add_le_add_left (hP _ _ _ _ _ _) _) (by decide)

private theorem acceptCoreC_queries_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S)}
    {getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv)}
    {getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat}
    {getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.hdrT}
    {plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ ActiveProgs.spkEntryT →
      Var Δ _root_.ReductionDsl.hdrT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt _root_.ReductionDsl.drKeyT) (.prod .nat (.list ActiveProgs.prfCacheEntryT)))}
    (hP : ∀ {Δ} st bE hdr d1 d2 d3 d4?,
      (plug (Δ := Δ) st bE hdr d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) ≤ 2) :
    (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr plug).queries (fun _ => 1) (fun _ => 0) ≤ 8 := by
  cases isOpk
  · simp only [acceptCoreC, guardOnline, letV, bindV, caseOptV, ActiveProgs.qPrim,
      ActiveProgs.sampDRKey96, ActiveProgs.sampBytes32, Comp.queries, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, Nat.zero_add, max_self, Nat.zero_max, Nat.max_zero, ← Nat.add_assoc]
    exact le_trans (Nat.add_le_add_left (hP _ _ _ _ _ _ _) _) (by decide)
  · simp only [acceptCoreC, guardOnline, letV, bindV, caseOptV, ActiveProgs.qPrim,
      ActiveProgs.sampDRKey96, ActiveProgs.sampBytes32, Comp.queries, ↓reduceIte,
      Nat.add_zero, Nat.zero_add, max_self, Nat.zero_max, Nat.max_zero, ← Nat.add_assoc]
    exact le_trans (Nat.add_le_add_left (hP _ _ _ _ _ _ _) _) (by decide)

private theorem sharedArms_queries_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) :
    (initPrinArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (corruptIKArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (genSpkArm (C := C) S b useChal).queries (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 5 ∧
    (genOPKArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (testSessionArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (revealSessionKeyArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (revealSpkSkArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (revealDhSecretsArm (C := C) S b allowRevealDh).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (registerKeyArm (C := C) S b).queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    (roQueryArm (C := C) S roMode).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, roQueryArm_queries_le_one S roMode⟩
  · simp [initPrinArm, guardOnline, bindV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, Comp.queries]
  · simp [corruptIKArm, guardOnline, caseOptV, Comp.queries]
  · cases useChal <;> simp [genSpkArm, guardOnline, bindV, letV, caseOptV, ActiveProgs.sampBytes32,
      ActiveProgs.sampRandom64, ActiveProgs.qPrim, genNormalSlotsC_queries, genChalSlotsC_queries,
      Comp.queries] <;> omega
  · simp [genOPKArm, guardOnline, bindV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, Comp.queries]
  · simp [testSessionArm, guardOnline, caseOptV, Comp.queries]
  · simp [revealSessionKeyArm, guardOnline, caseOptV, Comp.queries]
  · simp [revealSpkSkArm, guardOnline, caseOptV, Comp.queries]
  · cases allowRevealDh <;> simp [revealDhSecretsArm, guardOnline, Comp.queries]
  · simp [registerKeyArm, guardOnline, bindV, ActiveProgs.qPrim, Comp.queries]

private theorem dispatchKeyIndQ_queries_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {σ R : Ty pqAtomicSig}
    (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {M : ℕ}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (h1 : a1.queries wt ws ≤ M) (h2 : a2.queries wt ws ≤ M) (h3 : a3.queries wt ws ≤ M)
    (h4 : a4.queries wt ws ≤ M) (h5 : a5.queries wt ws ≤ M) (h6 : a6.queries wt ws ≤ M)
    (h7 : a7.queries wt ws ≤ M) (h8 : a8.queries wt ws ≤ M) (h9 : a9.queries wt ws ≤ M)
    (h10 : a10.queries wt ws ≤ M) (h11 : a11.queries wt ws ≤ M) (h12 : a12.queries wt ws ≤ M)
    (h13 : a13.queries wt ws ≤ M) (h14 : a14.queries wt ws ≤ M) :
    (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 :
      Comp pqAtomicOps I [σ, (pqKeyIndCodec S).Q] R).queries wt ws ≤ M := by
  simp only [dispatchKeyIndQ, Comp.queries, comp_queries_rename]
  omega

theorem hndlKemCcaHandleC_queries_le (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    (hndlKemCcaHandleC S b roMode allowRevealDh).queries (fun _ => 1) (fun _ => 0) ≤
      activeMSend S b + 12 := by
  change (hndlKemCcaHandleC S b roMode allowRevealDh :
    Comp pqAtomicOps (pqAuthChalIface Wire.kemCcaOracle) _ _).queries (fun _ => 1) (fun _ => 0) ≤ _
  obtain ⟨h0, h1, h2, h3, h8, h9, h10, h11, h12, h13⟩ :=
    sharedArms_queries_le (C := Wire.kemCcaOracle) S b true roMode allowRevealDh
  have h4 := initiateCoreC_queries_le S b true (mkSid := fun e => .inl (.pair (.fst e) (.fst (.snd e))))
    (getU := fun e => .fst e) (getBu := fun e => .snd (.snd e))
    (fun st bu d1 d2 d3 d4? => le_of_eq (kemCcaInitPlug_queries S b st bu d1 d2 d3 d4?))
  have h5 := initiateCoreC_queries_le S b false (mkSid := fun e => .inr (.inl (.pair (.fst e) (.fst (.snd e)))))
    (getU := fun e => .fst e) (getBu := fun e => .snd (.snd e))
    (fun st bu d1 d2 d3 d4? => le_of_eq (kemCcaInitPlug_queries S b st bu d1 d2 d3 d4?))
  have h6 := acceptCoreC_queries_le S b true
    (mkSid := fun e => .inr (.inr (.inl (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
    (getK := fun e => .fst e) (getJ := fun e => .fst (.snd e))
    (getOL := fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (getHdr := fun e => .snd (.snd (.snd e)))
    (fun st bE hdr d1 d2 d3 d4? => le_of_eq (kemCcaDecPlug_queries S b st bE hdr d1 d2 d3 d4?))
  have h7 := acceptCoreC_queries_le S b false
    (mkSid := fun e => .inr (.inr (.inr (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
    (getK := fun e => .fst e) (getJ := fun e => .fst (.snd e))
    (getOL := fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (getHdr := fun e => .snd (.snd (.snd e)))
    (fun st bE hdr d1 d2 d3 d4? => le_of_eq (kemCcaDecPlug_queries S b st bE hdr d1 d2 d3 d4?))
  exact dispatchKeyIndQ_queries_le (I := pqAuthChalIface Wire.kemCcaOracle) S (fun _ => 1) (fun _ => 0)
    (by omega) (by omega) (by omega) (by omega)
    (le_trans h4 (by omega)) (le_trans h5 (by omega)) (le_trans h6 (by omega)) (le_trans h7 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem hndlHkdfPrfHandleC_queries_le (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    (hndlHkdfPrfHandleC S b roMode allowRevealDh).queries (fun _ => 1) (fun _ => 0) ≤
      activeMSend S b + 12 := by
  change (hndlHkdfPrfHandleC S b roMode allowRevealDh :
    Comp pqAtomicOps (pqAuthChalIface Wire.hkdfPrfOracle) _ _).queries (fun _ => 1) (fun _ => 0) ≤ _
  obtain ⟨h0, h1, h2, h3, h8, h9, h10, h11, h12, h13⟩ :=
    sharedArms_queries_le (C := Wire.hkdfPrfOracle) S b false roMode allowRevealDh
  have h4 := initiateCoreC_queries_le S b true (mkSid := fun e => .inl (.pair (.fst e) (.fst (.snd e))))
    (getU := fun e => .fst e) (getBu := fun e => .snd (.snd e))
    (fun st bu d1 d2 d3 d4? => le_of_eq (hkdfPrfInitPlug_queries S b st bu d1 d2 d3 d4?))
  have h5 := initiateCoreC_queries_le S b false (mkSid := fun e => .inr (.inl (.pair (.fst e) (.fst (.snd e)))))
    (getU := fun e => .fst e) (getBu := fun e => .snd (.snd e))
    (fun st bu d1 d2 d3 d4? => le_of_eq (hkdfPrfInitPlug_queries S b st bu d1 d2 d3 d4?))
  have h6 := acceptCoreC_queries_le S b true
    (mkSid := fun e => .inr (.inr (.inl (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
    (getK := fun e => .fst e) (getJ := fun e => .fst (.snd e))
    (getOL := fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (getHdr := fun e => .snd (.snd (.snd e)))
    (fun st bE hdr d1 d2 d3 d4? => le_of_eq (hkdfPrfDecPlug_queries S b st bE hdr d1 d2 d3 d4?))
  have h7 := acceptCoreC_queries_le S b false
    (mkSid := fun e => .inr (.inr (.inr (.pair (.fst e) (.pair (.fst (.snd e)) (.fst (.snd (.snd e))))))))
    (getK := fun e => .fst e) (getJ := fun e => .fst (.snd e))
    (getOL := fun e => ActiveProgs.eFinVal (.fst (.snd (.snd e)))) (getHdr := fun e => .snd (.snd (.snd e)))
    (fun st bE hdr d1 d2 d3 d4? => le_of_eq (hkdfPrfDecPlug_queries S b st bE hdr d1 d2 d3 d4?))
  exact dispatchKeyIndQ_queries_le (I := pqAuthChalIface Wire.hkdfPrfOracle) S (fun _ => 1) (fun _ => 0)
    (by omega) (by omega) (by omega) (by omega)
    (le_trans h4 (by omega)) (le_trans h5 (by omega)) (le_trans h6 (by omega)) (le_trans h7 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem activeMSend_add_12_le_pqCanonQKind0 (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    activeMSend S b + 12 ≤ pqCanonQKind S b q_off 0 := by
  dsimp only [pqCanonQKind, Matrix.cons_val_zero, activeMSend, activeMOn]
  have hle : min (min b.q_on b.q_total) S.N_send_tot ≤ min (min b.q_on b.q_total) S.N_sess_tot :=
    le_min (Nat.min_le_left _ _)
      (le_trans (Nat.min_le_right _ _) (by unfold _root_.SignalPqxdh.Setup.N_sess_tot; omega))
  omega

theorem one_le_pqCanonQKind1 (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    1 ≤ pqCanonQKind S b q_off 1 := by
  unfold pqCanonQKind
  change 1 ≤ 16 * min b.q_on b.q_total + 2500
  omega

/-- Generic `GuardedQueriesWithin` for any `reSampC f cm` at `Q_cap ≥ cm.queries 1 0`. -/
theorem reSampC_guardedQueriesWithin_of_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ) {Q_cap : ℕ}
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) :
    GuardedQueriesWithin (reSampI I f) (fun g x y => A g x y) (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (reSampC f cm) ρ) :=
  (wireEval_queriesWithin (I := reSampI I f) (fun g x y => A g x y) (fun _ _ => True)
    (fun _ => 1) (fun _ => 0) (reSampC f cm) ρ (compQFit_true_loc _ _ ρ)).mono
    (le_trans (le_of_eq (comp_queries_reSampC f (fun _ => 1) cm)) hQ)

private theorem reSampC_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    reSampC f (compRename ξ c) = compRename ξ (reSampC f c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, reSampC, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, reSampC, ih]

private theorem wireEval_reSampC_wk1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ) t) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (reSampC f (compRename (fun {_} => SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1) c))
        (.cons a (.cons b ρ)) =
      wireEval (reSampC f c) (.cons a ρ) := by
  rw [reSampC_rename]
  exact wireEval_rename (reSampC f c)
    (fun {_} => SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1)
    (.cons a ρ) (.cons a (.cons b ρ)) (fun v => by cases v <;> rfl)

private theorem wireEval_reSampC_dispatch_ro {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (S : Setup) {σ R : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (st : σ.denote) (sec : Bytes) :
    wireEval
      (reSampC f (dispatchKeyIndQ S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
    wireEval (reSampC f a10)
      (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  simp only [dispatchKeyIndQ, reSampC, wireEval, Expr.eval, Expr.v0, Env.get, pqKeyIndCodec,
    _root_.ReductionDsl.keyIndQenc, wireEval_reSampC_wk1]

/-- Kind-1 (`.roQuery`) `GuardedQueriesWithin` at `Q_cap = 1 ≤ pqCanonQKind S b q_off 1` for
`reSampC f (hndlKemCcaHandleC ...)` and `reSampC f (hndlHkdfPrfHandleC ...)`. -/
theorem reSampC_kemCcaHandle_ro_guarded (f : SampFn pqKemCcaIface) (A : AnsPred pqKemCcaIface)
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    GuardedQueriesWithin (reSampI pqKemCcaIface f) (fun g x y => A g x y) (fun _ _ => True)
      (fun _ => 1) 1
      (wireEval (reSampC f (hndlKemCcaHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  have heq :
      wireEval (reSampC f (hndlKemCcaHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (reSampC f (roQueryArm S roMode))
        (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
    wireEval_reSampC_dispatch_ro f S st sec
  exact heq ▸ reSampC_guardedQueriesWithin_of_le f A (roQueryArm S roMode) _
    (roQueryArm_queries_le_one S roMode)

theorem reSampC_hkdfPrfHandle_ro_guarded (f : SampFn pqHkdfPrfIface) (A : AnsPred pqHkdfPrfIface)
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    GuardedQueriesWithin (reSampI pqHkdfPrfIface f) (fun g x y => A g x y) (fun _ _ => True)
      (fun _ => 1) 1
      (wireEval (reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  have heq :
      wireEval (reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (reSampC f (roQueryArm S roMode))
        (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
    wireEval_reSampC_dispatch_ro f S st sec
  exact heq ▸ reSampC_guardedQueriesWithin_of_le f A (roQueryArm S roMode) _
    (roQueryArm_queries_le_one S roMode)

end GuardedQueries

/-! ## §3. Exact `IsQueryBoundP` Bounds on `R.eval` (`q_prim`, `q_dec`, `q_prf`) -/

section ExactQueryBounds

private theorem isQueryBoundP_query_zero_loc {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) (hq : ¬ P q) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 0 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl hq, fun _ => by simp⟩

theorem hndlKemCcaClampedRed_eval_qPrim_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : (A ()).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total)
    (x : Bytes × Bytes × Bytes) :
    ((hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval A x).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  have hQ := CostedReduction.queryBound_eval
    (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck)
    (fun q => isPrimQuery q = true) (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl)
    (fun n => isQueryBoundP_query_zero_loc (SignalPqxdh.PrimBaseSpec + kemCcaSpec)
      (fun q => isPrimQuery q = true) (.inl (.inl n)) (by simp [isPrimQuery]))
    A b.q_total (fun _ => hA) x
  refine hQ.mono ?_
  dsimp only [CostedReduction.totalQueries, hndlKemCcaClampedRed]
  have hF : Comp.queries (I := pqKemCcaIface) (fun _ => 1) (fun _ => 0)
      (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck) = 0 :=
    hndlFinishC_queries_zero (C := Wire.kemCcaOracle) S b hybridCheck
  rw [hndlKemCcaClampedInitC_queries_zero, hF]
  have hH := hndlKemCcaHandleC_queries_le S b roMode allowRevealDh
  have hSend : activeMSend S b ≤ S.N_sess_tot := by
    unfold activeMSend _root_.SignalPqxdh.Setup.N_sess_tot; omega
  have hMul : b.q_total * (activeMSend S b + 12) ≤
      (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) :=
    Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have h16 : (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) ≤ primQueryBudget S b := by
    unfold primQueryBudget
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  have hStep : b.q_total * Comp.queries (I := pqKemCcaIface) (fun _ => 1) (fun _ => 0)
      (hndlKemCcaHandleC S b roMode allowRevealDh) ≤ b.q_total * (activeMSend S b + 12) :=
    Nat.mul_le_mul_left b.q_total hH
  simp only [Nat.zero_add, Nat.add_zero]
  exact le_trans hStep (le_trans hMul h16)

theorem hndlHkdfPrfActiveRed_eval_qPrim_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : (A ()).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total) :
    ((hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval A ()).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  have hQ := CostedReduction.queryBound_eval
    (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck)
    (fun q => isPrimQuery q = true) (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl)
    (fun n => isQueryBoundP_query_zero_loc (SignalPqxdh.PrimBaseSpec + hkdfPrfSpec)
      (fun q => isPrimQuery q = true) (.inl (.inl n)) (by simp [isPrimQuery]))
    A b.q_total (fun _ => hA) ()
  refine hQ.mono ?_
  dsimp only [CostedReduction.totalQueries, hndlHkdfPrfActiveRed]
  have hF : Comp.queries (I := pqHkdfPrfIface) (fun _ => 1) (fun _ => 0)
      (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck) = 0 :=
    hndlFinishC_queries_zero (C := Wire.hkdfPrfOracle) S b hybridCheck
  rw [hndlHkdfPrfInitC_queries_zero, hF]
  have hH := hndlHkdfPrfHandleC_queries_le S b roMode allowRevealDh
  have hSend : activeMSend S b ≤ S.N_sess_tot := by
    unfold activeMSend _root_.SignalPqxdh.Setup.N_sess_tot; omega
  have hMul : b.q_total * (activeMSend S b + 12) ≤
      (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) :=
    Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have h16 : (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) ≤ primQueryBudget S b := by
    unfold primQueryBudget
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  have hStep : b.q_total * Comp.queries (I := pqHkdfPrfIface) (fun _ => 1) (fun _ => 0)
      (hndlHkdfPrfHandleC S b roMode allowRevealDh) ≤ b.q_total * (activeMSend S b + 12) :=
    Nat.mul_le_mul_left b.q_total hH
  simp only [Nat.zero_add, Nat.add_zero]
  exact le_trans hStep (le_trans hMul h16)

/-! ### 3.1. Unconditional `vRemChal` Potential Bounds (`q_dec` & `q_prf`) -/

private def isRightW {C : ChallengerOracle} : (pqAuthChalIface C).Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem bind_zero_right_pot {ιX : Type} {X : OracleSpec ιX} {α β : Type}
    {oa : OracleComp (SignalPqxdh.PrimBaseSpec + X) α}
    {k : α → OracleComp (SignalPqxdh.PrimBaseSpec + X) β} {m : ℕ}
    (hoa : oa.IsQueryBoundP (fun q => q.isRight = true) 0)
    (hk : ∀ a ∈ support oa, (k a).IsQueryBoundP (fun q => q.isRight = true) m) :
    (oa >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  simpa using isQueryBoundP_bind hoa hk

private theorem comp_right_zero {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (h0 : c.queries isRightW (fun _ => 0) = 0) (ρ : Env Γ) :
    (c.eval ρ).IsQueryBoundP (fun q => q.isRight = true) 0 := by
  have h := Comp.queryBound_eval (I := pqAuthChalIface C) (fun q => q.isRight = true)
    isRightW (fun _ => 0)
    (fun g _ hg => by cases g <;> simp [isRightW] at hg ⊢)
    (fun n => isQueryBoundP_query_zero_loc (SignalPqxdh.PrimBaseSpec + C.spec)
      (fun q => q.isRight = true) (.inl (.inl n)) (by simp)) c ρ
  rwa [h0] at h

private theorem comp_eval_preserves_rem_and_zero_right {C : ChallengerOracle}
    {S : Setup} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps (pqAuthChalIface C) Γ (.prod _root_.ReductionDsl.keyIndRT (hndlStateT S)))
    (ρ : Env Γ) (st : (hndlStateT S).denote)
    (h0 : c.queries isRightW (fun _ => 0) = 0)
    (hRem : ∀ v ∈ support (c.eval ρ), vRemChal v.2 = vRemChal st) :
    ∀ {β : Type} (k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
        OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β),
      (∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2)) →
      (c.eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) (vRemChal st) := by
  intro β k hk
  exact bind_zero_right_pot (comp_right_zero c h0 ρ) fun v hv => by
    rw [← hRem v hv]; exact hk v

private theorem support_eval_bind_mem {ι : Type} {T : OracleSpec ι} {α β : Type}
    {oa : OracleComp T α} {f : α → OracleComp T β} {v : β}
    (h : v ∈ support (oa >>= f)) : ∃ a ∈ support oa, v ∈ support (f a) :=
  (mem_support_bind_iff oa f v).1 h

private theorem mem_support_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ τ} {ρ : Env Γ}
    {v : τ.denote} (h : v ∈ support ((Comp.ret (I := I) e).eval ρ)) : v = e.eval ρ :=
  (mem_support_pure_iff _ _).1 h

private theorem mem_support_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps I Γ τ} {ρ : Env Γ} {v : τ.denote}
    (h : v ∈ support ((Comp.ite b c d).eval ρ)) :
    (b.eval ρ = true ∧ v ∈ support (c.eval ρ)) ∨ (b.eval ρ = false ∧ v ∈ support (d.eval ρ)) := by
  change v ∈ support (if b.eval ρ then c.eval ρ else d.eval ρ) at h
  cases hb : b.eval ρ
  · rw [hb] at h; exact Or.inr ⟨rfl, h⟩
  · rw [hb] at h; exact Or.inl ⟨rfl, h⟩

private theorem mem_support_caseOptV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {o : Expr pqAtomicOps Γ (.opt τ₁)}
    {kn : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂}
    {ks : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {v : τ₂.denote}
    (h : v ∈ support ((caseOptV o kn ks).eval ρ)) :
    (o.eval ρ = none ∧ v ∈ support (kn.eval ρ)) ∨
      ∃ x, o.eval ρ = some x ∧ v ∈ support ((ks .zero).eval (.cons x ρ)) := by
  dsimp only [caseOptV, Comp.eval] at h
  cases ho : o.eval ρ
  · rw [ho] at h; exact Or.inl ⟨rfl, h⟩
  · rw [ho] at h; exact Or.inr ⟨_, rfl, h⟩

private theorem mem_support_bindV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {m : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₁}
    {k : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {v : τ₂.denote}
    (h : v ∈ support ((bindV m k).eval ρ)) :
    ∃ x ∈ support (m.eval ρ), v ∈ support ((k .zero).eval (.cons x ρ)) :=
  support_eval_bind_mem h

private theorem mem_support_letV {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ τ₁}
    {k : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {v : τ₂.denote}
    (h : v ∈ support ((letV e k).eval ρ)) :
    v ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)) := by
  obtain ⟨x, hx, hv⟩ := support_eval_bind_mem h
  have hx' := mem_support_ret hx; subst hx'; exact hv

private theorem rem_eq_of_mem_support_guardOnline {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    {qT : Ty pqAtomicSig}
    {body : Var [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S] qT →
            Var [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S]
              (.prod _root_.ReductionDsl.keyIndRT (hndlStateT S))}
    {q : qT.denote} {st : (hndlStateT S).denote} {qRaw : (_root_.ReductionDsl.keyIndQT S).denote}
    {v : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote}
    (hv : v ∈ support ((guardOnline S b body).eval (.cons q (.cons st (.cons qRaw .nil))))) :
    vRemChal v.2 = vRemChal st ∨
      v ∈ support ((body .zero (.succ .zero)).eval (.cons q (.cons st (.cons qRaw .nil)))) := by
  dsimp only [guardOnline] at hv
  rcases mem_support_ite hv with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inr h
  · have hv' := mem_support_ret h; subst hv'; exact Or.inl rfl

-- Head-only CPS `IsQueryBoundP` combinators (zero `Comp.eval` unfolding)
private theorem ret_rem_pot {ιX : Type} {X : OracleSpec ιX}
    {I : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + X)}
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    {e : Expr pqAtomicOps Γ τ} {ρ : Env Γ}
    {k : τ.denote → OracleComp (SignalPqxdh.PrimBaseSpec + X) β} {m : ℕ}
    (h : (k (e.eval ρ)).IsQueryBoundP (fun q => q.isRight = true) m) :
    ((Comp.ret (I := I) e).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  simpa [Comp.eval] using h

private theorem letV_rem_pot {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {β : Type}
    {e : Expr pqAtomicOps Γ τ₁}
    {f : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β} {m : ℕ}
    (h : ((f .zero).eval (.cons (e.eval ρ) ρ) >>= k).IsQueryBoundP (fun q => q.isRight = true) m) :
    ((letV e f).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  dsimp only [letV, Comp.eval]
  simpa [pure_bind] using h

private theorem bindV_rem_pot {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {β : Type}
    {c : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₁}
    {f : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β} {m : ℕ}
    (h : (c.eval ρ >>= fun x => (f .zero).eval (.cons x ρ) >>= k).IsQueryBoundP
      (fun q => q.isRight = true) m) :
    ((bindV c f).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  dsimp only [bindV, Comp.eval]
  rwa [bind_assoc]

private theorem bindV_zero_rem_pot {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {β : Type}
    {c : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₁}
    {f : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β} {m : ℕ}
    (h0 : c.queries isRightW (fun _ => 0) = 0)
    (h : ∀ x, ((f .zero).eval (.cons x ρ) >>= k).IsQueryBoundP (fun q => q.isRight = true) m) :
    ((bindV c f).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m :=
  bindV_rem_pot (bind_zero_right_pot (comp_right_zero c h0 ρ) fun x _ => h x)

private theorem ite_rem_pot {ιX : Type} {X : OracleSpec ιX}
    {I : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + X)}
    {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ τ}
    {ρ : Env Γ} {k : τ.denote → OracleComp (SignalPqxdh.PrimBaseSpec + X) β} {m : ℕ}
    (ht : b.eval ρ = true → (c.eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m)
    (hf : b.eval ρ = false → (d.eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m) :
    ((Comp.ite b c d).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  dsimp only [Comp.eval]
  cases hb : b.eval ρ
  · simpa using hf hb
  · simpa using ht hb

private theorem caseOptV_rem_pot {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    {τ₁ τ₂ : Ty pqAtomicSig} {β : Type}
    {o : Expr pqAtomicOps Γ (.opt τ₁)}
    {kn : Comp pqAtomicOps (pqAuthChalIface C) Γ τ₂}
    {ks : Var (τ₁ :: Γ) τ₁ → Comp pqAtomicOps (pqAuthChalIface C) (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β} {m : ℕ}
    (hn : o.eval ρ = none → (kn.eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m)
    (hs : ∀ x, o.eval ρ = some x →
      ((ks .zero).eval (.cons x ρ) >>= k).IsQueryBoundP (fun q => q.isRight = true) m) :
    ((caseOptV o kn ks).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) m := by
  dsimp only [caseOptV, Comp.eval]
  cases ho : o.eval ρ
  · exact hn ho
  · exact hs _ ho

private theorem guardOnline_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    {qT : Ty pqAtomicSig}
    {body : Var [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S] qT →
            Var [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, _root_.ReductionDsl.keyIndQT S]
              (.prod _root_.ReductionDsl.keyIndRT (hndlStateT S))}
    {q : qT.denote} {st : (hndlStateT S).denote} {qRaw : (_root_.ReductionDsl.keyIndQT S).denote}
    {β : Type}
    {k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β}
    (hk : ∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2))
    (hBody : ((body .zero (.succ .zero)).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st)) :
    ((guardOnline S b body).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [guardOnline]
  exact ite_rem_pot (fun _ => hBody) (fun _ => ret_rem_pot (hk _))

private theorem shared_arms_zero_right_and_rem {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) (st : (hndlStateT S).denote)
    (qRaw : (_root_.ReductionDsl.keyIndQT S).denote) :
    (∀ u v, v ∈ support ((initPrinArm (C := C) S b).eval (.cons u (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ u v, v ∈ support ((corruptIKArm (C := C) S b).eval (.cons u (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ p v, v ∈ support ((genSpkArm (C := C) S b useChal).eval (.cons p (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ p v, v ∈ support ((genOPKArm (C := C) S b).eval (.cons p (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ s v, v ∈ support ((testSessionArm (C := C) S b).eval (.cons s (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ s v, v ∈ support ((revealSessionKeyArm (C := C) S b).eval (.cons s (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ p v, v ∈ support ((revealSpkSkArm (C := C) S b).eval (.cons p (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ p v, v ∈ support ((revealDhSecretsArm (C := C) S b allowRevealDh).eval (.cons p (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ sk v, v ∈ support ((registerKeyArm (C := C) S b).eval (.cons sk (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) ∧
    (∀ sec v, v ∈ support ((roQueryArm (C := C) S roMode).eval (.cons sec (.cons st (.cons qRaw .nil)))) →
      vRemChal v.2 = vRemChal st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hv
    dsimp only [initPrinArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro u v hv
    dsimp only [corruptIKArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro p v hv
    dsimp only [genSpkArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
      · obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
          ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro p v hv
    dsimp only [genOPKArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro s v hv
    dsimp only [testSessionArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
    · rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
      · rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
        · have hv' := mem_support_ret hv; subst hv'
          simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
        · have hv' := mem_support_ret hv; subst hv'
          simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
            ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
          ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro s v hv
    dsimp only [revealSessionKeyArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
    · rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
      · rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
        · have hv' := mem_support_ret hv; subst hv'
          simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
            ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
        · have hv' := mem_support_ret hv; subst hv'
          simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
            ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
          ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
      · have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
          ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro p v hv
    dsimp only [revealSpkSkArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_caseOptV hv with ⟨_, hv⟩ | ⟨_, _, hv⟩
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro p v hv
    dsimp only [revealDhSecretsArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    cases allowRevealDh
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv
      have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · simp only [↓reduceIte] at hv
      have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro sk v hv
    dsimp only [registerKeyArm] at hv
    rcases rem_eq_of_mem_support_guardOnline hv with h | hv; · exact h
    rcases mem_support_ite hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      obtain ⟨_, -, hv⟩ := mem_support_bindV hv
      have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.mkState, ActiveProgs.stRemChal,
        ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    · have hv' := mem_support_ret hv; subst hv'
      simp only [vRemChal, Expr.eval, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
        ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
  · intro sec v hv
    cases roMode with
    | false =>
        simp only [roQueryArm, Bool.false_eq_true, ↓reduceIte] at hv
        have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]
    | true =>
        simp only [roQueryArm, ↓reduceIte] at hv
        obtain ⟨_, -, hv⟩ := mem_support_bindV hv
        have hv' := mem_support_ret hv; subst hv'
        simp only [vRemChal, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]

private theorem shared_arms_right_queries_zero {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) :
    (initPrinArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (corruptIKArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (genSpkArm (C := C) S b useChal).queries isRightW (fun _ => 0) = 0 ∧
    (genOPKArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (testSessionArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (revealSessionKeyArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (revealSpkSkArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (revealDhSecretsArm (C := C) S b allowRevealDh).queries isRightW (fun _ => 0) = 0 ∧
    (registerKeyArm (C := C) S b).queries isRightW (fun _ => 0) = 0 ∧
    (roQueryArm (C := C) S roMode).queries isRightW (fun _ => 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initPrinArm, guardOnline, bindV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, isRightW, Comp.queries]
  · simp [corruptIKArm, guardOnline, caseOptV, Comp.queries]
  · cases useChal <;> simp [genSpkArm, guardOnline, bindV, letV, caseOptV, ActiveProgs.sampBytes32,
      ActiveProgs.sampRandom64, ActiveProgs.qPrim, genNormalSlotsC, genChalSlotsC, isRightW, Comp.queries]
  · simp [genOPKArm, guardOnline, bindV, ActiveProgs.sampBytes32, ActiveProgs.qPrim, isRightW, Comp.queries]
  · simp [testSessionArm, guardOnline, caseOptV, Comp.queries]
  · simp [revealSessionKeyArm, guardOnline, caseOptV, Comp.queries]
  · simp [revealSpkSkArm, guardOnline, caseOptV, Comp.queries]
  · cases allowRevealDh <;> simp [revealDhSecretsArm, guardOnline, Comp.queries]
  · simp [registerKeyArm, guardOnline, bindV, ActiveProgs.qPrim, isRightW, Comp.queries]
  · cases roMode <;> simp [roQueryArm, bindV, ActiveProgs.qPrim, isRightW, Comp.queries]

private theorem ret_incOn_rem_pot {C : ChallengerOracle} {S : Setup} {Γ : List (Ty pqAtomicSig)}
    {r : Expr pqAtomicOps Γ _root_.ReductionDsl.keyIndRT}
    {stv : Var Γ (hndlStateT S)} {ρ : Env Γ} {st : (hndlStateT S).denote}
    (hEq : ρ.get stv = st) {β : Type}
    {k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β}
    (hk : ∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2)) :
    ((Comp.ret (I := pqAuthChalIface C)
      (.pair r (ActiveProgs.incOnState (ActiveProgs.hv stv)))).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  refine ret_rem_pot ?_
  convert hk _ using 1
  simp only [vRemChal, Expr.eval, Env.get, ActiveProgs.incOnState, ActiveProgs.incOnCtrl,
    ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, hEq]

private theorem query_inr_rem_pot {C : ChallengerOracle} {Γ : List (Ty pqAtomicSig)}
    (c : C.Tag) (e : Expr pqAtomicOps Γ (C.dom c)) (ρ : Env Γ) {β : Type}
    (k : (C.cod c).denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β) {m : ℕ}
    (hm : 0 < m)
    (hk : ∀ y, (k ((pqAuthChalIface C).dec (.inr c) (e.eval ρ) y)).IsQueryBoundP
      (fun q => q.isRight = true) (m - 1)) :
    ((Comp.query (I := pqAuthChalIface C) (.inr c) e).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) m := by
  dsimp only [Comp.eval]
  rw [bind_map_left, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr hm, fun y => hk y⟩

set_option maxHeartbeats 400000 in
/-- Generic `initiateCoreC` right-query potential step: if `kdfPlug` preserves the `vRemChal`
potential (returns `rem'` with `c` making at most `vRemChal st - rem'` right-queries), so does
`initiateCoreC`. -/
private theorem initiateCoreC_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S)}
    {getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.bundleT}
    {plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod _root_.ReductionDsl.drKeyT (.prod .nat (.list ActiveProgs.prfCacheEntryT)))))}
    (st : (hndlStateT S).denote)
    (hPlug : ∀ {Δ} (stv : Var Δ (hndlStateT S)) buv d1 d2 d3 d4? (ρ : Env Δ) {β : Type}
        (k : Option (Bytes × _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote) →
          OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β),
        ρ.get stv = st →
        (∀ res?, (k res?).IsQueryBoundP (fun q => q.isRight = true)
          (match res? with | none => vRemChal st | some (_, _, rem', _) => rem')) →
        ((plug stv buv d1 d2 d3 d4?).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) (vRemChal st))
    (q : qT.denote) (qRaw : (_root_.ReductionDsl.keyIndQT S).denote) {β : Type}
    (k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2)) :
    ((initiateCoreC S b isOpk mkSid getU getBu plug).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [initiateCoreC]
  refine guardOnline_rem_pot hk ?_
  refine letV_rem_pot (letV_rem_pot (ite_rem_pot ?_ (fun _ => ret_incOn_rem_pot rfl hk)))
  intro _
  refine caseOptV_rem_pot (fun _ => ret_incOn_rem_pot rfl hk) fun _ _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [caseOptV, bindV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_incOn_rem_pot rfl hk)
  intro _
  refine letV_rem_pot ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_incOn_rem_pot rfl hk)
  intro _
  refine bindV_zero_rem_pot (by simp [ActiveProgs.sampBytes32, bindV, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [caseOptV, bindV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_rem_pot (hPlug _ _ _ _ _ _ _ _ rfl fun res? => ?_)
  refine caseOptV_rem_pot (fun h => by cases res? <;> [exact ret_incOn_rem_pot rfl hk; cases h]) fun res h => ?_
  cases res? with
  | none => cases h
  | some p =>
      cases h
      refine letV_rem_pot (letV_rem_pot (letV_rem_pot (letV_rem_pot (letV_rem_pot ?_))))
      refine bindV_zero_rem_pot
        (by simp [caseOptV, ActiveProgs.sampDRKey96, bindV, ActiveProgs.sampBytes32, Comp.queries]) fun _ => ?_
      refine letV_rem_pot (letV_rem_pot (ret_rem_pot ?_))
      convert hk _ using 1
      simp only [vRemChal, ActiveProgs.mkState, Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk, Env.get]

set_option maxHeartbeats 400000 in
/-- Generic `acceptCoreC` right-query potential step. -/
private theorem acceptCoreC_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    (isOpk : Bool) {qT : Ty pqAtomicSig}
    {mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S)}
    {getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id)}
    {getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv)}
    {getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat}
    {getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.hdrT}
    {plug : ∀ {Δ}, Var Δ (hndlStateT S) → Var Δ ActiveProgs.spkEntryT →
      Var Δ _root_.ReductionDsl.hdrT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt _root_.ReductionDsl.drKeyT) (.prod .nat (.list ActiveProgs.prfCacheEntryT)))}
    (st : (hndlStateT S).denote)
    (hPlug : ∀ {Δ} (stv : Var Δ (hndlStateT S)) bv hv0 d1 d2 d3 d4? (ρ : Env Δ) {β : Type}
        (k : Option _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote →
          OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β),
        ρ.get stv = st →
        (∀ res, (k res).IsQueryBoundP (fun q => q.isRight = true) res.2.1) →
        ((plug stv bv hv0 d1 d2 d3 d4?).eval ρ >>= k).IsQueryBoundP (fun q => q.isRight = true) (vRemChal st))
    (q : qT.denote) (qRaw : (_root_.ReductionDsl.keyIndQT S).denote) {β : Type}
    (k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β)
    (hk : ∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2)) :
    ((acceptCoreC S b isOpk mkSid getK getJ getOL getHdr plug).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [acceptCoreC]
  refine guardOnline_rem_pot hk ?_
  refine letV_rem_pot (letV_rem_pot (letV_rem_pot (letV_rem_pot (letV_rem_pot ?_))))
  refine ite_rem_pot ?_ (fun _ => ret_rem_pot (hk _))
  intro _
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_rem_pot (hk _))
  intro _
  refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk _)) fun _ _ => ?_
  refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk _)) fun _ _ => ?_
  refine letV_rem_pot ?_
  refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk _)) fun _ _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_rem_pot (hk _))
  intro _
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_rem_pot (hk _))
  intro _
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine bindV_zero_rem_pot (by cases isOpk <;> simp [bindV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
  refine ite_rem_pot ?_ (fun _ => ret_rem_pot (hk _))
  intro _
  refine bindV_rem_pot (hPlug _ _ _ _ _ _ _ _ _ rfl fun res => ?_)
  refine letV_rem_pot (letV_rem_pot ?_)
  refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk _)) fun _ _ => ?_
  refine letV_rem_pot ?_
  refine bindV_zero_rem_pot
    (by simp [caseOptV, ActiveProgs.sampDRKey96, bindV, ActiveProgs.sampBytes32, Comp.queries]) fun _ => ?_
  refine letV_rem_pot (ret_rem_pot ?_)
  simpa [Expr.eval, ActiveProgs.mkState, ActiveProgs.hv, ActiveProgs.HExt.wk, vRemChal] using hk _

private theorem kemCcaInitPlug_rem_pot {S : Setup} {b : QueryBudget} {Δ : List (Ty pqAtomicSig)}
    (st : (hndlStateT S).denote) (stv : Var Δ (hndlStateT S)) (buv : Var Δ _root_.ReductionDsl.bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : Option (Bytes × _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote) →
      OracleComp (SignalPqxdh.PrimBaseSpec + Wire.kemCcaOracle.spec) β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res?, (k res?).IsQueryBoundP (fun q => q.isRight = true)
      (match res? with | none => vRemChal st | some (_, _, rem', _) => rem')) :
    ((kemCcaInitPlug S b stv buv d1 d2 d3 d4? :
      Comp pqAtomicOps (pqAuthChalIface Wire.kemCcaOracle) _ _).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [kemCcaInitPlug]
  refine caseOptV_rem_pot ?_ ?_
  · intro _
    refine bindV_zero_rem_pot (by simp [ActiveProgs.sampBytes32, bindV, Comp.queries]) fun _ => ?_
    refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ => ?_
    refine letV_rem_pot ?_
    refine bindV_zero_rem_pot
      (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
      ActiveProgs.HExt.wk, hEq, vRemChal] using hk (some _)
  · intro _ _
    refine letV_rem_pot ?_
    refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ => ?_
    refine letV_rem_pot (letV_rem_pot ?_)
    refine bindV_zero_rem_pot
      (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
      ActiveProgs.HExt.wk, hEq, vRemChal] using hk (some _)

private theorem kemCcaDecPlug_rem_pot {S : Setup} {b : QueryBudget} {Δ : List (Ty pqAtomicSig)}
    (st : (hndlStateT S).denote) (stv : Var Δ (hndlStateT S)) (bv : Var Δ ActiveProgs.spkEntryT)
    (hv0 : Var Δ _root_.ReductionDsl.hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32)))
    (ρ : Env Δ) {β : Type}
    (k : Option _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + Wire.kemCcaOracle.spec) β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res, (k res).IsQueryBoundP (fun q => q.isRight = true) res.2.1) :
    ((kemCcaDecPlug S b stv bv hv0 d1 d2 d3 d4? :
      Comp pqAtomicOps (pqAuthChalIface Wire.kemCcaOracle) _ _).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [kemCcaDecPlug]
  refine caseOptV_rem_pot ?_ ?_
  · intro _
    refine ite_rem_pot ?_ ?_
    · intro _
      refine ite_rem_pot ?_ ?_
      · intro hPos
        have hLt : 0 < vRemChal st := by
          simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
            ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal] using hPos
        refine letV_rem_pot (bindV_rem_pot ?_)
        change IsQueryBoundP ((_ <$> liftM ((SignalPqxdh.PrimBaseSpec + Wire.kemCcaOracle.spec).query (.inr _))) >>= _)
          (fun q => Sum.isRight q = true) (vRemChal st)
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hLt, fun ss? => ?_⟩
        refine caseOptV_rem_pot ?_ ?_
        · intro _
          refine ret_rem_pot ?_
          simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
            ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
        · intro _ _
          refine bindV_zero_rem_pot
            (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
          refine ret_rem_pot ?_
          simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
            ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
      · intro _
        refine ret_rem_pot ?_
        simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
    · intro _
      refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
      refine caseOptV_rem_pot ?_ ?_
      · intro _
        refine ret_rem_pot ?_
        simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
      · intro _ _
        refine bindV_zero_rem_pot
          (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
        refine ret_rem_pot ?_
        simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
  · intro _ _
    refine letV_rem_pot ?_
    refine bindV_zero_rem_pot
      (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
      ActiveProgs.HExt.wk, hEq, vRemChal] using hk _

private theorem evalSlotKdfPrfC_rem_pot {S : Setup} {b : QueryBudget} {Δ : List (Ty pqAtomicSig)}
    (st : (hndlStateT S).denote) (stv : Var Δ (hndlStateT S)) (bIdx sMin : Var Δ .nat)
    (randSs d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + Wire.hkdfPrfOracle.spec) β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res, (k res).IsQueryBoundP (fun q => q.isRight = true) res.2.1) :
    ((evalSlotKdfPrfC S b stv bIdx sMin randSs d1 d2 d3 d4? :
      Comp pqAtomicOps (pqAuthChalIface Wire.hkdfPrfOracle) _ _).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [evalSlotKdfPrfC]
  refine ite_rem_pot ?_ ?_
  · intro _
    refine caseOptV_rem_pot ?_ ?_
    · intro _
      refine bindV_zero_rem_pot
        (by simp [ActiveProgs.sampDRKey96, bindV, ActiveProgs.sampBytes32, Comp.queries]) fun _ => ?_
      refine ret_rem_pot ?_
      simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
        ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
    · intro _ _
      refine ret_rem_pot ?_
      simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
        ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
  · intro _
    refine ite_rem_pot ?_ ?_
    · intro _
      refine ite_rem_pot ?_ ?_
      · intro hPos
        have hLt0 : 0 < vRemChal st := by
          simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
            ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal] using hPos
        refine letV_rem_pot (bindV_rem_pot ?_)
        refine caseOptV_rem_pot ?_ ?_
        · intro _
          refine query_inr_rem_pot (C := Wire.hkdfPrfOracle) false _ _ _ hLt0 fun dk => ?_
          refine ret_rem_pot ?_
          convert hk _ using 1
          simp only [Expr.eval, Env.get, ActiveProgs.stRemChal, ActiveProgs.stCtrs,
            ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal]
        · intro _ _
          refine query_inr_rem_pot (C := Wire.hkdfPrfOracle) true _ _ _ hLt0 fun dk => ?_
          refine ret_rem_pot ?_
          convert hk _ using 1
          simp only [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs,
            ActiveProgs.stCtrl, ActiveProgs.hv, ActiveProgs.HExt.wk, hEq, vRemChal]
          rfl
      · intro _
        refine bindV_zero_rem_pot
          (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
        refine ret_rem_pot ?_
        simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
          ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
    · intro _
      refine bindV_zero_rem_pot
        (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
      refine ret_rem_pot ?_
      simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
        ActiveProgs.HExt.wk, hEq, vRemChal] using hk _

private theorem hkdfPrfInitPlug_rem_pot {S : Setup} {b : QueryBudget} {Δ : List (Ty pqAtomicSig)}
    (st : (hndlStateT S).denote) (stv : Var Δ (hndlStateT S)) (buv : Var Δ _root_.ReductionDsl.bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : Option (Bytes × _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote) →
      OracleComp (SignalPqxdh.PrimBaseSpec + Wire.hkdfPrfOracle.spec) β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res?, (k res?).IsQueryBoundP (fun q => q.isRight = true)
      (match res? with | none => vRemChal st | some (_, _, rem', _) => rem')) :
    ((hkdfPrfInitPlug S b stv buv d1 d2 d3 d4? :
      Comp pqAtomicOps (pqAuthChalIface Wire.hkdfPrfOracle) _ _).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [hkdfPrfInitPlug]
  refine caseOptV_rem_pot ?_ ?_
  · intro _
    refine bindV_zero_rem_pot (by simp [ActiveProgs.sampBytes32, bindV, Comp.queries]) fun _ => ?_
    refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ => ?_
    refine letV_rem_pot ?_
    refine bindV_zero_rem_pot
      (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
      ActiveProgs.HExt.wk, hEq, vRemChal] using hk (some _)
  · intro _ _
    refine letV_rem_pot ?_
    refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ => ?_
    refine letV_rem_pot ?_
    refine caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ => ?_
    refine letV_rem_pot (letV_rem_pot (letV_rem_pot (bindV_rem_pot ?_)))
    refine evalSlotKdfPrfC_rem_pot st _ _ _ _ _ _ _ _ _ _
      (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk] using hEq) fun res => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk] using hk (some _)

private theorem hkdfPrfDecPlug_rem_pot {S : Setup} {b : QueryBudget} {Δ : List (Ty pqAtomicSig)}
    (st : (hndlStateT S).denote) (stv : Var Δ (hndlStateT S)) (bv : Var Δ ActiveProgs.spkEntryT)
    (hv0 : Var Δ _root_.ReductionDsl.hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32)))
    (ρ : Env Δ) {β : Type}
    (k : Option _root_.ReductionDsl.drKeyT.denote × ℕ × List ActiveProgs.prfCacheEntryT.denote →
      OracleComp (SignalPqxdh.PrimBaseSpec + Wire.hkdfPrfOracle.spec) β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res, (k res).IsQueryBoundP (fun q => q.isRight = true) res.2.1) :
    ((hkdfPrfDecPlug S b stv bv hv0 d1 d2 d3 d4? :
      Comp pqAtomicOps (pqAuthChalIface Wire.hkdfPrfOracle) _ _).eval ρ >>= k).IsQueryBoundP
      (fun q => q.isRight = true) (vRemChal st) := by
  dsimp only [hkdfPrfDecPlug]
  refine caseOptV_rem_pot ?_ ?_
  · intro _
    refine bindV_zero_rem_pot (by simp [ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
    refine caseOptV_rem_pot ?_ ?_
    · intro _
      refine ret_rem_pot ?_
      simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
        ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
    · intro _ _
      refine bindV_zero_rem_pot
        (by simp [deriveRealHkdfC, caseOptV, ActiveProgs.qPrim, isRightW, Comp.queries]) fun _ => ?_
      refine ret_rem_pot ?_
      simpa [Expr.eval, ActiveProgs.stRemChal, ActiveProgs.stCtrs, ActiveProgs.stCtrl, ActiveProgs.hv,
        ActiveProgs.HExt.wk, hEq, vRemChal] using hk _
  · intro _ _
    refine letV_rem_pot (letV_rem_pot (letV_rem_pot (bindV_rem_pot ?_)))
    refine evalSlotKdfPrfC_rem_pot st _ _ _ _ _ _ _ _ _ _
      (by simpa [ActiveProgs.wkV, ActiveProgs.HExt.wk] using hEq) fun res => ?_
    refine ret_rem_pot ?_
    simpa [Expr.eval, ActiveProgs.hv, ActiveProgs.HExt.wk] using hk _

private theorem simulateQ_rem_pot {C : ChallengerOracle} {S : Setup}
    (handle : Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, _root_.ReductionDsl.keyIndQT S]
      (.prod _root_.ReductionDsl.keyIndRT (hndlStateT S)))
    (hStep : ∀ (st : (hndlStateT S).denote) (q : KeyIndQuery S) {β : Type}
        (k : _root_.ReductionDsl.keyIndRT.denote × (hndlStateT S).denote →
          OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β),
        (∀ v, (k v).IsQueryBoundP (fun q => q.isRight = true) (vRemChal v.2)) →
        (handle.eval (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) >>= k).IsQueryBoundP
          (fun q => q.isRight = true) (vRemChal st)) :
    ∀ {α β : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α)
      (st : (hndlStateT S).denote)
      (k : α × (hndlStateT S).denote → OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) β),
      (∀ p, (k p).IsQueryBoundP (fun q => q.isRight = true) (vRemChal p.2)) →
      ((simulateQ (handlerImpl (C := pqKeyIndCodec S) handle) oa).run st >>= k).IsQueryBoundP
        (fun q => q.isRight = true) (vRemChal st) := by
  intro α β oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro st k hk
      simpa [simulateQ_pure] using hk (a, st)
  | query_bind q mx ih =>
      intro st k hk
      rw [simulateQ_query_bind, StateT.run_bind, bind_assoc]
      rcases q with u | t
      · have hL : ((handlerImpl (C := pqKeyIndCodec S) handle) (.inl u)).run st =
            (fun r => (r, st)) <$>
              (liftM ((SignalPqxdh.PrimBaseSpec + C.spec).query (.inl (.inl u))) :
                OracleComp (SignalPqxdh.PrimBaseSpec + C.spec) (unifSpec.Range u)) := by
          change (StateT.lift ((pqAuthChalIface C).fwdU u)).run st = _
          rw [StateT.run_lift]
          simp [map_eq_bind_pure_comp]
        simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        rw [hL, bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r st k hk⟩
      · simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        dsimp only [handlerImpl, StateT.run, StateT.mk]
        simp only [bind_assoc, pure_bind]
        exact hStep st t _ fun v => ih ((pqKeyIndCodec S).rdec t v.1) v.2 k hk

theorem hndlKemCcaClampedRed_eval_qDec_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes × Bytes) :
    ((hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval A x).IsQueryBoundP
      (fun q => q.isRight = true) (hndlKemDecQueryBudget S b) := by
  have hInit0 : ((hndlKemCcaClampedInitC S b).eval (.cons x .nil)).IsQueryBoundP
      (fun q => q.isRight = true) 0 :=
    comp_right_zero (C := Wire.kemCcaOracle) (hndlKemCcaClampedInitC S b) (by
      have h : Comp.queries (I := pqAuthChalIface Wire.kemCcaOracle) (fun _ => 1) (fun _ => 0)
          (hndlKemCcaClampedInitC S b) = 0 :=
        hndlKemCcaClampedInitC_queries_zero S b
      have hm := comp_queries_mono_wt (I := pqAuthChalIface Wire.kemCcaOracle)
        (w₁ := isRightW (C := Wire.kemCcaOracle))
        (w₂ := fun _ => 1) (fun g => by cases g <;> simp [isRightW])
        (hndlKemCcaClampedInitC S b)
      rw [h] at hm; omega) _
  have hFin0 : ∀ p : Bool × (hndlStateT S).denote,
      ((hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck).eval (.cons p.2 (.cons p.1 .nil))).IsQueryBoundP
        (fun q => q.isRight = true) (vRemChal p.2) := fun p =>
    (comp_right_zero (C := Wire.kemCcaOracle) (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck) (by
      have h := hndlFinishC_queries_zero (C := Wire.kemCcaOracle) S b hybridCheck
      have hm := comp_queries_mono_wt (I := pqAuthChalIface Wire.kemCcaOracle)
        (w₁ := isRightW (C := Wire.kemCcaOracle))
        (w₂ := fun _ => 1) (fun g => by cases g <;> simp [isRightW])
        (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck)
      rw [h] at hm; omega) _).mono (Nat.zero_le _)
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [hndlKemCcaClampedRed]
  refine bind_zero_right_pot hInit0 fun p₀ hp₀ => ?_
  have hRem0 : vRemChal p₀.2 = hndlKemDecQueryBudget S b := by
    change p₀ ∈ support ((hndlKemCcaClampedInitC S b :
      Comp pqAtomicOps (pqAuthChalIface Wire.kemCcaOracle) _ _).eval (.cons x .nil)) at hp₀
    dsimp only [hndlKemCcaClampedInitC] at hp₀
    have hp₀ := mem_support_letV hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    have hp₀' := mem_support_ret hp₀; subst hp₀'; rfl
  rw [← hRem0]
  refine simulateQ_rem_pot (C := Wire.kemCcaOracle) (hndlKemCcaHandleC S b roMode allowRevealDh)
    (fun st q β k hk => ?_) (A p₀.1) p₀.2 _ hFin0
  obtain ⟨r0, r1, r2, r3, r8, r9, r10, r11, r12, r13⟩ :=
    shared_arms_zero_right_and_rem (C := Wire.kemCcaOracle) S b true roMode allowRevealDh st
      ((pqKeyIndCodec S).qenc q)
  obtain ⟨z0, z1, z2, z3, z8, z9, z10, z11, z12, z13⟩ :=
    shared_arms_right_queries_zero (C := Wire.kemCcaOracle) S b true roMode allowRevealDh
  have hDisp :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase.dispatchKeyIndQ_eval
      (I := pqAuthChalIface Wire.kemCcaOracle) S
      (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b true) (genOPKArm S b)
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b))
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (kemCcaInitPlug S b))
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => ActiveProgs.eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b))
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => ActiveProgs.eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (kemCcaDecPlug S b))
      (testSessionArm S b) (roQueryArm S roMode)
      (revealDhSecretsArm S b allowRevealDh) (revealSessionKeyArm S b)
      (registerKeyArm S b) (revealSpkSkArm S b) st q
  refine Eq.mp (congrArg (fun m => (m >>= k).IsQueryBoundP (fun q => q.isRight = true) (vRemChal st)) hDisp.symm) ?_
  cases q with
  | initPrin u => exact comp_eval_preserves_rem_and_zero_right _ _ st z0 (r0 u) k hk
  | corruptIK u => exact comp_eval_preserves_rem_and_zero_right _ _ st z1 (r1 u) k hk
  | genSPK u j => exact comp_eval_preserves_rem_and_zero_right _ _ st z2 (r2 (u, j)) k hk
  | genOPK u j o => exact comp_eval_preserves_rem_and_zero_right _ _ st z3 (r3 (u, j, o)) k hk
  | initiateOPK u i bu =>
      exact initiateCoreC_rem_pot true st (kemCcaInitPlug_rem_pot st) _ _ k hk
  | initiateNoOPK u i bu =>
      exact initiateCoreC_rem_pot false st (kemCcaInitPlug_rem_pot st) _ _ k hk
  | acceptOPK k' j o hdr =>
      exact acceptCoreC_rem_pot true st (kemCcaDecPlug_rem_pot st) _ _ k hk
  | acceptNoOPK k' j l hdr =>
      exact acceptCoreC_rem_pot false st (kemCcaDecPlug_rem_pot st) _ _ k hk
  | testSession sid => exact comp_eval_preserves_rem_and_zero_right _ _ st z8 (r8 _) k hk
  | roQuery sec => exact comp_eval_preserves_rem_and_zero_right _ _ st z13 (r13 sec) k hk
  | revealDhSecrets => exact comp_eval_preserves_rem_and_zero_right _ _ st z11 (r11 ()) k hk
  | revealSessionKey sid => exact comp_eval_preserves_rem_and_zero_right _ _ st z9 (r9 _) k hk
  | registerKey sk => exact comp_eval_preserves_rem_and_zero_right _ _ st z12 (r12 sk) k hk
  | revealSpkSk u j => exact comp_eval_preserves_rem_and_zero_right _ _ st z10 (r10 (u, j)) k hk

theorem hndlHkdfPrfActiveRed_eval_qPrf_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) :
    ((hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval A ()).IsQueryBoundP
      (fun q => q.isRight = true) (hndlHkdfPrfQueryBudget S b) := by
  have hInit0 : ((hndlHkdfPrfInitC S b).eval (.cons () .nil)).IsQueryBoundP
      (fun q => q.isRight = true) 0 :=
    comp_right_zero (C := Wire.hkdfPrfOracle) (hndlHkdfPrfInitC S b) (by
      have h : Comp.queries (I := pqAuthChalIface Wire.hkdfPrfOracle) (fun _ => 1) (fun _ => 0)
          (hndlHkdfPrfInitC S b) = 0 :=
        hndlHkdfPrfInitC_queries_zero S b
      have hm := comp_queries_mono_wt (I := pqAuthChalIface Wire.hkdfPrfOracle)
        (w₁ := isRightW (C := Wire.hkdfPrfOracle))
        (w₂ := fun _ => 1) (fun g => by cases g <;> simp [isRightW])
        (hndlHkdfPrfInitC S b)
      rw [h] at hm; omega) _
  have hFin0 : ∀ p : Bool × (hndlStateT S).denote,
      ((hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck).eval (.cons p.2 (.cons p.1 .nil))).IsQueryBoundP
        (fun q => q.isRight = true) (vRemChal p.2) := fun p =>
    (comp_right_zero (C := Wire.hkdfPrfOracle) (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck) (by
      have h := hndlFinishC_queries_zero (C := Wire.hkdfPrfOracle) S b hybridCheck
      have hm := comp_queries_mono_wt (I := pqAuthChalIface Wire.hkdfPrfOracle)
        (w₁ := isRightW (C := Wire.hkdfPrfOracle))
        (w₂ := fun _ => 1) (fun g => by cases g <;> simp [isRightW])
        (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck)
      rw [h] at hm; omega) _).mono (Nat.zero_le _)
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [hndlHkdfPrfActiveRed]
  refine bind_zero_right_pot hInit0 fun p₀ hp₀ => ?_
  have hRem0 : vRemChal p₀.2 = hndlHkdfPrfQueryBudget S b := by
    change p₀ ∈ support ((hndlHkdfPrfInitC S b :
      Comp pqAtomicOps (pqAuthChalIface Wire.hkdfPrfOracle) _ _).eval (.cons () .nil)) at hp₀
    dsimp only [hndlHkdfPrfInitC] at hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    obtain ⟨_, -, hp₀⟩ := mem_support_bindV hp₀
    have hp₀' := mem_support_ret hp₀; subst hp₀'; rfl
  rw [← hRem0]
  refine simulateQ_rem_pot (C := Wire.hkdfPrfOracle) (hndlHkdfPrfHandleC S b roMode allowRevealDh)
    (fun st q β k hk => ?_) (A p₀.1) p₀.2 _ hFin0
  obtain ⟨r0, r1, r2, r3, r8, r9, r10, r11, r12, r13⟩ :=
    shared_arms_zero_right_and_rem (C := Wire.hkdfPrfOracle) S b false roMode allowRevealDh st
      ((pqKeyIndCodec S).qenc q)
  obtain ⟨z0, z1, z2, z3, z8, z9, z10, z11, z12, z13⟩ :=
    shared_arms_right_queries_zero (C := Wire.hkdfPrfOracle) S b false roMode allowRevealDh
  have hDisp :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase.dispatchKeyIndQ_eval
      (I := pqAuthChalIface Wire.hkdfPrfOracle) S
      (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b false) (genOPKArm S b)
      (initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b))
      (initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
        (fun q => .fst q) (fun q => .snd (.snd q)) (hkdfPrfInitPlug S b))
      (acceptCoreC S b true
        (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => ActiveProgs.eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b))
      (acceptCoreC S b false
        (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
        (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => ActiveProgs.eFinVal (.fst (.snd (.snd q))))
        (fun q => .snd (.snd (.snd q))) (hkdfPrfDecPlug S b))
      (testSessionArm S b) (roQueryArm S roMode)
      (revealDhSecretsArm S b allowRevealDh) (revealSessionKeyArm S b)
      (registerKeyArm S b) (revealSpkSkArm S b) st q
  refine Eq.mp (congrArg (fun m => (m >>= k).IsQueryBoundP (fun q => q.isRight = true) (vRemChal st)) hDisp.symm) ?_
  cases q with
  | initPrin u => exact comp_eval_preserves_rem_and_zero_right _ _ st z0 (r0 u) k hk
  | corruptIK u => exact comp_eval_preserves_rem_and_zero_right _ _ st z1 (r1 u) k hk
  | genSPK u j => exact comp_eval_preserves_rem_and_zero_right _ _ st z2 (r2 (u, j)) k hk
  | genOPK u j o => exact comp_eval_preserves_rem_and_zero_right _ _ st z3 (r3 (u, j, o)) k hk
  | initiateOPK u i bu =>
      exact initiateCoreC_rem_pot true st (hkdfPrfInitPlug_rem_pot st) _ _ k hk
  | initiateNoOPK u i bu =>
      exact initiateCoreC_rem_pot false st (hkdfPrfInitPlug_rem_pot st) _ _ k hk
  | acceptOPK k' j o hdr =>
      exact acceptCoreC_rem_pot true st (hkdfPrfDecPlug_rem_pot st) _ _ k hk
  | acceptNoOPK k' j l hdr =>
      exact acceptCoreC_rem_pot false st (hkdfPrfDecPlug_rem_pot st) _ _ k hk
  | testSession sid => exact comp_eval_preserves_rem_and_zero_right _ _ st z8 (r8 _) k hk
  | roQuery sec => exact comp_eval_preserves_rem_and_zero_right _ _ st z13 (r13 sec) k hk
  | revealDhSecrets => exact comp_eval_preserves_rem_and_zero_right _ _ st z11 (r11 ()) k hk
  | revealSessionKey sid => exact comp_eval_preserves_rem_and_zero_right _ _ st z9 (r9 _) k hk
  | registerKey sk => exact comp_eval_preserves_rem_and_zero_right _ _ st z12 (r12 sk) k hk
  | revealSpkSk u j => exact comp_eval_preserves_rem_and_zero_right _ _ st z10 (r10 (u, j)) k hk

end ExactQueryBounds

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
