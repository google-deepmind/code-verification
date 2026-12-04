/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Exact Extra-Time Bounds (`exactX`) for HNDL Active Reductions (`ActiveExactX`)

Untrusted, proof-side only (`std3` axioms only). Proves tight `CompXBExact.exactX` bounds for all
three phases (`init`, `handle` kind 0 / kind 1, `finish`) of both `hndlKemCcaRunRed` and
`hndlHkdfPrfRunRed` under `(pqEMF w, pqECNat{KemCca,HkdfPrf} w hw0 keyIndAnsCap)` and native
answer guards `hndl{KemCca,HkdfPrf}NativeAns keyIndAnsCap`:

1. **Per-variable byte-length invariant & syntactic `XPoly` decider (§1–§3):**
   `ValBytesLe B t x`, `EnvBytesLe envB ρ`, per-op `(pqEMF w).opX` bounds for all 12 pure ops used
   in `ActiveProgs`/`ActiveCostX`, tag-arity `queryX` bounds for `pqECNatKemCca` and
   `pqECNatHkdfPrf`, and a `kernel_rfl`-verified quadratic polynomial upper bound `exprXPoly` /
   `compXPoly`.
2. **Closed per-phase `exactX` theorems (§4):**
   * `exactX_kemCcaInit_le` / `exactX_hkdfPrfInit_le`: `≤ 1000000000` (O(1) via `ePbLen` clamping!)
   * `exactX_kemCcaHandle_kind0_le` / `exactX_hkdfPrfHandle_kind0_le`:
     `≤ 4000000000 * (activeMOn S b + 1)`
   * `exactX_kemCcaHandle_kind1_le` / `exactX_hkdfPrfHandle_kind1_le`:
     `≤ 49 * (n + 1) + 9100000`
   * `exactX_finishQuad_kemCca_le` / `exactX_finishQuad_hkdfPrf_le`: `≤ hndlXFin S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow ramWireMax)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  PB PTag PU32 Sig Ty Var bits keyIndQT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec kyberCtLen
  kyberPkLen primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ wkRen1)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_encQ_roQuery_len_ge pqEMF_opX_bv256ToPbytes32 pqEMF_opX_finVal_le_10k
  pqEMF_opX_of_pqMFOpB pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons pqEMF_opX_pbytesDrop
  pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le pqEMF_opX_pu32OfNat
  preKeyBundle_bytes_encode_len_ge)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (hkdfPrfOracle kemCcaOracle pqHkdfPrfAnsBridge
  pqHkdfPrfIface pqHkdfPrfQuerySer pqKemCcaAnsBridge pqKemCcaIface pqKemCcaQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatHkdfPrf pqECNatKemCca)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (acceptCoreC activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSess activeMSpk bindV corruptIKArm eEmptyPb eFinVal
  ePbLen genOPKArm genSpkArm guardOnline hkdfPrfDecPlug hkdfPrfInitPlug hndlHkdfPrfHandleC
  hndlHkdfPrfInitC hndlKemCcaHandleC hndlStateT hv incOnState initPrinArm initiateCoreC
  kemCcaDecPlug kemCcaInitPlug kemChalInT letV mkState pqOp rDrKey rNone registerKeyArm
  revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm sampBool sampIndex
  testSessionArm wkE wkV)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlStateInv
  PartnerKeysLenLe hkdfPrfAnsByteBound_of_native hndlKemCcaClampedInitC kemCcaAnsByteBound_of_native
  keyIndQ_bytes_le_of_encQ_le vAdv vBStar vChalIn vInitSess vOnCnt vOpks vPrfCache vPrins vRecvCnt
  vRemChal vRespSess vSStar vSecb vSeenTriples vSendCnt vSpkCnt vSpks vUsedNoOpk vUsedOpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (compLoopLe exprLoopLe
  hndlFinishQuadC hndlFinishQuadC_loopLe hndlHkdfPrfHandleC_loopLe hndlHkdfPrfRunRed
  hndlKemCcaHandleC_loopLe hndlKemCcaRunRed hndlXFin)

/-! ## §1. `ValBytesLe`, `EnvBytesLe`, & Pure-Op `(pqEMF w).opX` Bounds -/

section ValBytesAndOps

/-- Every `pbytes` leaf has length `≤ B` and every `fin n` leaf satisfies `n ≤ 2 ^ 32`. -/
@[expose] def ValBytesLe (B : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .unit, _ => True
  | .bool, _ => True
  | .nat, _ => True
  | .base (.pbytes _), bs => bs.length ≤ B
  | .base (.fin n), _ => n ≤ 2 ^ 32
  | .base _, _ => True
  | .prod a b, (x, y) => ValBytesLe B a x ∧ ValBytesLe B b y
  | .sum a _, .inl x => ValBytesLe B a x
  | .sum _ b, .inr y => ValBytesLe B b y
  | .opt _, none => True
  | .opt a, some x => ValBytesLe B a x
  | .list a, l => ∀ x ∈ l, ValBytesLe B a x
  | .tbl _, _ => True

theorem ValBytesLe.mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {x : t.denote}, ValBytesLe B₁ t x → ValBytesLe B₂ t x := by
  intro t
  induction t with
  | unit | bool | nat | tbl _ => intro _ _; trivial
  | base b =>
      cases b with
      | pbytes _ => intro _ hx; exact le_trans hx h
      | fin _ => intro _ hx; exact hx
      | _ => intro _ _; trivial
  | prod _ _ ih1 ih2 => intro ⟨_, _⟩ ⟨hx, hy⟩; exact ⟨ih1 hx, ih2 hy⟩
  | sum _ _ ih1 ih2 => intro x hx; cases x with | inl _ => exact ih1 hx | inr _ => exact ih2 hx
  | opt _ ih => intro x hx; cases x with | none => trivial | some _ => exact ih hx
  | list _ ih => intro l hl x hx; exact ih (hl x hx)

/-- De Bruijn index as a `Nat`. -/
@[expose] def varIdx : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

/-- Structural byte-length shape for an environment slot or sub-expression:
- `.any`: arbitrary (allowed by length-independent ops like `pbytesLen`, `pu32Eq`, `pu32OfNat`),
- `.sig`: a `pbytes` whose native `BitCodec.encode` length is `≤ N` (e.g. `spkSig`, `pqspkSig`, `roQuery`),
- `.flat B`: every `pbytes` leaf has length `≤ B` and every `fin n` has `n ≤ 2 ^ 32`,
- `.pair a b`: per-component product shape (collapsed to `.flat` when both sides are `.flat`). -/
private inductive BShape where
  | any : BShape
  | sig : BShape
  | flat (B : ℕ) : BShape
  | pair (a b : BShape) : BShape
  deriving DecidableEq

private def BShape.mkPair : BShape → BShape → BShape
  | .flat x, .flat y => .flat (max x y)
  | a, b => .pair a b

private def BShape.fst : BShape → BShape
  | .flat B => .flat B
  | .pair a _ => a
  | _ => .any

private def BShape.snd : BShape → BShape
  | .flat B => .flat B
  | .pair _ b => b
  | _ => .any

private def BShape.flatten : BShape → BShape
  | .flat B => .flat B
  | .pair a b =>
      match a.flatten, b.flatten with
      | .flat x, .flat y => .flat (max x y)
      | _, _ => .any
  | _ => .any

private def BShape.join : BShape → BShape → BShape
  | .flat a, .flat b => .flat (max a b)
  | .sig, .sig => .sig
  | .pair a1 b1, .pair a2 b2 => (a1.join a2).mkPair (b1.join b2)
  | _, _ => .any

private def BShape.le : BShape → BShape → Bool
  | _, .any => true
  | .flat a, .flat b => decide (a ≤ b)
  | .sig, .sig => true
  | .pair a1 b1, .pair a2 b2 => a1.le a2 && b1.le b2
  | .pair a1 b1, .flat b => a1.le (.flat b) && b1.le (.flat b)
  | _, _ => false

private def BShape.val (N : ℕ) : BShape → (t : Ty pqAtomicSig) → t.denote → Prop
  | .any, _, _ => True
  | .sig, .base (.pbytes _), bs => (BitCodec.encode bs).length ≤ N
  | .sig, _, _ => False
  | .flat B, t, v => ValBytesLe B t v
  | .pair a b, .prod t u, (x, y) => a.val N t x ∧ b.val N u y
  | .pair _ _, _, _ => False

private theorem BShape.val_mkPair {N : ℕ} {a b : BShape} {t u : Ty pqAtomicSig}
    {x : t.denote} {y : u.denote} (hx : a.val N t x) (hy : b.val N u y) :
    (a.mkPair b).val N (.prod t u) (x, y) := by
  cases a <;> cases b <;> first
    | exact ⟨hx, hy⟩
    | exact ⟨ValBytesLe.mono (le_max_left _ _) hx, ValBytesLe.mono (le_max_right _ _) hy⟩

private theorem BShape.val_fst {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig}
    {p : (Ty.prod t u).denote} (h : s.val N (.prod t u) p) :
    s.fst.val N t p.1 := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat B => exact h.1
  | pair a b => exact h.1

private theorem BShape.val_snd {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig}
    {p : (Ty.prod t u).denote} (h : s.val N (.prod t u) p) :
    s.snd.val N u p.2 := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat B => exact h.2
  | pair a b => exact h.2

private theorem BShape.flatten_eq_any_or_flat :
    ∀ (s : BShape), s.flatten = .any ∨ ∃ B, s.flatten = .flat B
  | .any | .sig => .inl rfl
  | .flat B => .inr ⟨B, rfl⟩
  | .pair a b => by
      dsimp only [BShape.flatten]
      rcases BShape.flatten_eq_any_or_flat a with ha | ⟨x, ha⟩ <;>
        rcases BShape.flatten_eq_any_or_flat b with hb | ⟨y, hb⟩ <;>
        simp [ha, hb]

private theorem BShape.val_flatten {N : ℕ} :
    ∀ {s : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      s.val N t v → s.flatten.val N t v
  | .any, _, _, _ => trivial
  | .sig, _, _, _ => trivial
  | .flat _, _, _, h => h
  | .pair a b, .prod t u, (x, y), ⟨hx, hy⟩ => by
      have ha := BShape.val_flatten hx
      have hb := BShape.val_flatten hy
      dsimp only [BShape.flatten]
      rcases BShape.flatten_eq_any_or_flat a with hfa | ⟨x', hfa⟩ <;>
        rcases BShape.flatten_eq_any_or_flat b with hfb | ⟨y', hfb⟩ <;>
        simp only [hfa, hfb, BShape.val] at ha hb ⊢
      exact ⟨ValBytesLe.mono (le_max_left _ _) ha, ValBytesLe.mono (le_max_right _ _) hb⟩
  | .pair _ _, .unit, _, h | .pair _ _, .bool, _, h | .pair _ _, .nat, _, h
  | .pair _ _, .base _, _, h | .pair _ _, .sum _ _, _, h | .pair _ _, .opt _, _, h
  | .pair _ _, .list _, _, h | .pair _ _, .tbl _, _, h => False.elim h

private theorem BShape.val_join_left {N : ℕ} :
    ∀ {a b : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      a.val N t v → (a.join b).val N t v
  | .flat _, .flat _, _, _, h => ValBytesLe.mono (le_max_left _ _) h
  | .sig, .sig, _, _, h => h
  | .pair _ _, .pair _ _, .prod _ _, (_, _), ⟨hx, hy⟩ =>
      BShape.val_mkPair (BShape.val_join_left hx) (BShape.val_join_left hy)
  | .pair _ _, .pair _ _, .unit, _, h | .pair _ _, .pair _ _, .bool, _, h
  | .pair _ _, .pair _ _, .nat, _, h | .pair _ _, .pair _ _, .base _, _, h
  | .pair _ _, .pair _ _, .sum _ _, _, h | .pair _ _, .pair _ _, .opt _, _, h
  | .pair _ _, .pair _ _, .list _, _, h | .pair _ _, .pair _ _, .tbl _, _, h => False.elim h
  | .any, _, _, _, _ | .flat _, .any, _, _, _ | .flat _, .sig, _, _, _
  | .flat _, .pair _ _, _, _, _ | .sig, .any, _, _, _ | .sig, .flat _, _, _, _
  | .sig, .pair _ _, _, _, _ | .pair _ _, .any, _, _, _ | .pair _ _, .sig, _, _, _
  | .pair _ _, .flat _, _, _, _ => trivial

private theorem BShape.val_join_right {N : ℕ} :
    ∀ {a b : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      b.val N t v → (a.join b).val N t v
  | .flat _, .flat _, _, _, h => ValBytesLe.mono (le_max_right _ _) h
  | .sig, .sig, _, _, h => h
  | .pair _ _, .pair _ _, .prod _ _, (_, _), ⟨hx, hy⟩ =>
      BShape.val_mkPair (BShape.val_join_right hx) (BShape.val_join_right hy)
  | .pair _ _, .pair _ _, .unit, _, h | .pair _ _, .pair _ _, .bool, _, h
  | .pair _ _, .pair _ _, .nat, _, h | .pair _ _, .pair _ _, .base _, _, h
  | .pair _ _, .pair _ _, .sum _ _, _, h | .pair _ _, .pair _ _, .opt _, _, h
  | .pair _ _, .pair _ _, .list _, _, h | .pair _ _, .pair _ _, .tbl _, _, h => False.elim h
  | .any, .any, _, _, _ | .flat _, .any, _, _, _ | .sig, .any, _, _, _ | .pair _ _, .any, _, _, _
  | .any, .flat _, _, _, _ | .any, .sig, _, _, _ | .any, .pair _ _, _, _, _
  | .flat _, .sig, _, _, _ | .flat _, .pair _ _, _, _, _
  | .sig, .flat _, _, _, _ | .sig, .pair _ _, _, _, _
  | .pair _ _, .flat _, _, _, _ | .pair _ _, .sig, _, _, _ => trivial

private theorem BShape.val_of_le {N : ℕ} :
    ∀ {a b : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      a.le b = true → a.val N t v → b.val N t v
  | _, .any, _, _, _, _ => trivial
  | .flat _, .flat _, _, _, hle, hv => ValBytesLe.mono (of_decide_eq_true hle) hv
  | .sig, .sig, _, _, _, hv => hv
  | .pair a1 b1, .pair a2 b2, .prod _ _, (_, _), hle, ⟨hx, hy⟩ => by
      simp only [BShape.le, Bool.and_eq_true] at hle
      exact ⟨BShape.val_of_le hle.1 hx, BShape.val_of_le hle.2 hy⟩
  | .pair a1 b1, .flat _, .prod _ _, (_, _), hle, ⟨hx, hy⟩ => by
      simp only [BShape.le, Bool.and_eq_true] at hle
      exact ⟨BShape.val_of_le hle.1 hx, BShape.val_of_le hle.2 hy⟩
  | .pair _ _, .pair _ _, .unit, _, _, hv | .pair _ _, .pair _ _, .bool, _, _, hv
  | .pair _ _, .pair _ _, .nat, _, _, hv | .pair _ _, .pair _ _, .base _, _, _, hv
  | .pair _ _, .pair _ _, .sum _ _, _, _, hv | .pair _ _, .pair _ _, .opt _, _, _, hv
  | .pair _ _, .pair _ _, .list _, _, _, hv | .pair _ _, .pair _ _, .tbl _, _, _, hv
  | .pair _ _, .flat _, .unit, _, _, hv | .pair _ _, .flat _, .bool, _, _, hv
  | .pair _ _, .flat _, .nat, _, _, hv | .pair _ _, .flat _, .base _, _, _, hv
  | .pair _ _, .flat _, .sum _ _, _, _, hv | .pair _ _, .flat _, .opt _, _, _, hv
  | .pair _ _, .flat _, .list _, _, _, hv | .pair _ _, .flat _, .tbl _, _, _, hv => False.elim hv
  | .any, .sig, _, _, hle, _ | .any, .flat _, _, _, hle, _ | .any, .pair _ _, _, _, hle, _
  | .sig, .flat _, _, _, hle, _ | .sig, .pair _ _, _, _, hle, _
  | .flat _, .sig, _, _, hle, _ | .flat _, .pair _ _, _, _, hle, _
  | .pair _ _, .sig, _, _, hle, _ => by simp [BShape.le] at hle

private theorem BShape.val_opt_some {N : ℕ} {s : BShape} {t : Ty pqAtomicSig} {v : t.denote}
    (h : s.val N (.opt t) (some v)) : s.flatten.val N t v := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat _ => exact h
  | pair _ _ => exact False.elim h

private theorem BShape.val_sum_inl {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig} {a : t.denote}
    (h : s.val N (.sum t u) (.inl a)) : s.flatten.val N t a := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat _ => exact h
  | pair _ _ => exact False.elim h

private theorem BShape.val_sum_inr {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig} {b : u.denote}
    (h : s.val N (.sum t u) (.inr b)) : s.flatten.val N u b := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat _ => exact h
  | pair _ _ => exact False.elim h

private theorem BShape.val_list_mem {N : ℕ} {s : BShape} {t : Ty pqAtomicSig} {xs : List t.denote}
    (h : s.val N (.list t) xs) {x : t.denote} (hx : x ∈ xs) : s.flatten.val N t x := by
  cases s with
  | any => trivial
  | sig => exact False.elim h
  | flat _ => exact h x hx
  | pair _ _ => exact False.elim h

private theorem BShape.val_cons {N : ℕ} {sx sl : BShape} {t : Ty pqAtomicSig}
    {x : t.denote} {xs : List t.denote}
    (hx : sx.val N t x) (hxs : sl.val N (.list t) xs) :
    (sx.flatten.join sl.flatten).val N (.list t) (x :: xs) := by
  have hx' := BShape.val_flatten hx
  have hxs' := BShape.val_flatten hxs
  rcases BShape.flatten_eq_any_or_flat sx with hfx | ⟨Bx, hfx⟩ <;>
    rcases BShape.flatten_eq_any_or_flat sl with hfl | ⟨Bl, hfl⟩ <;>
    simp only [hfx, hfl, BShape.join, BShape.val] at hx' hxs' ⊢
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ValBytesLe.mono (le_max_left _ _) hx'
  · exact ValBytesLe.mono (le_max_right _ _) (hxs' y hy')

private theorem BShape.val_append {N : ℕ} {sa sb : BShape} {t : Ty pqAtomicSig}
    {xs ys : List t.denote}
    (hxs : sa.val N (.list t) xs) (hys : sb.val N (.list t) ys) :
    (sa.flatten.join sb.flatten).val N (.list t) (xs ++ ys) := by
  have hxs' := BShape.val_flatten hxs
  have hys' := BShape.val_flatten hys
  rcases BShape.flatten_eq_any_or_flat sa with hfa | ⟨Ba, hfa⟩ <;>
    rcases BShape.flatten_eq_any_or_flat sb with hfb | ⟨Bb, hfb⟩ <;>
    simp only [hfa, hfb, BShape.join, BShape.val] at hxs' hys' ⊢
  intro y hy
  rcases List.mem_append.mp hy with h1 | h2
  · exact ValBytesLe.mono (le_max_left _ _) (hxs' y h1)
  · exact ValBytesLe.mono (le_max_right _ _) (hys' y h2)

private theorem BShape.val_take {N : ℕ} {sl : BShape} {t : Ty pqAtomicSig}
    {k : ℕ} {xs : List t.denote} (hxs : sl.val N (.list t) xs) :
    sl.flatten.val N (.list t) (xs.take k) := by
  have hxs' := BShape.val_flatten hxs
  rcases BShape.flatten_eq_any_or_flat sl with hfl | ⟨Bl, hfl⟩ <;>
    simp only [hfl, BShape.val] at hxs' ⊢
  exact fun y hy => hxs' y (List.mem_of_mem_take hy)

private theorem BShape.val_take_direct {N : ℕ} {sl : BShape} {t : Ty pqAtomicSig}
    {k : ℕ} {xs : List t.denote} (hxs : sl.val N (.list t) xs) :
    sl.val N (.list t) (xs.take k) := by
  cases sl with
  | any => trivial
  | sig => exact False.elim hxs
  | flat _ => exact fun y hy => hxs y (List.mem_of_mem_take hy)
  | pair _ _ => exact False.elim hxs

private theorem BShape.val_map {N : ℕ} {sb : BShape} {α : Type} {t : Ty pqAtomicSig}
    {xs : List α} {f : α → t.denote} (hf : ∀ x ∈ xs, sb.val N t (f x)) :
    sb.flatten.val N (.list t) (xs.map f) := by
  rcases BShape.flatten_eq_any_or_flat sb with hfb | ⟨Bb, hfb⟩ <;>
    simp only [hfb, BShape.val]
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  have h := BShape.val_flatten (hf x hx)
  rw [hfb] at h
  exact h

/-- Per-variable shape invariant on `Env Γ`. -/
private def EnvShapeLe (N : ℕ) : List BShape → {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], [], .nil => True
  | s :: ss, t :: _, .cons x ρ => s.val N t x ∧ EnvShapeLe N ss ρ
  | _, _, _ => False

private theorem envShapeLe_get {N : ℕ} :
    ∀ {envS : List BShape} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (v : Var Γ t) {ρ : Env Γ},
      EnvShapeLe N envS ρ → (envS.getD (varIdx v) .any).val N t (ρ.get v)
  | _ :: _, _ :: _, _, .zero, .cons _ _, h => h.1
  | _ :: _, _ :: _, _, .succ v, .cons _ _, h => by
      simpa [varIdx] using envShapeLe_get v h.2
  | [], _ :: _, _, _, .cons _ _, h => False.elim h

private theorem pqEMF_opX_finEq_le_10k {w : ℕ} (hw : 64 ≤ w) {n : ℕ} (hn : n ≤ 2 ^ 32)
    (a b : Fin n) : (pqEMF w).opX (.finEq n) (a, b) ≤ 10000 := by
  have h := pqEMF_opX_of_pqMFOpB hw (.finEq n) rfl (a, b)
  have ha : bits a.val ≤ 33 := (ReductionDsl.bits_mono (Nat.le_trans (Nat.le_of_lt a.isLt) hn)).trans (by decide)
  have hb : bits b.val ≤ 33 := (ReductionDsl.bits_mono (Nat.le_trans (Nat.le_of_lt b.isLt) hn)).trans (by decide)
  dsimp only [Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz, Ops.ioW, pqAtomicOps,
    AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
    _root_.ReductionDsl.Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io] at h
  exact h.trans (by omega)

private theorem pqEMF_opX_pbytesToBv256_le {w : ℕ} (hw : 64 ≤ w) (bs : Bytes) :
    (pqEMF w).opX .pbytesToBv256 bs ≤ 44 * bs.length + 50000 := by
  have h := pqEMF_opX_of_pqMFOpB hw .pbytesToBv256 rfl bs
  have hc : pqAtomicOps.cost .pbytesToBv256 = 32 := rfl
  have hsz : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w .pbytesToBv256 bs =
      ((bs.length + 31) / 32 + 1) + 1 := rfl
  rw [hc, hsz] at h
  exact h.trans (by omega)

/-- Per-op `(opXUpper, bOut, ok)` specification when the operand satisfies `ValBytesLe ba`. -/
@[expose] def opXSpec (o : AtomicPureOp) (ba : ℕ) : ℕ × ℕ × Bool :=
  match o with
  | .pbytesWiden _ _ => (6, ba, true)
  | .pbytesToBytes _ => (6, ba, true)
  | .pbytesLen _ => (13, 0, true)
  | .pu32OfNat => (16, 0, true)
  | .pu32Eq => (10000, 0, true)
  | .finVal _ => (10000, 0, true)
  | .finEq _ => (10000, 0, true)
  | .bv256ToPbytes32 => (1436, 32, true)
  | .pbytesToBv256 => (44 * ba + 50000, 0, true)
  | .pbytesCons _ _ => (38 * ba + 66, ba + 1, true)
  | .pbytesCat _ _ => (76 * ba + 66, 2 * ba, true)
  | .pbytesEq _ _ => (3 * ba + 139, 0, true)
  | .pbytesTakeK _ k => (38 * ba + 66, min k.val ba, true)
  | .pbytesDrop _ => (38 * ba + 66, ba, true)
  | .pbytesLit m v =>
      (1377 * (m.val + v.length) + 1377 * (2 + (v.length + 31) / 32),
        v.length, decide (v.length ≤ 36))
  | _ => (0, 0, false)

private theorem opXSpec_sound {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (ba : ℕ)
    (x : (pqAtomicOps.dom o).denote) (hx : ValBytesLe ba (pqAtomicOps.dom o) x)
    (hok : (opXSpec o ba).2.2 = true) :
    (pqEMF w).opX o x ≤ (opXSpec o ba).1 ∧
    ValBytesLe (opXSpec o ba).2.1 (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  cases o with
  | pbytesWiden m n =>
      exact ⟨by rw [pqEMF_opX_pbytesWiden]; exact le_rfl, hx⟩
  | pbytesToBytes m =>
      exact ⟨by rw [pqEMF_opX_pbytesToBytes]; exact le_rfl, trivial⟩
  | pbytesLen m =>
      exact ⟨by rw [pqEMF_opX_pbytesLen]; exact le_rfl, trivial⟩
  | pu32OfNat =>
      exact ⟨by rw [pqEMF_opX_pu32OfNat]; exact le_rfl, trivial⟩
  | pu32Eq =>
      rcases x with ⟨a, b⟩
      exact ⟨pqEMF_opX_pu32Eq_le hw a b, trivial⟩
  | finVal n =>
      exact ⟨pqEMF_opX_finVal_le_10k hw hx x, trivial⟩
  | finEq n =>
      rcases x with ⟨a, b⟩
      exact ⟨pqEMF_opX_finEq_le_10k hw hx.1 a b, trivial⟩
  | bv256ToPbytes32 =>
      refine ⟨by rw [pqEMF_opX_bv256ToPbytes32]; exact le_rfl, ?_⟩
      change (SignalPqxdh.word256ToBytes x).length ≤ 32
      simp [SignalPqxdh.word256ToBytes]
  | pbytesToBv256 =>
      have h := pqEMF_opX_pbytesToBv256_le hw x
      have hx' : x.length ≤ ba := hx
      exact ⟨h.trans (by dsimp only [opXSpec]; omega), trivial⟩
  | pbytesCons b n =>
      have hx' : x.length ≤ ba := hx
      refine ⟨by rw [pqEMF_opX_pbytesCons]; dsimp only [opXSpec]; omega, ?_⟩
      change (b :: x).length ≤ ba + 1
      simp only [List.length_cons]; omega
  | pbytesCat m n =>
      rcases x with ⟨a, b⟩
      have ha : a.length ≤ ba := hx.1
      have hb : b.length ≤ ba := hx.2
      refine ⟨by rw [pqEMF_opX_pbytesCat]; dsimp only [opXSpec]; omega, ?_⟩
      change (a ++ b).length ≤ 2 * ba
      rw [List.length_append]; omega
  | pbytesEq m n =>
      rcases x with ⟨a, b⟩
      have ha : a.length ≤ ba := hx.1
      have h := pqEMF_opX_pbytesEq_le w m n a b
      have hdiv : min a.length b.length / w ≤ ba / 64 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.min_le_left _ _) ha))
          (Nat.div_le_div_left hw (by decide))
      exact ⟨h.trans (by dsimp only [opXSpec]; omega), trivial⟩
  | pbytesTakeK n k =>
      have hx' : x.length ≤ ba := hx
      refine ⟨by rw [pqEMF_opX_pbytesTakeK]; dsimp only [opXSpec]; omega, ?_⟩
      change (x.take k.val).length ≤ min k.val ba
      simp only [List.length_take]; omega
  | pbytesDrop n =>
      rcases x with ⟨k, bs⟩
      have hbs : bs.length ≤ ba := hx.2
      refine ⟨by rw [pqEMF_opX_pbytesDrop]; dsimp only [opXSpec]; omega, ?_⟩
      change (bs.drop k).length ≤ ba
      simp only [List.length_drop]; omega
  | pbytesLit m v =>
      have hv : v.length ≤ 36 := of_decide_eq_true hok
      have h := pqEMF_opX_pbytesLit_le hw m v hv
      refine ⟨h.trans (by dsimp only [opXSpec]; omega), ?_⟩
      change v.length ≤ v.length
      exact le_rfl
  | _ => simp [opXSpec] at hok

/-- Shape-aware `opX` specification: delegates `.flat B` to `opXSpec`, and handles the 5
length-independent pure ops directly on `.any`/`.sig` operands. -/
private def opXSpecShape (o : AtomicPureOp) (s : BShape) : ℕ × BShape × Bool :=
  match s.flatten with
  | .flat B =>
      let (ox, bo, ok) := opXSpec o B
      (ox, .flat bo, ok)
  | _ =>
      match o with
      | .pbytesLen _ => (13, .flat 0, true)
      | .pu32OfNat => (16, .flat 0, true)
      | .pu32Eq => (10000, .flat 0, true)
      | .bv256ToPbytes32 => (1436, .flat 32, true)
      | .pbytesLit m v =>
          (1377 * (m.val + v.length) + 1377 * (2 + (v.length + 31) / 32),
            .flat v.length, decide (v.length ≤ 36))
      | _ => (0, .any, false)

private theorem opXSpecShape_sound {w N : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (s : BShape)
    (x : (pqAtomicOps.dom o).denote) (hx : s.val N (pqAtomicOps.dom o) x)
    (hok : (opXSpecShape o s).2.2 = true) :
    (pqEMF w).opX o x ≤ (opXSpecShape o s).1 ∧
    (opXSpecShape o s).2.1.val N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have hfl := BShape.val_flatten hx
  rcases BShape.flatten_eq_any_or_flat s with hsf | ⟨B, hsf⟩
  · simp only [opXSpecShape, hsf] at hok ⊢
    cases o with
    | pbytesLen _ => exact ⟨by rw [pqEMF_opX_pbytesLen], trivial⟩
    | pu32OfNat => exact ⟨by rw [pqEMF_opX_pu32OfNat], trivial⟩
    | pu32Eq => rcases x with ⟨a, b⟩; exact ⟨pqEMF_opX_pu32Eq_le hw a b, trivial⟩
    | bv256ToPbytes32 =>
        refine ⟨by rw [pqEMF_opX_bv256ToPbytes32], ?_⟩
        change (SignalPqxdh.word256ToBytes x).length ≤ 32
        simp [SignalPqxdh.word256ToBytes]
    | pbytesLit m v =>
        have hv : v.length ≤ 36 := of_decide_eq_true hok
        have h := pqEMF_opX_pbytesLit_le hw m v hv
        refine ⟨h.trans (by dsimp only; omega), ?_⟩
        change v.length ≤ v.length; exact le_rfl
    | _ => simp at hok
  · simp only [opXSpecShape, hsf] at hok ⊢
    rw [hsf] at hfl
    exact opXSpec_sound hw o B x hfl hok

end ValBytesAndOps

/-! ## §2. `queryX` & Answer Byte-Length Bounds for `pqECNatKemCca` / `pqECNatHkdfPrf` -/

section QueryXBounds

/-- Query arity (number of `Bytes` fields encoded into the oracle wire query) for `PTag`. -/
@[expose] def ptagArity : PTag → ℕ
  | .isCanonical | .x25519Base | .pow8 | .sigPkGen | .kemKeyGen | .hkdfDerive96 _ => 1
  | .x25519 | .kemEncaps | .kemDecaps => 2
  | .sigSign _ | .sigVerify _ => 3

/-- Query `(arity, supported)` for `pqKemCcaIface`. -/
@[expose] def kemCcaQueryArity : pqKemCcaIface.Tag → ℕ × Bool
  | .inl (.inl t) => (ptagArity t, true)
  | .inl (.inr _) => (0, false)
  | .inr () => (1, true)

/-- Query `(arity, supported)` for `pqHkdfPrfIface`. -/
@[expose] def hkdfPrfQueryArity : pqHkdfPrfIface.Tag → ℕ × Bool
  | .inl (.inl t) => (ptagArity t, true)
  | .inl (.inr _) => (0, false)
  | .inr _ => (0, true)

private theorem encode_nat_le_12 {k : ℕ} (hk : k ≤ 12) : (BitCodec.encode k).length ≤ 12 := by
  refine (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

private theorem ptag_enc_len_le (t : PTag) (B : ℕ) (x : (t.dom).denote)
    (hx : ValBytesLe B t.dom x) :
    (BitCodec.encode (t.enc x)).length ≤ 9 * ptagArity t * B + 20 := by
  cases t with
  | isCanonical =>
      have h2 := encode_nat_le_12 (k := 2) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | x25519 =>
      rcases x with ⟨a, b⟩
      have h0 := encode_nat_le_12 (k := 0) (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b
      have ha' : a.length ≤ B := hx.1; have hb' : b.length ≤ B := hx.2
      change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | x25519Base =>
      have h1 := encode_nat_le_12 (k := 1) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | pow8 =>
      have h3 := encode_nat_le_12 (k := 3) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | sigPkGen =>
      have h4 := encode_nat_le_12 (k := 4) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | sigSign _ =>
      rcases x with ⟨a, b, c⟩
      have h5 := encode_nat_le_12 (k := 5) (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b; have hc := bytes_encode_length c
      have ha' : a.length ≤ B := hx.1; have hb' : b.length ≤ B := hx.2.1; have hc' : c.length ≤ B := hx.2.2
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | sigVerify _ =>
      rcases x with ⟨a, b, c⟩
      have h6 := encode_nat_le_12 (k := 6) (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b; have hc := bytes_encode_length c
      have ha' : a.length ≤ B := hx.1; have hb' : b.length ≤ B := hx.2.1; have hc' : c.length ≤ B := hx.2.2
      change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | kemKeyGen =>
      have h7 := encode_nat_le_12 (k := 7) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (7 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | kemEncaps =>
      rcases x with ⟨a, b⟩
      have h8 := encode_nat_le_12 (k := 8) (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b
      have ha' : a.length ≤ B := hx.1; have hb' : b.length ≤ B := hx.2
      change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | kemDecaps =>
      rcases x with ⟨a, b⟩
      have h9 := encode_nat_le_12 (k := 9) (by decide)
      have ha := bytes_encode_length a; have hb := bytes_encode_length b
      have ha' : a.length ≤ B := hx.1; have hb' : b.length ≤ B := hx.2
      change (BitCodec.encode (9 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
      simp only [List.length_append, ptagArity]; omega
  | hkdfDerive96 _ =>
      have h10 := encode_nat_le_12 (k := 10) (by decide)
      have hb := bytes_encode_length x
      have hx' : x.length ≤ B := hx
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode x).length ≤ _
      simp only [List.length_append, ptagArity]; omega

private theorem pqECNatKemCca_queryX_le {w : ℕ} (hWin : RAMWordWindow w)
    (g : pqKemCcaIface.Tag) (B : ℕ) (x : (pqKemCcaIface.dom g).denote)
    (hx : ValBytesLe B (pqKemCcaIface.dom g) x) (hok : (kemCcaQueryArity g).2 = true) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatKemCca w hw0 keyIndAnsCap).queryX g x ≤
      441 * (kemCcaQueryArity g).1 * B + 9000000 := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqKemCcaQuerySer hw0) keyIndAnsCap g x
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
        have hp := ptag_enc_len_le t B x hx
        have hlen : (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inl (.inl t)) x)).length ≤
            9 * ptagArity t * B + 21 := by
          change (false :: BitCodec.encode (t.enc x)).length ≤ _
          simp only [List.length_cons]; omega
        change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
          keyIndAnsCap).queryX (.inl (.inl t)) x ≤ 441 * ptagArity t * B + 9000000
        have hm : 49 * (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inl (.inl t)) x)).length ≤
            441 * ptagArity t * B + 1029 := by
          have := Nat.mul_le_mul_left 49 hlen
          have e : 49 * (9 * ptagArity t * B + 21) = 441 * ptagArity t * B + 1029 := by ring
          omega
        omega
    | inr _ => simp [kemCcaQueryArity] at hok
  | inr u =>
    cases u
    let bs : Bytes := x
    have hb := bytes_encode_length bs
    have hx' : bs.length ≤ B := hx
    have hlen : (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inr ()) bs)).length ≤ 9 * B + 2 := by
      change (true :: BitCodec.encode bs).length ≤ _
      simp only [List.length_cons]; omega
    change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
      keyIndAnsCap).queryX (.inr ()) bs ≤ 441 * 1 * B + 9000000
    have hqx' : (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
        keyIndAnsCap).queryX (.inr ()) bs ≤
        49 * (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inr ()) bs)).length + 68 * keyIndAnsCap + w + 14306 := hqx
    omega

private theorem pqECNatHkdfPrf_queryX_le {w : ℕ} (hWin : RAMWordWindow w)
    (g : pqHkdfPrfIface.Tag) (B : ℕ) (x : (pqHkdfPrfIface.dom g).denote)
    (hx : ValBytesLe B (pqHkdfPrfIface.dom g) x) (hok : (hkdfPrfQueryArity g).2 = true) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatHkdfPrf w hw0 keyIndAnsCap).queryX g x ≤
      441 * (hkdfPrfQueryArity g).1 * B + 9000000 := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqHkdfPrfQuerySer hw0) keyIndAnsCap g x
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
        have hp := ptag_enc_len_le t B x hx
        have hlen : (BitCodec.encode (pqHkdfPrfAnsBridge.toQ (.inl (.inl t)) x)).length ≤
            9 * ptagArity t * B + 21 := by
          change (false :: BitCodec.encode (t.enc x)).length ≤ _
          simp only [List.length_cons]; omega
        change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0)
          keyIndAnsCap).queryX (.inl (.inl t)) x ≤ 441 * ptagArity t * B + 9000000
        have hm : 49 * (BitCodec.encode (pqHkdfPrfAnsBridge.toQ (.inl (.inl t)) x)).length ≤
            441 * ptagArity t * B + 1029 := by
          have := Nat.mul_le_mul_left 49 hlen
          have e : 49 * (9 * ptagArity t * B + 21) = 441 * ptagArity t * B + 1029 := by ring
          omega
        omega
    | inr _ => simp [hkdfPrfQueryArity] at hok
  | inr c =>
    have hbv : ∀ k : BitVec 256, (BitCodec.encode k).length = 256 := fun k => by
      change (List.ofFn fun (i : Fin 256) => k.getLsbD i.val).length = 256
      exact List.length_ofFn
    have hlen : (BitCodec.encode (pqHkdfPrfAnsBridge.toQ (.inr c) x)).length ≤ 1040 := by
      cases c with
      | false =>
          rcases (x : BitVec 256 × BitVec 256 × BitVec 256) with ⟨d1, d2, d3⟩
          have h0 := encode_nat_le_12 (k := 0) (by decide)
          have hq : pqHkdfPrfAnsBridge.toQ (.inr false) (d1, d2, d3) =
              .inr (.eval3 (Wire.bv256ToVec32 d1) (Wire.bv256ToVec32 d2) (Wire.bv256ToVec32 d3)) := rfl
          rw [hq]
          change (true :: (((BitCodec.encode (0 : ℕ) ++ BitCodec.encode (Wire.bv256ToVec32 d1)) ++
            BitCodec.encode (Wire.bv256ToVec32 d2)) ++ BitCodec.encode (Wire.bv256ToVec32 d3))).length ≤ 1040
          rw [List.length_cons, List.length_append, List.length_append, List.length_append,
            Wire.encode_bv256ToVec32, Wire.encode_bv256ToVec32, Wire.encode_bv256ToVec32,
            hbv, hbv, hbv]
          generalize (BitCodec.encode (0 : ℕ)).length = l0 at h0 ⊢
          omega
      | true =>
          rcases (x : BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256) with ⟨d1, d2, d3, d4⟩
          have h1 := encode_nat_le_12 (k := 1) (by decide)
          have hq : pqHkdfPrfAnsBridge.toQ (.inr true) (d1, d2, d3, d4) =
              .inr (.eval4 (Wire.bv256ToVec32 d1) (Wire.bv256ToVec32 d2)
                (Wire.bv256ToVec32 d3) (Wire.bv256ToVec32 d4)) := rfl
          rw [hq]
          change (true :: ((((BitCodec.encode (1 : ℕ) ++ BitCodec.encode (Wire.bv256ToVec32 d1)) ++
            BitCodec.encode (Wire.bv256ToVec32 d2)) ++ BitCodec.encode (Wire.bv256ToVec32 d3)) ++
            BitCodec.encode (Wire.bv256ToVec32 d4))).length ≤ 1040
          rw [List.length_cons, List.length_append, List.length_append, List.length_append,
            List.length_append, Wire.encode_bv256ToVec32, Wire.encode_bv256ToVec32,
            Wire.encode_bv256ToVec32, Wire.encode_bv256ToVec32,
            hbv, hbv, hbv, hbv]
          generalize (BitCodec.encode (1 : ℕ)).length = l1 at h1 ⊢
          omega
    change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0)
      keyIndAnsCap).queryX (.inr c) x ≤ 441 * 0 * B + 9000000
    omega

private theorem kemCcaNativeAns_valBytesLe {g : pqKemCcaIface.Tag}
    {x : (pqKemCcaIface.dom g).denote} {y : (pqKemCcaIface.cod g).denote}
    (hok : (kemCcaQueryArity g).2 = true)
    (h : hndlKemCcaNativeAns keyIndAnsCap g x y) :
    ValBytesLe 14563 (pqKemCcaIface.cod g) y := by
  have hb := kemCcaAnsByteBound_of_native h
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
      cases t with
      | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact hb
      | isCanonical | sigVerify _ => trivial
      | kemKeyGen => exact hb
      | kemEncaps => rcases y with _ | ⟨_, _⟩ <;> [trivial; exact hb]
      | kemDecaps => rcases y with _ | _ <;> [trivial; exact hb]
      | hkdfDerive96 _ => exact hb
    | inr _ => simp [kemCcaQueryArity] at hok
  | inr u =>
    cases u
    rcases y with _ | _ <;> [trivial; exact hb]

private theorem hkdfPrfNativeAns_valBytesLe {g : pqHkdfPrfIface.Tag}
    {x : (pqHkdfPrfIface.dom g).denote} {y : (pqHkdfPrfIface.cod g).denote}
    (hok : (hkdfPrfQueryArity g).2 = true)
    (h : hndlHkdfPrfNativeAns keyIndAnsCap g x y) :
    ValBytesLe 14563 (pqHkdfPrfIface.cod g) y := by
  have hb := hkdfPrfAnsByteBound_of_native h
  cases g with
  | inl g1 =>
    cases g1 with
    | inl t =>
      cases t with
      | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact hb
      | isCanonical | sigVerify _ => trivial
      | kemKeyGen => exact hb
      | kemEncaps => rcases y with _ | ⟨_, _⟩ <;> [trivial; exact hb]
      | kemDecaps => rcases y with _ | _ <;> [trivial; exact hb]
      | hkdfDerive96 _ => exact hb
    | inr _ => simp [hkdfPrfQueryArity] at hok
  | inr c =>
    cases c <;> exact hb

private theorem atomicSamp_valBytesLe {C : ChallengerOracle}
    (s : (pqAuthChalIface C).smp.Samp) (y : ((pqAuthChalIface C).smp.sTy s).denote) :
    ValBytesLe 0 ((pqAuthChalIface C).smp.sTy s) y := by
  cases s with
  | bool | index _ => trivial
  | base b => cases b <;> trivial

private theorem pqECNatKemCca_queryX_sigVerify_le {w : ℕ} (hWin : RAMWordWindow w)
    (m : ℕ+) (B1 B2 N : ℕ) (a b c : Bytes)
    (ha : a.length ≤ B1) (hb : b.length ≤ B2) (hc : (BitCodec.encode c).length ≤ N) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatKemCca w hw0 keyIndAnsCap).queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤
      441 * (B1 + B2) + 9000000 + 49 * N := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqKemCcaQuerySer hw0) keyIndAnsCap (.inl (.inl (.sigVerify m))) (a, (b, c))
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  have h6 := encode_nat_le_12 (k := 6) (by decide)
  have hae := bytes_encode_length a; have hbe := bytes_encode_length b
  have hlen : (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inl (.inl (.sigVerify m)))
      (a, (b, c)))).length ≤ 9 * B1 + 9 * B2 + 15 + N := by
    change (false :: (BitCodec.encode (6 : ℕ) ++ BitCodec.encode a ++
      BitCodec.encode b ++ BitCodec.encode c)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
    keyIndAnsCap).queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤ _
  omega

private theorem pqECNatHkdfPrf_queryX_sigVerify_le {w : ℕ} (hWin : RAMWordWindow w)
    (m : ℕ+) (B1 B2 N : ℕ) (a b c : Bytes)
    (ha : a.length ≤ B1) (hb : b.length ≤ B2) (hc : (BitCodec.encode c).length ≤ N) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatHkdfPrf w hw0 keyIndAnsCap).queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤
      441 * (B1 + B2) + 9000000 + 49 * N := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqHkdfPrfQuerySer hw0) keyIndAnsCap (.inl (.inl (.sigVerify m))) (a, (b, c))
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  have h6 := encode_nat_le_12 (k := 6) (by decide)
  have hae := bytes_encode_length a; have hbe := bytes_encode_length b
  have hlen : (BitCodec.encode (pqHkdfPrfAnsBridge.toQ (.inl (.inl (.sigVerify m)))
      (a, (b, c)))).length ≤ 9 * B1 + 9 * B2 + 15 + N := by
    change (false :: (BitCodec.encode (6 : ℕ) ++ BitCodec.encode a ++
      BitCodec.encode b ++ BitCodec.encode c)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0)
    keyIndAnsCap).queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤ _
  omega

private theorem pqECNatKemCca_queryX_hkdfSig_le {w : ℕ} (hWin : RAMWordWindow w)
    (m : ℕ+) (N : ℕ) (x : Bytes) (hx : (BitCodec.encode x).length ≤ N) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatKemCca w hw0 keyIndAnsCap).queryX (.inl (.inl (.hkdfDerive96 m))) x ≤
      9000000 + 49 * N := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqKemCcaQuerySer hw0) keyIndAnsCap (.inl (.inl (.hkdfDerive96 m))) x
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  have h10 := encode_nat_le_12 (k := 10) (by decide)
  have hlen : (BitCodec.encode (pqKemCcaAnsBridge.toQ (.inl (.inl (.hkdfDerive96 m)))
      x)).length ≤ 13 + N := by
    change (false :: (BitCodec.encode (10 : ℕ) ++ BitCodec.encode x)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
    keyIndAnsCap).queryX (.inl (.inl (.hkdfDerive96 m))) x ≤ _
  omega

private theorem pqECNatHkdfPrf_queryX_hkdfSig_le {w : ℕ} (hWin : RAMWordWindow w)
    (m : ℕ+) (N : ℕ) (x : Bytes) (hx : (BitCodec.encode x).length ≤ N) :
    let hw0 : 0 < w := by have := hWin.1; omega
    (pqECNatHkdfPrf w hw0 keyIndAnsCap).queryX (.inl (.inl (.hkdfDerive96 m))) x ≤
      9000000 + 49 * N := by
  intro hw0
  have hqx := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl
    (pqHkdfPrfQuerySer hw0) keyIndAnsCap (.inl (.inl (.hkdfDerive96 m))) x
  have hw192 : w ≤ 192 := hWin.2
  have hcap : keyIndAnsCap = 2 ^ 17 := rfl
  have h10 := encode_nat_le_12 (k := 10) (by decide)
  have hlen : (BitCodec.encode (pqHkdfPrfAnsBridge.toQ (.inl (.inl (.hkdfDerive96 m)))
      x)).length ≤ 13 + N := by
    change (false :: (BitCodec.encode (10 : ℕ) ++ BitCodec.encode x)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  change (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl (pqHkdfPrfQuerySer hw0)
    keyIndAnsCap).queryX (.inl (.inl (.hkdfDerive96 m))) x ≤ _
  omega

end QueryXBounds

/-! ## §3. Syntactic `XPoly` Decider & Soundness for `exprExtra` and `exactX` -/

section XPolyEngine

/-- Polynomial `c0 + c1 * M + c2 * M * M + cn * N` for `exprExtra` / `exactX` bounds. -/
private structure XPoly where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  cn : ℕ
  deriving DecidableEq

private def XPoly.eval (p : XPoly) (M N : ℕ) : ℕ :=
  p.c0 + p.c1 * M + p.c2 * M * M + p.cn * N

private def XPoly.zero : XPoly := ⟨0, 0, 0, 0⟩
private def XPoly.add (p q : XPoly) : XPoly := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.cn + q.cn⟩
private def XPoly.maxP (p q : XPoly) : XPoly :=
  ⟨max p.c0 q.c0, max p.c1 q.c1, max p.c2 q.c2, max p.cn q.cn⟩
private def XPoly.addC (k : ℕ) (p : XPoly) : XPoly := ⟨p.c0 + k, p.c1, p.c2, p.cn⟩
private def XPoly.mulM (p : XPoly) : XPoly := ⟨0, p.c0, p.c1, 0⟩
private def XPoly.leP (p q : XPoly) : Bool :=
  decide (p.c0 ≤ q.c0) && decide (p.c1 ≤ q.c1) && decide (p.c2 ≤ q.c2) && decide (p.cn ≤ q.cn)

private theorem XPoly.eval_zero (M N : ℕ) : XPoly.zero.eval M N = 0 := by
  simp [XPoly.eval, XPoly.zero]

private theorem XPoly.eval_add (p q : XPoly) (M N : ℕ) :
    (p.add q).eval M N = p.eval M N + q.eval M N := by
  simp only [XPoly.eval, XPoly.add]; ring

private theorem XPoly.eval_addC (k : ℕ) (p : XPoly) (M N : ℕ) :
    (p.addC k).eval M N = p.eval M N + k := by
  simp only [XPoly.eval, XPoly.addC]; ring

private theorem XPoly.eval_maxP_left (p q : XPoly) (M N : ℕ) :
    p.eval M N ≤ (p.maxP q).eval M N := by
  simp only [XPoly.eval, XPoly.maxP]
  have h0 : p.c0 ≤ max p.c0 q.c0 := le_max_left _ _
  have h1 : p.c1 * M ≤ max p.c1 q.c1 * M := Nat.mul_le_mul_right M (le_max_left _ _)
  have h2 : p.c2 * M * M ≤ max p.c2 q.c2 * M * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_right M (le_max_left _ _))
  have hn : p.cn * N ≤ max p.cn q.cn * N := Nat.mul_le_mul_right N (le_max_left _ _)
  omega

private theorem XPoly.eval_maxP_right (p q : XPoly) (M N : ℕ) :
    q.eval M N ≤ (p.maxP q).eval M N := by
  simp only [XPoly.eval, XPoly.maxP]
  have h0 : q.c0 ≤ max p.c0 q.c0 := le_max_right _ _
  have h1 : q.c1 * M ≤ max p.c1 q.c1 * M := Nat.mul_le_mul_right M (le_max_right _ _)
  have h2 : q.c2 * M * M ≤ max p.c2 q.c2 * M * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_right M (le_max_right _ _))
  have hn : q.cn * N ≤ max p.cn q.cn * N := Nat.mul_le_mul_right N (le_max_right _ _)
  omega

private theorem XPoly.eval_mulM (p : XPoly) (hp2 : p.c2 = 0) (hpn : p.cn = 0) (M N : ℕ) :
    M * p.eval M N = p.mulM.eval M N := by
  simp only [XPoly.eval, XPoly.mulM, hp2, hpn]; ring

private theorem XPoly.eval_le_of_leP {p q : XPoly} (h : p.leP q = true) (M N : ℕ) :
    p.eval M N ≤ q.eval M N := by
  simp only [XPoly.leP, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [XPoly.eval]
  have h1 : p.c1 * M ≤ q.c1 * M := Nat.mul_le_mul_right M h.1.1.2
  have h2 : p.c2 * M * M ≤ q.c2 * M * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_right M h.1.2)
  have hn : p.cn * N ≤ q.cn * N := Nat.mul_le_mul_right N h.2
  omega

private theorem nat_sSup_le {S : Set ℕ} {B : ℕ} (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

private theorem list_sum_map_le {α : Type} {C : ℕ} (f : α → ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ C) → (l.map f).sum ≤ l.length * C
  | [], _ => by simp
  | a :: t, h => by
      have ha : f a ≤ C := h a List.mem_cons_self
      have ht := list_sum_map_le f t (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem loopX_le_mul {α : Type} {K M C : ℕ} {xs : List α} {f : α → ℕ}
    (hKM : K ≤ M) (hf : ∀ x ∈ xs, f x ≤ C) :
    loopX K xs f ≤ M * C := by
  unfold loopX
  have hsum := list_sum_map_le f (xs.take K) (fun x hx => hf x (List.mem_of_mem_take hx))
  have hlen : (xs.take K).length ≤ M := Nat.le_trans (List.length_take_le K xs) hKM
  exact hsum.trans (Nat.mul_le_mul_right C hlen)

private theorem foldrX_sound {α β : Type} {P : β → Prop} {C : ℕ}
    (f : α → β → β) (g : α → β → ℕ) :
    ∀ (xs : List α) (z : β),
      P z → (∀ x ∈ xs, ∀ acc, P acc → P (f x acc) ∧ g x acc ≤ C) →
      P (xs.foldr f z) ∧ foldrX f g xs z ≤ xs.length * C
  | [], z, hz, _ => ⟨hz, by simp [foldrX]⟩
  | x :: xs, z, hz, hstep => by
      obtain ⟨hPxs, hXxs⟩ := foldrX_sound f g xs z hz
        (fun a ha acc hacc => hstep a (List.mem_cons_of_mem _ ha) acc hacc)
      obtain ⟨hPx, hGx⟩ := hstep x List.mem_cons_self (xs.foldr f z) hPxs
      refine ⟨hPx, ?_⟩
      simp only [foldrX, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Syntactic polynomial + output-shape + validity checker for `Expr`. -/
private def exprXPoly : List BShape → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → XPoly × BShape × Bool
  | envS, _, _, .var v => (.zero, envS.getD (varIdx v) .any, true)
  | _, _, _, .unit => (.zero, .flat 0, true)
  | _, _, _, .bool _ => (.zero, .flat 0, true)
  | _, _, _, .nat _ => (.zero, .flat 0, true)
  | envS, _, _, .add a b | envS, _, _, .sub a b | envS, _, _, .lt a b
  | envS, _, _, .eqN a b | envS, _, _, .and a b =>
      let (pa, _, oka) := exprXPoly envS a
      let (pb, _, okb) := exprXPoly envS b
      (pa.add pb, .flat 0, oka && okb)
  | envS, _, _, .mulK _ a | envS, _, _, .divK _ a | envS, _, _, .modK _ a
  | envS, _, _, .not a | envS, _, _, .len a =>
      let (pa, _, oka) := exprXPoly envS a
      (pa, .flat 0, oka)
  | envS, _, _, .ite c a b =>
      let (pc, _, okc) := exprXPoly envS c
      let (pa, ba, oka) := exprXPoly envS a
      let (pb, bb, okb) := exprXPoly envS b
      (pc.add (pa.maxP pb), ba.join bb, okc && oka && okb)
  | envS, _, _, .pair a b =>
      let (pa, ba, oka) := exprXPoly envS a
      let (pb, bb, okb) := exprXPoly envS b
      (pa.add pb, ba.mkPair bb, oka && okb)
  | envS, _, _, .fst a =>
      let (pa, ba, oka) := exprXPoly envS a
      (pa, ba.fst, oka)
  | envS, _, _, .snd a =>
      let (pa, ba, oka) := exprXPoly envS a
      (pa, ba.snd, oka)
  | envS, _, _, .inl a | envS, _, _, .inr a | envS, _, _, .some a =>
      let (pa, ba, oka) := exprXPoly envS a
      (pa, ba.flatten, oka)
  | envS, _, _, .tconst a =>
      let (pa, _, oka) := exprXPoly envS a
      (pa, .flat 0, oka)
  | _, _, _, .none | _, _, _, .nil => (.zero, .flat 0, true)
  | envS, _, _, .caseOpt e n s =>
      let (pe, be, oke) := exprXPoly envS e
      let (pn, bn, okn) := exprXPoly envS n
      let (ps, bs, oks) := exprXPoly (be.flatten :: envS) s
      (pe.add (pn.maxP ps), bn.join bs, oke && okn && oks)
  | envS, _, _, .caseSum e l r =>
      let (pe, be, oke) := exprXPoly envS e
      let (pl, bl, okl) := exprXPoly (be.flatten :: envS) l
      let (pr, br, okr) := exprXPoly (be.flatten :: envS) r
      (pe.add (pl.maxP pr), bl.join br, oke && okl && okr)
  | envS, _, _, .letE x b =>
      let (px, bx, okx) := exprXPoly envS x
      let (pb, bb, okb) := exprXPoly (bx :: envS) b
      (px.add pb, bb, okx && okb)
  | envS, _, _, .op o a =>
      let (pa, ba, oka) := exprXPoly envS a
      let (ox, bo, oko) := opXSpecShape o ba
      (pa.addC ox, bo, oka && oko)
  | envS, _, _, .cons x l =>
      let (px, bx, okx) := exprXPoly envS x
      let (pl, bl, okl) := exprXPoly envS l
      (px.add pl, bx.flatten.join bl.flatten, okx && okl)
  | envS, _, _, .take n l =>
      let (pn, _, okn) := exprXPoly envS n
      let (pl, bl, okl) := exprXPoly envS l
      (pn.add pl, bl.flatten, okn && okl)
  | envS, _, _, .appendL _ a b =>
      let (pa, ba, oka) := exprXPoly envS a
      let (pb, bb, okb) := exprXPoly envS b
      (pa.add pb, ba.flatten.join bb.flatten, oka && okb)
  | envS, _, _, .findB _ l q =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pq, _, okq) := exprXPoly (bl.flatten :: envS) q
      (pl.add pq.mulM, bl.flatten, okl && okq && decide (pq.c2 == 0) && decide (pq.cn == 0))
  | envS, _, _, .anyB _ l q =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pq, _, okq) := exprXPoly (bl.flatten :: envS) q
      (pl.add pq.mulM, .flat 0, okl && okq && decide (pq.c2 == 0) && decide (pq.cn == 0))
  | envS, _, _, .mapB _ l f =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pf, bf, okf) := exprXPoly (bl.flatten :: envS) f
      (pl.add pf.mulM, bf.flatten, okl && okf && decide (pf.c2 == 0) && decide (pf.cn == 0))
  | envS, _, _, .foldrB _ l z f =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pz, bz, okz) := exprXPoly envS z
      let bInv := match bz.flatten, bl.flatten with
        | .flat Bz, .flat Bl => BShape.flat (max Bz (max Bl 14563))
        | _, _ => .any
      let (pf, bf, okf) := exprXPoly (bl.flatten :: bInv :: envS) f
      ((pl.add pz).add pf.mulM, bInv,
        okl && okz && okf && bf.le bInv && decide (pf.c2 == 0) && decide (pf.cn == 0))
  | _, _, _, .tget _ _ | _, _, _, .tset _ _ _ => (.zero, .any, false)

private theorem exprXPoly_sound {w : ℕ} (hw : 64 ≤ w) (M N : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (envS : List BShape) (ρ : Env Γ),
      EnvShapeLe N envS ρ → exprLoopLe M e → (exprXPoly envS e).2.2 = true →
      exprExtra (pqEMF w) e ρ ≤ (exprXPoly envS e).1.eval M N ∧
      (exprXPoly envS e).2.1.val N t (e.eval ρ)
  | _, _, .var v, envS, ρ, hρ, _, _ => by
      simpa [exprXPoly, exprExtra, XPoly.eval_zero, Expr.eval] using envShapeLe_get v hρ
  | _, _, .unit, _, _, _, _, _ | _, _, .bool _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _ => by
      simp [exprXPoly, exprExtra, XPoly.eval_zero, Expr.eval, BShape.val, ValBytesLe]
  | _, _, .nil, _, _, _, _, _ => by
      simp [exprXPoly, exprExtra, XPoly.eval_zero, Expr.eval, BShape.val, ValBytesLe]
  | _, _, .add a b, envS, ρ, hρ, hL, hok | _, _, .sub a b, envS, ρ, hρ, hL, hok
  | _, _, .lt a b, envS, ρ, hρ, hL, hok | _, _, .eqN a b, envS, ρ, hρ, hL, hok
  | _, _, .and a b, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, _⟩ := exprXPoly_sound hw M N a envS ρ hρ hL.1 hok.1
      obtain ⟨hXb, _⟩ := exprXPoly_sound hw M N b envS ρ hρ hL.2 hok.2
      simp only [exprExtra, XPoly.eval_add, BShape.val, ValBytesLe]
      exact ⟨Nat.add_le_add hXa hXb, trivial⟩
  | _, _, .mulK _ a, envS, ρ, hρ, hL, hok | _, _, .divK _ a, envS, ρ, hρ, hL, hok
  | _, _, .modK _ a, envS, ρ, hρ, hL, hok | _, _, .not a, envS, ρ, hρ, hL, hok
  | _, _, .len a, envS, ρ, hρ, hL, hok | _, _, .tconst a, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, _⟩ := exprXPoly_sound hw M N a envS ρ hρ hL hok
      exact ⟨hXa, trivial⟩
  | _, _, .ite c a b, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXc, _⟩ := exprXPoly_sound hw M N c envS ρ hρ hL.1 hok.1.1
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL.2.1 hok.1.2
      obtain ⟨hXb, hVb⟩ := exprXPoly_sound hw M N b envS ρ hρ hL.2.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      refine ⟨Nat.add_le_add hXc (max_le (hXa.trans (XPoly.eval_maxP_left _ _ M N))
        (hXb.trans (XPoly.eval_maxP_right _ _ M N))), ?_⟩
      cases c.eval ρ
      · exact BShape.val_join_right hVb
      · exact BShape.val_join_left hVa
  | _, _, .pair a b, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL.1 hok.1
      obtain ⟨hXb, hVb⟩ := exprXPoly_sound hw M N b envS ρ hρ hL.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add hXa hXb, BShape.val_mkPair hVa hVb⟩
  | _, _, .fst a, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL hok
      exact ⟨hXa, BShape.val_fst hVa⟩
  | _, _, .snd a, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL hok
      exact ⟨hXa, BShape.val_snd hVa⟩
  | _, _, .inl a, envS, ρ, hρ, hL, hok | _, _, .inr a, envS, ρ, hρ, hL, hok
  | _, _, .some a, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL hok
      have hfl := BShape.val_flatten hVa
      refine ⟨hXa, ?_⟩
      rcases BShape.flatten_eq_any_or_flat (exprXPoly envS a).2.1 with hf | ⟨B, hf⟩
      · rw [hf]; trivial
      · rw [hf] at hfl ⊢; exact hfl
  | _, _, .caseOpt e n s, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      obtain ⟨hXn, hVn⟩ := exprXPoly_sound hw M N n envS ρ hρ hL.2.1 hok.1.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      cases he : e.eval ρ with
      | none =>
          exact ⟨Nat.add_le_add hXe (hXn.trans (XPoly.eval_maxP_left _ _ M N)),
            BShape.val_join_left hVn⟩
      | some v =>
          rw [he] at hVe
          obtain ⟨hXs, hVs⟩ := exprXPoly_sound hw M N s ((exprXPoly envS e).2.1.flatten :: envS)
            (.cons v ρ) ⟨BShape.val_opt_some hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨Nat.add_le_add hXe (hXs.trans (XPoly.eval_maxP_right _ _ M N)),
            BShape.val_join_right hVs⟩
  | _, _, .caseSum e l r, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      cases he : e.eval ρ with
      | inl a =>
          rw [he] at hVe
          obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l ((exprXPoly envS e).2.1.flatten :: envS)
            (.cons a ρ) ⟨BShape.val_sum_inl hVe, hρ⟩ hL.2.1 hok.1.2
          exact ⟨Nat.add_le_add hXe (hXl.trans (XPoly.eval_maxP_left _ _ M N)),
            BShape.val_join_left hVl⟩
      | inr b =>
          rw [he] at hVe
          obtain ⟨hXr, hVr⟩ := exprXPoly_sound hw M N r ((exprXPoly envS e).2.1.flatten :: envS)
            (.cons b ρ) ⟨BShape.val_sum_inr hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨Nat.add_le_add hXe (hXr.trans (XPoly.eval_maxP_right _ _ M N)),
            BShape.val_join_right hVr⟩
  | _, _, .letE x b, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXx, hVx⟩ := exprXPoly_sound hw M N x envS ρ hρ hL.1 hok.1
      obtain ⟨hXb, hVb⟩ := exprXPoly_sound hw M N b ((exprXPoly envS x).2.1 :: envS)
        (.cons (x.eval ρ) ρ) ⟨hVx, hρ⟩ hL.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add hXx hXb, hVb⟩
  | _, _, .op o a, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL hok.1
      obtain ⟨hXo, hVo⟩ := opXSpecShape_sound hw o (exprXPoly envS a).2.1 (a.eval ρ) hVa hok.2
      simp only [exprExtra, XPoly.eval_addC, Expr.eval]
      exact ⟨Nat.add_le_add hXa hXo, hVo⟩
  | _, _, .cons x l, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXx, hVx⟩ := exprXPoly_sound hw M N x envS ρ hρ hL.1 hok.1
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add hXx hXl, BShape.val_cons hVx hVl⟩
  | _, _, .take n l, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXn, _⟩ := exprXPoly_sound hw M N n envS ρ hρ hL.1 hok.1
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add hXn hXl, BShape.val_take hVl⟩
  | _, _, .appendL _ a b, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := exprXPoly_sound hw M N a envS ρ hρ hL.2.1 hok.1
      obtain ⟨hXb, hVb⟩ := exprXPoly_sound hw M N b envS ρ hρ hL.2.2 hok.2
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add hXa hXb, BShape.val_take_direct (BShape.val_append hVa hVb)⟩
  | _, _, .findB K l q, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2.1 hok.1.1.1
      have hLoop : loopX K (l.eval ρ) (fun x => exprExtra (pqEMF w) q (.cons x ρ)) ≤
          (exprXPoly ((exprXPoly envS l).2.1.flatten :: envS) q).1.mulM.eval M N := by
        rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
        exact loopX_le_mul hL.1 fun x hx =>
          (exprXPoly_sound hw M N q ((exprXPoly envS l).2.1.flatten :: envS) (.cons x ρ)
            ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2).1
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      refine ⟨Nat.add_le_add hXl hLoop, ?_⟩
      cases hf : ((l.eval ρ).take K).find? (fun x => q.eval (.cons x ρ)) with
      | none =>
          rcases BShape.flatten_eq_any_or_flat (exprXPoly envS l).2.1 with hfl | ⟨Bl, hfl⟩
          · rw [hfl]; trivial
          · rw [hfl]; trivial
      | some x =>
          have hxm := BShape.val_list_mem hVl (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
          rcases BShape.flatten_eq_any_or_flat (exprXPoly envS l).2.1 with hfl | ⟨Bl, hfl⟩
          · rw [hfl]; trivial
          · rw [hfl] at hxm ⊢; exact hxm
  | _, _, .anyB K l q, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2.1 hok.1.1.1
      have hLoop : loopX K (l.eval ρ) (fun x => exprExtra (pqEMF w) q (.cons x ρ)) ≤
          (exprXPoly ((exprXPoly envS l).2.1.flatten :: envS) q).1.mulM.eval M N := by
        rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
        exact loopX_le_mul hL.1 fun x hx =>
          (exprXPoly_sound hw M N q ((exprXPoly envS l).2.1.flatten :: envS) (.cons x ρ)
            ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2).1
      simp only [exprExtra, XPoly.eval_add, BShape.val, ValBytesLe]
      exact ⟨Nat.add_le_add hXl hLoop, trivial⟩
  | _, _, .mapB K l f, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2.1 hok.1.1.1
      have hLoop : loopX K (l.eval ρ) (fun x => exprExtra (pqEMF w) f (.cons x ρ)) ≤
          (exprXPoly ((exprXPoly envS l).2.1.flatten :: envS) f).1.mulM.eval M N := by
        rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
        exact loopX_le_mul hL.1 fun x hx =>
          (exprXPoly_sound hw M N f ((exprXPoly envS l).2.1.flatten :: envS) (.cons x ρ)
            ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2).1
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      refine ⟨Nat.add_le_add hXl hLoop, BShape.val_map fun x hx => ?_⟩
      exact (exprXPoly_sound hw M N f ((exprXPoly envS l).2.1.flatten :: envS) (.cons x ρ)
        ⟨BShape.val_list_mem hVl (List.mem_of_mem_take hx), hρ⟩ hL.2.2 hok.1.1.2).2
  | _, _, .foldrB K l z f, envS, ρ, hρ, hL, hok => by
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := exprXPoly_sound hw M N l envS ρ hρ hL.2.1 hok.1.1.1.1.1
      obtain ⟨hXz, hVz⟩ := exprXPoly_sound hw M N z envS ρ hρ hL.2.2.1 hok.1.1.1.1.2
      set bInv := match (exprXPoly envS z).2.1.flatten, (exprXPoly envS l).2.1.flatten with
        | .flat Bz, .flat Bl => BShape.flat (max Bz (max Bl 14563))
        | _, _ => .any
      have hVzInv : bInv.val N _ (z.eval ρ) := by
        have hzf := BShape.val_flatten hVz
        dsimp only [bInv]
        rcases BShape.flatten_eq_any_or_flat (exprXPoly envS z).2.1 with hfz | ⟨Bz, hfz⟩ <;>
          rcases BShape.flatten_eq_any_or_flat (exprXPoly envS l).2.1 with hfl | ⟨Bl, hfl⟩ <;>
          simp only [hfz, hfl, BShape.val] at hzf ⊢
        exact ValBytesLe.mono (le_max_left _ _) hzf
      have hStep : ∀ x ∈ (l.eval ρ).take K, ∀ acc, bInv.val N _ acc →
          bInv.val N _ (f.eval (.cons x (.cons acc ρ))) ∧
          exprExtra (pqEMF w) f (.cons x (.cons acc ρ)) ≤
            (exprXPoly ((exprXPoly envS l).2.1.flatten :: bInv :: envS) f).1.eval M N := by
        intro x hx acc hacc
        obtain ⟨hXf, hVf⟩ := exprXPoly_sound hw M N f
          ((exprXPoly envS l).2.1.flatten :: bInv :: envS) (.cons x (.cons acc ρ))
          ⟨BShape.val_list_mem hVl (List.mem_of_mem_take hx), hacc, hρ⟩ hL.2.2.2 hok.1.1.1.2
        exact ⟨BShape.val_of_le hok.1.1.2 hVf, hXf⟩
      obtain ⟨hPf, hXf⟩ := foldrX_sound (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprExtra (pqEMF w) f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ) hVzInv hStep
      have hlen : ((l.eval ρ).take K).length ≤ M := Nat.le_trans (List.length_take_le K _) hL.1
      have hMul : foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => exprExtra (pqEMF w) f (.cons x (.cons acc ρ)))
          ((l.eval ρ).take K) (z.eval ρ) ≤
          (exprXPoly ((exprXPoly envS l).2.1.flatten :: bInv :: envS) f).1.mulM.eval M N := by
        rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
        exact hXf.trans (Nat.mul_le_mul_right _ hlen)
      simp only [exprExtra, XPoly.eval_add, Expr.eval]
      exact ⟨Nat.add_le_add (Nat.add_le_add hXl hXz) hMul, hPf⟩
  | _, _, .tget _ _, _, _, _, _, hok | _, _, .tset _ _ _, _, _, _, _, hok => by
      simp [exprXPoly] at hok

/-- Abstract `queryX` + answer-bound context for polymorphic `compXPoly_sound`. -/
private structure QueryXCtx {C : ChallengerOracle} {w : ℕ} (hw0 : 0 < w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    (EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0)))
    (A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))) : Prop where
  sampX : ∀ s x, EC.sampX s x = 6
  queryFlat : ∀ g B x, ValBytesLe B ((pqAuthChalIface C).dom g) x →
    (qArity g).2 = true → EC.queryX g x ≤ 441 * (qArity g).1 * B + 9000000
  querySig : ∀ m B1 B2 N (a b c : Bytes), a.length ≤ B1 → b.length ≤ B2 →
    (BitCodec.encode c).length ≤ N →
    EC.queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤ 441 * (B1 + B2) + 9000000 + 49 * N
  queryHkdf : ∀ m N (x : Bytes), (BitCodec.encode x).length ≤ N →
    EC.queryX (.inl (.inl (.hkdfDerive96 m))) x ≤ 9000000 + 49 * N
  ansVal : ∀ g x y, (qArity g).2 = true → A g x y →
    ValBytesLe 14563 ((pqAuthChalIface C).cod g) y
  aritySig : ∀ m, (qArity (.inl (.inl (.sigVerify m)))).2 = true
  arityHkdf : ∀ m, (qArity (.inl (.inl (.hkdfDerive96 m)))).2 = true

private theorem queryXCtx_kemCca {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    QueryXCtx hw0 kemCcaQueryArity (pqECNatKemCca w hw0 keyIndAnsCap)
      (hndlKemCcaNativeAns keyIndAnsCap) where
  sampX s x := by
    unfold pqECNatKemCca
    exact pqECNatReSamp_sampX w _ (pqBaseSampFn w _) rfl (pqKemCcaQuerySer _) keyIndAnsCap s x
  queryFlat g B x hx hok := pqECNatKemCca_queryX_le hWin g B x hx hok
  querySig m B1 B2 N a b c ha hb hc := pqECNatKemCca_queryX_sigVerify_le hWin m B1 B2 N a b c ha hb hc
  queryHkdf m N x hx := pqECNatKemCca_queryX_hkdfSig_le hWin m N x hx
  ansVal _ _ _ hok h := kemCcaNativeAns_valBytesLe hok h
  aritySig _ := rfl
  arityHkdf _ := rfl

private theorem queryXCtx_hkdfPrf {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    QueryXCtx hw0 hkdfPrfQueryArity (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (hndlHkdfPrfNativeAns keyIndAnsCap) where
  sampX s x := by
    unfold pqECNatHkdfPrf
    exact pqECNatReSamp_sampX w _ (pqBaseSampFn w _) rfl (pqHkdfPrfQuerySer _) keyIndAnsCap s x
  queryFlat g B x hx hok := pqECNatHkdfPrf_queryX_le hWin g B x hx hok
  querySig m B1 B2 N a b c ha hb hc := pqECNatHkdfPrf_queryX_sigVerify_le hWin m B1 B2 N a b c ha hb hc
  queryHkdf m N x hx := pqECNatHkdfPrf_queryX_hkdfSig_le hWin m N x hx
  ansVal _ _ _ hok h := hkdfPrfNativeAns_valBytesLe hok h
  aritySig _ := rfl
  arityHkdf _ := rfl

/-- Query-cost polynomial + validity for a single `.query g e` given the argument's `BShape`. -/
private def queryXPolySpec {C : ChallengerOracle}
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool) (g : (pqAuthChalIface C).Tag)
    (be : BShape) : XPoly × Bool :=
  match be.flatten with
  | .flat B =>
      let (ar, okg) := qArity g
      (⟨441 * ar * B + 9000000, 0, 0, 0⟩, okg)
  | _ =>
      match g with
      | .inl (.inl (.sigVerify _)) =>
          match be with
          | .pair (.flat B1) (.pair (.flat B2) .sig) =>
              (⟨441 * (B1 + B2) + 9000000, 0, 0, 49⟩, true)
          | _ => (.zero, false)
      | .inl (.inl (.hkdfDerive96 _)) =>
          match be with
          | .sig => (⟨9000000, 0, 0, 49⟩, true)
          | _ => (.zero, false)
      | _ => (.zero, false)

private theorem queryXPolySpec_sound {C : ChallengerOracle} {w : ℕ} (hw0 : 0 < w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    (ctx : QueryXCtx hw0 qArity EC A) (M N : ℕ)
    (g : (pqAuthChalIface C).Tag) (be : BShape)
    (x : Ty.denote ((pqAuthChalIface C).dom g))
    (hx : be.val N ((pqAuthChalIface C).dom g) x)
    (hok : (queryXPolySpec qArity g be).2 = true) :
    EC.queryX g x ≤ (queryXPolySpec qArity g be).1.eval M N ∧
    (qArity g).2 = true := by
  dsimp only [queryXPolySpec] at hok ⊢
  rcases BShape.flatten_eq_any_or_flat be with hfl | ⟨B, hfl⟩
  · simp only [hfl] at hok ⊢
    cases g with
    | inr r => simp at hok
    | inl l =>
        cases l with
        | inr r => simp at hok
        | inl p =>
            cases p with
            | sigVerify m =>
                cases be with
                | pair b1 b23 =>
                    cases b1 with
                    | flat B1 =>
                        cases b23 with
                        | pair b2 b3 =>
                            cases b2 with
                            | flat B2 =>
                                cases b3 with
                                | sig =>
                                    rcases x with ⟨a, ⟨b, c⟩⟩
                                    simp only [XPoly.eval, Nat.zero_mul, Nat.add_zero]
                                    exact ⟨ctx.querySig m B1 B2 N a b c hx.1 hx.2.1 hx.2.2,
                                      ctx.aritySig m⟩
                                | _ => simp at hok
                            | _ => simp at hok
                        | _ => simp at hok
                    | _ => simp at hok
                | _ => simp at hok
            | hkdfDerive96 m =>
                cases be with
                | sig =>
                    simp only [XPoly.eval, Nat.zero_mul, Nat.add_zero]
                    exact ⟨ctx.queryHkdf m N x hx, ctx.arityHkdf m⟩
                | _ => simp at hok
            | _ => simp at hok
  · simp only [hfl] at hok ⊢
    have hx' := BShape.val_flatten hx
    rw [hfl] at hx'
    simp only [XPoly.eval, Nat.zero_mul, Nat.add_zero]
    exact ⟨ctx.queryFlat g B x hx' hok, hok⟩

/-- Syntactic polynomial + output-shape + validity checker for `Comp`. -/
private def compXPoly {C : ChallengerOracle} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool) :
    List BShape → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → XPoly × BShape × Bool
  | envS, _, _, .ret e => exprXPoly envS e
  | envS, _, _, .bind c k =>
      let (pc, bc, okc) := compXPoly qArity envS c
      let (pk, bk, okk) := compXPoly qArity (bc :: envS) k
      (pc.add pk, bk, okc && okk)
  | envS, _, _, .ite b c d =>
      let (pb, _, okb) := exprXPoly envS b
      let (pc, bc, okc) := compXPoly qArity envS c
      let (pd, bd, okd) := compXPoly qArity envS d
      (pb.add (pc.maxP pd), bc.join bd, okb && okc && okd)
  | envS, _, _, .caseOpt e n s =>
      let (pe, be, oke) := exprXPoly envS e
      let (pn, bn, okn) := compXPoly qArity envS n
      let (ps, bs, oks) := compXPoly qArity (be.flatten :: envS) s
      (pe.add (pn.maxP ps), bn.join bs, oke && okn && oks)
  | envS, _, _, .caseSum e l r =>
      let (pe, be, oke) := exprXPoly envS e
      let (pl, bl, okl) := compXPoly qArity (be.flatten :: envS) l
      let (pr, br, okr) := compXPoly qArity (be.flatten :: envS) r
      (pe.add (pl.maxP pr), bl.join br, oke && okl && okr)
  | envS, _, _, .sample _ e =>
      let (pe, _, oke) := exprXPoly envS e
      (pe.addC 6, .flat 0, oke)
  | envS, _, _, .query g e =>
      let (pe, be, oke) := exprXPoly envS e
      let (pq, okq) := queryXPolySpec qArity g be
      (pe.add pq, .flat 14563, oke && okq)
  | envS, _, _, .iter _ e body =>
      let (pe, be, oke) := exprXPoly envS e
      let bInv := match be.flatten with
        | .flat B => BShape.flat (max B 14563)
        | _ => .any
      let (pb, bb, okb) := compXPoly qArity (bInv :: envS) body
      (pe.add pb.mulM, bInv,
        oke && okb && bb.le bInv && decide (pb.c2 == 0) && decide (pb.cn == 0))
  | _, _, _, .findM _ _ _ | _, _, _, .anyM _ _ _ | _, _, _, .mapM _ _ _
  | _, _, _, .consumeFirstM _ _ _ _ | _, _, _, .foldM _ _ _ _ =>
      (.zero, .any, false)

private theorem compXPoly_sound {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A) (M N : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (envS : List BShape) (ρ : Env Γ),
      EnvShapeLe N envS ρ → compLoopLe M cm → (compXPoly qArity envS cm).2.2 = true →
      exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) cm) ρ ≤
        (compXPoly qArity envS cm).1.eval M N ∧
      ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))) A
          (wireEval (reSampC (pqBaseSampFn w (by omega)) cm) ρ),
        (compXPoly qArity envS cm).2.1.val N t v
  | _, _, .ret e, envS, ρ, hρ, hL, hok => by
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL hok
      refine ⟨hXe, fun v hv => ?_⟩
      have heq := mem_gsupp_pure hv
      subst heq; exact hVe
  | _, _, .bind c k, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXc, hVc⟩ := compXPoly_sound hw qArity ctx M N c envS ρ hρ hL.1 hok.1
      have hSup : sSup ((fun x => exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) k) (.cons x ρ)) ''
          gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))) A
            (wireEval (reSampC (pqBaseSampFn w (by omega)) c) ρ)) ≤
          (compXPoly qArity ((compXPoly qArity envS c).2.1 :: envS) k).1.eval M N := by
        refine nat_sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (compXPoly_sound hw qArity ctx M N k ((compXPoly qArity envS c).2.1 :: envS)
          (.cons x ρ) ⟨hVc x hx, hρ⟩ hL.2 hok.2).1
      simp only [reSampC, exactX, XPoly.eval_add]
      refine ⟨Nat.add_le_add hXc hSup, fun v hv => ?_⟩
      obtain ⟨x, hx, hvk⟩ := mem_gsupp_bind hv
      exact (compXPoly_sound hw qArity ctx M N k ((compXPoly qArity envS c).2.1 :: envS)
        (.cons x ρ) ⟨hVc x hx, hρ⟩ hL.2 hok.2).2 v hvk
  | _, _, .ite b c d, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXb, _⟩ := exprXPoly_sound hw M N b envS ρ hρ hL.1 hok.1.1
      simp only [reSampC, exactX, wireEval, XPoly.eval_add]
      cases hb : b.eval ρ with
      | true =>
          obtain ⟨hXc, hVc⟩ := compXPoly_sound hw qArity ctx M N c envS ρ hρ hL.2.1 hok.1.2
          simp only [↓reduceIte]
          exact ⟨Nat.add_le_add hXb (hXc.trans (XPoly.eval_maxP_left _ _ M N)),
            fun v hv => BShape.val_join_left (hVc v hv)⟩
      | false =>
          obtain ⟨hXd, hVd⟩ := compXPoly_sound hw qArity ctx M N d envS ρ hρ hL.2.2 hok.2
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.add_le_add hXb (hXd.trans (XPoly.eval_maxP_right _ _ M N)),
            fun v hv => BShape.val_join_right (hVd v hv)⟩
  | _, _, .caseOpt e n s, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      simp only [reSampC, exactX, wireEval, XPoly.eval_add]
      cases he : e.eval ρ with
      | none =>
          obtain ⟨hXn, hVn⟩ := compXPoly_sound hw qArity ctx M N n envS ρ hρ hL.2.1 hok.1.2
          exact ⟨Nat.add_le_add hXe (hXn.trans (XPoly.eval_maxP_left _ _ M N)),
            fun v hv => BShape.val_join_left (hVn v hv)⟩
      | some x =>
          rw [he] at hVe
          obtain ⟨hXs, hVs⟩ := compXPoly_sound hw qArity ctx M N s
            ((exprXPoly envS e).2.1.flatten :: envS) (.cons x ρ)
            ⟨BShape.val_opt_some hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨Nat.add_le_add hXe (hXs.trans (XPoly.eval_maxP_right _ _ M N)),
            fun v hv => BShape.val_join_right (hVs v hv)⟩
  | _, _, .caseSum e l r, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      simp only [reSampC, exactX, wireEval, XPoly.eval_add]
      cases he : e.eval ρ with
      | inl x =>
          rw [he] at hVe
          obtain ⟨hXl, hVl⟩ := compXPoly_sound hw qArity ctx M N l
            ((exprXPoly envS e).2.1.flatten :: envS) (.cons x ρ)
            ⟨BShape.val_sum_inl hVe, hρ⟩ hL.2.1 hok.1.2
          exact ⟨Nat.add_le_add hXe (hXl.trans (XPoly.eval_maxP_left _ _ M N)),
            fun v hv => BShape.val_join_left (hVl v hv)⟩
      | inr y =>
          rw [he] at hVe
          obtain ⟨hXr, hVr⟩ := compXPoly_sound hw qArity ctx M N r
            ((exprXPoly envS e).2.1.flatten :: envS) (.cons y ρ)
            ⟨BShape.val_sum_inr hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨Nat.add_le_add hXe (hXr.trans (XPoly.eval_maxP_right _ _ M N)),
            fun v hv => BShape.val_join_right (hVr v hv)⟩
  | _, _, .sample s e, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly] at hok ⊢
      obtain ⟨hXe, _⟩ := exprXPoly_sound hw M N e envS ρ hρ hL hok
      simp only [reSampC, exactX, XPoly.eval_addC]
      have hsx : EC.sampX (s : (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))).smp.Samp)
          (e.eval ρ) = 6 := ctx.sampX s (e.eval ρ)
      exact ⟨hsx ▸ Nat.add_le_add_right hXe 6, fun v _ => atomicSamp_valBytesLe s v⟩
  | _, _, .query g e, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL hok.1
      obtain ⟨hqx, har⟩ := queryXPolySpec_sound (by omega) qArity ctx M N g
        (exprXPoly envS e).2.1 (e.eval ρ) hVe hok.2
      simp only [reSampC, exactX, XPoly.eval_add]
      refine ⟨Nat.add_le_add hXe hqx, fun v hv => ?_⟩
      exact ctx.ansVal g (e.eval ρ) v har (gsupp_query_inr_subset A g (e.eval ρ) hv)
  | _, _, .iter n e body, envS, ρ, hρ, hL, hok => by
      simp only [compXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.2.1 hok.1.1.1.1
      set bInv := match (exprXPoly envS e).2.1.flatten with
        | .flat B => BShape.flat (max B 14563)
        | _ => .any
      have hVeInv : bInv.val N _ (e.eval ρ) := by
        have hef := BShape.val_flatten hVe
        dsimp only [bInv]
        rcases BShape.flatten_eq_any_or_flat (exprXPoly envS e).2.1 with hfe | ⟨Be, hfe⟩ <;>
          simp only [hfe, BShape.val] at hef ⊢
        exact ValBytesLe.mono (le_max_left _ _) hef
      have hIterInv : ∀ k a, a ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC (pqBaseSampFn w (by omega)) body) (.cons a ρ))
            k (e.eval ρ)) → bInv.val N _ a := by
        intro k
        induction k with
        | zero =>
            intro a ha
            have heq := mem_gsupp_pure ha
            subst heq; exact hVeInv
        | succ k ih =>
            intro a ha
            rw [iterM_succ_right] at ha
            obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
            have hb := (compXPoly_sound hw qArity ctx M N body (bInv :: envS) (.cons a0 ρ)
              ⟨ih a0 ha0, hρ⟩ hL.2.2 hok.1.1.1.2).2 a ha1
            exact BShape.val_of_le hok.1.1.2 hb
      have hSup : sSup {v | ∃ k < n, ∃ a ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC (pqBaseSampFn w (by omega)) body) (.cons a ρ))
            k (e.eval ρ)), v = exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) body) (.cons a ρ)} ≤
          (compXPoly qArity (bInv :: envS) body).1.eval M N := by
        refine nat_sSup_le ?_
        rintro _ ⟨k, _, a, ha, rfl⟩
        exact (compXPoly_sound hw qArity ctx M N body (bInv :: envS) (.cons a ρ)
          ⟨hIterInv k a ha, hρ⟩ hL.2.2 hok.1.1.1.2).1
      have hMul : n * sSup {v | ∃ k < n, ∃ a ∈ gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega))) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC (pqBaseSampFn w (by omega)) body) (.cons a ρ))
            k (e.eval ρ)), v = exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) body) (.cons a ρ)} ≤
          (compXPoly qArity (bInv :: envS) body).1.mulM.eval M N := by
        rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
        exact Nat.mul_le_mul hL.1 hSup
      simp only [reSampC, exactX, wireEval, XPoly.eval_add]
      exact ⟨Nat.add_le_add hXe hMul, hIterInv n⟩
  | _, _, .findM _ _ _, _, _, _, _, hok | _, _, .anyM _ _ _, _, _, _, _, hok
  | _, _, .mapM _ _ _, _, _, _, _, hok | _, _, .consumeFirstM _ _ _ _, _, _, _, _, hok
  | _, _, .foldM _ _ _ _, _, _, _, _, hok => by
      simp [compXPoly] at hok

/-! ### 3.1. Renaming & `dispatchKeyIndQ` Transfer for `exactX` -/

private theorem expr_eval_rename_loc {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u)
    (ρ : Env Γ) (ρ' : Env Δ) (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) :
    (exprRename ξ e).eval ρ' = e.eval ρ :=
  Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval e ξ ρ ρ' hρ

private theorem exprExtra_rename {E : ExtCode pqAtomicOps} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ), (∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprExtra E (exprRename ξ e) ρ' = exprExtra E e ρ
  | _, _, _, .var _, _, _, _, _ | _, _, _, .unit, _, _, _, _ | _, _, _, .bool _, _, _, _, _
  | _, _, _, .nat _, _, _, _, _ | _, _, _, .none, _, _, _, _ | _, _, _, .nil, _, _, _, _ => rfl
  | _, _, _, .add a b, ξ, ρ, ρ', hρ | _, _, _, .sub a b, ξ, ρ, ρ', hρ
  | _, _, _, .lt a b, ξ, ρ, ρ', hρ | _, _, _, .eqN a b, ξ, ρ, ρ', hρ
  | _, _, _, .and a b, ξ, ρ, ρ', hρ | _, _, _, .pair a b, ξ, ρ, ρ', hρ
  | _, _, _, .cons a b, ξ, ρ, ρ', hρ | _, _, _, .take a b, ξ, ρ, ρ', hρ
  | _, _, _, .appendL _ a b, ξ, ρ, ρ', hρ | _, _, _, .tget a b, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename a ξ ρ ρ' hρ, exprExtra_rename b ξ ρ ρ' hρ]
  | _, _, _, .mulK _ a, ξ, ρ, ρ', hρ | _, _, _, .divK _ a, ξ, ρ, ρ', hρ
  | _, _, _, .modK _ a, ξ, ρ, ρ', hρ | _, _, _, .not a, ξ, ρ, ρ', hρ
  | _, _, _, .fst a, ξ, ρ, ρ', hρ | _, _, _, .snd a, ξ, ρ, ρ', hρ
  | _, _, _, .inl a, ξ, ρ, ρ', hρ | _, _, _, .inr a, ξ, ρ, ρ', hρ
  | _, _, _, .some a, ξ, ρ, ρ', hρ | _, _, _, .len a, ξ, ρ, ρ', hρ
  | _, _, _, .tconst a, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename a ξ ρ ρ' hρ]
  | _, _, _, .ite c a b, ξ, ρ, ρ', hρ | _, _, _, .tset c a b, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename c ξ ρ ρ' hρ,
        exprExtra_rename a ξ ρ ρ' hρ, exprExtra_rename b ξ ρ ρ' hρ]
  | _, _, _, .op o a, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename a ξ ρ ρ' hρ,
        expr_eval_rename_loc a ξ ρ ρ' hρ]
  | _, _, _, .caseOpt e n s, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename e ξ ρ ρ' hρ,
        exprExtra_rename n ξ ρ ρ' hρ, expr_eval_rename_loc e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => rfl
      | some v =>
          have hLift : ∀ {u} (w : Var _ u),
              (Env.cons v ρ').get (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ w) =
                (Env.cons v ρ).get w := fun
            | .zero => rfl
            | .succ w => hρ w
          simp only [Option.elim, exprExtra_rename s _ (.cons v ρ) (.cons v ρ') hLift]
  | _, _, _, .caseSum e l r, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl a =>
          have hLift : ∀ {u} (w : Var _ u),
              (Env.cons a ρ').get (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ w) =
                (Env.cons a ρ).get w := fun
            | .zero => rfl
            | .succ w => hρ w
          simp only [Sum.elim, exprExtra_rename l _ (.cons a ρ) (.cons a ρ') hLift]
      | inr b =>
          have hLift : ∀ {u} (w : Var _ u),
              (Env.cons b ρ').get (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ w) =
                (Env.cons b ρ).get w := fun
            | .zero => rfl
            | .succ w => hρ w
          simp only [Sum.elim, exprExtra_rename r _ (.cons b ρ) (.cons b ρ') hLift]
  | _, _, _, .letE x b, ξ, ρ, ρ', hρ => by
      have hLift : ∀ {u} (w : Var _ u),
          (Env.cons (x.eval ρ) ρ').get (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ w) =
            (Env.cons (x.eval ρ) ρ).get w := fun
        | .zero => rfl
        | .succ w => hρ w
      simp only [exprRename, exprExtra, exprExtra_rename x ξ ρ ρ' hρ,
        expr_eval_rename_loc x ξ ρ ρ' hρ, exprExtra_rename b _ (.cons (x.eval ρ) ρ) _ hLift]
  | _, _, _, .findB K l q, ξ, ρ, ρ', hρ | _, _, _, .anyB K l q, ξ, ρ, ρ', hρ
  | _, _, _, .mapB K l q, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename l ξ ρ ρ' hρ,
        expr_eval_rename_loc l ξ ρ ρ' hρ]
      congr 1; unfold loopX; congr 1
      refine List.map_congr_left fun x _ => exprExtra_rename q _ (.cons x ρ) (.cons x ρ') fun
        | .zero => rfl
        | .succ w => hρ w
  | Γ, Δ, a, .foldrB (t := el) K l z f, ξ, ρ, ρ', hρ => by
      simp only [exprRename, exprExtra, exprExtra_rename l ξ ρ ρ' hρ,
        exprExtra_rename z ξ ρ ρ' hρ, expr_eval_rename_loc l ξ ρ ρ' hρ,
        expr_eval_rename_loc z ξ ρ ρ' hρ]
      let ξ2 : ∀ {u}, Var (el :: a :: Γ) u → Var (el :: a :: Δ) u :=
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen
          (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
      have hBody : ∀ x acc,
          (exprRename ξ2 f).eval (.cons x (.cons acc ρ')) = f.eval (.cons x (.cons acc ρ)) ∧
          exprExtra E (exprRename ξ2 f) (.cons x (.cons acc ρ')) =
            exprExtra E f (.cons x (.cons acc ρ)) := by
        intro x acc
        have hLift : ∀ {u} (w : Var (el :: a :: Γ) u),
            (Env.cons x (.cons acc ρ')).get (ξ2 w) = (Env.cons x (.cons acc ρ)).get w := fun
          | .zero => rfl
          | .succ .zero => rfl
          | .succ (.succ w) => hρ w
        exact ⟨expr_eval_rename_loc f ξ2 _ _ hLift, exprExtra_rename f ξ2 _ _ hLift⟩
      have hFold : ∀ (xs : List el.denote),
          foldrX (fun x acc => (exprRename ξ2 f).eval (.cons x (.cons acc ρ')))
            (fun x acc => exprExtra E (exprRename ξ2 f) (.cons x (.cons acc ρ'))) xs (z.eval ρ) =
          foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
            (fun x acc => exprExtra E f (.cons x (.cons acc ρ))) xs (z.eval ρ) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            have hfr : xs.foldr (fun x acc => (exprRename ξ2 f).eval (.cons x (.cons acc ρ'))) (z.eval ρ) =
                xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ) := by
              clear ih
              induction xs with
              | nil => rfl
              | cons y ys ihy => simp only [List.foldr_cons, ihy, (hBody y _).1]
            simp only [foldrX, ih, hfr, (hBody x _).2]
      exact congrArg (exprExtra E l ρ + exprExtra E z ρ + ·) (hFold (List.take K (l.eval ρ)))

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (cm : Comp pqAtomicOps I Γ t) :
    reSampC f (compRename ξ cm) = compRename ξ (reSampC f cm) := by
  induction cm generalizing Δ <;> first | rfl | simp [reSampC, compRename, *]

private theorem exactX_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps I Γ t) (ξ : ∀ {u}, Var Γ u → Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ), (∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exactX A E EC (compRename ξ cm) ρ' = exactX A E EC cm ρ
  | _, _, _, .ret e, ξ, ρ, ρ', hρ => exprExtra_rename e ξ ρ ρ' hρ
  | Γ, Δ, _, .bind (t := aT) c k, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exactX_compRename c ξ ρ ρ' hρ]
      rw [wireEval_rename c ξ ρ ρ' hρ]
      let ξ1 : ∀ {u}, Var (aT :: Γ) u → Var (aT :: Δ) u :=
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ
      congr 2; ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (exactX_compRename k ξ1 (.cons x ρ) (.cons x ρ') fun
          | .zero => rfl | .succ w => hρ w).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, exactX_compRename k ξ1 (.cons x ρ) (.cons x ρ') fun
          | .zero => rfl | .succ w => hρ w⟩
  | _, _, _, .ite b c d, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename b ξ ρ ρ' hρ,
        expr_eval_rename_loc b ξ ρ ρ' hρ, exactX_compRename c ξ ρ ρ' hρ,
        exactX_compRename d ξ ρ ρ' hρ]
  | Γ, Δ, _, .caseOpt (t := aT) e n s, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ, exactX_compRename n ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => rfl
      | some v =>
          dsimp only [Option.elim]
          congr 1
          exact exactX_compRename s _ (.cons v ρ) (.cons v ρ') fun
            | .zero => rfl | .succ w => hρ w
  | Γ, Δ, _, .caseSum (t := aT) (u := bT) e l r, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl a =>
          dsimp only [Sum.elim]
          congr 1
          exact exactX_compRename l _ (.cons a ρ) (.cons a ρ') fun
            | .zero => rfl | .succ w => hρ w
      | inr b =>
          dsimp only [Sum.elim]
          congr 1
          exact exactX_compRename r _ (.cons b ρ) (.cons b ρ') fun
            | .zero => rfl | .succ w => hρ w
  | _, _, _, .sample s e, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ]
  | _, _, _, .query g e, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ]
  | Γ, Δ, aT, .iter n e body, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ,
        expr_eval_rename_loc e ξ ρ ρ' hρ]
      have hw : (fun a => wireEval (compRename (fun {u} => Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ) body) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) := funext fun a =>
        wireEval_rename body _ (.cons a ρ) (.cons a ρ') fun
          | .zero => rfl | .succ w => hρ w
      congr 1; congr 1; congr 1
      ext v; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
      rw [hw, exactX_compRename body (fun {u} => Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)
        (.cons a ρ) (.cons a ρ') fun | .zero => rfl | .succ w => hρ w]
  | Γ, Δ, _, .findM (t := aT) K l p, ξ, ρ, ρ', hρ | Γ, Δ, _, .anyM (t := aT) K l p, ξ, ρ, ρ', hρ
  | Γ, Δ, _, .mapM (t := aT) K l p, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ,
        expr_eval_rename_loc l ξ ρ ρ' hρ]
      let ξ1 : ∀ {u}, Var (aT :: Γ) u → Var (aT :: Δ) u :=
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ
      congr 1; unfold loopX; congr 1
      refine List.map_congr_left fun x _ => exactX_compRename p ξ1 (.cons x ρ) (.cons x ρ') fun
        | .zero => rfl | .succ w => hρ w
  | Γ, Δ, _, .consumeFirstM (t := aT) K l p mk, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ,
        expr_eval_rename_loc l ξ ρ ρ' hρ]
      let ξ1 : ∀ {u}, Var (aT :: Γ) u → Var (aT :: Δ) u :=
        Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ
      congr 1; unfold loopX; congr 1
      refine List.map_congr_left fun x _ => by
        rw [exactX_compRename p ξ1 (.cons x ρ) (.cons x ρ') (fun | .zero => rfl | .succ w => hρ w),
          exprExtra_rename mk ξ1 (.cons x ρ) (.cons x ρ') (fun | .zero => rfl | .succ w => hρ w)]
  | Γ, Δ, bT, .foldM (t := aT) K l z f, ξ, ρ, ρ', hρ => by
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ,
        exprExtra_rename z ξ ρ ρ' hρ, expr_eval_rename_loc l ξ ρ ρ' hρ,
        expr_eval_rename_loc z ξ ρ ρ' hρ]
      have hw : (fun x acc =>
          wireEval (compRename (fun {u} => Computational.Proofs.SignalPqxdh.AtomicLift.liftRen
            (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ)) f) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) := funext fun x => funext fun acc =>
        wireEval_rename f _ (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) fun
          | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => hρ w
      congr 1; congr 1; congr 1
      ext v; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc => ?_
      rw [hw, exactX_compRename f
        (fun {u} => Computational.Proofs.SignalPqxdh.AtomicLift.liftRen
          (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ))
        (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ')) fun
        | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => hρ w]

end XPolyEngine

/-! ## §4. Closed Per-Phase `exactX` Bounds for Both Active Reductions -/

section ClosedExactX

/-! ### 4.1. `ValBytesLe` for `HndlStateInv`, `exactX` Dispatch, & Outer-`ite` Peeling -/

private theorem partnerKeys_valBytesLe {B : ℕ} {pk : ActiveProgs.partnerKeysT.denote}
    (h : PartnerKeysLenLe B pk) : ValBytesLe B ActiveProgs.partnerKeysT pk := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  cases hOp : pk.2.2.2.1 with
  | none => trivial
  | some x => exact h.2.2.2.1 x hOp

private theorem drKey_valBytesLe {B : ℕ} {dk : (_root_.ReductionDsl.drKeyT : Ty pqAtomicSig).denote}
    (h : DrKeyLenLe B dk) : ValBytesLe B _root_.ReductionDsl.drKeyT dk :=
  ⟨h.1, h.2.1, h.2.2⟩

private theorem sid_valBytesLe {S : Setup} {B : ℕ} (hS : SetupFits32 S)
    (sid : (_root_.ReductionDsl.sidT S).denote) :
    ValBytesLe B (_root_.ReductionDsl.sidT S) sid := by
  rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  · exact ⟨hS.1, hS.2.2.2.2.1⟩
  · exact ⟨hS.1, hS.2.2.2.2.2⟩
  · exact ⟨hS.1, hS.2.1, hS.2.2.1⟩
  · exact ⟨hS.1, hS.2.1, hS.2.2.2.1⟩

private theorem hndlStateInv_valBytesLe {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    (hS : SetupFits32 S) {st : (hndlStateT S).denote}
    (h : HndlStateInv S b maxChal 14563 st) :
    ValBytesLe 14563 (hndlStateT S) st := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩, ?_⟩,
     ⟨trivial, trivial, trivial,
      ⟨le_trans h.chalLen.1 (by decide), le_trans h.chalLen.2.1 (by decide),
       le_trans h.chalLen.2.2 (by decide)⟩,
      ⟨trivial, trivial, trivial, trivial, trivial⟩, ?_⟩⟩⟩
  · intro e he
    have w := h.prinsWf e he
    exact ⟨trivial, le_trans (le_of_eq w.2.1) (by decide), w.2.2.1, w.2.2.2, trivial⟩
  · intro e he
    have w := h.spksWf e he
    exact ⟨⟨trivial, trivial⟩,
      ⟨trivial, le_trans (le_of_eq w.2.2.2.1) (by decide), w.2.2.2.2.1, w.2.2.2.2.2.1⟩,
      w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, trivial, fun sl hsl =>
        let ws := w.2.2.2.2.2.2.2.2.2 sl hsl
        ⟨trivial, ws.2.1, ws.2.2.1, ws.2.2.2⟩⟩
  · intro e he
    have w := h.opksWf e he
    exact ⟨⟨trivial, trivial, trivial⟩,
      le_trans (le_of_eq w.2.2.2.1) (by decide), w.2.2.2.2.1, w.2.2.2.2.2, trivial⟩
  · exact fun p hp => h.advWf p hp
  · intro s hs
    have w := h.initWf s hs
    exact ⟨⟨sid_valBytesLe hS s.1.1, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      partnerKeys_valBytesLe w.1, le_trans (le_of_eq w.2.1) (by decide),
      drKey_valBytesLe w.2.2.1, drKey_valBytesLe w.2.2.2⟩
  · intro r hr
    have w := h.respWf r hr
    exact ⟨⟨sid_valBytesLe hS r.1.1, trivial, trivial, trivial⟩,
      partnerKeys_valBytesLe w.1, drKey_valBytesLe w.2.1, drKey_valBytesLe w.2.2⟩
  · intro t ht
    exact ⟨trivial, trivial, trivial, le_trans (h.seenWf t ht).2 (by decide)⟩
  · intro e he
    have w := h.prfWf e he
    refine ⟨⟨trivial, trivial⟩, ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, ?_⟩, drKey_valBytesLe w.2.2.2.2.2.2⟩
    cases hOp : e.2.1.2.2.2 with
    | none => trivial
    | some x => exact w.2.2.2.2.2.1 x hOp

private theorem exprLoopLe_rename_loc {M : ℕ} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t),
      exprLoopLe M (exprRename ξ e) ↔ exprLoopLe M e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => Iff.rfl
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b
  | _, _, _, ξ, .eqN a b | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .tget a b => by
      simp only [exprRename, exprLoopLe, exprLoopLe_rename_loc _ a, exprLoopLe_rename_loc _ b]
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a
  | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a | _, _, _, ξ, .some a
  | _, _, _, ξ, .op _ a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => by
      simp only [exprRename, exprLoopLe, exprLoopLe_rename_loc _ a]
  | _, _, _, ξ, .ite a b c | _, _, _, ξ, .caseOpt a b c | _, _, _, ξ, .caseSum a b c
  | _, _, _, ξ, .tset a b c => by
      simp only [exprRename, exprLoopLe, exprLoopLe_rename_loc _ a,
        exprLoopLe_rename_loc _ b, exprLoopLe_rename_loc _ c]
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .findB _ a b
  | _, _, _, ξ, .anyB _ a b | _, _, _, ξ, .mapB _ a b => by
      simp only [exprRename, exprLoopLe, exprLoopLe_rename_loc _ a, exprLoopLe_rename_loc _ b]
  | _, _, _, ξ, .foldrB _ a b c => by
      simp only [exprRename, exprLoopLe, exprLoopLe_rename_loc _ a,
        exprLoopLe_rename_loc _ b, exprLoopLe_rename_loc _ c]

private theorem compLoopLe_rename_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {M : ℕ} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {u}, Var Γ u → Var Δ u) (cm : Comp pqAtomicOps I Γ t),
      compLoopLe M (compRename ξ cm) ↔ compLoopLe M cm
  | _, _, _, ξ, .ret e | _, _, _, ξ, .sample _ e | _, _, _, ξ, .query _ e =>
      exprLoopLe_rename_loc ξ e
  | _, _, _, ξ, .bind c k => by
      simp only [compRename, compLoopLe, compLoopLe_rename_loc _ c, compLoopLe_rename_loc _ k]
  | _, _, _, ξ, .ite b c d | _, _, _, ξ, .caseOpt b c d | _, _, _, ξ, .caseSum b c d => by
      simp only [compRename, compLoopLe, exprLoopLe_rename_loc _ b,
        compLoopLe_rename_loc _ c, compLoopLe_rename_loc _ d]
  | _, _, _, ξ, .iter _ e b | _, _, _, ξ, .findM _ e b
  | _, _, _, ξ, .anyM _ e b | _, _, _, ξ, .mapM _ e b => by
      simp only [compRename, compLoopLe, exprLoopLe_rename_loc _ e, compLoopLe_rename_loc _ b]
  | _, _, _, ξ, .consumeFirstM _ l p mk => by
      simp only [compRename, compLoopLe, exprLoopLe_rename_loc _ l,
        compLoopLe_rename_loc _ p, exprLoopLe_rename_loc _ mk]
  | _, _, _, ξ, .foldM _ l z f => by
      simp only [compRename, compLoopLe, exprLoopLe_rename_loc _ l,
        exprLoopLe_rename_loc _ z, compLoopLe_rename_loc _ f]

private theorem exactX_letV {C : ChallengerOracle} {w : ℕ} {hw0 : 0 < w}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t)
    (k : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u)
    (ρ : Env Γ) :
    exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (letV e k)) ρ =
      exprExtra (pqEMF w) e ρ +
      exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (k .zero)) (.cons (e.eval ρ) ρ) := by
  simp only [letV, reSampC, exactX, wireEval]
  have hImg : ((fun x => exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (k .zero)) (.cons x ρ)) ''
      gsupp (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0)) A (pure (e.eval ρ))) =
      {exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (k .zero)) (.cons (e.eval ρ) ρ)} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have he := mem_gsupp_pure hx; subst he; rfl
    · rintro rfl
      exact ⟨e.eval ρ, by simp [gsupp], rfl⟩
  rw [hImg, csSup_singleton]

private theorem exactX_guardOnline_le {C : ChallengerOracle} {w : ℕ} {hw0 : 0 < w}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    (S : Setup) (b : QueryBudget) {qT : Ty pqAtomicSig}
    (body : Var [qT, hndlStateT S, keyIndQT S] qT →
            Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
            Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S]
              (.prod keyIndRT (hndlStateT S)))
    (ρ : Env [qT, hndlStateT S, keyIndQT S]) {B : ℕ}
    (hB : exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (body .zero (.succ .zero))) ρ ≤ B) :
    exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w hw0) (guardOnline S b body)) ρ ≤ B := by
  simp only [guardOnline, reSampC, exactX, ActiveProgs.stOnCnt, ActiveProgs.stCtrs, ActiveProgs.stCtrl,
    hv, ActiveProgs.HExt.wk, rNone, exprExtra, Nat.zero_add, Nat.add_zero]
  split_ifs
  · exact hB
  · exact Nat.zero_le B

private theorem exactX_ite_branch_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A) (M N : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cond : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (envPre envThen envElse : List BShape) (ρ : Env Γ) (capPre capThen capElse : XPoly)
    (hPre : EnvShapeLe N envPre ρ)
    (hThen : cond.eval ρ = true → EnvShapeLe N envThen ρ)
    (hElse : cond.eval ρ = false → EnvShapeLe N envElse ρ)
    (hL : compLoopLe M (.ite cond c d))
    (hPreOk : (exprXPoly envPre cond).2.2 = true)
    (hPreLe : (exprXPoly envPre cond).1.leP capPre = true)
    (hThenOk : (compXPoly qArity envThen c).2.2 = true)
    (hThenLe : (compXPoly qArity envThen c).1.leP capThen = true)
    (hElseOk : (compXPoly qArity envElse d).2.2 = true)
    (hElseLe : (compXPoly qArity envElse d).1.leP capElse = true) :
    exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) (.ite cond c d)) ρ ≤
      capPre.eval M N + max (capThen.eval M N) (capElse.eval M N) := by
  have hXc := (exprXPoly_sound hw M N cond envPre ρ hPre hL.1 hPreOk).1.trans
    (XPoly.eval_le_of_leP hPreLe M N)
  simp only [reSampC, exactX]
  cases hc : cond.eval ρ with
  | true =>
      have hXt := (compXPoly_sound hw qArity ctx M N c envThen ρ (hThen hc) hL.2.1 hThenOk).1.trans
        (XPoly.eval_le_of_leP hThenLe M N)
      simp only [↓reduceIte]
      exact Nat.add_le_add hXc (hXt.trans (le_max_left _ _))
  | false =>
      have hXe := (compXPoly_sound hw qArity ctx M N d envElse ρ (hElse hc) hL.2.2 hElseOk).1.trans
        (XPoly.eval_le_of_leP hElseLe M N)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add hXc (hXe.trans (le_max_right _ _))

private theorem exactX_reSampC_wkRen1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {A : AnsPred I} {E : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {A0 B0 R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (cm : Comp pqAtomicOps I (A0 :: Γ) R) (a : A0.denote) (b : B0.denote) (ρ : Env Γ) :
    exactX (I := reSampI I f) A E EC (reSampC f (compRename wkRen1 cm)) (.cons a (.cons b ρ)) =
      exactX (I := reSampI I f) A E EC (reSampC f cm) (.cons a ρ) := by
  rw [reSampC_compRename]
  exact exactX_compRename (I := reSampI I f) (reSampC f cm) wkRen1 (.cons a ρ) (.cons a (.cons b ρ)) (fun
    | .zero => rfl
    | .succ _ => rfl)

private theorem compLoopLe_dispatchKeyIndQ_elim {C : ChallengerOracle} {M : ℕ}
    (S : Setup) {R : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.FinT S.N_id, hndlStateT S, keyIndQT S] R}
    {a2 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.FinT S.N_id, hndlStateT S, keyIndQT S] R}
    {a3 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv), hndlStateT S, keyIndQT S] R}
    {a4 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (_root_.ReductionDsl.FinT S.N_opk)), hndlStateT S, keyIndQT S] R}
    {a5 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_opk) _root_.ReductionDsl.bundleT), hndlStateT S, keyIndQT S] R}
    {a6 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_no_opk) _root_.ReductionDsl.bundleT), hndlStateT S, keyIndQT S] R}
    {a7 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_opk) _root_.ReductionDsl.hdrT)), hndlStateT S, keyIndQT S] R}
    {a8 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_no_opk) _root_.ReductionDsl.hdrT)), hndlStateT S, keyIndQT S] R}
    {a9 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.sidT S, hndlStateT S, keyIndQT S] R}
    {a10 : Comp pqAtomicOps (pqAuthChalIface C) [PB 192, hndlStateT S, keyIndQT S] R}
    {a11 : Comp pqAtomicOps (pqAuthChalIface C) [.unit, hndlStateT S, keyIndQT S] R}
    {a12 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.sidT S, hndlStateT S, keyIndQT S] R}
    {a13 : Comp pqAtomicOps (pqAuthChalIface C) [PB 32, hndlStateT S, keyIndQT S] R}
    {a14 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv), hndlStateT S, keyIndQT S] R}
    (h : compLoopLe M (dispatchKeyIndQ S (.var (.succ .zero))
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) :
    compLoopLe M a1 ∧ compLoopLe M a2 ∧ compLoopLe M a3 ∧ compLoopLe M a4 ∧
    compLoopLe M a5 ∧ compLoopLe M a6 ∧ compLoopLe M a7 ∧ compLoopLe M a8 ∧
    compLoopLe M a9 ∧ compLoopLe M a10 ∧ compLoopLe M a11 ∧ compLoopLe M a12 ∧
    compLoopLe M a13 ∧ compLoopLe M a14 := by
  simp only [dispatchKeyIndQ, compLoopLe, exprLoopLe, Expr.v0, compLoopLe_rename_loc] at h
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem dispatchKeyIndQ_exactX {C : ChallengerOracle}
    (f : SampFn (pqAuthChalIface C))
    {A : AnsPred (pqAuthChalIface C)}
    {E : ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    (S : Setup) {R : Ty pqAtomicSig}
    (a1 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.FinT S.N_id, hndlStateT S, keyIndQT S] R)
    (a2 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.FinT S.N_id, hndlStateT S, keyIndQT S] R)
    (a3 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv), hndlStateT S, keyIndQT S] R)
    (a4 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (_root_.ReductionDsl.FinT S.N_opk)), hndlStateT S, keyIndQT S] R)
    (a5 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_opk) _root_.ReductionDsl.bundleT), hndlStateT S, keyIndQT S] R)
    (a6 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_send_no_opk) _root_.ReductionDsl.bundleT), hndlStateT S, keyIndQT S] R)
    (a7 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_opk) _root_.ReductionDsl.hdrT)), hndlStateT S, keyIndQT S] R)
    (a8 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (.prod (_root_.ReductionDsl.FinT S.N_recv) (.prod (_root_.ReductionDsl.FinT S.N_no_opk) _root_.ReductionDsl.hdrT)), hndlStateT S, keyIndQT S] R)
    (a9 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.sidT S, hndlStateT S, keyIndQT S] R)
    (a10 : Comp pqAtomicOps (pqAuthChalIface C) [PB 192, hndlStateT S, keyIndQT S] R)
    (a11 : Comp pqAtomicOps (pqAuthChalIface C) [.unit, hndlStateT S, keyIndQT S] R)
    (a12 : Comp pqAtomicOps (pqAuthChalIface C) [_root_.ReductionDsl.sidT S, hndlStateT S, keyIndQT S] R)
    (a13 : Comp pqAtomicOps (pqAuthChalIface C) [PB 32, hndlStateT S, keyIndQT S] R)
    (a14 : Comp pqAtomicOps (pqAuthChalIface C) [.prod (_root_.ReductionDsl.FinT S.N_id) (_root_.ReductionDsl.FinT S.N_recv), hndlStateT S, keyIndQT S] R)
    (st : (hndlStateT S).denote) (q : KeyIndQuery S) :
    let ρ : Env [hndlStateT S, keyIndQT S] := .cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)
    exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f (dispatchKeyIndQ S (.var (.succ .zero))
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) ρ =
      match q with
      | .initPrin u => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a1) (.cons u ρ)
      | .corruptIK u => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a2) (.cons u ρ)
      | .genSPK u j => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a3) (.cons (u, j) ρ)
      | .genOPK u j o => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a4) (.cons (u, j, o) ρ)
      | .initiateOPK u i bu => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a5) (.cons (u, i, _root_.ReductionDsl.bundleV bu) ρ)
      | .initiateNoOPK u i bu => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a6) (.cons (u, i, _root_.ReductionDsl.bundleV bu) ρ)
      | .acceptOPK k j o hdr => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a7) (.cons (k, j, o, _root_.ReductionDsl.hdrV hdr) ρ)
      | .acceptNoOPK k j l hdr => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a8) (.cons (k, j, l, _root_.ReductionDsl.hdrV hdr) ρ)
      | .testSession sid => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a9) (.cons (_root_.ReductionDsl.sidV sid) ρ)
      | .roQuery sec => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a10) (.cons sec ρ)
      | .revealDhSecrets => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a11) (.cons () ρ)
      | .revealSessionKey sid => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a12) (.cons (_root_.ReductionDsl.sidV sid) ρ)
      | .registerKey sk => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a13) (.cons sk ρ)
      | .revealSpkSk u j => exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a14) (.cons (u, j) ρ) := by
  intro ρ
  cases q <;> (
    simp only [dispatchKeyIndQ, pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
      _root_.ReductionDsl.keyIndQenc, reSampC, exactX, exprExtra, Expr.eval, Expr.v0,
      Env.get, Sum.elim, Nat.zero_add, ρ]
    try simp only [exactX_reSampC_wkRen1])

private theorem exactX_of_compXPoly {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A) (M N : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (envS : List BShape) (ρ : Env Γ)
    (cap : XPoly) (hρ : EnvShapeLe N envS ρ) (hL : compLoopLe M cm)
    (hCheck : ((compXPoly qArity envS cm).2.2 && (compXPoly qArity envS cm).1.leP cap) = true) :
    exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) cm) ρ ≤ cap.eval M N := by
  simp only [Bool.and_eq_true] at hCheck
  exact (compXPoly_sound hw qArity ctx M N cm envS ρ hρ hL hCheck.1).1.trans
    (XPoly.eval_le_of_leP hCheck.2 M N)

/-! ### 4.2. Init & Finish `exactX` Bounds -/

private theorem hndlKemCcaClampedInitC_loopLe (S : Setup) (b : QueryBudget) :
    compLoopLe 0 (hndlKemCcaClampedInitC S b) := by
  simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, mkState, ePbLen, eEmptyPb,
    pqOp, hv, compLoopLe, exprLoopLe, and_self]

private theorem hndlHkdfPrfInitC_loopLe (S : Setup) (b : QueryBudget) :
    compLoopLe 0 (hndlHkdfPrfInitC S b) := by
  simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, mkState, eEmptyPb, pqOp, hv,
    compLoopLe, exprLoopLe, and_self]

private theorem kemCcaInit_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.any] (hndlKemCcaClampedInitC S b)
    (r.2.2 && r.1.leP ⟨1000000000, 0, 0, 0⟩) = true := by
  dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdfPrfInit_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.any] (hndlHkdfPrfInitC S b)
    (r.2.2 && r.1.leP ⟨1000000000, 0, 0, 0⟩) = true := by
  dsimp only; as_aux_lemma => kernel_rfl

/-- O(1) `exactX` bound (`≤ 1000000000`) for `hndlKemCcaRunRed.init` on arbitrary wire inputs. -/
theorem exactX_kemCcaInit_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w)
    (x : kemChalInT.denote) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).init)
      (.cons x .nil) ≤ 1000000000 := by
  intro hw0
  have h := exactX_of_compXPoly hWin.1 kemCcaQueryArity (queryXCtx_kemCca hWin) 0 0
    (hndlKemCcaClampedInitC S b) [.any] (.cons x .nil) ⟨1000000000, 0, 0, 0⟩
    ⟨trivial, trivial⟩ (hndlKemCcaClampedInitC_loopLe S b) (kemCcaInit_xCheck S b)
  exact h.trans (by simp [XPoly.eval])

/-- O(1) `exactX` bound (`≤ 1000000000`) for `hndlHkdfPrfRunRed.init`. -/
theorem exactX_hkdfPrfInit_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).init)
      (.cons () .nil) ≤ 1000000000 := by
  intro hw0
  have h := exactX_of_compXPoly hWin.1 hkdfPrfQueryArity (queryXCtx_hkdfPrf hWin) 0 0
    (hndlHkdfPrfInitC S b) [.any] (.cons () .nil) ⟨1000000000, 0, 0, 0⟩
    ⟨trivial, trivial⟩ (hndlHkdfPrfInitC_loopLe S b) (hkdfPrfInit_xCheck S b)
  exact h.trans (by simp [XPoly.eval])

private theorem finishQuad_kemCca_xCheck (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    let r := compXPoly kemCcaQueryArity [.flat 14563, .flat 0]
      (hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck)
    (r.2.2 && r.1.leP ⟨1000000000, 500000000, 500000000, 0⟩) = true := by
  cases hybridCheck <;> (dsimp only; as_aux_lemma => kernel_rfl)

private theorem finishQuad_hkdfPrf_xCheck (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    let r := compXPoly hkdfPrfQueryArity [.flat 14563, .flat 0]
      (hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck)
    (r.2.2 && r.1.leP ⟨1000000000, 500000000, 500000000, 0⟩) = true := by
  cases hybridCheck <;> (dsimp only; as_aux_lemma => kernel_rfl)

/-- Quadratic `exactX` bound (`≤ hndlXFin S b`) for `hndlKemCcaRunRed.finish`. -/
theorem exactX_finishQuad_kemCca_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (bOut : Bool) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).finish)
      (.cons st (.cons (t := .bool) bOut .nil)) ≤ hndlXFin S b := by
  intro hw0
  have h := exactX_of_compXPoly hWin.1 kemCcaQueryArity (queryXCtx_kemCca hWin) (activeMOn S b) 0
    (hndlFinishQuadC (C := kemCcaOracle) S b hybridCheck)
    [.flat 14563, .flat 0] (.cons st (.cons (t := .bool) bOut .nil))
    ⟨1000000000, 500000000, 500000000, 0⟩
    ⟨hndlStateInv_valBytesLe hS hSt, trivial, trivial⟩
    (hndlFinishQuadC_loopLe S b hybridCheck) (finishQuad_kemCca_xCheck S b hybridCheck)
  have heq : (XPoly.mk 1000000000 500000000 500000000 0).eval (activeMOn S b) 0 = hndlXFin S b := by
    simp only [XPoly.eval, hndlXFin]; ring
  rw [heq] at h
  exact h

/-- Quadratic `exactX` bound (`≤ hndlXFin S b`) for `hndlHkdfPrfRunRed.finish`. -/
theorem exactX_finishQuad_hkdfPrf_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (bOut : Bool) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish)
      (.cons st (.cons (t := .bool) bOut .nil)) ≤ hndlXFin S b := by
  intro hw0
  have h := exactX_of_compXPoly hWin.1 hkdfPrfQueryArity (queryXCtx_hkdfPrf hWin) (activeMOn S b) 0
    (hndlFinishQuadC (C := hkdfPrfOracle) S b hybridCheck)
    [.flat 14563, .flat 0] (.cons st (.cons (t := .bool) bOut .nil))
    ⟨1000000000, 500000000, 500000000, 0⟩
    ⟨hndlStateInv_valBytesLe hS hSt, trivial, trivial⟩
    (hndlFinishQuadC_loopLe S b hybridCheck) (finishQuad_hkdfPrf_xCheck S b hybridCheck)
  have heq : (XPoly.mk 1000000000 500000000 500000000 0).eval (activeMOn S b) 0 = hndlXFin S b := by
    simp only [XPoly.eval, hndlXFin]; ring
  rw [heq] at h
  exact h

/-! ### 4.3. Handle Phase Per-Arm `exactX` Certificates & Dispatch -/

private def kind0Cap : XPoly := ⟨3999000000, 3999000000, 0, 150⟩

private def buShapeLenOk : BShape :=
  .pair (.flat 32)
    (.pair (.flat 0)
      (.pair (.flat 32)
        (.pair .sig
          (.pair (.flat 32)
            (.pair (.flat 0)
              (.pair (.flat 1568) .sig))))))

private theorem kem_arm0_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any] (initPrinArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm1_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any] (corruptIKArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm2_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any] (genSpkArm (C := kemCcaOracle) S b true)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm3_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any] (genOPKArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm8_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any] (testSessionArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm9_xCheck (S : Setup) (roMode : Bool) :
    let r := compXPoly kemCcaQueryArity [.sig, .flat 14563, .any] (roQueryArm (C := kemCcaOracle) S roMode)
    (r.2.2 && r.1.leP ⟨9100000, 0, 0, 49⟩) = true := by
  cases roMode <;> (dsimp only; as_aux_lemma => kernel_rfl)

private theorem kem_arm10_xCheck (S : Setup) (b : QueryBudget) (allowRevealDh : Bool) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any]
      (revealDhSecretsArm (C := kemCcaOracle) S b allowRevealDh)
    (r.2.2 && r.1.leP kind0Cap) = true := by
  cases allowRevealDh <;> (dsimp only; as_aux_lemma => kernel_rfl)

private theorem kem_arm11_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any]
      (revealSessionKeyArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem kem_arm13_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly kemCcaQueryArity [.flat 0, .flat 14563, .any]
      (revealSpkSkArm (C := kemCcaOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm0_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any] (initPrinArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm1_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any] (corruptIKArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm2_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any] (genSpkArm (C := hkdfPrfOracle) S b false)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm3_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any] (genOPKArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm8_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any] (testSessionArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm9_xCheck (S : Setup) (roMode : Bool) :
    let r := compXPoly hkdfPrfQueryArity [.sig, .flat 14563, .any] (roQueryArm (C := hkdfPrfOracle) S roMode)
    (r.2.2 && r.1.leP ⟨9100000, 0, 0, 49⟩) = true := by
  cases roMode <;> (dsimp only; as_aux_lemma => kernel_rfl)

private theorem hkdf_arm10_xCheck (S : Setup) (b : QueryBudget) (allowRevealDh : Bool) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any]
      (revealDhSecretsArm (C := hkdfPrfOracle) S b allowRevealDh)
    (r.2.2 && r.1.leP kind0Cap) = true := by
  cases allowRevealDh <;> (dsimp only; as_aux_lemma => kernel_rfl)

private theorem hkdf_arm11_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any]
      (revealSessionKeyArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem hkdf_arm13_xCheck (S : Setup) (b : QueryBudget) :
    let r := compXPoly hkdfPrfQueryArity [.flat 0, .flat 14563, .any]
      (revealSpkSkArm (C := hkdfPrfOracle) S b)
    (r.2.2 && r.1.leP kind0Cap) = true := by dsimp only; as_aux_lemma => kernel_rfl

private theorem exactX_registerKeyArm_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A)
    (S : Setup) (b : QueryBudget) {maxChal n : ℕ} (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (sk : Bytes) (rawQ : (keyIndQT S).denote)
    (hL : compLoopLe (activeMOn S b) (registerKeyArm (C := C) S b))
    (hThenOk : ∀ {c : Comp pqAtomicOps (pqAuthChalIface C) [PB 32, hndlStateT S, keyIndQT S]
        (.prod _root_.ReductionDsl.keyIndRT (hndlStateT S))},
      registerKeyArm (C := C) S b = guardOnline S b (fun sk st =>
        .ite (.eqN (ePbLen 32 (hv sk)) (.nat 32)) c (.ret (.pair rNone (incOnState (hv st))))) →
      (compXPoly qArity [.flat 32, .flat 14563, .any] c).2.2 = true ∧
      (compXPoly qArity [.flat 32, .flat 14563, .any] c).1.leP ⟨3998000000, 3999000000, 0, 0⟩ = true) :
    exactX A (pqEMF w) EC (reSampC (pqBaseSampFn w (by omega)) (registerKeyArm (C := C) S b))
      (.cons sk (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hStV := hndlStateInv_valBytesLe hS hSt
  refine exactX_guardOnline_le S b _ _ ?_
  obtain ⟨ht1, ht2⟩ := hThenOk rfl
  let ρR : Env [PB 32, hndlStateT S, keyIndQT S] := .cons sk (.cons st (.cons rawQ .nil))
  have hIte := exactX_ite_branch_le hw qArity ctx (activeMOn S b) n _ _ _
    [.any, .flat 14563, .any] [.flat 32, .flat 14563, .any] [.any, .flat 14563, .any]
    ρR ⟨1000, 0, 0, 0⟩ ⟨3998000000, 3999000000, 0, 0⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hStV, trivial, trivial⟩
    (fun hc => by
      simp only [Expr.eval, ePbLen, pqOp, hv, ActiveProgs.HExt.wk, Env.get,
        pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval, decide_eq_true_eq, ρR] at hc
      exact ⟨le_of_eq hc, hStV, trivial, trivial⟩)
    (fun _ => ⟨trivial, hStV, trivial, trivial⟩)
    hL.2.1
    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
    ht1 ht2
    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)
  refine hIte.trans ?_
  simp only [XPoly.eval, kind0Cap]; omega

private theorem exactX_acceptCore_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S))
    (getK : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_id))
    (getJ : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_recv))
    (getOL : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.hdrT)
    (decKdfPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ ActiveProgs.spkEntryT → Var Δ _root_.ReductionDsl.hdrT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.prod (.opt _root_.ReductionDsl.drKeyT) (.prod .nat (.list ActiveProgs.prfCacheEntryT))))
    {maxChal n : ℕ} (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (qShape : BShape) (q : qT.denote) (hqS : qShape.val n qT q) (rawQ : (keyIndQT S).denote)
    (hL : compLoopLe (activeMOn S b) (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug))
    (hSidOk : (exprXPoly [qShape, .flat 14563, .any]
        (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero))).2.2 = true ∧
      (exprXPoly [qShape, .flat 14563, .any]
        (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hKOk : (exprXPoly [.flat 0, qShape, .flat 14563, .any]
        (eFinVal (getK (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero))))).2.2 = true ∧
      (exprXPoly [.flat 0, qShape, .flat 14563, .any]
        (eFinVal (getK (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero))))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hJOk : (exprXPoly [.flat 0, .flat 0, qShape, .flat 14563, .any]
        (eFinVal (getJ (Δ := [.nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ .zero)))))).2.2 = true ∧
      (exprXPoly [.flat 0, .flat 0, qShape, .flat 14563, .any]
        (eFinVal (getJ (Δ := [.nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ .zero)))))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hOLOk : (exprXPoly [.flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
        (getOL (Δ := [.nat, .nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ .zero)))))).2.2 = true ∧
      (exprXPoly [.flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
        (getOL (Δ := [.nat, .nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ .zero)))))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hHdrOk : (exprXPoly [.flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
        (getHdr (Δ := [.nat, .nat, .nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ (.succ .zero))))))).2.2 = true ∧
      (exprXPoly [.flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
        (getHdr (Δ := [.nat, .nat, .nat, _root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ (.succ .zero))))))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hBodyOk : ∀ {cond c d},
      acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug =
        guardOnline S b (fun q _ =>
          letV (mkSid (hv q)) fun _ =>
          letV (eFinVal (getK (hv q))) fun _ =>
          letV (eFinVal (getJ (hv q))) fun _ =>
          letV (getOL (hv q)) fun _ =>
          letV (getHdr (hv q)) fun _ =>
          .ite cond c d) →
      (exprXPoly [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] cond).2.2 = true ∧
      (exprXPoly [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] cond).1.leP ⟨1000000, 1000000, 0, 0⟩ = true ∧
      (compXPoly qArity [.flat 1568, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] c).2.2 = true ∧
      (compXPoly qArity [.flat 1568, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] c).1.leP ⟨3997000000, 3998000000, 0, 0⟩ = true ∧
      (compXPoly qArity [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] d).2.2 = true ∧
      (compXPoly qArity [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] d).1.leP ⟨1000, 0, 0, 0⟩ = true) :
    exactX A (pqEMF w) EC
      (reSampC (pqBaseSampFn w (by omega))
        (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug))
      (.cons q (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hStV := hndlStateInv_valBytesLe hS hSt
  unfold acceptCoreC at hL ⊢
  refine exactX_guardOnline_le S b _ _ ?_
  rw [exactX_letV, exactX_letV, exactX_letV, exactX_letV, exactX_letV]
  set ρ0 : Env [qT, hndlStateT S, keyIndQT S] := .cons q (.cons st (.cons rawQ .nil))
  have hρ0 : EnvShapeLe n [qShape, .flat 14563, .any] ρ0 := ⟨hqS, hStV, trivial, trivial⟩
  have hL0 := hL.2.1
  have hX1 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ0 hρ0 hL0.1 hSidOk.1).1.trans
    (XPoly.eval_le_of_leP hSidOk.2 (activeMOn S b) n)
  set sidV := (mkSid (hv (Var.zero : Var [qT, hndlStateT S, keyIndQT S] qT))).eval ρ0
  have hSidV : ValBytesLe 0 (_root_.ReductionDsl.sidT S) sidV := sid_valBytesLe hS sidV
  set ρ1 := Env.cons sidV ρ0
  have hρ1 : EnvShapeLe n [.flat 0, qShape, .flat 14563, .any] ρ1 := ⟨hSidV, hρ0⟩
  have hX2 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ1 hρ1 hL0.2.1 hKOk.1).1.trans
    (XPoly.eval_le_of_leP hKOk.2 (activeMOn S b) n)
  set kV := (eFinVal (getK (.var (.succ .zero)))).eval ρ1
  set ρ2 := Env.cons kV ρ1
  have hρ2 : EnvShapeLe n [.flat 0, .flat 0, qShape, .flat 14563, .any] ρ2 := ⟨trivial, hρ1⟩
  have hX3 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ2 hρ2 hL0.2.2.1 hJOk.1).1.trans
    (XPoly.eval_le_of_leP hJOk.2 (activeMOn S b) n)
  set jV := (eFinVal (getJ (.var (.succ (.succ .zero))))).eval ρ2
  set ρ3 := Env.cons jV ρ2
  have hρ3 : EnvShapeLe n [.flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] ρ3 := ⟨trivial, hρ2⟩
  have hX4 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ3 hρ3 hL0.2.2.2.1 hOLOk.1).1.trans
    (XPoly.eval_le_of_leP hOLOk.2 (activeMOn S b) n)
  set olV := (getOL (.var (.succ (.succ (.succ .zero))))).eval ρ3
  set ρ4 := Env.cons olV ρ3
  have hρ4 : EnvShapeLe n [.flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any] ρ4 :=
    ⟨trivial, hρ3⟩
  have hX5 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ4 hρ4 hL0.2.2.2.2.1 hHdrOk.1).1.trans
    (XPoly.eval_le_of_leP hHdrOk.2 (activeMOn S b) n)
  set hdrV := (getHdr (.var (.succ (.succ (.succ (.succ .zero)))))).eval ρ4
  set ρ5 := Env.cons hdrV ρ4
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hBodyOk rfl
  have hIte := exactX_ite_branch_le hw qArity ctx (activeMOn S b) n _ _ _
    [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
    [.flat 1568, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
    [.any, .flat 0, .flat 0, .flat 0, .flat 0, qShape, .flat 14563, .any]
    ρ5 ⟨1000000, 1000000, 0, 0⟩ ⟨3997000000, 3998000000, 0, 0⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hρ4⟩
    (fun hc => by
      simp only [Expr.eval, Bool.and_eq_true, decide_eq_true_eq, ePbLen, pqOp, hv,
        ActiveProgs.HExt.wk, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval,
        ActiveProgs.hdIkAPk, ActiveProgs.hdEkAPk, ActiveProgs.hdKemCt, ρ5, Env.get] at hc
      have h1 : hdrV.1.length = 32 := hc.1.2.2.2.1
      have h2 : hdrV.2.1.length = 32 := hc.1.2.2.2.2.1
      have h3 : hdrV.2.2.2.2.2.length = kyberCtLen := hc.1.2.2.2.2.2.1
      have hHdrVal : ValBytesLe 1568 _root_.ReductionDsl.hdrT hdrV :=
        ⟨le_trans (le_of_eq h1) (by decide), le_trans (le_of_eq h2) (by decide), trivial,
          by cases hdrV.2.2.2.1 <;> trivial, trivial,
          by change hdrV.2.2.2.2.2.length ≤ 1568; unfold kyberCtLen at h3; omega⟩
      exact ⟨hHdrVal, hρ4⟩)
    (fun _ => ⟨trivial, hρ4⟩)
    hL0.2.2.2.2.2 hb1 hb2 hb3 hb4 hb5 hb6
  have hSum : XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
      (XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
        (XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
          (XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
            (XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
              (XPoly.eval ⟨1000000, 1000000, 0, 0⟩ (activeMOn S b) n +
                max (XPoly.eval ⟨3997000000, 3998000000, 0, 0⟩ (activeMOn S b) n)
                    (XPoly.eval ⟨1000, 0, 0, 0⟩ (activeMOn S b) n)))))) ≤
      kind0Cap.eval (activeMOn S b) n := by
    simp only [XPoly.eval, kind0Cap]; omega
  exact (Nat.add_le_add hX1 (Nat.add_le_add hX2 (Nat.add_le_add hX3
    (Nat.add_le_add hX4 (Nat.add_le_add hX5 hIte))))).trans hSum

private theorem exactX_initiateCore_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w (by omega)))}
    (ctx : QueryXCtx (by omega : 0 < w) qArity EC A)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.sidT S))
    (getU : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (_root_.ReductionDsl.FinT S.N_id))
    (getBu : ∀ {Δ : List (Ty pqAtomicSig)}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ _root_.ReductionDsl.bundleT)
    (kdfPlug : ∀ {Δ : List (Ty pqAtomicSig)},
      Var Δ (hndlStateT S) → Var Δ _root_.ReductionDsl.bundleT →
      Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
      Comp pqAtomicOps (pqAuthChalIface C) Δ
        (.opt (.prod (PB 1568) (.prod _root_.ReductionDsl.drKeyT (.prod .nat (.list ActiveProgs.prfCacheEntryT))))))
    {maxChal n : ℕ} (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (qShape : BShape) (q : qT.denote) (hqS : qShape.val n qT q) (rawQ : (keyIndQT S).denote)
    (hSigLe : ∀ sidV : (_root_.ReductionDsl.sidT S).denote,
      (BitCodec.encode ((getBu (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S])
        (.var (.succ .zero))).eval (.cons sidV (.cons q (.cons st (.cons rawQ .nil))))).2.2.2.1).length ≤ n ∧
      (BitCodec.encode ((getBu (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S])
        (.var (.succ .zero))).eval (.cons sidV (.cons q (.cons st (.cons rawQ .nil))))).2.2.2.2.2.2.2).length ≤ n)
    (hL : compLoopLe (activeMOn S b) (initiateCoreC S b isOpk mkSid getU getBu kdfPlug))
    (hSidOk : (exprXPoly [qShape, .flat 14563, .any]
        (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero))).2.2 = true ∧
      (exprXPoly [qShape, .flat 14563, .any]
        (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hBuOk : (exprXPoly [.flat 0, qShape, .flat 14563, .any]
        (getBu (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero)))).2.2 = true ∧
      (exprXPoly [.flat 0, qShape, .flat 14563, .any]
        (getBu (Δ := [_root_.ReductionDsl.sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero)))).1.leP ⟨100000, 0, 0, 0⟩ = true)
    (hBodyOk : ∀ {cond c d},
      initiateCoreC S b isOpk mkSid getU getBu kdfPlug =
        guardOnline S b (fun q _ =>
          letV (mkSid (hv q)) fun _ =>
          letV (getBu (hv q)) fun _ =>
          .ite cond c d) →
      (exprXPoly [.any, .flat 0, qShape, .flat 14563, .any] cond).2.2 = true ∧
      (exprXPoly [.any, .flat 0, qShape, .flat 14563, .any] cond).1.leP ⟨1000000, 1000000, 0, 0⟩ = true ∧
      (compXPoly qArity [buShapeLenOk, .flat 0, qShape, .flat 14563, .any] c).2.2 = true ∧
      (compXPoly qArity [buShapeLenOk, .flat 0, qShape, .flat 14563, .any] c).1.leP ⟨3997000000, 3998000000, 0, 150⟩ = true ∧
      (compXPoly qArity [.any, .flat 0, qShape, .flat 14563, .any] d).2.2 = true ∧
      (compXPoly qArity [.any, .flat 0, qShape, .flat 14563, .any] d).1.leP ⟨1000, 0, 0, 0⟩ = true) :
    exactX A (pqEMF w) EC
      (reSampC (pqBaseSampFn w (by omega))
        (initiateCoreC S b isOpk mkSid getU getBu kdfPlug))
      (.cons q (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hStV := hndlStateInv_valBytesLe hS hSt
  unfold initiateCoreC at hL ⊢
  refine exactX_guardOnline_le S b _ _ ?_
  rw [exactX_letV, exactX_letV]
  set ρ0 : Env [qT, hndlStateT S, keyIndQT S] := .cons q (.cons st (.cons rawQ .nil))
  have hρ0 : EnvShapeLe n [qShape, .flat 14563, .any] ρ0 := ⟨hqS, hStV, trivial, trivial⟩
  have hL0 := hL.2.1
  have hX1 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ0 hρ0 hL0.1 hSidOk.1).1.trans
    (XPoly.eval_le_of_leP hSidOk.2 (activeMOn S b) n)
  set sidV := (mkSid (hv (Var.zero : Var [qT, hndlStateT S, keyIndQT S] qT))).eval ρ0
  have hSidV : ValBytesLe 0 (_root_.ReductionDsl.sidT S) sidV := sid_valBytesLe hS sidV
  set ρ1 := Env.cons sidV ρ0
  have hρ1 : EnvShapeLe n [.flat 0, qShape, .flat 14563, .any] ρ1 := ⟨hSidV, hρ0⟩
  have hX2 := (exprXPoly_sound hw (activeMOn S b) n _ _ ρ1 hρ1 hL0.2.1 hBuOk.1).1.trans
    (XPoly.eval_le_of_leP hBuOk.2 (activeMOn S b) n)
  set buV := (getBu (.var (.succ .zero))).eval ρ1
  set ρ2 := Env.cons buV ρ1
  have hSig := hSigLe sidV
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hBodyOk rfl
  have hIte := exactX_ite_branch_le hw qArity ctx (activeMOn S b) n _ _ _
    [.any, .flat 0, qShape, .flat 14563, .any]
    [buShapeLenOk, .flat 0, qShape, .flat 14563, .any]
    [.any, .flat 0, qShape, .flat 14563, .any]
    ρ2 ⟨1000000, 1000000, 0, 0⟩ ⟨3997000000, 3998000000, 0, 150⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hρ1⟩
    (fun hc => by
      simp only [Expr.eval, Bool.and_eq_true, decide_eq_true_eq, ePbLen, pqOp, hv,
        ActiveProgs.HExt.wk, pqAtomicOps, _root_.ReductionDsl.AtomicPureOp.eval,
        ActiveProgs.buIkB, ActiveProgs.buSpkB, ActiveProgs.buPqspkB, ActiveProgs.buOpkB?,
        ρ2, Env.get] at hc
      have h1 : buV.1.length = 32 := hc.2.1.1
      have h2 : buV.2.2.1.length = 32 := hc.2.1.2.1
      have h3 : buV.2.2.2.2.2.2.1.length = kyberPkLen := hc.2.1.2.2.1
      have h4 := hc.2.1.2.2.2
      have hOpk : ValBytesLe 32 (.opt (.prod PU32 (PB 32))) buV.2.2.2.2.1 := by
        cases hOp : buV.2.2.2.2.1 with
        | none => trivial
        | some p =>
            rw [hOp] at h4
            simp only [decide_eq_true_eq] at h4
            exact ⟨trivial, le_of_eq h4⟩
      have hBuVal : buShapeLenOk.val n _root_.ReductionDsl.bundleT buV :=
        ⟨le_of_eq h1, trivial, le_of_eq h2, hSig.1, hOpk, trivial,
          by change buV.2.2.2.2.2.2.1.length ≤ 1568; unfold kyberPkLen at h3; omega,
          hSig.2⟩
      exact ⟨hBuVal, hρ1⟩)
    (fun _ => ⟨trivial, hρ1⟩)
    hL0.2.2 hb1 hb2 hb3 hb4 hb5 hb6
  have hSum : XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
      (XPoly.eval ⟨100000, 0, 0, 0⟩ (activeMOn S b) n +
        (XPoly.eval ⟨1000000, 1000000, 0, 0⟩ (activeMOn S b) n +
          max (XPoly.eval ⟨3997000000, 3998000000, 0, 150⟩ (activeMOn S b) n)
              (XPoly.eval ⟨1000, 0, 0, 0⟩ (activeMOn S b) n))) ≤
      kind0Cap.eval (activeMOn S b) n := by
    simp only [XPoly.eval, kind0Cap]; omega
  exact (Nat.add_le_add hX1 (Nat.add_le_add hX2 hIte)).trans hSum

private theorem bu_sigs_encode_le_of_encQ {n : ℕ}
    {bu : _root_.SignalPqxdh.PreKeyBundleInput}
    (hBu : (BitCodec.encode bu).length ≤ n) :
    (BitCodec.encode bu.spkSig).length ≤ n ∧ (BitCodec.encode bu.pqspkSig).length ≤ n := by
  have hg := preKeyBundle_bytes_encode_len_ge bu
  have h1 := bytes_encode_length bu.spkSig
  have h2 := bytes_encode_length bu.pqspkSig
  exact ⟨by omega, by omega⟩

private def qShapeInit : BShape := .pair (.flat 0) (.pair (.flat 0) .any)
private def qShapeAccept : BShape := .pair (.flat 0) (.pair (.flat 0) (.pair (.flat 0) .any))

set_option maxHeartbeats 800000 in
private theorem exactX_kemCcaHandle_step {S : Setup} {b : QueryBudget}
    (roMode allowRevealDh : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      if keyIndQueryKind q = 0 then kind0Cap.eval (activeMOn S b) n
      else (XPoly.mk 9100000 0 0 49).eval (activeMOn S b) n := by
  intro hw0
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11, hL12, hL13⟩ :=
    compLoopLe_dispatchKeyIndQ_elim S (hndlKemCcaHandleC_loopLe S b roMode allowRevealDh)
  have hStV := hndlStateInv_valBytesLe hS hSt
  have hCtx := queryXCtx_kemCca hWin
  unfold hndlKemCcaHandleC
  refine (le_of_eq (dispatchKeyIndQ_exactX (C := kemCcaOracle) (pqBaseSampFn w hw0)
    (A := hndlKemCcaNativeAns keyIndAnsCap) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ st q)).trans ?_
  cases q with
  | initPrin u =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (initPrinArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨hS.1, hStV, trivial, trivial⟩ hL0 (kem_arm0_xCheck S b)
  | corruptIK u =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (corruptIKArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨hS.1, hStV, trivial, trivial⟩ hL1 (kem_arm1_xCheck S b)
  | genSPK u j =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (genSpkArm S b true) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1⟩, hStV, trivial, trivial⟩ hL2 (kem_arm2_xCheck S b)
  | genOPK u j o =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (genOPKArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1, hS.2.2.1⟩, hStV, trivial, trivial⟩ hL3 (kem_arm3_xCheck S b)
  | initiateOPK u i bu =>
      simp only [keyIndQueryKind, ↓reduceIte]
      have hBuLen : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤
            ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
          change (BitCodec.encode bu).length ≤
            (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
              BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      refine exactX_initiateCore_le hWin.1 kemCcaQueryArity hCtx S b true _ _ _ _ hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.1, trivial⟩) _ (fun _ => bu_sigs_encode_le_of_encQ hBuLen)
        hL4
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | initiateNoOPK u i bu =>
      simp only [keyIndQueryKind, ↓reduceIte]
      have hBuLen : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤
            ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
          change (BitCodec.encode bu).length ≤
            (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
              BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      refine exactX_initiateCore_le hWin.1 kemCcaQueryArity hCtx S b false _ _ _ _ hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.2, trivial⟩) _ (fun _ => bu_sigs_encode_le_of_encQ hBuLen)
        hL5
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | acceptOPK k j o hdr =>
      simp only [keyIndQueryKind, ↓reduceIte]
      refine exactX_acceptCore_le hWin.1 kemCcaQueryArity hCtx S b true _ _ _ _ _ _ hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.1, trivial⟩) _
        hL6
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | acceptNoOPK k j l hdr =>
      simp only [keyIndQueryKind, ↓reduceIte]
      refine exactX_acceptCore_le hWin.1 kemCcaQueryArity hCtx S b false _ _ _ _ _ _ hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.2.1, trivial⟩) _
        hL7
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | testSession sid =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (testSessionArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨sid_valBytesLe hS _, hStV, trivial, trivial⟩ hL8
        (kem_arm8_xCheck S b)
  | roQuery sec =>
      have hk1 : keyIndQueryKind (S := S) (.roQuery sec) ≠ 0 := by simp [keyIndQueryKind]
      simp only [hk1, ↓reduceIte]
      have hSecLe : (BitCodec.encode sec).length ≤ n := by
        have h1 := keyIndGame_encQ_roQuery_len_ge S sec
        have h2 := bytes_encode_length sec
        omega
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (roQueryArm S roMode) [.sig, .flat 14563, .any] _ ⟨9100000, 0, 0, 49⟩
        ⟨hSecLe, hStV, trivial, trivial⟩ hL9
        (kem_arm9_xCheck S roMode)
  | revealDhSecrets =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (revealDhSecretsArm S b allowRevealDh) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨trivial, hStV, trivial, trivial⟩ hL10
        (kem_arm10_xCheck S b allowRevealDh)
  | revealSessionKey sid =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (revealSessionKeyArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨sid_valBytesLe hS _, hStV, trivial, trivial⟩
        hL11 (kem_arm11_xCheck S b)
  | registerKey sk =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_registerKeyArm_le hWin.1 kemCcaQueryArity hCtx S b hS hSt sk _
        hL12
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | revealSpkSk u j =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 kemCcaQueryArity hCtx (activeMOn S b) n
        (revealSpkSkArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1⟩, hStV, trivial, trivial⟩
        hL13 (kem_arm13_xCheck S b)

set_option maxHeartbeats 800000 in
private theorem exactX_hkdfPrfHandle_step {S : Setup} {b : QueryBudget}
    (roMode allowRevealDh : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfHandleC S b roMode allowRevealDh))
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      if keyIndQueryKind q = 0 then kind0Cap.eval (activeMOn S b) n
      else (XPoly.mk 9100000 0 0 49).eval (activeMOn S b) n := by
  intro hw0
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11, hL12, hL13⟩ :=
    compLoopLe_dispatchKeyIndQ_elim S (hndlHkdfPrfHandleC_loopLe S b roMode allowRevealDh)
  have hStV := hndlStateInv_valBytesLe hS hSt
  have hCtx := queryXCtx_hkdfPrf hWin
  unfold hndlHkdfPrfHandleC
  refine (le_of_eq (dispatchKeyIndQ_exactX (C := hkdfPrfOracle) (pqBaseSampFn w hw0)
    (A := hndlHkdfPrfNativeAns keyIndAnsCap) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ st q)).trans ?_
  cases q with
  | initPrin u =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (initPrinArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨hS.1, hStV, trivial, trivial⟩ hL0 (hkdf_arm0_xCheck S b)
  | corruptIK u =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (corruptIKArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨hS.1, hStV, trivial, trivial⟩ hL1 (hkdf_arm1_xCheck S b)
  | genSPK u j =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (genSpkArm S b false) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1⟩, hStV, trivial, trivial⟩ hL2 (hkdf_arm2_xCheck S b)
  | genOPK u j o =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (genOPKArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1, hS.2.2.1⟩, hStV, trivial, trivial⟩ hL3 (hkdf_arm3_xCheck S b)
  | initiateOPK u i bu =>
      simp only [keyIndQueryKind, ↓reduceIte]
      have hBuLen : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤
            ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
          change (BitCodec.encode bu).length ≤
            (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
              BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      refine exactX_initiateCore_le hWin.1 hkdfPrfQueryArity hCtx S b true _ _ _ _ hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.1, trivial⟩) _ (fun _ => bu_sigs_encode_le_of_encQ hBuLen)
        hL4
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | initiateNoOPK u i bu =>
      simp only [keyIndQueryKind, ↓reduceIte]
      have hBuLen : (BitCodec.encode bu).length ≤ n := by
        have h1 : (BitCodec.encode bu).length ≤
            ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
          change (BitCodec.encode bu).length ≤
            (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
              BitCodec.encode bu).length
          simp only [List.length_append]; omega
        omega
      refine exactX_initiateCore_le hWin.1 hkdfPrfQueryArity hCtx S b false _ _ _ _ hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.2, trivial⟩) _ (fun _ => bu_sigs_encode_le_of_encQ hBuLen)
        hL5
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | acceptOPK k j o hdr =>
      simp only [keyIndQueryKind, ↓reduceIte]
      refine exactX_acceptCore_le hWin.1 hkdfPrfQueryArity hCtx S b true _ _ _ _ _ _ hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.1, trivial⟩) _
        hL6
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | acceptNoOPK k j l hdr =>
      simp only [keyIndQueryKind, ↓reduceIte]
      refine exactX_acceptCore_le hWin.1 hkdfPrfQueryArity hCtx S b false _ _ _ _ _ _ hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.2.1, trivial⟩) _
        hL7
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
          by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | testSession sid =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (testSessionArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨sid_valBytesLe hS _, hStV, trivial, trivial⟩ hL8
        (hkdf_arm8_xCheck S b)
  | roQuery sec =>
      have hk1 : keyIndQueryKind (S := S) (.roQuery sec) ≠ 0 := by simp [keyIndQueryKind]
      simp only [hk1, ↓reduceIte]
      have hSecLe : (BitCodec.encode sec).length ≤ n := by
        have h1 := keyIndGame_encQ_roQuery_len_ge S sec
        have h2 := bytes_encode_length sec
        omega
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (roQueryArm S roMode) [.sig, .flat 14563, .any] _ ⟨9100000, 0, 0, 49⟩
        ⟨hSecLe, hStV, trivial, trivial⟩ hL9
        (hkdf_arm9_xCheck S roMode)
  | revealDhSecrets =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (revealDhSecretsArm S b allowRevealDh) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨trivial, hStV, trivial, trivial⟩ hL10
        (hkdf_arm10_xCheck S b allowRevealDh)
  | revealSessionKey sid =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (revealSessionKeyArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨sid_valBytesLe hS _, hStV, trivial, trivial⟩
        hL11 (hkdf_arm11_xCheck S b)
  | registerKey sk =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_registerKeyArm_le hWin.1 hkdfPrfQueryArity hCtx S b hS hSt sk _
        hL12
        (fun h => by cases h; exact ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl⟩)
  | revealSpkSk u j =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_of_compXPoly hWin.1 hkdfPrfQueryArity hCtx (activeMOn S b) n
        (revealSpkSkArm S b) [.flat 0, .flat 14563, .any] _ kind0Cap
        ⟨⟨hS.1, hS.2.1⟩, hStV, trivial, trivial⟩
        hL13 (hkdf_arm13_xCheck S b)

/-- Kind-0 (online) `exactX` bound (`≤ 3999000000 * (activeMOn S b + 1) + 150 * (n + 1)`) for
`hndlKemCcaRunRed.handle`. -/
theorem exactX_kemCcaHandle_kind0_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n)
    (hk : keyIndQueryKind q = 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      3999000000 * (activeMOn S b + 1) + 150 * (n + 1) := by
  intro hw0
  have h := exactX_kemCcaHandle_step roMode allowRevealDh hWin hS hSt q hq
  simp only [hk, ↓reduceIte] at h
  exact h.trans (by simp only [XPoly.eval, kind0Cap]; omega)

/-- Kind-1 (`.roQuery`) `exactX` bound (`≤ 49 * (n + 1) + 9100000`) for
`hndlKemCcaRunRed.handle`. -/
theorem exactX_kemCcaHandle_kind1_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n)
    (hk : keyIndQueryKind q ≠ 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      49 * (n + 1) + 9100000 := by
  intro hw0
  have h := exactX_kemCcaHandle_step roMode allowRevealDh hWin hS hSt q hq
  simp only [hk, ↓reduceIte] at h
  exact h.trans (by simp only [XPoly.eval]; omega)

/-- Kind-0 (online) `exactX` bound (`≤ 3999000000 * (activeMOn S b + 1) + 150 * (n + 1)`) for
`hndlHkdfPrfRunRed.handle`. -/
theorem exactX_hkdfPrfHandle_kind0_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n)
    (hk : keyIndQueryKind q = 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      3999000000 * (activeMOn S b + 1) + 150 * (n + 1) := by
  intro hw0
  have h := exactX_hkdfPrfHandle_step roMode allowRevealDh hWin hS hSt q hq
  simp only [hk, ↓reduceIte] at h
  exact h.trans (by simp only [XPoly.eval, kind0Cap]; omega)

/-- Kind-1 (`.roQuery`) `exactX` bound (`≤ 49 * (n + 1) + 9100000`) for
`hndlHkdfPrfRunRed.handle`. -/
theorem exactX_hkdfPrfHandle_kind1_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n)
    (hk : keyIndQueryKind q ≠ 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      49 * (n + 1) + 9100000 := by
  intro hw0
  have h := exactX_hkdfPrfHandle_step roMode allowRevealDh hWin hS hSt q hq
  simp only [hk, ↓reduceIte] at h
  exact h.trans (by simp only [XPoly.eval]; omega)

end ClosedExactX

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX

