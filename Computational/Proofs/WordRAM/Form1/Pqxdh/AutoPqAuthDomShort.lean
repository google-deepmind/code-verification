/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

/-!
# Shared `LegWP` / `CompOK` / `dispatchAuthQ` / `RoBothAvlInv` Machinery (`AutoPqAuthDomShort`)

Untrusted, proof-side only (`std3` axioms only). Factors the common query-length predicates,
`avlHStep`, `LegWP` combinators, `CompOK` combinators, `roShadowStepC` / `roRootShadowStepC` /
`syncRoBothC` wrappers, `dispatchAuthQ_ok`, and clamp-transfer adapters shared by
`AuthShcrDomShort` and `AuthCpaDomShort`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes F_X25519 Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (PTag pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface compRename embedCtx embedEnv embedTy
  embedVal_projVal exprRename exprRename_eval mapComp mapExpr projVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy
  authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ liftExpr1 liftExpr2 roAvlTy roBothAvlTy
  roListAtomicTy roRootAvlTy roRootListAtomicTy roRootShadowStepC roShadowStepC syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow1
  liftAuthPrim1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (NoVarLenPrimB authQ_send_recv_short
  compQFit_liftAuthPrim_of_noVarLen compQFit_rename compQFit_shadowArmC compQFit_shadowBind2C
  compQFit_shadowBindC compQFit_shadowInitC gsupp_shadowArmC gsupp_shadowBind2C gsupp_shadowBindC
  gsupp_shadowInitC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (compQFit_liftAuthPrim1
  mem_gsupp_liftAuthPrim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP legWP_sound pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (authPrimAnsAG
  nativeAnsAG_kemDecaps_le nativeAnsAG_kemEncaps_le nativeAnsAG_x25519_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv compQFit_of_queriesNone roRootShadowStepC_preserves
  roRootShadowStepC_queriesNone roShadowStepC_preserves roShadowStepC_queriesNone
  syncRoBothC_compQFit syncRoBothC_preserves)

/-! ## 1. `avlHStep`, `AuthQueryShort`, & Byte-Length Helpers -/

/-- Inductive height ceiling matching `RoBothAvlReach`'s `syncRoBothC_preserves`. -/
@[expose] def avlHStep (cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max 1 (avlHStep cap k) + 2 * avlHeightCap cap

theorem avlHStep_mono (cap : ℕ) {a b : ℕ} (h : a ≤ b) : avlHStep cap a ≤ avlHStep cap b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
      refine ih.trans ?_
      change _ ≤ max 1 _ + 2 * avlHeightCap cap
      omega

/-- Compact query-length predicate on `AuthQuery S`, immediately implied by
`((authGame S).encQ q).length ≤ n`. -/
@[expose] def AuthQueryShort (B_spqr B_pt B_ct L_ro : ℕ) {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ m0 m1 => m0.length ≤ B_pt ∧ m1.length ≤ B_pt
  | .sendNoOPK _ _ _ m0 m1 => m0.length ≤ B_pt ∧ m1.length ≤ B_pt
  | .recvOPK _ _ _ msg => msg.pqRatchetMsg.length ≤ B_spqr ∧ msg.aeadCt.length ≤ B_ct
  | .recvNoOPK _ _ _ msg => msg.pqRatchetMsg.length ≤ B_spqr ∧ msg.aeadCt.length ≤ B_ct
  | .roQuery sec => sec.length ≤ L_ro
  | .roRootQuery rk dh => rk.length ≤ L_ro ∧ dh.length ≤ L_ro
  | _ => True

theorem authQueryShort_of_encQ {S : Setup} {n : ℕ} (q : AuthQuery S)
    (hn : ((authGame S).encQ q).length ≤ n) :
    AuthQueryShort (n / 9) (n / 9) (n / 9) (n / 9) q := by
  have hsr := authQ_send_recv_short q hn
  cases q with
  | sendOPK u i bu m0 m1 => exact hsr.1 u i bu m0 m1 rfl
  | sendNoOPK u i bu m0 m1 => exact hsr.2.1 u i bu m0 m1 rfl
  | recvOPK u j o msg => exact hsr.2.2.1 u j o msg rfl
  | recvNoOPK u j l msg => exact hsr.2.2.2 u j l msg rfl
  | roQuery sec =>
      have hq : BitCodec.encode (AuthQuery.roQuery (S := S) sec) =
          BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
      have hlen : (BitCodec.encode (AuthQuery.roQuery (S := S) sec)).length ≤ n := hn
      rw [hq, List.length_append] at hlen
      have hs := bytes_encode_length sec
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  | roRootQuery rk dh =>
      have hq : BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh) =
          BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh := rfl
      have hlen : (BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh)).length ≤ n := hn
      rw [hq, List.length_append, List.length_append] at hlen
      have h1 := bytes_encode_length rk
      have h2 := bytes_encode_length dh
      exact ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩
  | _ => trivial

theorem f_x25519_length : F_X25519.length = 32 := rfl

@[expose] def optBytesLen : Option Bytes → ℕ
  | none => 0
  | some d => d.length

theorem ite_bytes_len_le (c1 c2 : Bool) (m0 m1 : Bytes) :
    (if c1 then (if c2 then m1 else m0) else m0).length ≤ max m0.length m1.length := by
  cases c1 <;> cases c2 <;> [exact Nat.le_max_left _ _; exact Nat.le_max_left _ _;
    exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]

theorem mem_of_head_eq_some {α : Type} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => cases h
  | cons a as => cases h; exact List.mem_cons_self

/-! ## 2. `LegWP` Combinators -/

theorem legWP_ite {b : Bool} {P Q : Prop} (ht : P) (hf : Q) : (if (b = true) then P else Q) := by
  by_cases h : b = true
  · simpa [h] using ht
  · simpa [h] using hf

theorem legWP_bind {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a} {k : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : LegWP gAns gQ c ρ R) (hk : ∀ x, R x → LegWP gAns gQ k (.cons x ρ) P) :
    LegWP gAns gQ (.bind c k) ρ P :=
  LegWP.mono c hk hc

theorem legWP_letC {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : a.denote, x = e.eval ρ → LegWP gAns gQ k (.cons x ρ) P) :
    LegWP gAns gQ (.bind (.ret e) k) ρ P :=
  hk (e.eval ρ) rfl

theorem legWP_iteC {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (hc : LegWP gAns gQ c ρ P) (hd : LegWP gAns gQ d ρ P) :
    LegWP gAns gQ (.ite b c d) ρ P := by
  dsimp only [LegWP]; cases b.eval ρ <;> [exact hd; exact hc]

theorem legWP_caseOptC {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ t}
    {s : Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hn : LegWP gAns gQ n ρ P) (hs : ∀ x, LegWP gAns gQ s (.cons x ρ) P) :
    LegWP gAns gQ (.caseOpt e n s) ρ P := by
  dsimp only [LegWP]; cases e.eval ρ with | none => exact hn | some x => exact hs x

theorem legWP_caseOpt_eq {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {n : Comp pqxdhOps pqPrimIface Γ t}
    {s : Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hn : e.eval ρ = none → LegWP gAns gQ n ρ P)
    (hs : ∀ x, e.eval ρ = some x → LegWP gAns gQ s (.cons x ρ) P) :
    LegWP gAns gQ (.caseOpt e n s) ρ P := by
  dsimp only [LegWP]; cases he : e.eval ρ with | none => exact hn he | some x => exact hs x he

theorem legWP_caseSumC {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {r : Comp pqxdhOps pqPrimIface (b :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hl : ∀ x, LegWP gAns gQ l (.cons x ρ) P) (hr : ∀ y, LegWP gAns gQ r (.cons y ρ) P) :
    LegWP gAns gQ (.caseSum e l r) ρ P := by
  dsimp only [LegWP]; cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y

theorem legWP_caseSum_eq {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a b t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {l : Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {r : Comp pqxdhOps pqPrimIface (b :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hl : ∀ x, e.eval ρ = .inl x → LegWP gAns gQ l (.cons x ρ) P)
    (hr : ∀ y, e.eval ρ = .inr y → LegWP gAns gQ r (.cons y ρ) P) :
    LegWP gAns gQ (.caseSum e l r) ρ P := by
  dsimp only [LegWP]; cases he : e.eval ρ with | inl x => exact hl x he | inr y => exact hr y he

theorem legWP_findM {gAns : ∀ g : PTag, g.dom.denote → g.cod.denote → Prop}
    {gQ : ∀ g : PTag, g.dom.denote → Prop} {Γ : List (Ty pqSig)} {a : Ty pqSig}
    {K : ℕ} {l : Expr pqxdhOps Γ (.list a)} {p : Comp pqxdhOps pqPrimIface (a :: Γ) .bool}
    {ρ : Env Γ}
    (hp : ∀ x ∈ l.eval ρ, LegWP gAns gQ p (.cons x ρ) (fun _ => True)) :
    LegWP gAns gQ (.findM K l p) ρ (fun res => ∀ x : a.denote, res = some x → x ∈ l.eval ρ) := by
  dsimp only [LegWP]
  refine ⟨hp, ?_, ?_⟩
  · intro _ h; cases h
  · intro x hx _ h; cases h; exact hx

/-! ## 3. Atomic Extractors, `liftExpr1/2`, & `CompOK` Combinators -/

theorem pullAns_x25519_le (capG : AuthPTag → ℕ) (q : Bytes × Bytes) :
    ∀ r, pullAns (authPrimAnsAG capG) .x25519 q r → r.length ≤ capG (.inl .x25519) / 9 := by
  intro r hr; have h := nativeAnsAG_x25519_le (x := q) hr; omega

theorem pullAns_kemEncaps_le (capG : AuthPTag → ℕ) (q : Bytes × Bytes) (sc : Bytes × Bytes)
    (h : pullAns (authPrimAnsAG capG) .kemEncaps q (some sc)) :
    sc.1.length ≤ capG (.inl .kemEncaps) / 9 := by
  have hl := nativeAnsAG_kemEncaps_le (x := q) (ss := sc.1) (ct := sc.2) h; omega

theorem pullAns_kemDecaps_le (capG : AuthPTag → ℕ) (q : Bytes × Bytes) (ss : Bytes)
    (h : pullAns (authPrimAnsAG capG) .kemDecaps q (some ss)) :
    ss.length ≤ capG (.inl .kemDecaps) / 9 := by
  have hl := nativeAnsAG_kemDecaps_le (x := q) (ss := ss) h; omega

theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a] (embedTy b)).eval (.cons (argE.eval ρ) .nil) := by
  dsimp only [liftExpr1, Expr.eval]
  exact exprRename_eval _ _ _ _ (fun | .zero => rfl | .succ v' => nomatch v')

theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      (mapExpr e : Expr pqAtomicOps [embedTy a, embedTy b] (embedTy c)).eval
        (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [show (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ from
    exprRename_eval _ _ _ _ (fun _ => rfl)]
  exact exprRename_eval _ _ _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ v') => nomatch v')

theorem mem_gsupp_comp_ret {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure h

/-- Opaque `compQFit` + `gsupp` predicate on `Comp pqAtomicOps I` so `CompOK.*` combinators
compose directly on `Comp` syntax without kernel `isDefEq` unfolding `wireEval` / `wireSpec`. -/
def CompOK {ι : Type} {T : _root_.OracleSpec ι} (I : Iface pqAtomicSig T)
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  compQFit A Q c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), P y

theorem CompOK.of_pair {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : compQFit A Q c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), P y) :
    CompOK I A Q c ρ P := h

theorem CompOK.out {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : CompOK I A Q c ρ P) :
    compQFit A Q c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), P y := h

theorem CompOK.ret {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : CompOK I A Q (.ret e) ρ P :=
  ⟨trivial, fun _ hy => (mem_gsupp_pure hy).symm ▸ h⟩

theorem CompOK.bind {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : CompOK I A Q c ρ R)
    (hk : ∀ x, R x → CompOK I A Q k (.cons x ρ) P) :
    CompOK I A Q (.bind c k) ρ P :=
  ⟨⟨hc.1, fun x hx => (hk x (hc.2 x hx)).1⟩,
   fun y hy => by rcases mem_gsupp_bind hy with ⟨x, hx, hyk⟩; exact (hk x (hc.2 x hx)).2 y hyk⟩

theorem CompOK.letC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {P : b.denote → Prop}
    (hk : CompOK I A Q k (.cons (e.eval ρ) ρ) P) :
    CompOK I A Q (.bind (.ret e) k) ρ P :=
  CompOK.bind (R := fun x => x = e.eval ρ) (CompOK.ret rfl) (fun _ hx => hx.symm ▸ hk)

theorem CompOK.ite {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t}
    {ρ : Env Γ} {P : t.denote → Prop}
    (ht : b.eval ρ = true → CompOK I A Q c ρ P)
    (hf : b.eval ρ = false → CompOK I A Q d ρ P) :
    CompOK I A Q (.ite b c d) ρ P := by
  unfold CompOK
  cases hb : b.eval ρ with
  | false =>
      have h := hf hb
      exact ⟨by simpa only [compQFit, hb, Bool.false_eq_true, ↓reduceIte] using h.1,
        fun y hy => h.2 y (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hy)⟩
  | true =>
      have h := ht hb
      exact ⟨by simpa only [compQFit, hb, ↓reduceIte] using h.1,
        fun y hy => h.2 y (by simpa only [wireEval, hb, ↓reduceIte] using hy)⟩

theorem CompOK.caseOpt {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ b}
    {s : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → CompOK I A Q n ρ P)
    (hs : ∀ x, e.eval ρ = some x → CompOK I A Q s (.cons x ρ) P) :
    CompOK I A Q (.caseOpt e n s) ρ P := by
  unfold CompOK
  cases he : e.eval ρ with
  | none =>
      have h := hn he
      exact ⟨by simpa only [compQFit, he] using h.1,
        fun y hy => h.2 y (by simpa only [wireEval, he] using hy)⟩
  | some x =>
      have h := hs x he
      exact ⟨by simpa only [compQFit, he] using h.1,
        fun y hy => h.2 y (by simpa only [wireEval, he] using hy)⟩

theorem CompOK.caseSum {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)}
    {l : Comp pqAtomicOps I (a :: Γ) c} {r : Comp pqAtomicOps I (b :: Γ) c}
    {ρ : Env Γ} {P : c.denote → Prop}
    (hl : ∀ x, e.eval ρ = .inl x → CompOK I A Q l (.cons x ρ) P)
    (hr : ∀ y, e.eval ρ = .inr y → CompOK I A Q r (.cons y ρ) P) :
    CompOK I A Q (.caseSum e l r) ρ P := by
  unfold CompOK
  cases he : e.eval ρ with
  | inl x =>
      have h := hl x he
      exact ⟨by simpa only [compQFit, he] using h.1,
        fun z hz => h.2 z (by simpa only [wireEval, he] using hz)⟩
  | inr y =>
      have h := hr y he
      exact ⟨by simpa only [compQFit, he] using h.1,
        fun z hz => h.2 z (by simpa only [wireEval, he] using hz)⟩

theorem CompOK.inl_bind {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {mC : Comp pqAtomicOps I Γ a} {ρ : Env Γ}
    {P : a.denote → Prop} {PL : a.denote → Prop} {PR : b.denote → Prop}
    (h : compQFit A Q mC ρ ∧ ∀ out ∈ gsupp I A (wireEval mC ρ), P out)
    (himp : ∀ out, P out → PL out) :
    compQFit A Q (Comp.bind mC (.ret (.inl .v0)) : Comp pqAtomicOps I Γ (.sum a b)) ρ ∧
    ∀ v ∈ gsupp I A (wireEval (Comp.bind mC (.ret (.inl .v0)) : Comp pqAtomicOps I Γ (.sum a b)) ρ),
      Sum.elim PL PR v :=
  CompOK.out (CompOK.bind (CompOK.of_pair h) fun out hout => CompOK.ret (himp out hout))

theorem CompOK.shadowInitC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I Γ (.prod u σR)} {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh}
    {ρ : Env Γ} {R : (Ty.prod u σR).denote → Prop}
    {P : (Ty.prod u (Ty.prod σR sh)).denote → Prop}
    (hc : CompOK I A Q c ρ R)
    (hP : ∀ p, R p → P (p.1, (p.2, sh0.eval (.cons p ρ)))) :
    CompOK I A Q (shadowInitC c sh0) ρ P :=
  ⟨compQFit_shadowInitC A Q hc.1,
   gsupp_shadowInitC (P := fun x y z => P (x, (y, z))) A (fun p hp => hP p (hc.2 p hp))⟩

theorem CompOK.shadowArmC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R : (Ty.prod r σR).denote → Prop}
    {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (harm : CompOK I A Q arm (.cons xv (.cons p.1 ρ)) R)
    (hP : ∀ out, R out → P (out.1, (out.2, p.2))) :
    CompOK I A Q (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ)) P :=
  ⟨compQFit_shadowArmC A Q harm.1,
   gsupp_shadowArmC (P := fun x y z => P (x, (y, z))) A (fun out hout => hP out (harm.2 out hout))⟩

theorem CompOK.shadowBindC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop}
    {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : CompOK I A Q pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost : ∀ out, R₀ out →
      CompOK I A Q post (.cons out.1 (.cons xv (.cons p.1 ρ))) (fun res => P (res.1, (res.2, out.2)))) :
    CompOK I A Q (shadowBindC pre post) (.cons xv (.cons p ρ)) P :=
  ⟨compQFit_shadowBindC A Q hpre.1 (fun out hout => (hpost out (hpre.2 out hout)).1),
   gsupp_shadowBindC (P := fun x y z => P (x, (y, z))) A
     (fun out hout res hres => (hpost out (hpre.2 out hout)).2 res hres)⟩

theorem CompOK.shadowBind2C {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop} {R₁ : r₁.denote → Prop}
    {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : CompOK I A Q pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost1 : ∀ out, R₀ out → CompOK I A Q post1 (.cons out.1 (.cons xv (.cons p.1 ρ))) R₁)
    (hpost2 : ∀ out, R₀ out → ∀ rv, R₁ rv →
      CompOK I A Q post2 (.cons rv (.cons xv (.cons p.1 ρ))) (fun res => P (res.1, (res.2, out.2)))) :
    CompOK I A Q (shadowBind2C pre post1 post2) (.cons xv (.cons p ρ)) P :=
  ⟨compQFit_shadowBind2C A Q hpre.1
     (fun out hout => (hpost1 out (hpre.2 out hout)).1)
     (fun out hout rv hrv =>
       (hpost2 out (hpre.2 out hout) rv ((hpost1 out (hpre.2 out hout)).2 rv hrv)).1),
   gsupp_shadowBind2C (P := fun x y z => P (x, (y, z))) A (fun out hout rv hrv res hres =>
     (hpost2 out (hpre.2 out hout) rv ((hpost1 out (hpre.2 out hout)).2 rv hrv)).2 res hres)⟩

/-! ## 4. Shared `liftAuthPrim1`, `syncRoBothC`, `roShadowStepC`, `dropShadow1`, `dispatchAuthQ_ok`, & Clamp Adapters -/

theorem liftAuthPrim1_of_legWP (A : AnsPred pqAuthPrimIface)
    (B_spqr B_pt B_ct : ℕ) {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    {P : r.denote → Prop}
    (h : LegWP (pullAns A) (LegDomShort B_spqr B_pt B_ct) c (.cons (projVal a (e.eval ρ)) .nil) P) :
    CompOK pqAuthPrimIface A (AuthDomShort B_spqr B_pt B_ct) (liftAuthPrim1 c e) ρ
      (fun y => P (projVal r y)) := by
  have hs := legWP_sound A B_spqr B_pt B_ct c (.cons (projVal a (e.eval ρ)) .nil) h
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  rw [hEnv] at hs
  exact ⟨compQFit_liftAuthPrim1 A _ c e ρ hs.1,
    fun y hy => hs.2 y (mem_gsupp_liftAuthPrim1 A c e ρ hy)⟩

theorem syncRoBothC_compOK {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {L_key m hBnd : ℕ}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : RoBothAvlInv L_key m hBnd (roBothE.eval ρ))
    (hRoHead : ∀ kv, (roListE.eval ρ).head? = some kv →
      kv.1.length ≤ L_key ∧ DrKeyBytes32 kv.2)
    (hRootHead : ∀ kv, (rootListE.eval ρ).head? = some kv →
      (kv.1.1.length ≤ L_key ∧ kv.1.2.length ≤ L_key) ∧ Pair32Bytes32 kv.2) :
    CompOK I A Q (syncRoBothC cap roListE rootListE roBothE) ρ
      (fun both' => RoBothAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) both') :=
  ⟨syncRoBothC_compQFit A Q cap roListE rootListE roBothE ρ,
   fun _ hboth' => syncRoBothC_preserves A cap roListE rootListE roBothE ρ ht hRoHead hRootHead hboth'⟩

theorem roShadowStepC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface)
    (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (ReductionDsl.PB 192)) (ρ : Env Γ)
    (ht : RoAvlInv L_key m hBnd (tblE.eval ρ))
    (hSec : (secE.eval ρ).length ≤ L_key) :
    CompOK Ai.toIface A Q (roShadowStepC Ai cap roListE tblE secE) ρ
      (fun out => DrKeyBytes32 out.1 ∧
        RoAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
        (∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2))) :=
  ⟨compQFit_of_queriesNone A Q _ (roShadowStepC_queriesNone Ai cap roListE tblE secE) ρ,
   fun _ hout => roShadowStepC_preserves Ai A cap roListE tblE secE ρ rfl ht hSec hout⟩

theorem roRootShadowStepC_compOK {ι : Type} {T : _root_.OracleSpec ι}
    (Ai : AtomicIface T) (A : AnsPred Ai.toIface)
    (Q : ∀ g : Ai.toIface.Tag, (Ai.toIface.dom g).denote → Prop)
    (cap : ℕ) {L_key m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32))) (ρ : Env Γ)
    (ht : RoRootAvlInv L_key m hBnd (tblE.eval ρ))
    (hInp : (inpE.eval ρ).1.length ≤ L_key ∧ (inpE.eval ρ).2.length ≤ L_key) :
    CompOK Ai.toIface A Q (roRootShadowStepC Ai cap rootListE tblE inpE) ρ
      (fun out => Pair32Bytes32 out.1 ∧
        RoRootAvlInv L_key (m + 1) (max 1 hBnd + 2 * avlHeightCap cap) out.2.2 ∧
        (∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2))) :=
  ⟨compQFit_of_queriesNone A Q _ (roRootShadowStepC_queriesNone Ai cap rootListE tblE inpE) ρ,
   fun _ hout => roRootShadowStepC_preserves Ai A cap rootListE tblE inpE ρ rfl ht hInp hout⟩

theorem compQFit_dropShadow1_noVarLen (A : AnsPred pqAuthPrimIface) (B_spqr B_pt B_ct : ℕ)
    {stTy outTy : Ty pqSig} {Δ : List (Ty pqSig)}
    (c : Comp pqxdhOps pqPrimIface (stTy :: Δ) outTy) (hc : NoVarLenPrimB c = true)
    (s : (embedTy stTy).denote × roBothAvlTy.denote) (ρΔ : Env (embedCtx Δ)) :
    compQFit A (AuthDomShort B_spqr B_pt B_ct)
      (.bind (.ret (.fst .v0)) (compRename dropShadow1 (mapComp tlAuthPrim c)))
      (.cons s ρΔ) := by
  refine ⟨trivial, fun x _ => ?_⟩
  refine (compQFit_rename A (AuthDomShort B_spqr B_pt B_ct)
    (mapComp tlAuthPrim c) dropShadow1 (.cons x ρΔ) (.cons x (.cons s ρΔ))
    (fun {_} w => by cases w <;> rfl)).mpr ?_
  exact compQFit_liftAuthPrim_of_noVarLen A B_spqr B_pt B_ct c hc (.cons x ρΔ)

/-- Generic `dispatchAuthQ` routing theorem over **opaque** arm variables `a0..a11`, so checking
any single arm NEVER touches or unfolds the other 11 arms in the kernel or linter. -/
theorem dispatchAuthQ_ok {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    {P : out.denote → Prop}
    (a0 a1 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps I (ReductionDsl.PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps I (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps I (ReductionDsl.PB 32 :: Γ) out)
    (h0 : ∀ u, t = .initPrin u → compQFit A Q a0 (.cons u.val ρ) ∧
      ∀ y ∈ gsupp I A (wireEval a0 (.cons u.val ρ)), P y)
    (h1 : ∀ u, t = .corruptIK u → compQFit A Q a1 (.cons u.val ρ) ∧
      ∀ y ∈ gsupp I A (wireEval a1 (.cons u.val ρ)), P y)
    (h2 : ∀ u j, t = .genSPK u j → compQFit A Q a2 (.cons (u.val, j.val) ρ) ∧
      ∀ y ∈ gsupp I A (wireEval a2 (.cons (u.val, j.val) ρ)), P y)
    (h3 : ∀ u j o, t = .genOPK u j o → compQFit A Q a3 (.cons (u.val, (j.val, o.val)) ρ) ∧
      ∀ y ∈ gsupp I A (wireEval a3 (.cons (u.val, (j.val, o.val)) ρ)), P y)
    (h4 : ∀ u i bu m0 m1 (x : authSendQAtomicTy.denote), t = .sendOPK u i bu m0 m1 →
      x.2.2.2.1 = m0 → x.2.2.2.2 = m1 →
      compQFit A Q a4 (.cons x ρ) ∧ ∀ y ∈ gsupp I A (wireEval a4 (.cons x ρ)), P y)
    (h5 : ∀ u i bu m0 m1 (x : authSendQAtomicTy.denote), t = .sendNoOPK u i bu m0 m1 →
      x.2.2.2.1 = m0 → x.2.2.2.2 = m1 →
      compQFit A Q a5 (.cons x ρ) ∧ ∀ y ∈ gsupp I A (wireEval a5 (.cons x ρ)), P y)
    (h6 : ∀ k j o msg (x : authRecvQAtomicTy.denote), t = .recvOPK k j o msg →
      x.2.2.2.2.2.1 = msg.pqRatchetMsg → x.2.2.2.2.2.2 = msg.aeadCt →
      compQFit A Q a6 (.cons x ρ) ∧ ∀ y ∈ gsupp I A (wireEval a6 (.cons x ρ)), P y)
    (h7 : ∀ k j l msg (x : authRecvQAtomicTy.denote), t = .recvNoOPK k j l msg →
      x.2.2.2.2.2.1 = msg.pqRatchetMsg → x.2.2.2.2.2.2 = msg.aeadCt →
      compQFit A Q a7 (.cons x ρ) ∧ ∀ y ∈ gsupp I A (wireEval a7 (.cons x ρ)), P y)
    (h8 : ∀ sec, t = .roQuery sec →
      compQFit A Q a8 (.cons sec ρ) ∧ ∀ y ∈ gsupp I A (wireEval a8 (.cons sec ρ)), P y)
    (h9 : ∀ rk dh, t = .roRootQuery rk dh →
      compQFit A Q a9 (.cons (rk, dh) ρ) ∧ ∀ y ∈ gsupp I A (wireEval a9 (.cons (rk, dh) ρ)), P y)
    (h10 : t = .revealDhSecrets →
      compQFit A Q a10 (.cons () ρ) ∧ ∀ y ∈ gsupp I A (wireEval a10 (.cons () ρ)), P y)
    (h11 : ∀ sk, t = .registerKey sk →
      compQFit A Q a11 (.cons sk ρ) ∧ ∀ y ∈ gsupp I A (wireEval a11 (.cons sk ρ)), P y) :
    compQFit A Q (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ ∧
      ∀ y ∈ gsupp I A (wireEval (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ), P y := by
  have wk_ok : ∀ {a : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)}
      (arm : Comp pqAtomicOps I (a :: Γ) out) (x : a.denote) (ρ' : Env Δ)
      (hfn : ∀ {z}, Var Γ z → Var Δ z)
      (heq : ∀ {z} (w : Var Γ z), ρ'.get (hfn w) = ρ.get w),
      (compQFit A Q arm (.cons x ρ) ∧ ∀ y ∈ gsupp I A (wireEval arm (.cons x ρ)), P y) →
      let ren : ∀ {z}, Var (a :: Γ) z → Var (a :: Δ) z := fun
        | .zero => .zero
        | .succ w' => .succ (hfn w')
      compQFit A Q (compRename ren arm) (.cons x ρ') ∧
      ∀ y ∈ gsupp I A (wireEval (compRename ren arm) (.cons x ρ')), P y := by
    intro a Δ arm x ρ' hfn heq ⟨hqf, hgs⟩ ren
    have hvar : ∀ {z} (w : Var (a :: Γ) z),
        (Env.cons x ρ').get (ren w) = (Env.cons x ρ).get w := by
      intro z w; cases w with | zero => rfl | succ w' => exact heq w'
    refine ⟨(compQFit_rename A Q arm ren (.cons x ρ) (.cons x ρ') hvar).mpr hqf, fun y hy => ?_⟩
    rw [wireEval_rename (I := I) arm ren (.cons x ρ) (.cons x ρ') hvar] at hy
    exact hgs y hy
  have hres : ∀ {q0 : authQueryAtomicTy.denote},
      q0 = qE.eval ρ → q0 = (authCodec S).qenc t →
      compQFit A Q (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ ∧
        ∀ y ∈ gsupp I A (wireEval (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ),
          P y := by
    intro q0 _ _
    unfold dispatchAuthQ
    simp only [compQFit, wireEval]
    rw [hQ]
    cases t with
    | initPrin u => exact h0 u rfl
    | corruptIK u => exact wk_ok a1 _ _ _ (fun _ => rfl) (h1 u rfl)
    | genSPK u j => exact wk_ok a2 _ _ _ (fun _ => rfl) (h2 u j rfl)
    | genOPK u j o => exact wk_ok a3 _ _ _ (fun _ => rfl) (h3 u j o rfl)
    | sendOPK u i bu m0 m1 => exact wk_ok a4 _ _ _ (fun _ => rfl) (h4 u i bu m0 m1 _ rfl rfl rfl)
    | sendNoOPK u i bu m0 m1 => exact wk_ok a5 _ _ _ (fun _ => rfl) (h5 u i bu m0 m1 _ rfl rfl rfl)
    | recvOPK k j o msg => exact wk_ok a6 _ _ _ (fun _ => rfl) (h6 k j o msg _ rfl rfl rfl)
    | recvNoOPK k j l msg => exact wk_ok a7 _ _ _ (fun _ => rfl) (h7 k j l msg _ rfl rfl rfl)
    | roQuery sec => exact wk_ok a8 _ _ _ (fun _ => rfl) (h8 sec rfl)
    | roRootQuery rk dh => exact wk_ok a9 _ _ _ (fun _ => rfl) (h9 rk dh rfl)
    | revealDhSecrets => exact wk_ok a10 _ _ _ (fun _ => rfl) (h10 rfl)
    | registerKey sk => exact wk_ok a11 _ _ _ (fun _ => rfl) (h11 sk rfl)
  exact hres rfl hQ

/-- Generic `compQFit` + `gsupp` transfer across a 1-arg clamping let-binding
`.bind (.ret e) (compRename ren c)` (`clampPhase1` on `init`). -/
theorem compQFit_gsupp_let_ren1 (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {rIn out : Ty pqAtomicSig} (e : Expr pqAtomicOps [rIn] rIn)
    (ren : ∀ {u : Ty pqAtomicSig}, Var [rIn] u → Var [rIn, rIn] u)
    (c : Comp pqAtomicOps pqAuthPrimIface [rIn] out)
    (x : rIn.denote) {P : out.denote → Prop}
    (hren : ren (.zero : Var [rIn] rIn) = .zero)
    (hc : compQFit A Q c (.cons (e.eval (.cons x .nil)) .nil))
    (hs : ∀ y ∈ gsupp pqAuthPrimIface A (wireEval c (.cons (e.eval (.cons x .nil)) .nil)), P y) :
    compQFit A Q (.bind (.ret e) (compRename ren c)) (.cons x .nil) ∧
    ∀ y ∈ gsupp pqAuthPrimIface A (wireEval (.bind (.ret e) (compRename ren c)) (.cons x .nil)),
      P y := by
  refine CompOK.out (CompOK.letC ?_)
  have hvar : ∀ {z} (w : Var [rIn] z),
      (Env.cons (e.eval (.cons x .nil)) (.cons x .nil)).get (ren w) =
        (Env.cons (e.eval (.cons x .nil)) .nil).get w := by
    intro z w; cases w with | zero => rw [hren]; rfl | succ w' => nomatch w'
  refine ⟨(compQFit_rename A Q c ren _ _ hvar).mpr hc, fun y hy => ?_⟩
  change y ∈ gsupp pqAuthPrimIface A
    (wireEval (compRename ren c) (.cons (e.eval (.cons x .nil)) (.cons x .nil))) at hy
  rw [wireEval_rename (I := pqAuthPrimIface) c ren _ _ hvar] at hy
  exact hs y hy

/-- Generic `compQFit` + `gsupp` transfer across a 3rd-arg clamping let-binding
`.bind (.ret e) (compRename ren c)` (`clampPhase3` on `resume` and `finish`). -/
theorem compQFit_gsupp_let_ren3 (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {t₀ t₁ rIn2 out : Ty pqAtomicSig} (e : Expr pqAtomicOps [t₀, t₁, rIn2] rIn2)
    (ren : ∀ {u : Ty pqAtomicSig}, Var [t₀, t₁, rIn2] u → Var [rIn2, t₀, t₁, rIn2] u)
    (c : Comp pqAtomicOps pqAuthPrimIface [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) {P : out.denote → Prop}
    (hren0 : ren (.zero : Var [t₀, t₁, rIn2] t₀) = .succ .zero)
    (hren1 : ren (.succ .zero : Var [t₀, t₁, rIn2] t₁) = .succ (.succ .zero))
    (hren2 : ren (.succ (.succ .zero) : Var [t₀, t₁, rIn2] rIn2) = .zero)
    (hc : compQFit A Q c
      (.cons v₀ (.cons v₁ (.cons (e.eval (.cons v₀ (.cons v₁ (.cons y .nil)))) .nil))))
    (hs : ∀ z ∈ gsupp pqAuthPrimIface A (wireEval c
      (.cons v₀ (.cons v₁ (.cons (e.eval (.cons v₀ (.cons v₁ (.cons y .nil)))) .nil)))), P z) :
    compQFit A Q (.bind (.ret e) (compRename ren c)) (.cons v₀ (.cons v₁ (.cons y .nil))) ∧
    ∀ z ∈ gsupp pqAuthPrimIface A (wireEval (.bind (.ret e) (compRename ren c))
      (.cons v₀ (.cons v₁ (.cons y .nil)))), P z := by
  refine CompOK.out (CompOK.letC ?_)
  have hvar : ∀ {z} (w : Var [t₀, t₁, rIn2] z),
      (Env.cons (e.eval (.cons v₀ (.cons v₁ (.cons y .nil))))
        (.cons v₀ (.cons v₁ (.cons y .nil)))).get (ren w) =
        (Env.cons v₀ (.cons v₁ (.cons (e.eval (.cons v₀ (.cons v₁ (.cons y .nil)))) .nil))).get w := by
    intro z w
    cases w with
    | zero => rw [hren0]; rfl
    | succ w' => cases w' with
      | zero => rw [hren1]; rfl
      | succ w'' => cases w'' with
        | zero => rw [hren2]; rfl
        | succ w''' => nomatch w'''
  refine ⟨(compQFit_rename A Q c ren _ _ hvar).mpr hc, fun z hz => ?_⟩
  change z ∈ gsupp pqAuthPrimIface A
    (wireEval (compRename ren c)
      (.cons (e.eval (.cons v₀ (.cons v₁ (.cons y .nil))))
        (.cons v₀ (.cons v₁ (.cons y .nil))))) at hz
  rw [wireEval_rename (I := pqAuthPrimIface) c ren _ _ hvar] at hz
  exact hs z hz

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthDomShort
