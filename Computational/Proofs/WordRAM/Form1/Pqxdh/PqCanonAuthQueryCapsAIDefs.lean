/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Symbolic `BLen` / `TyLev` Abstract Interpreter & Soundness Core (`PqCanonAuthQueryCapsAIDefs`)

Untrusted proof helper module (`std3` axioms only) extracted from `PqCanonAuthQueryCaps`.
Defines `BLen`, `TyLev`, `evalOpLev`, `evalExprLev`, `evalCompLevG`, `compPostOK`,
`compPostOK_sound`, and `.caseSum` join combinators (`compPostOK_caseSum_var`, `post1_join`,
`postPre_join`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs

open OracleComp OracleSpec
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Iface PB PU32 Sig Ty Var
  atomicBaseSamplers consumeFirstML findML foldML iterM mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthSigAndDdhIface preKeyMsgT)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (pbVarint_facts)

/-- Symbolic byte-length affine upper bound `c + kL * L + kM * M + k1 * L1 + k2 * L2 + k3 * L3 + k4 * L4`
with `L1 + L2 + L3 + L4 ≤ L` (`L = n / 9`). -/
structure BLen where
  c  : ℕ
  kL : ℕ
  kM : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ
  deriving DecidableEq, Repr

@[expose] def BLen.eval (L M L1 L2 L3 L4 : ℕ) (b : BLen) : ℕ :=
  b.c + b.kL * L + b.kM * M + b.k1 * L1 + b.k2 * L2 + b.k3 * L3 + b.k4 * L4

@[expose] def BLen.const (c : ℕ) : BLen := ⟨c, 0, 0, 0, 0, 0, 0⟩
@[expose] def BLen.inc (d : ℕ) (b : BLen) : BLen := ⟨b.c + d, b.kL, b.kM, b.k1, b.k2, b.k3, b.k4⟩
@[expose] def BLen.varint (b : BLen) : BLen :=
  ⟨b.c / 128 + 1, min b.kL 1, min b.kM 1, min b.k1 1, min b.k2 1, min b.k3 1, min b.k4 1⟩
@[expose] def BLen.add (a b : BLen) : BLen :=
  ⟨a.c + b.c, a.kL + b.kL, a.kM + b.kM, a.k1 + b.k1, a.k2 + b.k2, a.k3 + b.k3, a.k4 + b.k4⟩
@[expose] def BLen.normL (b : BLen) : BLen :=
  ⟨b.c, b.kL + max (max b.k1 b.k2) (max b.k3 b.k4), b.kM, 0, 0, 0, 0⟩
@[expose] def BLen.join (a b : BLen) : BLen :=
  if Nat.beq a.kL 0 && Nat.beq b.kL 0 then
    ⟨max a.c b.c, 0, max a.kM b.kM,
     max a.k1 b.k1, max a.k2 b.k2, max a.k3 b.k3, max a.k4 b.k4⟩
  else
    let a' := a.normL
    let b' := b.normL
    ⟨max a'.c b'.c, max a'.kL b'.kL, max a'.kM b'.kM, 0, 0, 0, 0⟩
@[expose] def BLen.leB (a b : BLen) : Bool :=
  Nat.ble a.c b.c && Nat.ble a.kL b.kL && Nat.ble a.kM b.kM &&
    Nat.ble a.k1 b.k1 && Nat.ble a.k2 b.k2 && Nat.ble a.k3 b.k3 && Nat.ble a.k4 b.k4 &&
    Nat.ble b.kL 128 && Nat.ble b.kM 128 &&
    Nat.ble b.k1 128 && Nat.ble b.k2 128 && Nat.ble b.k3 128 && Nat.ble b.k4 128

theorem blen_eval_normL {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L) (b : BLen) :
    b.eval L M L1 L2 L3 L4 ≤ b.normL.eval L M L1 L2 L3 L4 := by
  dsimp only [BLen.eval, BLen.normL]
  set K := max (max b.k1 b.k2) (max b.k3 b.k4)
  have hk1 : b.k1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : b.k2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk3 : b.k3 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk4 : b.k4 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 := Nat.mul_le_mul_right L1 hk1
  have h2 := Nat.mul_le_mul_right L2 hk2
  have h3 := Nat.mul_le_mul_right L3 hk3
  have h4 := Nat.mul_le_mul_right L4 hk4
  have hsum : K * L1 + K * L2 + K * L3 + K * L4 ≤ K * L := by
    have hmul := Nat.mul_le_mul_left K hL
    have hd : K * (L1 + L2 + L3 + L4) = K * L1 + K * L2 + K * L3 + K * L4 := by
      simp only [Nat.mul_add]
    omega
  rw [Nat.add_mul]
  omega

private theorem blen_eval_join_left {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (a b : BLen) : a.eval L M L1 L2 L3 L4 ≤ (a.join b).eval L M L1 L2 L3 L4 := by
  unfold BLen.join
  split_ifs with h0
  · simp only [Bool.and_eq_true, Nat.beq_eq] at h0
    dsimp only [BLen.eval]
    rw [h0.1, Nat.zero_mul]
    have := Nat.mul_le_mul_right M (le_max_left a.kM b.kM)
    have := Nat.mul_le_mul_right L1 (le_max_left a.k1 b.k1)
    have := Nat.mul_le_mul_right L2 (le_max_left a.k2 b.k2)
    have := Nat.mul_le_mul_right L3 (le_max_left a.k3 b.k3)
    have := Nat.mul_le_mul_right L4 (le_max_left a.k4 b.k4)
    have := le_max_left a.c b.c
    omega
  · refine le_trans (blen_eval_normL hL a) ?_
    dsimp only [BLen.eval]
    have := le_max_left a.normL.c b.normL.c
    have := Nat.mul_le_mul_right L (le_max_left a.normL.kL b.normL.kL)
    have := Nat.mul_le_mul_right M (le_max_left a.normL.kM b.normL.kM)
    simp only [BLen.normL, Nat.zero_mul] at *
    omega

private theorem blen_join_comm (a b : BLen) : a.join b = b.join a := by
  unfold BLen.join
  rw [Bool.and_comm]
  split_ifs <;> (try dsimp only) <;> congr 1 <;> apply Nat.max_comm

private theorem blen_eval_join_right {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (a b : BLen) : b.eval L M L1 L2 L3 L4 ≤ (a.join b).eval L M L1 L2 L3 L4 :=
  blen_join_comm a b ▸ blen_eval_join_left hL b a

theorem blen_eval_of_leB {L M L1 L2 L3 L4 : ℕ} {a b : BLen} (hle : a.leB b = true) :
    a.eval L M L1 L2 L3 L4 ≤ b.eval L M L1 L2 L3 L4 := by
  simp only [BLen.leB, Bool.and_eq_true, Nat.ble_eq] at hle
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hkL⟩, hkM⟩, hk1⟩, hk2⟩, hk3⟩, hk4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hle
  dsimp only [BLen.eval]
  have := Nat.mul_le_mul_right L hkL
  have := Nat.mul_le_mul_right M hkM
  have := Nat.mul_le_mul_right L1 hk1
  have := Nat.mul_le_mul_right L2 hk2
  have := Nat.mul_le_mul_right L3 hk3
  have := Nat.mul_le_mul_right L4 hk4
  omega

private theorem add_one_le_pow128 : ∀ k : ℕ, k + 1 ≤ 128 ^ k
  | 0 => le_rfl
  | k + 1 => by
      have ih := add_one_le_pow128 k
      rw [Nat.pow_succ']
      omega

private theorem pbVarint_len_le (v : ℕ) : (SignalPqxdh.pbVarint v).length ≤ v / 128 + 1 := by
  obtain ⟨_, hge1, _, hdiv⟩ := pbVarint_facts v
  by_cases h1 : (SignalPqxdh.pbVarint v).length ≤ 1
  · omega
  · set k := (SignalPqxdh.pbVarint v).length - 2
    have hk : k + 1 < (SignalPqxdh.pbVarint v).length := by omega
    have hd := hdiv k hk
    have hp : 128 * 128 ^ k ≤ v :=
      (Nat.le_div_iff_mul_le (by positivity)).mp hd
    have hlin : 128 * (k + 1) ≤ v := le_trans (Nat.mul_le_mul_left 128 (add_one_le_pow128 k)) hp
    have hq : k + 1 ≤ v / 128 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm]; exact hlin)
    omega

private theorem mul_le_128_min1 {k X : ℕ} (hk : k ≤ 128) : k * X ≤ 128 * (min k 1 * X) := by
  rcases k with _ | k
  · simp
  · simp only [show min (k + 1) 1 = 1 by omega, Nat.one_mul]
    exact Nat.mul_le_mul_right X hk

private theorem blen_varint_sound {L M L1 L2 L3 L4 v : ℕ} {b : BLen}
    (hv : v ≤ b.eval L M L1 L2 L3 L4)
    (hkL : b.kL ≤ 128) (hkM : b.kM ≤ 128) (hk1 : b.k1 ≤ 128) (hk2 : b.k2 ≤ 128)
    (hk3 : b.k3 ≤ 128) (hk4 : b.k4 ≤ 128) :
    (SignalPqxdh.pbVarint v).length ≤ b.varint.eval L M L1 L2 L3 L4 := by
  refine le_trans (pbVarint_len_le v) ?_
  dsimp only [BLen.varint, BLen.eval] at hv ⊢
  set S := min b.kL 1 * L + min b.kM 1 * M + min b.k1 1 * L1 + min b.k2 1 * L2 +
    min b.k3 1 * L3 + min b.k4 1 * L4
  have h1 := mul_le_128_min1 (X := L) hkL
  have h2 := mul_le_128_min1 (X := M) hkM
  have h3 := mul_le_128_min1 (X := L1) hk1
  have h4 := mul_le_128_min1 (X := L2) hk2
  have h5 := mul_le_128_min1 (X := L3) hk3
  have h6 := mul_le_128_min1 (X := L4) hk4
  have hvS : v ≤ b.c + S * 128 := by
    have hd : S * 128 = 128 * (min b.kL 1 * L) + 128 * (min b.kM 1 * M) +
        128 * (min b.k1 1 * L1) + 128 * (min b.k2 1 * L2) +
        128 * (min b.k3 1 * L3) + 128 * (min b.k4 1 * L4) := by
      dsimp only [S]; simp only [Nat.add_mul]; ring
    omega
  have hdiv := Nat.div_le_div_right (c := 128) hvS
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 128)] at hdiv
  dsimp only [S] at hdiv
  omega

@[expose, reducible] def BaseLev : AtomicSort → Type
  | .pbytes _ => BLen
  | .bytes _ => BLen
  | _ => Unit

@[expose] def baseLevConst (b : BLen) : (s : AtomicSort) → BaseLev s
  | .pbytes _ => b
  | .bytes _ => b
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def baseLevJoin : (s : AtomicSort) → BaseLev s → BaseLev s → BaseLev s
  | .pbytes _, a, b => a.join b
  | .bytes _, a, b => a.join b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => ()

@[expose] def baseLevNormL : (s : AtomicSort) → BaseLev s → BaseLev s
  | .pbytes _, b => b.normL
  | .bytes _, b => b.normL
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => ()

@[expose] def baseLevLeB : (s : AtomicSort) → BaseLev s → BaseLev s → Bool
  | .pbytes _, a, b => a.leB b
  | .bytes _, a, b => a.leB b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

@[expose] def natLevJoin : Option BLen → Option BLen → Option BLen
  | some a, some b => some (a.join b)
  | _, _ => none

@[expose] def natLevNormL : Option BLen → Option BLen
  | _ => none

@[expose] def natLevLeB : Option BLen → Option BLen → Bool
  | _, none => true
  | some a, some b => a.leB b
  | none, some _ => false

@[expose, reducible] def TyLev : Ty pqAtomicSig → Type
  | .base s => BaseLev s
  | .unit | .bool => Unit
  | .nat => Option BLen
  | .opt t | .list t | .tbl t => TyLev t
  | .prod t u | .sum t u => TyLev t × TyLev u

@[expose] def tyLevConst (b : BLen) : (t : Ty pqAtomicSig) → TyLev t
  | .base s => baseLevConst b s
  | .unit | .bool => ()
  | .nat => none
  | .opt t | .list t | .tbl t => tyLevConst b t
  | .prod t u | .sum t u => (tyLevConst b t, tyLevConst b u)

@[expose] def tyLevJoin : (t : Ty pqAtomicSig) → TyLev t → TyLev t → TyLev t
  | .base s, a, b => baseLevJoin s a b
  | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => natLevJoin a b
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => tyLevJoin t a b
  | .prod t u, a, b | .sum t u, a, b => (tyLevJoin t a.1 b.1, tyLevJoin u a.2 b.2)

@[expose] def tyLevNormL : (t : Ty pqAtomicSig) → TyLev t → TyLev t
  | .base s, a => baseLevNormL s a
  | .unit, _ | .bool, _ => ()
  | .nat, a => natLevNormL a
  | .opt t, a | .list t, a | .tbl t, a => tyLevNormL t a
  | .prod t u, a | .sum t u, a => (tyLevNormL t a.1, tyLevNormL u a.2)

@[expose] def tyLevLeB : (t : Ty pqAtomicSig) → TyLev t → TyLev t → Bool
  | .base s, a, b => baseLevLeB s a b
  | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => natLevLeB a b
  | .opt t, a, b | .list t, a, b | .tbl t, a, b => tyLevLeB t a b
  | .prod t u, a, b | .sum t u, a, b => tyLevLeB t a.1 b.1 && tyLevLeB u a.2 b.2

inductive EnvLevShp : List (Ty pqAtomicSig) → Type
  | nil : EnvLevShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
      TyLev t → EnvLevShp Γ → EnvLevShp (t :: Γ)

@[expose] def EnvLevShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Var Γ t → TyLev t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => sh.get v

/-- Semantic realization of a symbolic `TyLev t` shape at parameters `(L, M, L1, L2, L3, L4)`. -/
@[expose] def BaseValLev (L M L1 L2 L3 L4 : ℕ) : (s : AtomicSort) → BaseLev s →
    pqAtomicSig.den s → Prop
  | .pbytes _, b, bs => bs.length ≤ b.eval L M L1 L2 L3 L4
  | .bytes _, b, bs => bs.length ≤ b.eval L M L1 L2 L3 L4
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => True

@[expose] def ValLev (L M L1 L2 L3 L4 : ℕ) : (t : Ty pqAtomicSig) → TyLev t → t.denote → Prop
  | .base s, sh, v => BaseValLev L M L1 L2 L3 L4 s sh v
  | .unit, _, _ | .bool, _, _ => True
  | .nat, none, _ => True
  | .nat, some b, v => v ≤ b.eval L M L1 L2 L3 L4
  | .opt _, _, none => True
  | .opt t, sh, some v => ValLev L M L1 L2 L3 L4 t sh v
  | .list t, sh, xs => ∀ x ∈ xs, ValLev L M L1 L2 L3 L4 t sh x
  | .tbl t, sh, f => ∀ i : ℕ, ValLev L M L1 L2 L3 L4 t sh (f i)
  | .prod t u, sh, p => ValLev L M L1 L2 L3 L4 t sh.1 p.1 ∧ ValLev L M L1 L2 L3 L4 u sh.2 p.2
  | .sum t _, sh, .inl x => ValLev L M L1 L2 L3 L4 t sh.1 x
  | .sum _ u, sh, .inr y => ValLev L M L1 L2 L3 L4 u sh.2 y

@[expose] def EnvLev (L M L1 L2 L3 L4 : ℕ) : {Γ : List (Ty pqAtomicSig)} →
    EnvLevShp Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons sh shs, .cons v ρ =>
      ValLev L M L1 L2 L3 L4 t sh v ∧ EnvLev L M L1 L2 L3 L4 shs ρ

private theorem envLev_get {L M L1 L2 L3 L4 : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ) (ρ : Env Γ)
      (v : Var Γ t), EnvLev L M L1 L2 L3 L4 sh ρ → ValLev L M L1 L2 L3 L4 t (sh.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ sh, .cons _ ρ, .succ v, h => envLev_get sh ρ v h.2

theorem envLev1 {L M L1 L2 L3 L4 : ℕ} {t : Ty pqAtomicSig}
    {s : TyLev t} {v : t.denote} (hv : ValLev L M L1 L2 L3 L4 t s v) :
    EnvLev L M L1 L2 L3 L4 (.cons s .nil) (.cons v .nil) :=
  ⟨hv, trivial⟩

theorem envLev2 {L M L1 L2 L3 L4 : ℕ} {t₁ t₂ : Ty pqAtomicSig}
    {s₁ : TyLev t₁} {s₂ : TyLev t₂} {v₁ : t₁.denote} {v₂ : t₂.denote}
    (h₁ : ValLev L M L1 L2 L3 L4 t₁ s₁ v₁) (h₂ : ValLev L M L1 L2 L3 L4 t₂ s₂ v₂) :
    EnvLev L M L1 L2 L3 L4 (.cons s₁ (.cons s₂ .nil)) (.cons v₁ (.cons v₂ .nil)) :=
  ⟨h₁, h₂, trivial⟩

theorem envLev3 {L M L1 L2 L3 L4 : ℕ} {t₁ t₂ t₃ : Ty pqAtomicSig}
    {s₁ : TyLev t₁} {s₂ : TyLev t₂} {s₃ : TyLev t₃}
    {v₁ : t₁.denote} {v₂ : t₂.denote} {v₃ : t₃.denote}
    (h₁ : ValLev L M L1 L2 L3 L4 t₁ s₁ v₁) (h₂ : ValLev L M L1 L2 L3 L4 t₂ s₂ v₂)
    (h₃ : ValLev L M L1 L2 L3 L4 t₃ s₃ v₃) :
    EnvLev L M L1 L2 L3 L4 (.cons s₁ (.cons s₂ (.cons s₃ .nil)))
      (.cons v₁ (.cons v₂ (.cons v₃ .nil))) :=
  ⟨h₁, h₂, h₃, trivial⟩

private theorem valLev_transport {L M L1 L2 L3 L4 L1' L2' L3' L4' : ℕ}
    (P : ∀ t : Ty pqAtomicSig, TyLev t → TyLev t → Prop)
    (hB : ∀ s (a b : BaseLev s), P (.base s) a b → ∀ v,
      BaseValLev L M L1 L2 L3 L4 s a v → BaseValLev L M L1' L2' L3' L4' s b v)
    (hN : ∀ (a b : Option BLen), P .nat a b → ∀ v : ℕ,
      ValLev L M L1 L2 L3 L4 .nat a v → ValLev L M L1' L2' L3' L4' .nat b v)
    (hO : ∀ t a b, P (.opt t) a b → P t a b)
    (hL : ∀ t a b, P (.list t) a b → P t a b)
    (hT : ∀ t a b, P (.tbl t) a b → P t a b)
    (hP : ∀ t u a b, P (.prod t u) a b → P t a.1 b.1 ∧ P u a.2 b.2)
    (hS : ∀ t u a b, P (.sum t u) a b → P t a.1 b.1 ∧ P u a.2 b.2) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) (v : t.denote),
      P t a b → ValLev L M L1 L2 L3 L4 t a v → ValLev L M L1' L2' L3' L4' t b v
  | .base s, a, b, v, hp, hv => hB s a b hp v hv
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, a, b, v, hp, hv => hN a b hp v hv
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, a, b, some v, hp, hv => valLev_transport P hB hN hO hL hT hP hS t a b v (hO t a b hp) hv
  | .list t, a, b, _, hp, hv => fun x hx =>
      valLev_transport P hB hN hO hL hT hP hS t a b x (hL t a b hp) (hv x hx)
  | .tbl t, a, b, f, hp, hv => fun i =>
      valLev_transport P hB hN hO hL hT hP hS t a b (f i) (hT t a b hp) (hv i)
  | .prod t u, a, b, p, hp, hv =>
      ⟨valLev_transport P hB hN hO hL hT hP hS t a.1 b.1 p.1 (hP t u a b hp).1 hv.1,
       valLev_transport P hB hN hO hL hT hP hS u a.2 b.2 p.2 (hP t u a b hp).2 hv.2⟩
  | .sum t u, a, b, .inl x, hp, hv =>
      valLev_transport P hB hN hO hL hT hP hS t a.1 b.1 x (hS t u a b hp).1 hv
  | .sum t u, a, b, .inr y, hp, hv =>
      valLev_transport P hB hN hO hL hT hP hS u a.2 b.2 y (hS t u a b hp).2 hv

private theorem valLev_join_left {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (t : Ty pqAtomicSig) (a b : TyLev t) (v : t.denote) (hv : ValLev L M L1 L2 L3 L4 t a v) :
    ValLev L M L1 L2 L3 L4 t (tyLevJoin t a b) v :=
  valLev_transport (fun t x y => ∃ z, y = tyLevJoin t x z)
    (fun s a _ ⟨z, hz⟩ _ hv => by
      subst hz; cases s <;> first | exact le_trans hv (blen_eval_join_left hL a z) | trivial)
    (fun a _ ⟨z, hz⟩ _ hv => by
      subst hz; cases a <;> cases z <;> first | exact le_trans hv (blen_eval_join_left hL _ _) | trivial)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ ⟨z, hz⟩ => by subst hz; exact ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩)
    (fun _ _ _ _ ⟨z, hz⟩ => by subst hz; exact ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩)
    t a (tyLevJoin t a b) v ⟨b, rfl⟩ hv

private theorem valLev_join_right {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (t : Ty pqAtomicSig) (a b : TyLev t) (v : t.denote) (hv : ValLev L M L1 L2 L3 L4 t b v) :
    ValLev L M L1 L2 L3 L4 t (tyLevJoin t a b) v :=
  valLev_transport (fun t x y => ∃ z, y = tyLevJoin t z x)
    (fun s b _ ⟨z, hz⟩ _ hv => by
      subst hz; cases s <;> first | exact le_trans hv (blen_eval_join_right hL z b) | trivial)
    (fun b _ ⟨z, hz⟩ _ hv => by
      subst hz; cases b <;> cases z <;> first | exact le_trans hv (blen_eval_join_right hL _ _) | trivial)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ ⟨z, hz⟩ => by subst hz; exact ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩)
    (fun _ _ _ _ ⟨z, hz⟩ => by subst hz; exact ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩)
    t b (tyLevJoin t a b) v ⟨a, rfl⟩ hv

theorem valLev_normL {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (t : Ty pqAtomicSig) (a : TyLev t) (v : t.denote) (hv : ValLev L M L1 L2 L3 L4 t a v) :
    ValLev L M 0 0 0 0 t (tyLevNormL t a) v :=
  valLev_transport (fun t x y => y = tyLevNormL t x)
    (fun s a _ hz _ hv => by
      subst hz; cases s <;> try trivial
      all_goals (have h1 := le_trans hv (blen_eval_normL hL a); dsimp only [ValLev, tyLevNormL, BaseValLev, baseLevNormL, BLen.normL, BLen.eval] at h1 ⊢; omega))
    (fun _ _ hz _ _ => by subst hz; trivial)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ hz => by subst hz; exact ⟨rfl, rfl⟩)
    (fun _ _ _ _ hz => by subst hz; exact ⟨rfl, rfl⟩)
    t a (tyLevNormL t a) v rfl hv

theorem valLev_weaken_Li {L M L1 L2 L3 L4 : ℕ}
    (t : Ty pqAtomicSig) (a : TyLev t) (v : t.denote) (hv : ValLev L M 0 0 0 0 t a v) :
    ValLev L M L1 L2 L3 L4 t a v :=
  valLev_transport (fun _ x y => x = y)
    (fun s a _ hz _ hv => by
      subst hz; cases s <;> try trivial
      all_goals (simp only [BaseValLev, BLen.eval, Nat.mul_zero] at hv ⊢; omega))
    (fun a _ hz _ hv => by
      subst hz; cases a with
      | none => trivial
      | some b => exact Nat.le_trans (show _ ≤ b.eval L M 0 0 0 0 from hv) (by simp only [BLen.eval, Nat.mul_zero, Nat.add_zero]; omega))
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ hz => by subst hz; exact ⟨rfl, rfl⟩)
    (fun _ _ _ _ hz => by subst hz; exact ⟨rfl, rfl⟩)
    t a a v rfl hv

theorem valLev_of_leB {L M L1 L2 L3 L4 : ℕ}
    (t : Ty pqAtomicSig) (a b : TyLev t) (hle : tyLevLeB t a b = true)
    (v : t.denote) (hv : ValLev L M L1 L2 L3 L4 t a v) : ValLev L M L1 L2 L3 L4 t b v :=
  valLev_transport (fun t x y => tyLevLeB t x y = true)
    (fun s a b hp _ hv => by
      cases s <;> first | exact le_trans hv (blen_eval_of_leB hp) | trivial)
    (fun a b hp _ hv => by
      cases a <;> cases b
      · trivial
      · exact Bool.noConfusion hp
      · trivial
      · exact le_trans hv (blen_eval_of_leB hp))
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ _ _ hp => by simpa only [tyLevLeB, Bool.and_eq_true] using hp)
    (fun _ _ _ _ hp => by simpa only [tyLevLeB, Bool.and_eq_true] using hp)
    t a b v hle hv

@[expose] def evalOpLev : (o : AtomicPureOp) → TyLev (pqAtomicOps.dom o) →
    Option (TyLev (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ => some (.const v.length)
  | .bytesLit _ v, _ => some (.const v.length)
  | .pbytesCat _ _, (a, b) => some (a.add b)
  | .bytesCat _ _, (a, b) => some (a.add b)
  | .pbytesCons _ _, a => some (a.inc 1)
  | .bytesCons _ _, a => some (a.inc 1)
  | .pbytesWiden _ _, a => some a
  | .bytesWiden _ _, a => some a
  | .pbytesTakeK _ k, _ => some (.const k)
  | .bytesTakeK _ k, _ => some (.const k)
  | .pbytesTake _, (_, b) => some b
  | .bytesTake _, (_, b) => some b
  | .pbytesDrop _, (_, b) => some b
  | .bytesDrop _, (_, b) => some b
  | .pbytesToBytes _, a => some a
  | .bytesToPbytes _, a => some a
  | .bv256ToPbytes32, _ => some (.const 32)
  | .bv256ToBytes32, _ => some (.const 32)
  | .u32BeBytes, _ => some (.const 4)
  | .u64LeBytes, _ => some (.const 8)
  | .bv128ToBytes16, _ => some (.const 16)
  | .bv512ToBytes64, _ => some (.const 64)
  | .bv512ToPbytes64, _ => some (.const 64)
  | .pbVarint, some b =>
      if Nat.ble b.kL 128 && Nat.ble b.kM 128 && Nat.ble b.k1 128 && Nat.ble b.k2 128 &&
          Nat.ble b.k3 128 && Nat.ble b.k4 128 then
        some b.varint
      else none
  | .pbVarint, none => none
  | .pbytesLen _, a => some (some a)
  | .bytesLen _, a => some (some a)
  | .pu32ToNat, _ | .u32ToNat, _ => some (some (.const (2 ^ 32)))
  | .u64ToNat, _ => some (some (.const (2 ^ 64)))
  | .u8ToNat, _ => some (some (.const 256))
  | .finVal _, _ => some none
  | .bytesAppend8, (a, _) => some (a.inc 8)
  | .bytesAppend16, (a, _) => some (a.inc 16)
  | .idKeySerialize, _ | .pkSerialize, _ => some (.const 33)
  | .plainToBytes, _ => some (.const 0)
  | .splitWhisperWire, a => some a
  | .wrapWhisperWire, a => some (a.inc 1)
  | .spqrAssembleMsg, _ => some (.const 96)
  | .spqrParsePreamble, a => some ((), ((), ((), a)))
  | .wrapPreKeyWire, _ => some (.const 2688)
  | .wireInnerBytes, a => some a
  | .partneredInnerBytes, (_, (_, (_, a))) => some a
  | .parsePreKeyWire, a =>
      some ((), ((.const 32, (.const 32, ((), ((), ((), .const 1568))))), a))
  | .finEq _, _ | .idKeyEq, _ | .pkEq, _ | .plainEq, _
  | .idKeyOfPbytes, _ | .pkOfPbytes, _ | .pkDeserialize, _
  | .plainDefault, _ | .fitPlain, _ | .bytesToPlain, _
  | .checkShortCiphertext, _ | .isValidSignalWire, _
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _
  | .pu32Lit _, _ | .pu32OfNat, _ | .pu32Eq, _ | .pu32ToU32, _ | .u32ToPu32, _
  | .u8Lit _, _ | .u8OfNat, _ | .u8Eq, _ | .u8Lt, _
  | .u32Lit _, _ | .u32OfNat, _ | .u32Eq, _ | .u32Lt, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Eq, _ | .u64Lt, _ | .u64Add, _ | .u64Sub, _ | .u64Trunc8, _
  | .bytesToU64Le, _
  | .bv128Lit _, _ | .bv128Eq, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .bv256Eq, _ | .pbytesToBv256, _ | .bytesToBv256, _
  | .bv512Lit _, _ => some ()
  | _, _ => none

private theorem evalOpLev_sound {L M L1 L2 L3 L4 : ℕ} (o : AtomicPureOp)
    (sa : TyLev (pqAtomicOps.dom o)) (so : TyLev (pqAtomicOps.cod o))
    (ho : evalOpLev o sa = some so) (x : (pqAtomicOps.dom o).denote)
    (hx : ValLev L M L1 L2 L3 L4 (pqAtomicOps.dom o) sa x) :
    ValLev L M L1 L2 L3 L4 (pqAtomicOps.cod o) so (pqAtomicOps.eval o x) := by
  cases o with
  | pbytesLit _ v | bytesLit _ v =>
      cases ho; simp only [ValLev, BaseValLev, BLen.const, BLen.eval, AtomicPureOp.eval]; omega
  | pbytesCat _ _ | bytesCat _ _ =>
      rcases sa with ⟨a, b⟩; cases ho
      dsimp only [ValLev, BaseValLev, BLen.add, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval] at hx ⊢
      rw [List.length_append]; simp only [Nat.add_mul]; have := hx.1; have := hx.2; omega
  | pbytesCons _ _ | bytesCons _ _ =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.inc, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval] at hx ⊢
      rw [List.length_cons]; omega
  | pbytesWiden _ _ | bytesWiden _ _ | pbytesLen _ | bytesLen _ => cases ho; exact hx
  | pbytesTakeK _ k | bytesTakeK _ k =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.const, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      have := List.length_take_le k.val x; omega
  | pbytesTake _ | bytesTake _ =>
      rcases sa with ⟨_, b⟩; cases ho
      dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] at hx ⊢
      rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) hx.2
  | pbytesDrop _ | bytesDrop _ =>
      rcases sa with ⟨_, b⟩; cases ho
      dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] at hx ⊢
      rw [List.length_drop]; have := hx.2; omega
  | pbytesToBytes _ | bytesToPbytes _ =>
      cases ho; dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] at hx ⊢
      simpa [CryptoVerification.E2E.ofU8, CryptoVerification.E2E.toU8] using hx
  | bv256ToPbytes32 | bv256ToBytes32 | u32BeBytes | u64LeBytes | bv128ToBytes16
  | bv512ToBytes64 | bv512ToPbytes64 | idKeySerialize | pkSerialize | plainToBytes =>
      cases ho
      simp [ValLev, BaseValLev, BLen.const, BLen.eval,
        AtomicPureOp.eval, SignalPqxdh.word256ToBytes, CryptoGames.HMAC.keyToBytes32,
        CryptoGames.HMAC.toBEBytes, ReductionDsl.toLEBytes, CryptoVerification.E2E.toU8,
        CryptoVerification.LibsignalSpqrV1.coinBytes_length,
        CryptoGames.LibsignalSession.IdentityKey.serialize,
        CryptoGames.LibsignalSession.PublicKey.serialize]
  | pbVarint =>
      rcases sa with _ | b
      · cases ho
      · dsimp only [evalOpLev] at ho; split_ifs at ho with hok; cases ho
        simp only [Bool.and_eq_true, Nat.ble_eq] at hok
        obtain ⟨⟨⟨⟨⟨hkL, hkM⟩, hk1⟩, hk2⟩, hk3⟩, hk4⟩ := hok
        exact blen_varint_sound hx hkL hkM hk1 hk2 hk3 hk4
  | pu32ToNat =>
      cases ho; simpa [ValLev, BLen.const, BLen.eval, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] using Nat.le_of_lt x.toBitVec.isLt
  | u32ToNat | u64ToNat | u8ToNat =>
      cases ho; simpa [ValLev, BLen.const, BLen.eval, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] using Nat.le_of_lt x.isLt
  | bytesAppend8 | bytesAppend16 =>
      rcases sa with ⟨a, _⟩; cases ho
      dsimp only [ValLev, BaseValLev, BLen.inc, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval] at hx ⊢
      rw [List.length_append, List.length_take]; have := hx.1; omega
  | splitWhisperWire =>
      cases ho; dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] at hx ⊢
      cases x with
      | nil => trivial
      | cons _ _ =>
          dsimp only; split
          · dsimp only [ValLev, BaseValLev]; simp only [List.length_cons] at hx; omega
          · trivial
  | wrapWhisperWire =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.inc, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval] at hx ⊢
      split
      · simp
      · simp only [List.length_take, List.length_cons]; omega
  | spqrAssembleMsg =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.const, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      exact le_trans (List.length_take_le 96 _) (by omega)
  | spqrParsePreamble =>
      cases ho; dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval] at hx ⊢
      cases CryptoVerification.LibsignalSpqrV1.msgPreamble x with
      | error _ => trivial
      | ok _ => exact ⟨trivial, trivial, trivial, by dsimp only [ValLev, BaseValLev]; rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) hx⟩
  | wrapPreKeyWire =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.const, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      split
      · simp
      · exact le_trans (List.length_take_le _ _) (by omega)
  | wireInnerBytes =>
      cases ho; dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval, ReductionDsl.e2eWireInnerBytes] at hx ⊢
      cases ReductionDsl.e2eDecodePreKeyMsg x with
      | some _ => dsimp only [ValLev, BaseValLev]; rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) hx
      | none => cases x with
        | nil => trivial
        | cons _ _ =>
            dsimp only; split
            · dsimp only [ValLev, BaseValLev]; simp only [List.length_cons] at hx; omega
            · trivial
  | partneredInnerBytes =>
      rcases sa with ⟨_, _, _, sa4⟩
      dsimp only [evalOpLev] at ho; injection ho with ho; subst ho
      dsimp only [ValLev, BaseValLev, pqAtomicOps, ReductionDsl.atomicPureOps,
        AtomicPureOp.eval, ReductionDsl.e2ePartneredInnerBytes] at hx ⊢
      have hxc : x.2.2.2.length ≤ BLen.eval L M L1 L2 L3 L4 sa4 := hx.2.2.2
      have htake : ∀ ys : List (BitVec 8), ValLev L M L1 L2 L3 L4 (.opt (.base (.bytes 2048))) sa4 (some (ys.take x.2.2.2.length)) := fun ys => by
        dsimp only [ValLev, BaseValLev]; rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) hxc
      split
      · cases ReductionDsl.e2eDecodePreKeyMsg x.2.2.2 with
        | none => trivial
        | some _ => dsimp only; split <;> [exact htake _; trivial]
      · cases ReductionDsl.e2eDecodePreKeyMsg x.2.2.2 with
        | some _ => dsimp only; split <;> [exact htake _; trivial]
        | none =>
            rcases h222 : x.2.2.2 with _ | ⟨_, _⟩
            · trivial
            · dsimp only; split
              · dsimp only [ValLev, BaseValLev]; rw [h222, List.length_cons] at hxc; omega
              · trivial
  | parsePreKeyWire =>
      cases ho; dsimp only [ValLev, BaseValLev, BLen.const, BLen.eval, pqAtomicOps,
        ReductionDsl.atomicPureOps, AtomicPureOp.eval] at hx ⊢
      cases ReductionDsl.e2eDecodePreKeyMsg x with
      | none => trivial
      | some m =>
          dsimp only [Option.map, ValLev, BaseValLev, BLen.const, BLen.eval,
            ReductionDsl.hdrV, ReductionDsl.e2eHdrOfPreKeyMsg]
          refine ⟨trivial, ⟨?_, ?_, trivial, (by cases m.opkId <;> trivial), trivial, ?_⟩, ?_⟩
          · simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
          · simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
          · simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]
          · rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) hx
  | pkDeserialize =>
      cases ho; dsimp only [ValLev, pqAtomicOps, ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      cases (CryptoGames.LibsignalSession.PublicKey.deserialize x).toOption <;> trivial
  | bytesToPlain =>
      cases ho; dsimp only [ValLev, pqAtomicOps, ReductionDsl.atomicPureOps, AtomicPureOp.eval]
      split <;> trivial
  | _ => cases ho <;> trivial

@[expose] def evalExprLev : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Expr pqAtomicOps Γ t → Option (TyLev t)
  | _, _, sh, .var v => some (sh.get v)
  | _, _, _, .unit | _, _, _, .bool _ => some ()
  | _, _, _, .nat k => some (some (.const k))
  | _, .opt t, _, .none => some (tyLevConst (.const 0) t)
  | _, .list t, _, .nil => some (tyLevConst (.const 0) t)
  | _, _, sh, .add a b | _, _, sh, .sub a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some none
      | _, _ => none
  | _, _, sh, .lt a b | _, _, sh, .eqN a b | _, _, sh, .and a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some _, some _ => some ()
      | _, _ => none
  | _, _, sh, .mulK _ a | _, _, sh, .divK _ a | _, _, sh, .modK _ a | _, _, sh, .len a =>
      match evalExprLev sh a with
      | some _ => some none
      | none => none
  | _, _, sh, .not a =>
      match evalExprLev sh a with
      | some _ => some ()
      | none => none
  | _, _, sh, .pair a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (sa, sb)
      | _, _ => none
  | _, _, sh, .fst a =>
      match evalExprLev sh a with
      | some s => some s.1
      | none => none
  | _, _, sh, .snd a =>
      match evalExprLev sh a with
      | some s => some s.2
      | none => none
  | _, .sum _ u, sh, .inl a =>
      match evalExprLev sh a with
      | some sa => some (sa, tyLevConst (.const 0) u)
      | none => none
  | _, .sum t _, sh, .inr b =>
      match evalExprLev sh b with
      | some sb => some (tyLevConst (.const 0) t, sb)
      | none => none
  | _, _, sh, .some (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (show TyLev (.opt t0) from sa)
      | none => none
  | _, t, sh, .ite c a b =>
      match evalExprLev sh c, evalExprLev sh a, evalExprLev sh b with
      | some _, some sa, some sb => some (tyLevJoin t sa sb)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev sh n, evalExprLev (.cons (show TyLev t0 from se) sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalExprLev (.cons se.1 sh) l, evalExprLev (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .letE e b =>
      match evalExprLev sh e with
      | some se => evalExprLev (.cons se sh) b
      | none => none
  | _, _, sh, .op o a =>
      match evalExprLev sh a with
      | some sa => evalOpLev o sa
      | none => none
  | _, .list t, sh, .cons x l =>
      match evalExprLev sh x, evalExprLev sh l with
      | some sx, some sl => some (tyLevJoin t sx sl)
      | _, _ => none
  | _, _, sh, .take n l =>
      match evalExprLev sh n, evalExprLev sh l with
      | some _, some sl => some sl
      | _, _ => none
  | _, .list t, sh, .appendL _ a b =>
      match evalExprLev sh a, evalExprLev sh b with
      | some sa, some sb => some (tyLevJoin t sa sb)
      | _, _ => none
  | _, _, sh, .findB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (.cons (show TyLev t0 from sl) sh) p with
          | some _ => some (show TyLev (.opt t0) from sl)
          | none => none
      | none => none
  | _, _, sh, .anyB (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (.cons (show TyLev t0 from sl) sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapB (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalExprLev (.cons (show TyLev t0 from sl) sh) f with
          | some sf => some (show TyLev (.list u0) from sf)
          | none => none
      | none => none
  | _, t, sh, .foldrB (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          let sl0 : TyLev t0 := sl
          match evalExprLev (.cons sl0 (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin t sz s1
              match evalExprLev (.cons sl0 (.cons inv sh)) f with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none
  | _, _, sh, .tconst (t := t0) a =>
      match evalExprLev sh a with
      | some sa => some (show TyLev (.tbl t0) from sa)
      | none => none
  | _, _, sh, .tget m i =>
      match evalExprLev sh m, evalExprLev sh i with
      | some sm, some _ => some sm
      | _, _ => none
  | _, .tbl t, sh, .tset m i a =>
      match evalExprLev sh m, evalExprLev sh i, evalExprLev sh a with
      | some sm, some _, some sa => some (tyLevJoin t sm sa)
      | _, _, _ => none

local macro "opt_some" h:ident ":=" e:term "as" x:ident "at" he:ident : tactic =>
  `(tactic| (rcases $h:ident : $e with _ | $x
             · simp [$h:ident] at $he:ident
             simp only [$h:ident] at $he:ident
             try dsimp only at $he:ident))

private theorem evalExprLev_sound {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ)
      (e : Expr pqAtomicOps Γ t) (se : TyLev t),
      evalExprLev sh e = some se →
      ∀ (ρ : Env Γ), EnvLev L M L1 L2 L3 L4 sh ρ →
        ValLev L M L1 L2 L3 L4 t se (e.eval ρ)
  | _, _, sh, .var v, se, he, ρ, hρ => by
      simp only [evalExprLev, Option.some.injEq] at he; subst he; exact envLev_get sh ρ v hρ
  | _, _, _, .unit, _, _, _, _ | _, _, _, .bool _, _, _, _, _
  | _, _, _, .lt _ _, _, _, _, _ | _, _, _, .eqN _ _, _, _, _, _
  | _, _, _, .and _ _, _, _, _, _ | _, _, _, .not _, _, _, _, _
  | _, _, _, .anyB _ _ _, _, _, _, _ => trivial
  | _, _, _, .nat k, se, he, _, _ => by
      simp only [evalExprLev, Option.some.injEq] at he; subst he
      simp [ValLev, BLen.const, BLen.eval, Expr.eval]
  | _, .opt _, _, .none, se, he, _, _ => by
      simp only [evalExprLev, Option.some.injEq] at he; subst he; trivial
  | _, .list _, _, .nil, se, he, _, _ => by
      simp only [evalExprLev, Option.some.injEq] at he; subst he; intro _ hx; cases hx
  | _, _, sh, .add a b, se, he, _, _ | _, _, sh, .sub a b, se, he, _, _ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he
      opt_some hb := evalExprLev sh b as sb at he; cases he; trivial
  | _, _, sh, .mulK _ a, se, he, _, _ | _, _, sh, .divK _ a, se, he, _, _
  | _, _, sh, .modK _ a, se, he, _, _ | _, _, sh, .len a, se, he, _, _ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he; cases he; trivial
  | _, _, sh, .pair a b, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he
      opt_some hb := evalExprLev sh b as sb at he; cases he
      exact ⟨evalExprLev_sound hL sh a sa ha ρ hρ, evalExprLev_sound hL sh b sb hb ρ hρ⟩
  | _, _, sh, .fst a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as s at he; cases he
      exact (evalExprLev_sound hL sh a s ha ρ hρ).1
  | _, _, sh, .snd a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as s at he; cases he
      exact (evalExprLev_sound hL sh a s ha ρ hρ).2
  | _, .sum _ _, sh, .inl a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he; cases he
      exact evalExprLev_sound hL sh a sa ha ρ hρ
  | _, .sum _ _, sh, .inr b, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hb := evalExprLev sh b as sb at he; cases he
      exact evalExprLev_sound hL sh b sb hb ρ hρ
  | _, _, sh, .some a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he; cases he
      exact evalExprLev_sound hL sh a se ha ρ hρ
  | _, t, sh, .ite c a b, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hc := evalExprLev sh c as sc at he
      opt_some ha := evalExprLev sh a as sa at he; opt_some hb := evalExprLev sh b as sb at he
      cases he; dsimp only [Expr.eval]; split_ifs
      · exact valLev_join_left hL t sa sb _ (evalExprLev_sound hL sh a sa ha ρ hρ)
      · exact valLev_join_right hL t sa sb _ (evalExprLev_sound hL sh b sb hb ρ hρ)
  | _, t, sh, .caseOpt (t := t0) e n s, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some he0 := evalExprLev sh e as se0 at he
      opt_some hn := evalExprLev sh n as sn at he
      opt_some hs := evalExprLev (.cons (t := t0) se0 sh) s as ss at he; cases he
      have hve := evalExprLev_sound hL sh e se0 he0 ρ hρ; dsimp only [Expr.eval]
      rcases hv : e.eval ρ with _ | x
      · exact valLev_join_left hL t sn ss _ (evalExprLev_sound hL sh n sn hn ρ hρ)
      · rw [hv] at hve; exact valLev_join_right hL t sn ss _
          (evalExprLev_sound hL (.cons (t := t0) se0 sh) s ss hs (.cons x ρ) ⟨hve, hρ⟩)
  | _, t, sh, .caseSum e l r, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some he0 := evalExprLev sh e as se0 at he
      opt_some hl := evalExprLev (.cons se0.1 sh) l as sl at he
      opt_some hr := evalExprLev (.cons se0.2 sh) r as sr at he; cases he
      have hve := evalExprLev_sound hL sh e se0 he0 ρ hρ; dsimp only [Expr.eval]
      rcases hv : e.eval ρ with x | y <;> rw [hv] at hve
      · exact valLev_join_left hL t sl sr _ (evalExprLev_sound hL (.cons se0.1 sh) l sl hl (.cons x ρ) ⟨hve, hρ⟩)
      · exact valLev_join_right hL t sl sr _ (evalExprLev_sound hL (.cons se0.2 sh) r sr hr (.cons y ρ) ⟨hve, hρ⟩)
  | _, _, sh, .letE e b, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some he0 := evalExprLev sh e as se0 at he
      exact evalExprLev_sound hL (.cons se0 sh) b se he (.cons (e.eval ρ) ρ)
        ⟨evalExprLev_sound hL sh e se0 he0 ρ hρ, hρ⟩
  | _, _, sh, .op o a, so, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he
      exact evalOpLev_sound o sa so he (a.eval ρ) (evalExprLev_sound hL sh a sa ha ρ hρ)
  | _, .list t, sh, .cons x l, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hx := evalExprLev sh x as sx at he
      opt_some hl := evalExprLev sh l as sl at he; cases he; intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact valLev_join_left hL t sx sl _ (evalExprLev_sound hL sh x sx hx ρ hρ)
      · exact valLev_join_right hL t sx sl _ (evalExprLev_sound hL sh l sl hl ρ hρ y hy')
  | _, _, sh, .take n l, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hn := evalExprLev sh n as sn at he
      opt_some hl := evalExprLev sh l as sl at he; cases he
      exact fun y hy => evalExprLev_sound hL sh l se hl ρ hρ y (List.mem_of_mem_take hy)
  | _, .list t, sh, .appendL _ a b, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he
      opt_some hb := evalExprLev sh b as sb at he; cases he; intro y hy
      rcases List.mem_append.mp (List.mem_of_mem_take hy) with hya | hyb
      · exact valLev_join_left hL t sa sb _ (evalExprLev_sound hL sh a sa ha ρ hρ y hya)
      · exact valLev_join_right hL t sa sb _ (evalExprLev_sound hL sh b sb hb ρ hρ y hyb)
  | _, _, sh, .findB (t := t0) _ l p, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hl := evalExprLev sh l as sl at he
      opt_some hp := evalExprLev (.cons (t := t0) sl sh) p as sp at he; cases he
      dsimp only [Expr.eval, ValLev]
      rcases hf : ((l.eval ρ).take _).find? (fun x => p.eval (.cons x ρ)) with _ | x
      · trivial
      · exact evalExprLev_sound hL sh l se hl ρ hρ x (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | _, _, sh, .mapB (t := t0) (u := u0) _ l f, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hl := evalExprLev sh l as sl at he
      opt_some hf := evalExprLev (.cons (t := t0) sl sh) f as sf at he; cases he
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact evalExprLev_sound hL (.cons (t := t0) sl sh) f se hf (.cons x ρ)
        ⟨evalExprLev_sound hL sh l sl hl ρ hρ x (List.mem_of_mem_take hx), hρ⟩
  | _, t, sh, .foldrB (t := t0) K l z f, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hl := evalExprLev sh l as sl at he
      opt_some hz := evalExprLev sh z as sz at he
      opt_some hf1 := evalExprLev (.cons (t := t0) sl (.cons sz sh)) f as s1 at he
      set inv := tyLevJoin t sz s1
      opt_some hf2 := evalExprLev (.cons (t := t0) sl (.cons inv sh)) f as s2 at he
      split_ifs at he with hle; obtain rfl := Option.some.inj he
      have hvl := evalExprLev_sound hL sh l sl hl ρ hρ
      have hvz : ValLev L M L1 L2 L3 L4 t inv (z.eval ρ) :=
        valLev_join_left hL t sz s1 _ (evalExprLev_sound hL sh z sz hz ρ hρ)
      suffices ∀ xs : List t0.denote, (∀ x ∈ xs, ValLev L M L1 L2 L3 L4 t0 sl x) →
          ValLev L M L1 L2 L3 L4 t inv (xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) from
        this ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx))
      intro xs; induction xs with
      | nil => intro _; exact hvz
      | cons x xs ih =>
          intro hxs; dsimp only [List.foldr]
          exact valLev_of_leB t s2 inv hle _
            (evalExprLev_sound hL (.cons (t := t0) sl (.cons inv sh)) f s2 hf2
              (.cons x (.cons _ ρ)) ⟨hxs x List.mem_cons_self,
                ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)), hρ⟩)
  | _, _, sh, .tconst a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some ha := evalExprLev sh a as sa at he; cases he
      exact fun _ => evalExprLev_sound hL sh a se ha ρ hρ
  | _, _, sh, .tget m i, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hm := evalExprLev sh m as sm at he
      opt_some hi := evalExprLev sh i as si at he; cases he
      exact evalExprLev_sound hL sh m se hm ρ hρ (i.eval ρ)
  | _, .tbl t, sh, .tset m i a, se, he, ρ, hρ => by
      simp only [evalExprLev] at he; opt_some hm := evalExprLev sh m as sm at he
      opt_some hi := evalExprLev sh i as si at he; opt_some ha := evalExprLev sh a as sa at he
      cases he; intro j; dsimp only [Expr.eval]; split_ifs
      · exact valLev_join_right hL t sm sa _ (evalExprLev_sound hL sh a sa ha ρ hρ)
      · exact valLev_join_left hL t sm sa _ (evalExprLev_sound hL sh m sm hm ρ hρ j)

@[expose] def evalCompLevG {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (qChk : ∀ g : I.Tag, TyLev (I.dom g) → Bool)
    (qOut : ∀ g : I.Tag, TyLev (I.cod g)) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps I Γ t → Option (TyLev t)
  | _, _, sh, .ret e => evalExprLev sh e
  | _, _, sh, .bind c k =>
      match evalCompLevG qChk qOut sh c with
      | some sc => evalCompLevG qChk qOut (.cons sc sh) k
      | none => none
  | _, t, sh, .ite b c d =>
      match evalExprLev sh b, evalCompLevG qChk qOut sh c, evalCompLevG qChk qOut sh d with
      | some _, some sc, some sd => some (tyLevJoin t sc sd)
      | _, _, _ => none
  | _, t, sh, .caseOpt (t := t0) e n s =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevG qChk qOut sh n,
              evalCompLevG qChk qOut (.cons (show TyLev t0 from se) sh) s with
          | some sn, some ss => some (tyLevJoin t sn ss)
          | _, _ => none
      | none => none
  | _, t, sh, .caseSum e l r =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevG qChk qOut (.cons se.1 sh) l,
              evalCompLevG qChk qOut (.cons se.2 sh) r with
          | some sl, some sr => some (tyLevJoin t sl sr)
          | _, _ => none
      | none => none
  | _, _, sh, .sample s e =>
      match evalExprLev sh e with
      | some _ => some (tyLevConst (.const 0) (I.smp.sTy s))
      | none => none
  | _, _, sh, .query g e =>
      match evalExprLev sh e with
      | some se => if qChk g se then some (qOut g) else none
      | none => none
  | _, t, sh, .iter _ e body =>
      match evalExprLev sh e with
      | some se =>
          match evalCompLevG qChk qOut (.cons se sh) body with
          | some s1 =>
              let inv := tyLevJoin t se s1
              match evalCompLevG qChk qOut (.cons inv sh) body with
              | some s2 => if tyLevLeB t s2 inv then some inv else none
              | none => none
          | none => none
      | none => none
  | _, _, sh, .findM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevG qChk qOut (.cons (show TyLev t0 from sl) sh) p with
          | some _ => some (show TyLev (.opt t0) from sl)
          | none => none
      | none => none
  | _, _, sh, .anyM (t := t0) _ l p =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevG qChk qOut (.cons (show TyLev t0 from sl) sh) p with
          | some _ => some ()
          | none => none
      | none => none
  | _, _, sh, .mapM (t := t0) (u := u0) _ l f =>
      match evalExprLev sh l with
      | some sl =>
          match evalCompLevG qChk qOut (.cons (show TyLev t0 from sl) sh) f with
          | some sf => some (show TyLev (.list u0) from sf)
          | none => none
      | none => none
  | _, _, sh, .consumeFirstM (t := t0) _ l p mk =>
      match evalExprLev sh l with
      | some sl =>
          let slu : TyLev t0 := sl
          match evalCompLevG qChk qOut (.cons slu sh) p, evalExprLev (.cons slu sh) mk with
          | some _, some sm => some ((), tyLevJoin t0 slu sm)
          | _, _ => none
      | none => none
  | _, b, sh, .foldM (t := t0) _ l z f =>
      match evalExprLev sh l, evalExprLev sh z with
      | some sl, some sz =>
          let slu : TyLev t0 := sl
          match evalCompLevG qChk qOut (.cons slu (.cons sz sh)) f with
          | some s1 =>
              let inv := tyLevJoin b sz s1
              match evalCompLevG qChk qOut (.cons slu (.cons inv sh)) f with
              | some s2 => if tyLevLeB b s2 inv then some inv else none
              | none => none
          | none => none
      | _, _ => none

private theorem gsupp_findML_mem {S_sig : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
    (A : AnsPred I) {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) {y : Option α}, y ∈ gsupp I A (findML f xs) → ∀ x, y = some x → x ∈ xs
  | [], _, hy, _, heq => by
      cases mem_gsupp_pure hy; cases heq
  | a :: xs, _, hy, x, heq => by
      subst heq
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind hy
      cases b
      · exact List.mem_cons_of_mem a (gsupp_findML_mem A f xs hb x rfl)
      · have h0 := mem_gsupp_pure hb
        cases h0; exact List.mem_cons_self

private theorem gsupp_mapML_forall {S_sig : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
    (A : AnsPred I) {α β : Type} (P : α → Prop) (Q : β → Prop)
    (f : α → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x, P x → ∀ y ∈ gsupp I A (f x), Q y) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) → ∀ ys ∈ gsupp I A (mapML f xs), ∀ y ∈ ys, Q y
  | [], _, _, hys, _, hy => by
      cases mem_gsupp_pure hys; cases hy
  | x :: xs, hxs, _, hys, z, hz => by
      obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
      obtain ⟨zs, hzs, hpure⟩ := mem_gsupp_bind hrest
      cases mem_gsupp_pure hpure
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hf x (hxs x List.mem_cons_self) z hy
      · exact gsupp_mapML_forall A P Q f hf xs (fun a ha => hxs a (List.mem_cons_of_mem x ha))
          zs hzs z hz'

private theorem gsupp_consumeFirstML_forall {S_sig : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I) {α : Type} (P Q : α → Prop) (hPQ : ∀ x, P x → Q x)
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mk : α → α)
    (hmk : ∀ x, P x → Q (mk x)) :
    ∀ (xs : List α), (∀ x ∈ xs, P x) →
      ∀ r ∈ gsupp I A (consumeFirstML f mk xs), ∀ y ∈ r.2, Q y
  | [], _, _, hr, _, hy => by
      cases mem_gsupp_pure hr; cases hy
  | x :: xs, hxs, _, hr, y, hy => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind hr
      cases b
      · obtain ⟨r', hr', hpure⟩ := mem_gsupp_bind hb
        cases mem_gsupp_pure hpure
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hPQ y (hxs y List.mem_cons_self)
        · exact gsupp_consumeFirstML_forall A P Q hPQ f mk hmk xs
            (fun a ha => hxs a (List.mem_cons_of_mem x ha)) r' hr' y hy'
      · cases mem_gsupp_pure hb
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hmk x (hxs x List.mem_cons_self)
        · exact hPQ y (hxs y (List.mem_cons_of_mem x hy'))

private theorem gsupp_foldML_inv {S_sig : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}
    (A : AnsPred I) {α β : Type} (P : α → Prop) (Inv : β → Prop)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x acc, P x → Inv acc → ∀ acc' ∈ gsupp I A (f x acc), Inv acc') :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, P x) → Inv z →
      ∀ acc ∈ gsupp I A (foldML f z xs), Inv acc
  | [], _, _, hz, _, hacc => by
      cases mem_gsupp_pure hacc; exact hz
  | x :: xs, z, hxs, hz, acc, hacc => by
      obtain ⟨z', hz', hrest⟩ := mem_gsupp_bind hacc
      exact gsupp_foldML_inv A P Inv f hf xs z'
        (fun a ha => hxs a (List.mem_cons_of_mem x ha))
        (hf x z (hxs x List.mem_cons_self) hz z' hz') acc hrest

private theorem gsupp_foldML_take_inv {S_sig : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I) {α β : Type} (P : α → Prop) (Inv : β → Prop)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x acc, P x → Inv acc → ∀ acc' ∈ gsupp I A (f x acc), Inv acc')
    (xs : List α) (hxs : ∀ x ∈ xs, P x) (z : β) (hz : Inv z) (j : ℕ) :
    ∀ acc ∈ gsupp I A (foldML f z (xs.take j)), Inv acc :=
  gsupp_foldML_inv A P Inv f hf (xs.take j) z (fun x hx => hxs x (List.mem_of_mem_take hx)) hz

private theorem atomicSamp_valLev {L M L1 L2 L3 L4 : ℕ}
    {smp : ReductionDsl.Samplers pqAtomicSig}
    (hsmp : smp = atomicBaseSamplers 0 Empty)
    (s : smp.Samp)
    (v : (smp.sTy s).denote) :
    ValLev L M L1 L2 L3 L4 (smp.sTy s) (tyLevConst (.const 0) (smp.sTy s)) v := by
  subst hsmp
  rcases s with _ | _ | b
  · trivial
  · trivial
  · cases b <;> trivial

private theorem evalCompLevG_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hsmp : I.smp = atomicBaseSamplers 0 Empty)
    (ShortY : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (qChk : ∀ g : I.Tag, TyLev (I.dom g) → Bool)
    (qOut : ∀ g : I.Tag, TyLev (I.cod g))
    {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (hqChk : ∀ g (se : TyLev (I.dom g)) x,
      qChk g se = true → ValLev L M L1 L2 L3 L4 (I.dom g) se x → Q g x)
    (hqOut : ∀ g (se : TyLev (I.dom g)) x y,
      qChk g se = true → ValLev L M L1 L2 L3 L4 (I.dom g) se x →
      ShortY g x y → ValLev L M L1 L2 L3 L4 (I.cod g) (qOut g) y) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (sh : EnvLevShp Γ)
      (c : Comp pqAtomicOps I Γ t) (sc : TyLev t),
      evalCompLevG qChk qOut sh c = some sc →
      ∀ (ρ : Env Γ), EnvLev L M L1 L2 L3 L4 sh ρ →
        compQFit ShortY Q c ρ ∧
          (∀ y ∈ gsupp I ShortY (wireEval c ρ), ValLev L M L1 L2 L3 L4 t sc y)
  | _, _, sh, .ret e, sc, hc, ρ, hρ =>
      ⟨trivial, fun y hy => by cases mem_gsupp_pure hy; exact evalExprLev_sound hL sh e sc hc ρ hρ⟩
  | _, _, sh, .bind c k, sc, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hc0 := evalCompLevG qChk qOut sh c as sc0 at hc
      obtain ⟨hqc, hgc⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut sh c sc0 hc0 ρ hρ
      refine ⟨⟨hqc, fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
        (.cons sc0 sh) k sc hc (.cons x ρ) ⟨hgc x hx, hρ⟩).1⟩, fun y hy => ?_⟩
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      exact (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
        (.cons sc0 sh) k sc hc (.cons x ρ) ⟨hgc x hx, hρ⟩).2 y hyk
  | _, t, sh, .ite b c d, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hb := evalExprLev sh b as sb at hc
      opt_some hc0 := evalCompLevG qChk qOut sh c as sc at hc
      opt_some hd0 := evalCompLevG qChk qOut sh d as sd at hc; cases hc
      dsimp only [compQFit, wireEval]; split_ifs
      · obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut sh c sc hc0 ρ hρ
        exact ⟨hq, fun y hy => valLev_join_left hL t sc sd y (hg y hy)⟩
      · obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut sh d sd hd0 ρ hρ
        exact ⟨hq, fun y hy => valLev_join_right hL t sc sd y (hg y hy)⟩
  | _, t, sh, .caseOpt (t := t0) e n s, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some he := evalExprLev sh e as se at hc
      opt_some hn := evalCompLevG qChk qOut sh n as sn at hc
      opt_some hs := evalCompLevG qChk qOut (.cons (t := t0) se sh) s as ss at hc; cases hc
      have hve := evalExprLev_sound hL sh e se he ρ hρ; dsimp only [compQFit, wireEval]
      rcases hv : e.eval ρ with _ | x
      · obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut sh n sn hn ρ hρ
        exact ⟨hq, fun y hy => valLev_join_left hL t sn ss y (hg y hy)⟩
      · rw [hv] at hve
        obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
          (.cons (t := t0) se sh) s ss hs (.cons x ρ) ⟨hve, hρ⟩
        exact ⟨hq, fun y hy => valLev_join_right hL t sn ss y (hg y hy)⟩
  | _, t, sh, .caseSum e l r, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some he := evalExprLev sh e as se at hc
      opt_some hl := evalCompLevG qChk qOut (.cons se.1 sh) l as sl at hc
      opt_some hr := evalCompLevG qChk qOut (.cons se.2 sh) r as sr at hc; cases hc
      have hve := evalExprLev_sound hL sh e se he ρ hρ; dsimp only [compQFit, wireEval]
      rcases hv : e.eval ρ with x | x <;> rw [hv] at hve
      · obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut (.cons se.1 sh) l sl hl (.cons x ρ) ⟨hve, hρ⟩
        exact ⟨hq, fun y hy => valLev_join_left hL t sl sr y (hg y hy)⟩
      · obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut (.cons se.2 sh) r sr hr (.cons x ρ) ⟨hve, hρ⟩
        exact ⟨hq, fun y hy => valLev_join_right hL t sl sr y (hg y hy)⟩
  | _, _, sh, .sample s e, scOut, hc, _, _ => by
      simp only [evalCompLevG] at hc; opt_some he := evalExprLev sh e as se at hc; cases hc
      exact ⟨trivial, fun y _ => atomicSamp_valLev hsmp s y⟩
  | _, _, sh, .query g e, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some he := evalExprLev sh e as se at hc
      split_ifs at hc with hchk; cases hc
      have hve := evalExprLev_sound hL sh e se he ρ hρ
      exact ⟨hqChk g se (e.eval ρ) hchk hve,
        fun y hy => hqOut g se (e.eval ρ) y hchk hve (gsupp_query_inr_subset ShortY g (e.eval ρ) hy)⟩
  | _, t, sh, .iter N e body, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some he := evalExprLev sh e as se at hc
      opt_some hb1 := evalCompLevG qChk qOut (.cons se sh) body as s1 at hc
      set inv := tyLevJoin t se s1
      opt_some hb2 := evalCompLevG qChk qOut (.cons inv sh) body as s2 at hc
      split_ifs at hc with hle; obtain rfl := Option.some.inj hc
      have hve : ValLev L M L1 L2 L3 L4 t inv (e.eval ρ) :=
        valLev_join_left hL t se s1 _ (evalExprLev_sound hL sh e se he ρ hρ)
      have hiter : ∀ j x0, ValLev L M L1 L2 L3 L4 t inv x0 →
          ∀ a ∈ gsupp I ShortY (iterM (fun x => wireEval body (.cons x ρ)) j x0),
            ValLev L M L1 L2 L3 L4 t inv a := fun j => by
        induction j with
        | zero => intro x0 hx0 a ha; simp only [iterM] at ha; cases mem_gsupp_pure ha; exact hx0
        | succ j ih =>
            intro x0 hx0 a ha; simp only [iterM] at ha; obtain ⟨x1, hx1, hax⟩ := mem_gsupp_bind ha
            exact ih x1 (valLev_of_leB t s2 inv hle x1
              ((evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut (.cons inv sh) body s2 hb2
                (.cons x0 ρ) ⟨hx0, hρ⟩).2 x1 hx1)) a hax
      exact ⟨fun j _ a ha => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut (.cons inv sh)
        body s2 hb2 (.cons a ρ) ⟨hiter j (e.eval ρ) hve a ha, hρ⟩).1, hiter N (e.eval ρ) hve⟩
  | _, _, sh, .findM (t := t0) _ l p, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hl := evalExprLev sh l as sl at hc
      opt_some hp := evalCompLevG qChk qOut (.cons (t := t0) sl sh) p as sp at hc; cases hc
      have hvl := evalExprLev_sound hL sh l scOut hl ρ hρ
      refine ⟨fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
        (.cons (t := t0) scOut sh) p sp hp (.cons x ρ) ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1, fun y hy => ?_⟩
      rcases y with _ | x; · trivial
      exact hvl x (List.mem_of_mem_take (gsupp_findML_mem ShortY _ _ hy x rfl))
  | _, _, sh, .anyM (t := t0) _ l p, _, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hl := evalExprLev sh l as sl at hc
      opt_some hp := evalCompLevG qChk qOut (.cons (t := t0) sl sh) p as sp at hc
      have hvl := evalExprLev_sound hL sh l sl hl ρ hρ
      exact ⟨fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
        (.cons (t := t0) sl sh) p sp hp (.cons x ρ) ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1, fun _ _ => trivial⟩
  | _, _, sh, .mapM (t := t0) (u := u0) K l f, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hl := evalExprLev sh l as sl at hc
      opt_some hf := evalCompLevG qChk qOut (.cons (t := t0) sl sh) f as sf at hc; cases hc
      have hvl := evalExprLev_sound hL sh l sl hl ρ hρ
      exact ⟨fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
          (.cons (t := t0) sl sh) f scOut hf (.cons x ρ) ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1,
        fun ys hys => gsupp_mapML_forall ShortY (ValLev L M L1 L2 L3 L4 t0 sl) (ValLev L M L1 L2 L3 L4 u0 scOut)
          (fun x => wireEval f (.cons x ρ))
          (fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
            (.cons (t := t0) sl sh) f scOut hf (.cons x ρ) ⟨hx, hρ⟩).2)
          ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx)) ys hys⟩
  | _, _, sh, .consumeFirstM (t := t0) K l p mk, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hl := evalExprLev sh l as sl at hc
      opt_some hp := evalCompLevG qChk qOut (.cons (t := t0) sl sh) p as sp at hc
      opt_some hm := evalExprLev (.cons (t := t0) sl sh) mk as sm at hc; cases hc
      have hvl := evalExprLev_sound hL sh l sl hl ρ hρ
      exact ⟨fun x hx => (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
          (.cons (t := t0) sl sh) p sp hp (.cons x ρ) ⟨hvl x (List.mem_of_mem_take hx), hρ⟩).1,
        fun r hr => ⟨trivial, gsupp_consumeFirstML_forall ShortY
          (ValLev L M L1 L2 L3 L4 t0 sl) (ValLev L M L1 L2 L3 L4 t0 (tyLevJoin t0 sl sm))
          (fun x hx => valLev_join_left hL t0 sl sm x hx)
          (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ))
          (fun x hx => valLev_join_right hL t0 sl sm _
            (evalExprLev_sound hL (.cons (t := t0) sl sh) mk sm hm (.cons x ρ) ⟨hx, hρ⟩))
          ((l.eval ρ).take K) (fun x hx => hvl x (List.mem_of_mem_take hx)) r hr⟩⟩
  | _, b, sh, .foldM (t := t0) K l z f, scOut, hc, ρ, hρ => by
      simp only [evalCompLevG] at hc; opt_some hl := evalExprLev sh l as sl at hc
      opt_some hz := evalExprLev sh z as sz at hc
      opt_some hf1 := evalCompLevG qChk qOut (.cons (t := t0) sl (.cons sz sh)) f as s1 at hc
      set inv := tyLevJoin b sz s1
      opt_some hf2 := evalCompLevG qChk qOut (.cons (t := t0) sl (.cons inv sh)) f as s2 at hc
      split_ifs at hc with hle; obtain rfl := Option.some.inj hc
      have hvl := evalExprLev_sound hL sh l sl hl ρ hρ
      have hvz : ValLev L M L1 L2 L3 L4 b inv (z.eval ρ) :=
        valLev_join_left hL b sz s1 _ (evalExprLev_sound hL sh z sz hz ρ hρ)
      have hstep : ∀ x acc, ValLev L M L1 L2 L3 L4 t0 sl x → ValLev L M L1 L2 L3 L4 b inv acc →
          ∀ acc' ∈ gsupp I ShortY (wireEval f (.cons x (.cons acc ρ))),
            ValLev L M L1 L2 L3 L4 b inv acc' := fun x acc hx hacc acc' hacc' =>
        valLev_of_leB b s2 inv hle acc'
          ((evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut
            (.cons (t := t0) sl (.cons inv sh)) f s2 hf2 (.cons x (.cons acc ρ)) ⟨hx, hacc, hρ⟩).2 acc' hacc')
      exact ⟨fun j _ x hxj acc hacc =>
          (evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut (.cons (t := t0) sl (.cons inv sh))
            f s2 hf2 (.cons x (.cons acc ρ)) ⟨hvl x (List.mem_of_getElem? hxj),
              gsupp_foldML_take_inv ShortY (ValLev L M L1 L2 L3 L4 t0 sl) (ValLev L M L1 L2 L3 L4 b inv)
                (fun a c0 => wireEval f (.cons a (.cons c0 ρ))) hstep (l.eval ρ) hvl (z.eval ρ) hvz j acc hacc,
              hρ⟩).1,
        gsupp_foldML_take_inv ShortY (ValLev L M L1 L2 L3 L4 t0 sl) (ValLev L M L1 L2 L3 L4 b inv)
          (fun a c0 => wireEval f (.cons a (.cons c0 ρ))) hstep (l.eval ρ) hvl (z.eval ρ) hvz K⟩

@[expose] def ptagOutLev : (t : AuthPTag) → TyLev t.cod
  | .inr (.spqrInitSend _ _) => (.const 87530, (.const 87530, .const 87530))
  | .inr (.spqrInitRecv _ _) => (⟨58330, 2, 0, 0, 0, 0, 0⟩, ⟨58330, 2, 0, 0, 0, 0, 0⟩)
  | .inr (.aeadEnc _ _ _) => ⟨439131, 4, 0, 0, 0, 0, 0⟩
  | .inr (.aeadDec _ _ _) => ⟨439131, 4, 0, 0, 0, 0, 0⟩
  | t => tyLevConst (.const 14564) t.cod

@[expose] def ptagArgChk : (t : AuthPTag) → TyLev t.dom → Bool
  | .inr (.spqrInitSend _ _), (bk, br) =>
      bk.leB (.const 14600) && br.leB (.const 14600)
  | .inr (.spqrInitRecv _ _), (bk, bm) =>
      bk.leB (.const 14600) && bm.normL.leB ⟨0, 1, 0, 0, 0, 0, 0⟩
  | .inr (.aeadEnc _ _ _), (bmk, (bad, bpt)) =>
      (bmk.1.add (bmk.2.1.add bmk.2.2)).normL.leB (.const 45000) &&
        (bad.add bpt).normL.leB ⟨160000, 2, 0, 0, 0, 0, 0⟩
  | .inr (.aeadDec _ _ _), (bmk, (bad, bct)) =>
      (bmk.1.add (bmk.2.1.add bmk.2.2)).normL.leB (.const 45000) &&
        (bad.add bct).normL.leB ⟨160000, 2, 0, 0, 0, 0, 0⟩
  | _, _ => true

@[expose] def sigDdhOutLev : (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.cod g)
  | .inl t => ptagOutLev t
  | .inr _ => tyLevConst (.const 14564) _

@[expose] def sigDdhArgChk : (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.dom g) → Bool
  | .inl t, s => ptagArgChk t s
  | .inr _, _ => true

@[expose] def bundleSh :
    TyLev (.prod (PB 32) (.prod PU32 (.prod (PB 32) (.prod (PB 64)
      (.prod (.opt (.prod PU32 (PB 32)))
        (.prod PU32 (.prod (PB 1568) (PB 64)))))))) :=
  (⟨0, 0, 0, 1, 0, 0, 0⟩, ((), (⟨0, 0, 0, 0, 0, 0, 1⟩, (⟨0, 0, 0, 0, 0, 0, 1⟩,
    (((), ⟨0, 0, 0, 0, 0, 0, 1⟩), ((), (⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩)))))))

@[expose] def hdrSh :
    TyLev (.prod (PB 32) (.prod (PB 32) (.prod PU32
      (.prod (.opt PU32) (.prod PU32 (PB 1568)))))) :=
  (⟨0, 0, 0, 1, 0, 0, 0⟩, (⟨0, 0, 0, 0, 0, 0, 1⟩, ((), ((), ((), ⟨0, 0, 0, 0, 0, 0, 1⟩)))))

@[expose] def preKeyMsgSh : TyLev preKeyMsgT :=
  (hdrSh, (⟨0, 0, 0, 0, 1, 0, 0⟩, (⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩)))

@[expose] def authQSh (S : Setup) : TyLev (authCodec S).Q :=
  let sendSh := (none, (none, (bundleSh, (⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩))))
  let recvSh := (none, (none, (none, preKeyMsgSh)))
  (none, (none, ((none, none), ((none, (none, none)),
    (sendSh, (sendSh, (recvSh, (recvSh,
      (⟨0, 0, 0, 0, 0, 0, 1⟩, ((⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩),
        ((), ⟨0, 0, 0, 0, 0, 0, 1⟩)))))))))))

@[expose] def stBasePB (w : ℕ) : BLen :=
  if Nat.beq w 192 then ⟨120000, 1, 1, 0, 0, 0, 0⟩
  else if Nat.beq w 1568 then ⟨14600, 1, 1, 0, 0, 0, 0⟩
  else if Nat.beq w 2048 then ⟨90000, 2, 0, 0, 0, 0, 0⟩
  else if Nat.beq w 3168 then ⟨14600, 1, 1, 0, 0, 0, 0⟩
  else if Nat.beq w 8192 then ⟨445000, 4, 1, 0, 0, 0, 0⟩
  else if Nat.beq w 8318 then ⟨150000, 2, 0, 0, 0, 0, 0⟩
  else ⟨14600, 1, 0, 0, 0, 0, 0⟩

@[expose] def stBaseP : (s : AtomicSort) → BaseLev s
  | .pbytes w | .bytes w => stBasePB w
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

@[expose] def stInv : (t : Ty pqAtomicSig) → TyLev t
  | .prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
      (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32)) .bool))) =>
      (.const 14600, (.const 14600, (.const 14600, (.const 14600, ()))))
  | .prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
      (.prod (.sum .nat (.sum (.prod .nat .nat) (.prod .nat .nat))) (.opt (.prod .nat .nat)))) =>
      (.const 14600, (.const 14600, ((none, ((none, none), (none, none))), (none, none))))
  | .prod .nat (.prod (.base (.pbytes 32)) (.opt (.prod (.base (.pbytes 1569)) (.base (.pbytes 64))))) =>
      (none, (.const 14600, (stBaseP (.pbytes 1569), stBaseP (.pbytes 64))))
  | .prod (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32)) (.base (.pbytes 32))))
      (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
        (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
          (.prod (.base (.pbytes 32)) (.base (.pbytes 16)))))))) =>
      ((.const 14600, (.const 14600, .const 14600)),
       (.const 14600, (.const 14600, (.const 14600,
         (.const 14600, (.const 14600, (.const 14600, .const 14600)))))))
  | .prod (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32)) (.base (.pbytes 32))))
      (.prod (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
        (.prod (.base (.pbytes 32)) (.base (.pbytes 32))))) v) =>
      ((.const 14600, (.const 14600, .const 14600)),
       ((.const 14600, (.const 14600, (.const 14600, .const 14600))), stInv v))
  | .prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32)) (.base (.pbytes 16))) =>
      (.const 14600, (.const 14600, .const 14600))
  | .prod (.base (.bytes 32)) (.prod (.base (.bytes 32)) (.base (.bytes 16))) =>
      (.const 14600, (.const 14600, .const 14600))
  | .prod (.base (.pbytes 192)) (.prod (.base (.pbytes 32))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32)))) =>
      (stBaseP (.pbytes 192), (.const 14600, (.const 14600, .const 14600)))
  | .prod (.base (.bytes 192)) (.prod (.base (.pbytes 32))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32)))) =>
      (stBaseP (.bytes 192), (.const 14600, (.const 14600, .const 14600)))
  | .prod (.base (.bytes 192)) (.prod (.prod (.base (.pbytes 32))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32)))) .nat) =>
      (stBaseP (.bytes 192), ((.const 14600, (.const 14600, .const 14600)), none))
  | .prod (.prod (.base (.pbytes 32)) (.base (.pbytes 32)))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32))) =>
      ((stBaseP (.pbytes 32), stBaseP (.pbytes 32)), (.const 14600, .const 14600))
  | .prod (.prod (.base (.bytes 32)) (.base (.bytes 32)))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32))) =>
      ((stBaseP (.bytes 32), stBaseP (.bytes 32)), (.const 14600, .const 14600))
  | .prod (.opt u) (.prod (.base (.pbytes 32)) (.prod (.base (.pbytes 32))
      (.prod (.base (.pbytes 32)) (.base (.pbytes 32))))) =>
      (stInv u, (stBaseP (.pbytes 32), (.const 14600, (.const 14600, .const 14600))))
  | .base s => stBaseP s
  | .unit | .bool => ()
  | .nat => none
  | .opt (.base (.pbytes 32)) => ⟨90000, 2, 0, 0, 0, 0, 0⟩
  | .opt u | .list u | .tbl u => stInv u
  | .prod u v | .sum u v => (stInv u, stInv v)

@[expose] def compPostOK {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (qChk : ∀ g : I.Tag, TyLev (I.dom g) → Bool)
    (qOut : ∀ g : I.Tag, TyLev (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (c : Comp pqAtomicOps I Γ t) (post : TyLev t → Bool) : Bool :=
  match evalCompLevG qChk qOut sh c with
  | some sc => post sc
  | none => false

theorem compPostOK_sound {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (hsmp : I.smp = atomicBaseSamplers 0 Empty)
    (ShortY : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (qChk : ∀ g : I.Tag, TyLev (I.dom g) → Bool)
    (qOut : ∀ g : I.Tag, TyLev (I.cod g))
    {L M L1 L2 L3 L4 : ℕ} (hL : L1 + L2 + L3 + L4 ≤ L)
    (hqChk : ∀ g se x, qChk g se = true → ValLev L M L1 L2 L3 L4 (I.dom g) se x → Q g x)
    (hqOut : ∀ g se x y, qChk g se = true → ValLev L M L1 L2 L3 L4 (I.dom g) se x →
      ShortY g x y → ValLev L M L1 L2 L3 L4 (I.cod g) (qOut g) y)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (c : Comp pqAtomicOps I Γ t) (post : TyLev t → Bool)
    (hok : compPostOK qChk qOut sh c post = true)
    (ρ : Env Γ) (hρ : EnvLev L M L1 L2 L3 L4 sh ρ) :
    ∃ sc : TyLev t, post sc = true ∧ compQFit ShortY Q c ρ ∧
      (∀ y ∈ gsupp I ShortY (wireEval c ρ), ValLev L M L1 L2 L3 L4 t sc y) := by
  unfold compPostOK at hok
  rcases hc : evalCompLevG qChk qOut sh c with _ | sc
  · simp [hc] at hok
  simp only [hc] at hok
  obtain ⟨hq, hg⟩ := evalCompLevG_sound hsmp ShortY Q qChk qOut hL hqChk hqOut sh c sc hc ρ hρ
  exact ⟨sc, hok, hq, hg⟩

private theorem blen_normL_join_leB {a b d : BLen}
    (ha : a.normL.leB d = true) (hb : b.normL.leB d = true) :
    (a.join b).normL.leB d = true := by
  simp only [BLen.normL, BLen.leB, Bool.and_eq_true, Nat.ble_eq] at ha hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hac, hakL⟩, hakM⟩, _⟩, _⟩, _⟩, _⟩, hdL⟩, hdM⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩ := ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbc, hbkL⟩, hbkM⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hb
  unfold BLen.join
  split_ifs
  · simp only [BLen.normL, BLen.leB, Bool.and_eq_true, Nat.ble_eq, Nat.zero_add, Nat.zero_le, and_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨max_le hac hbc, max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
      (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))⟩,
      max_le hakM hbkM⟩, hdL⟩, hdM⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩
  · simp only [BLen.normL, BLen.leB, Bool.and_eq_true, Nat.ble_eq, Nat.max_self, Nat.add_zero, Nat.zero_le, and_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨max_le hac hbc, max_le hakL hbkL⟩, max_le hakM hbkM⟩, hdL⟩, hdM⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩

private theorem tyLevLeB_normL_join :
    ∀ (t : Ty pqAtomicSig) (a b d : TyLev t),
      tyLevLeB t (tyLevNormL t a) d = true →
      tyLevLeB t (tyLevNormL t b) d = true →
      tyLevLeB t (tyLevNormL t (tyLevJoin t a b)) d = true
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => rfl
  | .nat, _, _, none, _, _ => rfl
  | .nat, _, _, some _, ha, _ => Bool.noConfusion ha
  | .base (.pbytes _), a, b, d, ha, hb | .base (.bytes _), a, b, d, ha, hb =>
      blen_normL_join_leB ha hb
  | .base .pu32, _, _, _, _, _ | .base .u8, _, _, _, _, _
  | .base .u32, _, _, _, _, _ | .base .u64, _, _, _, _, _
  | .base .bv128, _, _, _, _, _ | .base .bv256, _, _, _, _, _
  | .base .bv512, _, _, _, _, _ | .base (.fin _), _, _, _, _, _
  | .base .pk, _, _, _, _, _ | .base .idKey, _, _, _, _, _
  | .base .plain, _, _, _, _, _ | .base .pt, _, _, _, _, _
  | .base .ghostSt, _, _, _, _, _ | .base .binSt, _, _, _, _, _ => rfl
  | .opt u, a, b, d, ha, hb | .list u, a, b, d, ha, hb | .tbl u, a, b, d, ha, hb =>
      tyLevLeB_normL_join u a b d ha hb
  | .prod u v, a, b, d, ha, hb | .sum u v, a, b, d, ha, hb => by
      simp only [tyLevJoin, tyLevNormL, tyLevLeB, Bool.and_eq_true] at ha hb ⊢
      exact ⟨tyLevLeB_normL_join u a.1 b.1 d.1 ha.1 hb.1,
        tyLevLeB_normL_join v a.2 b.2 d.2 ha.2 hb.2⟩

theorem compPostOK_caseSum_var {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (qChk : ∀ g : I.Tag, TyLev (I.dom g) → Bool) (qOut : ∀ g : I.Tag, TyLev (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (v : Var Γ (.sum a b))
    (l : Comp pqAtomicOps I (a :: Γ) t) (r : Comp pqAtomicOps I (b :: Γ) t)
    (post : TyLev t → Bool)
    (hjoin : ∀ x y, post x = true → post y = true → post (tyLevJoin t x y) = true)
    (hl : compPostOK qChk qOut (.cons (sh.get v).1 sh) l post = true)
    (hr : compPostOK qChk qOut (.cons (sh.get v).2 sh) r post = true) :
    compPostOK qChk qOut sh (.caseSum (.var v) l r) post = true := by
  unfold compPostOK at hl hr ⊢
  dsimp only [evalCompLevG, evalExprLev]
  rcases h1 : evalCompLevG qChk qOut (.cons (sh.get v).1 sh) l with _ | sl
  · simp [h1] at hl
  rcases h2 : evalCompLevG qChk qOut (.cons (sh.get v).2 sh) r with _ | sr
  · simp [h2] at hr
  rw [h1] at hl; rw [h2] at hr
  exact hjoin sl sr hl hr

theorem post1_join (R σ : Ty pqAtomicSig) (x y : TyLev (.prod R σ))
    (hx : tyLevLeB σ (tyLevNormL σ x.2) (stInv σ) = true)
    (hy : tyLevLeB σ (tyLevNormL σ y.2) (stInv σ) = true) :
    tyLevLeB σ (tyLevNormL σ (tyLevJoin (.prod R σ) x y).2) (stInv σ) = true :=
  tyLevLeB_normL_join σ x.2 y.2 (stInv σ) hx hy

theorem postPre_join (R ch π σ : Ty pqAtomicSig)
    (x y : TyLev (.sum (.prod R σ) (.prod ch (.prod π σ))))
    (hx : (tyLevLeB σ (tyLevNormL σ x.1.2) (stInv σ) &&
           tyLevLeB π (tyLevNormL π x.2.2.1) (stInv π) &&
           tyLevLeB σ (tyLevNormL σ x.2.2.2) (stInv σ)) = true)
    (hy : (tyLevLeB σ (tyLevNormL σ y.1.2) (stInv σ) &&
           tyLevLeB π (tyLevNormL π y.2.2.1) (stInv π) &&
           tyLevLeB σ (tyLevNormL σ y.2.2.2) (stInv σ)) = true) :
    (tyLevLeB σ (tyLevNormL σ (tyLevJoin (.sum (.prod R σ) (.prod ch (.prod π σ))) x y).1.2)
       (stInv σ) &&
     tyLevLeB π (tyLevNormL π (tyLevJoin (.sum (.prod R σ) (.prod ch (.prod π σ))) x y).2.2.1)
       (stInv π) &&
     tyLevLeB σ (tyLevNormL σ (tyLevJoin (.sum (.prod R σ) (.prod ch (.prod π σ))) x y).2.2.2)
       (stInv σ)) = true := by
  simp only [Bool.and_eq_true] at hx hy ⊢
  exact ⟨⟨tyLevLeB_normL_join σ x.1.2 y.1.2 (stInv σ) hx.1.1 hy.1.1,
    tyLevLeB_normL_join π x.2.2.1 y.2.2.1 (stInv π) hx.1.2 hy.1.2⟩,
    tyLevLeB_normL_join σ x.2.2.2 y.2.2.2 (stInv σ) hx.2 hy.2⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs
