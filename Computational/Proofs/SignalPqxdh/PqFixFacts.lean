/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.PqxdhIoFacts -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.IoChargeF
public import Computational.Proofs.ReductionDsl.RunFixFits -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import

/-!
# PQXDH Fixed-Width Table Facts (option D-P)

**Checked by Lean.** Table-level facts for the headline fixity `pqFix S b` of the PQXDH
reductions over `pqAtomicOps`:

* `ReductionDsl.Ty.ioCapF_le_polyMax`: generic polynomial bound on `Ty.ioCapF` from a base-sort profile;
* `atomicSig_ioPolyF`: the atomic profile under `AtomicSort.fixed` (fixed sorts are degree `0`);
* `pqFixOk`: the operators whose fixed-width outputs are determined by fixed-width inputs
  (`pqAtomicOps_fixHonest`) and whose I/O caps are degree `≤ 1` (`pqAtomicOps_ioCappedF`);
* `PqIoF`: the per-interface/codec degree-`1` certificate, its `IoCapHypsF` instance at
  `M = 682 * (W + 1)` (`PqIoF.capHyps`), and one certificate per PQXDH interface/codec pair;
* `pqAtomicSamplers_fixHonest`: the coin-only samplers emit `FixFits` values.
-/
open scoped ReductionDsl
open Computational.Proofs.SignalPqxdh.PqxdhIoFacts (ChalIoPoly authCodec_ioPoly eufCmaSignOracle_ioPoly gapDhDdhOracle_ioPoly hmacPrfOracle_ioPoly msgKeyPrfOracle_ioPoly pqAuthChalIface_ioPoly pqAuthPrimIface_ioPoly pqChalIface_ioPoly sigAndDdhOracle_ioPoly)
open ReductionDsl (AtomicPureOp AtomicSort Env Expr GameCodec Iface IfaceIoPoly PB PTag Sig Ty atomicIoCoef atomicIoDeg atomicPureOps_ioPoly atomicSig atomicSig_ioPoly pqAtomicOps pqAtomicSamplers pqAtomicSig pqKeyIndCodec pqKeyIndCodec_ioPoly pqPrimIface pqPrimIface_ioPoly toLEBytes)
open SignalPqxdh (Setup)
open SignalPqxdh.Costed (AuthPTag ChallengerOracle authCodec eufCmaSignOracle gapDhDdhOracle hmacPrfOracle msgKeyPrfOracle pqAuthChalIface pqAuthPrimIface pqChalIface sigAndDdhOracle)

public section

namespace Computational.Proofs.SignalPqxdh.PqFixFacts

open Computational.Proofs.ReductionDsl.IoChargeF (IoCapHypsF OpsIoCappedOnF)
open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred OpsFixHonestOnE SampFixHonest)

set_option autoImplicit false

variable {S : Sig}

/-! ## Generic fixed-width polynomial bound -/

/-- Base-sort polynomial profile of `Ty.ioCapF F`: `ioCapF F W (.base b) ≤ cf b * (W + 1) ^ dg b`. -/
@[expose] def SigIoPolyF (S : Sig) (F : ReductionDsl.Ty.Fix S) (cf dg : S.Base → ℕ) : Prop :=
  ∀ b W, ReductionDsl.Ty.ioCapF F W (.base b : Ty S) ≤ cf b * (W + 1) ^ dg b

variable {cf dg : S.Base → ℕ}

private theorem one_le_powF (W d : ℕ) : 1 ≤ (W + 1) ^ d := Nat.one_le_pow _ _ (by omega)

private theorem pow_le_pow_max_leftF (W a b : ℕ) : (W + 1) ^ a ≤ (W + 1) ^ max a b :=
  Nat.pow_le_pow_right (by omega) (le_max_left _ _)

private theorem pow_le_pow_max_rightF (W a b : ℕ) : (W + 1) ^ b ≤ (W + 1) ^ max a b :=
  Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- `Ty.ioCapF F W t ≤ t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg` for every value type. -/
theorem _root_.ReductionDsl.Ty.ioCapF_le_polyMax {F : ReductionDsl.Ty.Fix S} (h : SigIoPolyF S F cf dg) (W : ℕ) :
    ∀ t : Ty S, t.ioCapF F W ≤ t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg
  | .base b => h b W
  | .unit => by simp [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
  | .bool => by simp [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
  | .nat => by
    have := _root_.ReductionDsl.Ty.ioCapF_nat_le F W
    simp only [ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg, Nat.pow_one, one_mul]
    exact this
  | .opt t => by
    have ih := ReductionDsl.Ty.ioCapF_le_polyMax h W t
    have hp := one_le_powF W (t.ioDeg dg)
    simp only [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
    rw [Nat.add_mul]; omega
  | .prod t u => by
    have iht := ReductionDsl.Ty.ioCapF_le_polyMax h W t
    have ihu := ReductionDsl.Ty.ioCapF_le_polyMax h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoefMax cf)
      (pow_le_pow_max_leftF W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoefMax cf)
      (pow_le_pow_max_rightF W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_powF W (max (t.ioDeg dg) (u.ioDeg dg))
    simp only [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
    rw [Nat.add_mul, Nat.add_mul]; omega
  | .sum t u => by
    have iht := ReductionDsl.Ty.ioCapF_le_polyMax h W t
    have ihu := ReductionDsl.Ty.ioCapF_le_polyMax h W u
    have h1 := Nat.mul_le_mul_left (t.ioCoefMax cf)
      (pow_le_pow_max_leftF W (t.ioDeg dg) (u.ioDeg dg))
    have h2 := Nat.mul_le_mul_left (u.ioCoefMax cf)
      (pow_le_pow_max_rightF W (t.ioDeg dg) (u.ioDeg dg))
    have hp := one_le_powF W (max (t.ioDeg dg) (u.ioDeg dg))
    have hmt := Nat.mul_le_mul_right ((W + 1) ^ max (t.ioDeg dg) (u.ioDeg dg))
      (le_max_left (t.ioCoefMax cf) (u.ioCoefMax cf))
    have hmu := Nat.mul_le_mul_right ((W + 1) ^ max (t.ioDeg dg) (u.ioDeg dg))
      (le_max_right (t.ioCoefMax cf) (u.ioCoefMax cf))
    simp only [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
    rw [Nat.add_mul]
    have := max_le (iht.trans (h1.trans hmt)) (ihu.trans (h2.trans hmu))
    omega
  | .list t => by
    have ih := ReductionDsl.Ty.ioCapF_le_polyMax h W t
    have hp := one_le_powF W (t.ioDeg dg)
    have h1 := Nat.mul_le_mul_left W ih
    have e : (t.ioCoefMax cf + 1) * (W + 1) ^ (t.ioDeg dg + 1) =
        W * (t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg) + t.ioCoefMax cf * (W + 1) ^ t.ioDeg dg +
          W * (W + 1) ^ t.ioDeg dg + (W + 1) ^ t.ioDeg dg := by ring
    simp only [ReductionDsl.Ty.ioCapF, ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioDeg]
    rw [e]; omega
  | .tbl _ => by simp [ReductionDsl.Ty.ioCapF]

/-- Degree-`1` form of `ReductionDsl.Ty.ioCapF_le_polyMax`. -/
theorem _root_.ReductionDsl.Ty.ioCapF_le_deg1 {F : ReductionDsl.Ty.Fix S} (h : SigIoPolyF S F cf dg) {t : Ty S}
    (hd : t.ioDeg dg ≤ 1) (W : ℕ) : t.ioCapF F W ≤ t.ioCoefMax cf * (W + 1) :=
  (ReductionDsl.Ty.ioCapF_le_polyMax h W t).trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) hd).trans (by simp)))

theorem _root_.ReductionDsl.Ty.ioCoefMax_le_ioCoef (cf : S.Base → ℕ) : ∀ t : Ty S, t.ioCoefMax cf ≤ t.ioCoef cf
  | .base _ => le_rfl
  | .unit => le_rfl
  | .bool => le_rfl
  | .nat => le_rfl
  | .opt t => by
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf t
    simp only [ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioCoef]; omega
  | .prod t u => by
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf t
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf u
    simp only [ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioCoef]; omega
  | .sum t u => by
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf t
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf u
    simp only [ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioCoef]; omega
  | .list t => by
    have := ReductionDsl.Ty.ioCoefMax_le_ioCoef cf t
    simp only [ReductionDsl.Ty.ioCoefMax, ReductionDsl.Ty.ioCoef]; omega
  | .tbl _ => le_rfl

theorem _root_.ReductionDsl.Ty.ioCoefMax_mono {cf cf' : S.Base → ℕ} (hc : ∀ b, cf b ≤ cf' b) :
    ∀ t : Ty S, t.ioCoefMax cf ≤ t.ioCoefMax cf'
  | .base b => hc b
  | .unit => le_rfl
  | .bool => le_rfl
  | .nat => le_rfl
  | .opt t => by
    have := ReductionDsl.Ty.ioCoefMax_mono hc t
    simp only [ReductionDsl.Ty.ioCoefMax]; omega
  | .prod t u => by
    have := ReductionDsl.Ty.ioCoefMax_mono hc t
    have := ReductionDsl.Ty.ioCoefMax_mono hc u
    simp only [ReductionDsl.Ty.ioCoefMax]; omega
  | .sum t u => by
    have := ReductionDsl.Ty.ioCoefMax_mono hc t
    have := ReductionDsl.Ty.ioCoefMax_mono hc u
    simp only [ReductionDsl.Ty.ioCoefMax]; omega
  | .list t => by
    have := ReductionDsl.Ty.ioCoefMax_mono hc t
    simp only [ReductionDsl.Ty.ioCoefMax]; omega
  | .tbl _ => le_rfl

/-! ## Atomic fixed-width profile -/

/-- Coefficient profile of `Ty.ioCapF` under `AtomicSort.fixed`: fixed sorts are charged their
one-block cap, other sorts their `atomicIoCoef`. -/
@[expose] def atomicIoCoefFix (b : AtomicSort) : ℕ :=
  if b.fixed then ReductionDsl.AtomicSort.ioCap b 1 else atomicIoCoef b

/-- Degree profile of `Ty.ioCapF` under `AtomicSort.fixed`: fixed sorts are degree `0`. -/
@[expose] def atomicIoDegFix (b : AtomicSort) : ℕ :=
  if b.fixed then 0 else atomicIoDeg b

theorem atomicIoCoefFix_le (b : AtomicSort) : atomicIoCoefFix b ≤ atomicIoCoef b := by
  cases b <;> simp [atomicIoCoefFix, ReductionDsl.AtomicSort.fixed, ReductionDsl.AtomicSort.ioCap, atomicIoCoef]

theorem atomicSig_ioPolyF (ℓ : ℕ) (Pt : Type) (natBits : Option ℕ) :
    SigIoPolyF (atomicSig ℓ Pt) ⟨ReductionDsl.AtomicSort.fixed, natBits⟩ atomicIoCoefFix atomicIoDegFix := by
  intro b W
  by_cases hb : ReductionDsl.AtomicSort.fixed b = true
  · simp only [ReductionDsl.Ty.ioCapF, hb, ite_true, atomicIoCoefFix, atomicIoDegFix, pow_zero, mul_one]
    cases b <;> simp only [ReductionDsl.AtomicSort.fixed, Bool.false_eq_true] at hb <;>
      simp only [ReductionDsl.AtomicSort.ioCap, le_refl]
    rename_i w
    have h1 : (w : ℕ) * min W 1 ≤ (w : ℕ) * 1 := Nat.mul_le_mul_left _ (min_le_right _ _)
    have h2 := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right h1 31)
    omega
  · have hb' : ReductionDsl.AtomicSort.fixed b = false := by simpa using hb
    simp only [ReductionDsl.Ty.ioCapF, hb', Bool.false_eq_true, ite_false, atomicIoCoefFix, atomicIoDegFix]
    exact atomicSig_ioPoly ℓ Pt b W

/-! ## Fixed-width leaves -/

/-- Atomic sorts whose values always satisfy the one-block fixity (every sort but `pbytes`). -/
@[expose] def atomicFixTriv : AtomicSort → Bool
  | .pbytes _ => false
  | _ => true

/-- Types whose values always satisfy `Ty.FixFits` under `AtomicSort.fixed` and `natBits = none`. -/
@[expose] def _root_.ReductionDsl.Ty.atomicFixTriv {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base b => Computational.Proofs.SignalPqxdh.PqFixFacts.atomicFixTriv b
  | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => t.atomicFixTriv
  | .prod t u | .sum t u => t.atomicFixTriv && u.atomicFixTriv

theorem _root_.ReductionDsl.Ty.fixFits_of_atomicFixTriv {ℓ : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)), t.atomicFixTriv = true → ∀ x,
      t.FixFits ⟨ReductionDsl.AtomicSort.fixed, Option.none⟩ x
  | .base b, h, x => by
    intro hf
    cases b <;> simp_all [ReductionDsl.Ty.atomicFixTriv, Computational.Proofs.SignalPqxdh.PqFixFacts.atomicFixTriv, ReductionDsl.AtomicSort.fixed,
      ReductionDsl.AtomicSort.blocks]
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, _ => by intro k hk; cases hk
  | .opt t, h, x => by
    cases x with
    | none => trivial
    | some a => exact ReductionDsl.Ty.fixFits_of_atomicFixTriv t h a
  | .list t, h, l => fun a _ => ReductionDsl.Ty.fixFits_of_atomicFixTriv t h a
  | .tbl t, h, m => fun i => ReductionDsl.Ty.fixFits_of_atomicFixTriv t h (m i)
  | .prod t u, h, x => by
    simp only [ReductionDsl.Ty.atomicFixTriv, Bool.and_eq_true] at h
    exact ⟨ReductionDsl.Ty.fixFits_of_atomicFixTriv t h.1 x.1, ReductionDsl.Ty.fixFits_of_atomicFixTriv u h.2 x.2⟩
  | .sum t u, h, x => by
    simp only [ReductionDsl.Ty.atomicFixTriv, Bool.and_eq_true] at h
    cases x with
    | inl a => exact ReductionDsl.Ty.fixFits_of_atomicFixTriv t h.1 a
    | inr b => exact ReductionDsl.Ty.fixFits_of_atomicFixTriv u h.2 b

theorem fixFits_pb_iff {ℓ : ℕ} {Pt : Type} {natBits : Option ℕ} (w : ℕ+) (x : SignalPqxdh.Bytes) :
    (PB (ℓ := ℓ) (Pt := Pt) w).FixFits ⟨ReductionDsl.AtomicSort.fixed, natBits⟩ x ↔ x.length ≤ (w : ℕ) := by
  have hw : 0 < (w : ℕ) := w.pos
  simp only [ReductionDsl.Ty.FixFits, ReductionDsl.AtomicSort.fixed, ReductionDsl.AtomicSort.blocks, forall_const]
  constructor
  · intro h
    have : (x.length + (w : ℕ) - 1) / (w : ℕ) < 2 := by omega
    rw [Nat.div_lt_iff_lt_mul hw] at this
    omega
  · intro h
    have : (x.length + (w : ℕ) - 1) / (w : ℕ) < 2 := by
      rw [Nat.div_lt_iff_lt_mul hw]; omega
    omega

private theorem pbVarint_go_length_le_128 :
    ∀ (f k n : ℕ), n < 128 ^ (k + 1) → (SignalPqxdh.pbVarint.go f n).length ≤ k + 1
  | 0, _, _, _ => by simp [SignalPqxdh.pbVarint.go]
  | f + 1, k, n, hn => by
    unfold SignalPqxdh.pbVarint.go
    split
    · simp
    · rename_i hge
      cases k with
      | zero => simp at hn; omega
      | succ k =>
        have hdiv : n / 128 < 128 ^ (k + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]
          rw [pow_succ] at hn
          exact hn
        have ih := pbVarint_go_length_le_128 f k (n / 128) hdiv
        simp only [List.length_cons]
        omega

/-- A protobuf varint of a value below `2 ^ 64` has at most `10` bytes. -/
theorem pbVarint_length_le_10 {n : ℕ} (hn : n < 2 ^ 64) : (SignalPqxdh.pbVarint n).length ≤ 10 :=
  pbVarint_go_length_le_128 _ 9 _ (lt_of_lt_of_le hn (by norm_num))

/-! ## Operators used by the PQXDH reductions -/

/-- Operators of `pqAtomicOps` admitted under the headline fixity (as an argument-blind
over-approximation, refined by `pqFixOkE`): every operator except an over-long `pbytesLit` and the
E2E wire/session-state codecs (composite or higher-degree types, unused by the PQXDH reductions).
`bv256ToPbytes32` / `bv512ToPbytes64` always emit exactly `32` / `64` bytes; `bytesToPbytes` and
`pbVarint` are admitted here but fix-honest only on the operands accepted by `pqFixOkE`. -/
@[expose] def pqFixOk : AtomicPureOp → Bool
  | .pbytesLit w v => decide (v.length ≤ (w : ℕ))
  | .parsePreKeyWire
  | .partneredInnerBytes | .signalMsgParse | .wrapPreKeyWire | .spqrParsePreamble
  | .spqrAssembleMsg | .spqrStateSplit | .spqrStateJoin | .ghostStateSplit | .ghostStateJoin
  | .encodeSessionRecord => false
  | _ => true

/-- Static upper bound on a `.nat`-valued operand: the length of a fixed-width `pbytes w` value
(`pbytesLen w`, at most `w`) or a literal. -/
@[expose] def pqLenBound : AtomicPureOp → Option ℕ
  | .pbytesLen w => some (w : ℕ)
  | _ => Option.none

@[expose] def pqNatArgBound : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Option ℕ
  | _, _, .op o _ => pqLenBound o
  | _, _, .nat k => some k
  | _, _, _ => Option.none

/-- Operators whose output is a byte slice of exactly `16` bytes. -/
@[expose] def pqBytes16Op : AtomicPureOp → Bool
  | .bv128ToBytes16 => true
  | _ => false

/-- The operand is syntactically a `bv128ToBytes16` application (so it has exactly `16` bytes). -/
@[expose] def pqIsBytes16 : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .op o _ => pqBytes16Op o
  | _, _, _ => false

/-- Argument-aware admission predicate: `pbVarint` is admitted only on an operand statically
bounded below `2 ^ 64` (so its output has at most `10` bytes); `bytesToPbytes w` only on a
`bv128ToBytes16` operand with `16 ≤ w`; other operators as `pqFixOk`. -/
@[expose] def pqFixOkE : OpArgPred pqAtomicOps := fun {_} (o : AtomicPureOp) a =>
  match o, a with
  | .pbVarint, a =>
    match pqNatArgBound a with
    | some w => decide (w < 2 ^ 64)
    | Option.none => false
  | .bytesToPbytes w, a => pqIsBytes16 a && decide (16 ≤ (w : ℕ))
  | o, _ => pqFixOk o

theorem pqFixOkE_imp {Γ : List (Ty pqAtomicSig)} (o : AtomicPureOp)
    (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) (h : pqFixOkE o a = true) : pqFixOk o = true := by
  cases o <;> first | rfl | exact h

/-- `n ≤ w` on `.nat`-typed values (vacuous at other types). -/
@[expose] def _root_.ReductionDsl.Ty.natLe {S : Sig} : (t : Ty S) → t.denote → ℕ → Prop
  | .nat, n, w => n ≤ w
  | _, _, _ => True

theorem pqNatArgBound_le {natBits : Option ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (a : Expr pqAtomicOps Γ t) (ρ : Env Γ) {w : ℕ} (hw : pqNatArgBound a = some w)
    (hc : a.ChildFits ⟨ReductionDsl.AtomicSort.fixed, natBits⟩ ρ) : t.natLe (a.eval ρ) w := by
  cases a with
  | nat k =>
    simp only [pqNatArgBound, Option.some.injEq] at hw
    subst hw
    exact le_refl k
  | op o b =>
    simp only [pqNatArgBound] at hw
    revert hc hw
    cases o <;> intro hw hc <;> simp only [pqLenBound, reduceCtorEq] at hw
    rename_i w'
    obtain rfl := Option.some.inj hw
    have h := (fixFits_pb_iff (ℓ := 0) (Pt := Empty) w' (b.eval ρ)).1 hc
    exact h
  | _ => simp only [pqNatArgBound, reduceCtorEq] at hw

/-- Byte length `≤ n` on byte-slice values (vacuous at other types). -/
@[expose] def _root_.ReductionDsl.Ty.bytesLenLe : (t : Ty pqAtomicSig) → t.denote → ℕ → Prop
  | .base (.bytes _), x, n => x.length ≤ n
  | _, _, _ => True

theorem pqIsBytes16_len {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (a : Expr pqAtomicOps Γ t) (ρ : Env Γ) (h : pqIsBytes16 a = true) :
    t.bytesLenLe (a.eval ρ) 16 := by
  cases a with
  | op o b =>
    revert h
    cases o <;> intro h <;> simp only [pqIsBytes16, pqBytes16Op, Bool.false_eq_true] at h
    change (toLEBytes 16 (b.eval ρ)).length ≤ 16
    simp [toLEBytes]
  | _ => simp only [pqIsBytes16, Bool.false_eq_true] at h

private theorem pqAtomicOps_fixHonest_ne (S₀ : SignalPqxdh.Setup) (b₀ : SignalPqxdh.QueryBudget)
    (o : AtomicPureOp) (hne : o ≠ .pbVarint) (hnb : ∀ w, o ≠ .bytesToPbytes w)
    (hp : pqFixOk o = true)
    (x : (pqAtomicOps.dom o).denote)
    (hx : (pqAtomicOps.dom o).FixFits (SignalPqxdh.Security.pqFix S₀ b₀) x) :
    (pqAtomicOps.cod o).FixFits (SignalPqxdh.Security.pqFix S₀ b₀) (pqAtomicOps.eval o x) := by
  change ReductionDsl.Ty.FixFits (S := pqAtomicSig) ⟨ReductionDsl.AtomicSort.fixed, Option.none⟩ _ _ at hx
  change ReductionDsl.Ty.FixFits (S := pqAtomicSig) ⟨ReductionDsl.AtomicSort.fixed, Option.none⟩ _ _
  cases o
  case pbytesLit w v =>
    simp only [pqFixOk, decide_eq_true_eq] at hp
    exact (fixFits_pb_iff w v).2 hp
  case pbytesCat m n =>
    rcases x with ⟨a, c⟩
    have ha := (fixFits_pb_iff m a).1 hx.1
    have hc := (fixFits_pb_iff n c).1 hx.2
    refine (fixFits_pb_iff (m + n) (a ++ c)).2 ?_
    have hl : (a ++ c).length = a.length + c.length := List.length_append
    simp only [PNat.add_coe]; omega
  case pbytesCons b w =>
    have ha := (fixFits_pb_iff w x).1 hx
    refine (fixFits_pb_iff (w + 1) (b :: x)).2 ?_
    simp only [List.length_cons, PNat.add_coe, PNat.val_ofNat]; omega
  case pbytesWiden w d =>
    have ha := (fixFits_pb_iff w x).1 hx
    refine (fixFits_pb_iff (w + d) x).2 ?_
    simp only [PNat.add_coe]; omega
  case pbytesTakeK w k =>
    exact (fixFits_pb_iff k (x.take k)).2 (List.length_take_le _ _)
  case pbytesTake w =>
    rcases x with ⟨n, a⟩
    have ha := (fixFits_pb_iff w a).1 hx.2
    exact (fixFits_pb_iff w (a.take n)).2 ((List.length_take_le' _ _).trans ha)
  case pbytesDrop w =>
    rcases x with ⟨n, a⟩
    have ha := (fixFits_pb_iff w a).1 hx.2
    refine (fixFits_pb_iff w (a.drop n)).2 ?_
    simp only [List.length_drop]; omega
  case pbVarint => exact absurd rfl hne
  case bytesToPbytes w => exact absurd rfl (hnb w)
  case bv256ToPbytes32 =>
    refine (fixFits_pb_iff 32 _).2 ?_
    dsimp only [ReductionDsl.AtomicPureOp.eval]
    simp [SignalPqxdh.word256ToBytes]
  case bv512ToPbytes64 =>
    refine (fixFits_pb_iff 64 _).2 ?_
    dsimp only [ReductionDsl.AtomicPureOp.eval]
    simp [CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  all_goals first
    | (simp only [pqFixOk, Bool.false_eq_true] at hp; done)
    | (refine ReductionDsl.Ty.fixFits_of_atomicFixTriv (ℓ := 0) (Pt := Empty) _ ?_ _; rfl)

theorem pqAtomicOps_fixHonestE (S₀ : SignalPqxdh.Setup) (b₀ : SignalPqxdh.QueryBudget) :
    OpsFixHonestOnE pqAtomicOps (SignalPqxdh.Security.pqFix S₀ b₀) pqFixOkE := by
  intro Γ o a ρ hp hx hc
  by_cases hv : o = .pbVarint
  · subst hv
    change (match pqNatArgBound a with
      | some w => decide (w < 2 ^ 64)
      | Option.none => false) = true at hp
    cases hb : pqNatArgBound a with
    | none => rw [hb] at hp; cases hp
    | some w =>
      rw [hb] at hp
      have hw : w < 2 ^ 64 := of_decide_eq_true hp
      have hle : a.eval ρ ≤ w := pqNatArgBound_le (natBits := Option.none) a ρ hb hc
      exact (fixFits_pb_iff (ℓ := 0) (Pt := Empty) 10 _).2
        (pbVarint_length_le_10 (lt_of_le_of_lt hle hw))
  by_cases hb : ∃ w, o = .bytesToPbytes w
  · obtain ⟨w, rfl⟩ := hb
    change (pqIsBytes16 a && decide (16 ≤ (w : ℕ))) = true at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hl : (a.eval ρ).length ≤ 16 := pqIsBytes16_len a ρ hp.1
    refine (fixFits_pb_iff (ℓ := 0) (Pt := Empty) w _).2 ?_
    change (CryptoVerification.E2E.toU8 (a.eval ρ)).length ≤ (w : ℕ)
    simp only [CryptoVerification.E2E.toU8, List.length_map]
    omega
  · exact pqAtomicOps_fixHonest_ne S₀ b₀ o hv (fun w h => hb ⟨w, h⟩) (pqFixOkE_imp o a hp) _ hx

/-- Every admitted operator has degree-`≤ 1` input and output types under the fixed profile. -/
theorem pqFixOk_deg (o : AtomicPureOp) (hp : pqFixOk o = true) :
    (pqAtomicOps.dom o).ioDeg atomicIoDegFix ≤ 1 ∧ (pqAtomicOps.cod o).ioDeg atomicIoDegFix ≤ 1 := by
  cases o <;> simp_all [pqFixOk, ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed, atomicIoDeg]

private theorem pair_leF {F : ReductionDsl.Ty.Fix S} (h : SigIoPolyF S F cf dg) {t u : Ty S} {c n : ℕ}
    (ht : t.ioDeg dg ≤ 1) (hu : u.ioDeg dg ≤ 1) (hc : t.ioCoefMax cf + u.ioCoefMax cf ≤ c * n)
    (W : ℕ) : t.ioCapF F W + u.ioCapF F W ≤ c * (W + 1) * n := by
  have a := ReductionDsl.Ty.ioCapF_le_deg1 h ht W
  have b := ReductionDsl.Ty.ioCapF_le_deg1 h hu W
  have hm := Nat.mul_le_mul_right (W + 1) hc
  have e1 : (t.ioCoefMax cf + u.ioCoefMax cf) * (W + 1) =
      t.ioCoefMax cf * (W + 1) + u.ioCoefMax cf * (W + 1) := by ring
  have e2 : c * n * (W + 1) = c * (W + 1) * n := by ring
  omega

private theorem coefFix_le (t : Ty pqAtomicSig) :
    t.ioCoefMax atomicIoCoefFix ≤ t.ioCoef atomicIoCoef :=
  (ReductionDsl.Ty.ioCoefMax_mono atomicIoCoefFix_le t).trans (ReductionDsl.Ty.ioCoefMax_le_ioCoef _ t)

theorem pqAtomicOps_ioCappedF (S₀ : SignalPqxdh.Setup) (b₀ : SignalPqxdh.QueryBudget) (W : ℕ) :
    OpsIoCappedOnF pqAtomicOps (SignalPqxdh.Security.pqFix S₀ b₀) W (682 * (W + 1)) pqFixOk := by
  intro o hp
  obtain ⟨hd, hc⟩ := pqFixOk_deg o hp
  have hcoef := (atomicPureOps_ioPoly 0 Empty o).2.2
  exact pair_leF (atomicSig_ioPolyF 0 Empty Option.none) hd hc
    ((Nat.add_le_add (coefFix_le _) (coefFix_le _)).trans hcoef) W

/-! ## Samplers -/

theorem pqAtomicSamplers_fixHonest (S₀ : SignalPqxdh.Setup) (b₀ : SignalPqxdh.QueryBudget) :
    SampFixHonest pqAtomicSamplers (SignalPqxdh.Security.pqFix S₀ b₀) := by
  intro s _ _ y _
  change ReductionDsl.Ty.FixFits (S := pqAtomicSig) ⟨ReductionDsl.AtomicSort.fixed, Option.none⟩ _ _
  rcases s with _ | _ | b
  · trivial
  · intro k hk; cases hk
  · cases b <;> exact ReductionDsl.Ty.fixFits_of_atomicFixTriv _ rfl _

/-! ## Interface and codec certificates -/

/-- Degree-`1` fixed-width certificate for a PQXDH interface `I` and game codec `C`: degree `≤ 1`
under `atomicIoDegFix`, with the (unfixed) `682` coefficient certificates. -/
structure PqIoF {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    (I : Iface pqAtomicSig T) (C : GameCodec pqAtomicSig G) : Prop where
  iface : IfaceIoPoly I atomicIoCoef atomicIoDeg 682
  ifaceDeg : ∀ g, (I.dom g).ioDeg atomicIoDegFix ≤ 1 ∧ (I.cod g).ioDeg atomicIoDegFix ≤ 1
  smpDeg : ∀ s, (I.smp.sDom s).ioDeg atomicIoDegFix ≤ 1 ∧ (I.smp.sTy s).ioDeg atomicIoDegFix ≤ 1
  codecQ : C.Q.ioDeg atomicIoDegFix ≤ 1 ∧ C.Q.ioCoefMax atomicIoCoef ≤ 682
  codecR : C.R.ioDeg atomicIoDegFix ≤ 1 ∧ C.R.ioCoefMax atomicIoCoef ≤ 682

theorem PqIoF.capHyps {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface pqAtomicSig T} {C : GameCodec pqAtomicSig G} (h : PqIoF I C)
    (S₀ : SignalPqxdh.Setup) (b₀ : SignalPqxdh.QueryBudget) (W : ℕ) :
    IoCapHypsF pqAtomicOps I C (SignalPqxdh.Security.pqFix S₀ b₀) W (682 * (W + 1)) pqFixOk where
  ops := pqAtomicOps_ioCappedF S₀ b₀ W
  iface := ⟨fun g => pair_leF (atomicSig_ioPolyF 0 Empty Option.none) (h.ifaceDeg g).1
      (h.ifaceDeg g).2 ((Nat.add_le_add (coefFix_le _) (coefFix_le _)).trans (h.iface.1 g).2.2) W,
    fun s => pair_leF (atomicSig_ioPolyF 0 Empty Option.none) (h.smpDeg s).1
      (h.smpDeg s).2 ((Nat.add_le_add (coefFix_le _) (coefFix_le _)).trans (h.iface.2 s).2.2) W⟩
  codecQ := (ReductionDsl.Ty.ioCapF_le_deg1 (atomicSig_ioPolyF 0 Empty Option.none) h.codecQ.1 W).trans
    (Nat.mul_le_mul_right _ ((ReductionDsl.Ty.ioCoefMax_mono atomicIoCoefFix_le _).trans h.codecQ.2))
  codecR := (ReductionDsl.Ty.ioCapF_le_deg1 (atomicSig_ioPolyF 0 Empty Option.none) h.codecR.1 W).trans
    (Nat.mul_le_mul_right _ ((ReductionDsl.Ty.ioCoefMax_mono atomicIoCoefFix_le _).trans h.codecR.2))
  width := by omega

/-- The degree-`pqTimeDeg` closure inequality at `M = 682 * (W + 1)`. -/
theorem pqTimeDeg_cap (W : ℕ) :
    6 * (682 * (W + 1)) + 1 ≤ 2 ^ 12 * (W + 1) ^ SignalPqxdh.Security.pqTimeDeg := by
  simp only [SignalPqxdh.Security.pqTimeDeg, pow_one]
  omega

theorem pqAtomicSamplers_deg (s : pqAtomicSamplers.Samp) :
    (pqAtomicSamplers.sDom s).ioDeg atomicIoDegFix ≤ 1 ∧
      (pqAtomicSamplers.sTy s).ioDeg atomicIoDegFix ≤ 1 := by
  rcases s with _ | _ | b <;> try cases b
  all_goals simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed, atomicIoDeg, ReductionDsl.AtomicBaseUnif.sort]

/-! ## Per-interface certificates -/

section Certs

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (pqChalIface pqAuthChalIface pqAuthPrimIface authCodec
  eufCmaSignOracle gapDhDdhOracle sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle ChallengerOracle
  AuthPTag)

/-- Fixed-profile degree certificate for a challenger oracle's tags. -/
@[expose] def ChalDegF (C : ChallengerOracle) : Prop :=
  ∀ t, (C.dom t).ioDeg atomicIoDegFix ≤ 1 ∧ (C.cod t).ioDeg atomicIoDegFix ≤ 1

theorem pTag_degF (g : PTag) :
    (pqPrimIface.dom g).ioDeg atomicIoDegFix ≤ 1 ∧ (pqPrimIface.cod g).ioDeg atomicIoDegFix ≤ 1 := by
  cases g <;> simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem authPTag_degF (g : AuthPTag) :
    (SignalPqxdh.Costed.AuthPTag.dom g).ioDeg atomicIoDegFix ≤ 1 ∧ (SignalPqxdh.Costed.AuthPTag.cod g).ioDeg atomicIoDegFix ≤ 1 := by
  rcases g with g | g <;> cases g <;>
    simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem sigAndDdhOracle_degF : ChalDegF sigAndDdhOracle := by
  dsimp only [ChalDegF, sigAndDdhOracle]
  rintro (m | ⟨⟩) <;> simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem eufCmaSignOracle_degF : ChalDegF eufCmaSignOracle := by
  dsimp only [ChalDegF, eufCmaSignOracle]
  intro m; simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem gapDhDdhOracle_degF : ChalDegF gapDhDdhOracle := by
  dsimp only [ChalDegF, gapDhDdhOracle]
  intro t; simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem msgKeyPrfOracle_degF : ChalDegF msgKeyPrfOracle := by
  dsimp only [ChalDegF, msgKeyPrfOracle]
  intro t; simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem hmacPrfOracle_degF : ChalDegF hmacPrfOracle := by
  dsimp only [ChalDegF, hmacPrfOracle]
  intro t; simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

theorem pqKeyIndCodec_degF (S : Setup) :
    (pqKeyIndCodec S).Q.ioDeg atomicIoDegFix ≤ 1 ∧ (pqKeyIndCodec S).R.ioDeg atomicIoDegFix ≤ 1 := by
  constructor <;> simp [ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed, atomicIoDeg]

theorem authCodec_degF (S : Setup) :
    (authCodec S).Q.ioDeg atomicIoDegFix ≤ 1 ∧ (authCodec S).R.ioDeg atomicIoDegFix ≤ 1 := by
  constructor <;> simp [authCodec, ReductionDsl.Ty.ioDeg, atomicIoDegFix, ReductionDsl.AtomicSort.fixed]

private theorem keyIndCodec_coef (S : Setup) :
    (pqKeyIndCodec S).Q.ioCoefMax atomicIoCoef ≤ 682 ∧
      (pqKeyIndCodec S).R.ioCoefMax atomicIoCoef ≤ 682 :=
  ⟨(ReductionDsl.Ty.ioCoefMax_le_ioCoef _ _).trans (pqKeyIndCodec_ioPoly S).2.1,
    (ReductionDsl.Ty.ioCoefMax_le_ioCoef _ _).trans (pqKeyIndCodec_ioPoly S).2.2.2⟩

theorem pqIoF_keyInd_prim (S : Setup) : PqIoF pqPrimIface (pqKeyIndCodec S) where
  iface := pqPrimIface_ioPoly
  ifaceDeg := pTag_degF
  smpDeg := pqAtomicSamplers_deg
  codecQ := ⟨(pqKeyIndCodec_degF S).1, (keyIndCodec_coef S).1⟩
  codecR := ⟨(pqKeyIndCodec_degF S).2, (keyIndCodec_coef S).2⟩

private theorem keyIndChal {C : ChallengerOracle} (hC : ChalIoPoly C) (hD : ChalDegF C)
    (S : Setup) : PqIoF (pqChalIface C) (pqKeyIndCodec S) where
  iface := pqChalIface_ioPoly hC
  ifaceDeg := fun | .inl g => pTag_degF g | .inr t => hD t
  smpDeg := pqAtomicSamplers_deg
  codecQ := ⟨(pqKeyIndCodec_degF S).1, (keyIndCodec_coef S).1⟩
  codecR := ⟨(pqKeyIndCodec_degF S).2, (keyIndCodec_coef S).2⟩

theorem pqIoF_keyInd_eufCma (S : Setup) : PqIoF (pqChalIface eufCmaSignOracle) (pqKeyIndCodec S) :=
  keyIndChal eufCmaSignOracle_ioPoly eufCmaSignOracle_degF S

theorem pqIoF_keyInd_gapDh (S : Setup) : PqIoF (pqChalIface gapDhDdhOracle) (pqKeyIndCodec S) :=
  keyIndChal gapDhDdhOracle_ioPoly gapDhDdhOracle_degF S

theorem pqIoF_keyInd_sigAndDdh (S : Setup) : PqIoF (pqChalIface sigAndDdhOracle) (pqKeyIndCodec S) :=
  keyIndChal sigAndDdhOracle_ioPoly sigAndDdhOracle_degF S

theorem pqIoF_auth_prim (S : Setup) : PqIoF pqAuthPrimIface (authCodec S) where
  iface := pqAuthPrimIface_ioPoly
  ifaceDeg := authPTag_degF
  smpDeg := pqAtomicSamplers_deg
  codecQ := ⟨(authCodec_degF S).1, (authCodec_ioPoly S).2.1⟩
  codecR := ⟨(authCodec_degF S).2, (authCodec_ioPoly S).2.2.2⟩

private theorem authChal {C : ChallengerOracle} (hC : ChalIoPoly C) (hD : ChalDegF C)
    (S : Setup) : PqIoF (pqAuthChalIface C) (authCodec S) where
  iface := pqAuthChalIface_ioPoly hC
  ifaceDeg := fun | .inl g => authPTag_degF g | .inr t => hD t
  smpDeg := pqAtomicSamplers_deg
  codecQ := ⟨(authCodec_degF S).1, (authCodec_ioPoly S).2.1⟩
  codecR := ⟨(authCodec_degF S).2, (authCodec_ioPoly S).2.2.2⟩

theorem pqIoF_auth_sigAndDdh (S : Setup) : PqIoF (pqAuthChalIface sigAndDdhOracle) (authCodec S) :=
  authChal sigAndDdhOracle_ioPoly sigAndDdhOracle_degF S

theorem pqIoF_auth_eufCma (S : Setup) : PqIoF (pqAuthChalIface eufCmaSignOracle) (authCodec S) :=
  authChal eufCmaSignOracle_ioPoly eufCmaSignOracle_degF S

theorem pqIoF_auth_gapDh (S : Setup) : PqIoF (pqAuthChalIface gapDhDdhOracle) (authCodec S) :=
  authChal gapDhDdhOracle_ioPoly gapDhDdhOracle_degF S

theorem pqIoF_auth_msgKeyPrf (S : Setup) : PqIoF (pqAuthChalIface msgKeyPrfOracle) (authCodec S) :=
  authChal msgKeyPrfOracle_ioPoly msgKeyPrfOracle_degF S

theorem pqIoF_auth_hmacPrf (S : Setup) : PqIoF (pqAuthChalIface hmacPrfOracle) (authCodec S) :=
  authChal hmacPrfOracle_ioPoly hmacPrfOracle_degF S

end Certs

end Computational.Proofs.SignalPqxdh.PqFixFacts
