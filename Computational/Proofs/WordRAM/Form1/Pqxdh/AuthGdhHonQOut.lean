/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ -- proof-setup: allow-public-import

/-!
# Honest Query-Answer Shapes for the Auth GDH Arm (`AuthGdhHonQOut`)

Untrusted proof module (`std3` axioms only).

* `qOutHon : QOut` is the honest, input-dependent answer-shape oracle for `pqAuthSigAndDdhIface`.
  Fixed-width tags get their natural `PB` widths (`tyLevPBW`). `aeadEnc` returns `pt + 24` and
  `aeadDec` returns `ct`. `spqrInitSend` returns `(k + r + 8128, 32, k + r + 8128)` (const `8192` at
  `32`-byte arguments). `spqrInitRecv` returns `(k + m + 8160, 32)`.
* `auHonAnsP : AnsPred pqAuthSigAndDdhIface` is the honest answer predicate: the answer has the
  `qOutHon` shape evaluated on the argument's exact byte lengths (`tyLevExact`) at level `0`.
  It holds for every honest `primImpl` / sign / DDH answer, and it is stable under answer
  truncation (`take`) and argument shortening.
* `qOutHon_sound : QOutSound L1 L2 L3 L4 auHonAnsP qOutHon`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut

open OracleComp OracleSpec
open _root_.ReductionDsl (Ty AtomicSort pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BaseLev BLen BLen.const BLen.eval_const
  BLen.eval_inc BLen.eval_add TyLev ValLev tyLevConst)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOut QOutSound)

/-! ## 1. Shape helpers -/

/-- Natural declared width of a base sort (`.pbytes k`/`.bytes k` to `.const k`). -/
@[expose] def baseLevPBW : (s : AtomicSort) → BaseLev s
  | .pbytes k => BLen.const k.val
  | .bytes k => BLen.const k.val
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey
  | .plain | .pt | .ghostSt | .binSt => ()

/-- Natural declared-width shape of a type (every `.pbytes k` leaf to `.const k`). -/
@[expose] def tyLevPBW : (t : Ty pqAtomicSig) → TyLev t
  | .base s => baseLevPBW s
  | .unit | .bool => ()
  | .nat => false
  | .opt t => tyLevPBW t
  | .prod t u => (tyLevPBW t, tyLevPBW u)
  | .sum t u => (tyLevPBW t, tyLevPBW u)
  | .list t => tyLevPBW t
  | .tbl t => tyLevPBW t

/-- Exact byte-length shape of a base value (`.const v.length` on byte sorts). -/
@[expose] def baseLevExact : (s : AtomicSort) → (Ty.base (S := pqAtomicSig) s).denote → BaseLev s
  | .pbytes _, v => BLen.const (List.length v)
  | .bytes _, v => BLen.const (List.length v)
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _ | .fin _, _
  | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => ()

/-- Exact byte-length shape of a value (`none`, the other `sum` side, and `list`/`tbl` get
`const 0`). -/
@[expose] def tyLevExact : (t : Ty pqAtomicSig) → t.denote → TyLev t
  | .base s, v => baseLevExact s v
  | .unit, _ | .bool, _ => ()
  | .nat, _ => false
  | .opt t, none => tyLevConst (.const 0) t
  | .opt t, some v => tyLevExact t v
  | .prod t u, v => (tyLevExact t v.1, tyLevExact u v.2)
  | .sum t u, .inl a => (tyLevExact t a, tyLevConst (.const 0) u)
  | .sum t u, .inr b => (tyLevConst (.const 0) t, tyLevExact u b)
  | .list t, _ => tyLevConst (.const 0) t
  | .tbl t, _ => tyLevConst (.const 0) t

/-! ## 2. The honest answer-shape oracle -/

/-- Honest answer shape (`Option`-free), by tag and argument shape. -/
@[expose] def qOutHonV : (g : pqAuthSigAndDdhIface.Tag) → TyLev (pqAuthSigAndDdhIface.dom g) →
    TyLev (pqAuthSigAndDdhIface.cod g)
  | .inl (.inr (.spqrInitSend _ _)), (bk, br) =>
      (((bk.add br).inc 8128), (BLen.const 32, ((bk.add br).inc 8128)))
  | .inl (.inr (.spqrInitRecv _ _)), (bk, bm) =>
      (((bk.add bm).inc 8160), BLen.const 32)
  | .inl (.inr (.aeadEnc _ _ _)), (_, (_, bpt)) => bpt.inc 24
  | .inl (.inr (.aeadDec _ _ _)), (_, (_, bct)) => bct
  | g, _ => tyLevPBW (pqAuthSigAndDdhIface.cod g)

/-- **Honest query-answer shapes** on `pqAuthSigAndDdhIface` (always `some`). -/
@[expose] def qOutHon : QOut := fun g se => some (qOutHonV g se)

/-- **Honest answer predicate**: `y` has the `qOutHon` shape of `x`'s exact byte lengths. -/
@[expose] def auHonAnsP : AnsPred pqAuthSigAndDdhIface := fun g x y =>
  ValLev 0 0 0 0 (pqAuthSigAndDdhIface.cod g)
    (qOutHonV g (tyLevExact (pqAuthSigAndDdhIface.dom g) x)) y

/-! ## 3. Soundness of `qOutHon` -/

/-- `ValLev` at the natural-width shape is level-independent. -/
theorem valLev_tyLevPBW {L1 L2 L3 L4 M1 M2 M3 M4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      ValLev L1 L2 L3 L4 t (tyLevPBW t) v → ValLev M1 M2 M3 M4 t (tyLevPBW t) v
  | .base s, v, h => by
      cases s <;> first
        | exact h
        | (change List.length _ ≤ (BLen.const _).eval _ _ _ _ at h ⊢
           rw [BLen.eval_const] at h ⊢; exact h)
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, h => h
  | .opt _, none, _ => trivial
  | .opt t, some v, h => valLev_tyLevPBW t v h
  | .prod t u, v, h => ⟨valLev_tyLevPBW t v.1 h.1, valLev_tyLevPBW u v.2 h.2⟩
  | .sum t _, .inl a, h => valLev_tyLevPBW t a h
  | .sum _ u, .inr b, h => valLev_tyLevPBW u b h
  | .list t, xs, h => fun x hx => valLev_tyLevPBW t x (h x hx)
  | .tbl t, f, h => fun i => valLev_tyLevPBW t (f i) (h i)

/-- **Soundness of the honest answer-shape oracle** (no hypotheses on the levels). -/
theorem qOutHon_sound {L1 L2 L3 L4 : ℕ} : QOutSound L1 L2 L3 L4 auHonAnsP qOutHon := by
  intro g se sc x y hq hx hy
  injection hq with hq; subst hq
  rcases g with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) |
      (_ | _ | _ | _ | _ | _ | _ | _)) | (_ | ⟨⟩)
  all_goals try exact valLev_tyLevPBW _ y hy
  · -- spqrInitSend
    obtain ⟨bk, br⟩ := se; obtain ⟨k, r⟩ := x
    obtain ⟨hk, hr⟩ := hx
    change List.length k ≤ bk.eval L1 L2 L3 L4 at hk
    change List.length r ≤ br.eval L1 L2 L3 L4 at hr
    rcases y with _ | ⟨st, salt, pq⟩
    · trivial
    · obtain ⟨hst, hsalt, hpq⟩ := hy
      change List.length st ≤ (((BLen.const k.length).add (BLen.const r.length)).inc 8128).eval
        0 0 0 0 at hst
      change List.length pq ≤ (((BLen.const k.length).add (BLen.const r.length)).inc 8128).eval
        0 0 0 0 at hpq
      simp only [BLen.eval_inc, BLen.eval_add, BLen.eval_const] at hst hpq
      refine ⟨?_, ?_, ?_⟩
      · change List.length st ≤ ((bk.add br).inc 8128).eval L1 L2 L3 L4
        rw [BLen.eval_inc, BLen.eval_add]; omega
      · rcases salt with _ | s
        · trivial
        · change List.length s ≤ (BLen.const 32).eval 0 0 0 0 at hsalt
          change List.length s ≤ (BLen.const 32).eval L1 L2 L3 L4
          rw [BLen.eval_const] at hsalt ⊢; exact hsalt
      · change List.length pq ≤ ((bk.add br).inc 8128).eval L1 L2 L3 L4
        rw [BLen.eval_inc, BLen.eval_add]; omega
  · -- spqrInitRecv
    obtain ⟨bk, bm⟩ := se; obtain ⟨k, msg⟩ := x
    obtain ⟨hk, hm⟩ := hx
    change List.length k ≤ bk.eval L1 L2 L3 L4 at hk
    change List.length msg ≤ bm.eval L1 L2 L3 L4 at hm
    rcases y with _ | ⟨st, salt⟩
    · trivial
    · obtain ⟨hst, hsalt⟩ := hy
      change List.length st ≤ (((BLen.const k.length).add (BLen.const msg.length)).inc 8160).eval
        0 0 0 0 at hst
      simp only [BLen.eval_inc, BLen.eval_add, BLen.eval_const] at hst
      refine ⟨?_, ?_⟩
      · change List.length st ≤ ((bk.add bm).inc 8160).eval L1 L2 L3 L4
        rw [BLen.eval_inc, BLen.eval_add]; omega
      · rcases salt with _ | s
        · trivial
        · change List.length s ≤ (BLen.const 32).eval 0 0 0 0 at hsalt
          change List.length s ≤ (BLen.const 32).eval L1 L2 L3 L4
          rw [BLen.eval_const] at hsalt ⊢; exact hsalt
  · -- aeadEnc
    obtain ⟨bmk, bad, bpt⟩ := se; obtain ⟨mk, ad, pt⟩ := x
    have hpt : List.length pt ≤ bpt.eval L1 L2 L3 L4 := hx.2.2
    change List.length y ≤ ((BLen.const pt.length).inc 24).eval 0 0 0 0 at hy
    change List.length y ≤ (bpt.inc 24).eval L1 L2 L3 L4
    rw [BLen.eval_inc, BLen.eval_const] at hy; rw [BLen.eval_inc]; omega
  · -- aeadDec
    obtain ⟨bmk, bad, bct⟩ := se; obtain ⟨mk, ad, ct⟩ := x
    have hct : List.length ct ≤ bct.eval L1 L2 L3 L4 := hx.2.2
    rcases y with _ | q
    · trivial
    · change List.length q ≤ (BLen.const ct.length).eval 0 0 0 0 at hy
      change List.length q ≤ bct.eval L1 L2 L3 L4
      rw [BLen.eval_const] at hy; omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonQOut
