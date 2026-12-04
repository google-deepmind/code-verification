/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound  -- proof-setup: allow-public-import statements use `primCap`, `primVal`
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import statements use `fsWordAg`
public import Computational.Proofs.WordRAM.Form1.PqTagCapSig  -- proof-setup: allow-public-import statements use `sigBg`
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import statements use `gdhReal`, `sigReal`

/-!
# PQ primitive answers inside per-tag caps (`PqPrimAnsBg`, lane L3/ADV)

Untrusted, proofs only. Restates `PqPrimAnsBound` against the per-tag answer predicates
`fsWordAg w pqPrimIface (primBg w nAns)` and `fsWordAg w pqSigAndDdhIface (sigBg w nAns)`, in the
`hd` / `himpl` shape of `QueryCapTransfer*.compileRedB_capQ_game_eq*`, under `12·w ≤ nAns` and
`2^16 ≤ nAns`.

* `primBg w nAns`: per-tag caps on `PTag` (`w` at `isCanonical` / `sigVerify`, `nAns` elsewhere),
  kept independent of the parked two-stage KeyInd module, with `primBg_cases` and `primBg_fits`.
* `primBg_primVal` / `primBg_default` / `primBg_primBaseImpl`: honest and `capQ₀`-default answers
  on `pqPrimIface`.
* `sigBg_primVal` / `sigBg_default`: the same on the primitive tags `.inl t` of
  `pqSigAndDdhIface`.
* `sigBg_sign` / `sigBg_ddh`: sign-oracle answers of at most `64` bytes and every DDH answer.
* `sigBg_default_all` / `sigBg_gdhReal` / `sigBg_sigReal`: whole-interface `hd` and `himpl` for
  `pqSigAndDdhIface` under `default`, `gdhReal`, and `sigReal`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec Fits)
open ReductionDsl (Iface PTag pqAtomicSig pqPrimIface pqSigAndDdhIface)
open SignalPqxdh (Primitives Bytes primSpec primImpl PrimBaseSpec primBaseImpl sigAndDdhSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal
  primImpl_eq_pure)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (sigBg bool_encode_length)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (primCap primCap_le primVal_encode_le
  default_encode_le sig_encode_le ddh_encode_le sigSign_length)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (gdhReal sigReal)

namespace Computational.Proofs.WordRAM.Form1.PqPrimAnsBg

/-! ## 1. Per-tag caps for `pqPrimIface` and monotonicity -/

/-- **Per-tag answer caps for `pqPrimIface`** (`Tag = PTag`): one word at the `bool` codomains,
`nAns` elsewhere. -/
@[expose] def primBg (w nAns : Nat) : PTag → Nat
  | .isCanonical => w
  | .sigVerify _ => w
  | _ => nAns

/-- **The `shortAns_fsWordAg` side condition at `primBg`.** -/
theorem primBg_cases (w nAns : Nat) (hw : 0 < w) (g : pqPrimIface.Tag) :
    nAns ≤ primBg w nAns g ∨
      ∀ y : (pqPrimIface.cod g).denote,
        (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w) y).length ≤ primBg w nAns g := by
  cases g <;>
    first
    | exact Or.inl le_rfl
    | exact Or.inr fun y => (bool_encode_length w hw y).le

/-- Every `primBg` cap fits a word. -/
theorem primBg_fits (w nAns : Nat) (hn : Fits w nAns) (g : pqPrimIface.Tag) :
    Fits w (primBg w nAns g) := by
  have hw : Fits w w := Nat.lt_two_pow_self
  cases g <;> first | exact hn | exact hw

/-- `fsWordAg` is monotone in the per-tag cap function `Bg`. -/
theorem fsWordAg_mono {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} {Bg Bg' : I.Tag → Nat} (hle : ∀ g, Bg g ≤ Bg' g) {g : I.Tag}
    {x : (I.dom g).denote} {y : (I.cod g).denote} (h : fsWordAg w I Bg g x y) :
    fsWordAg w I Bg' g x y :=
  Nat.le_trans h (hle g)

/-! ## 2. Per-tag bounds against `primBg` and `sigBg` -/

variable {w nAns : Nat}

theorem primCap_le_primBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ primBg w nAns g := by
  cases g <;> first | exact le_rfl | exact primCap_le h12 h16 _

theorem primCap_le_sigBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ sigBg w nAns (.inl g) := by
  cases g <;> first | exact le_rfl | exact primCap_le h12 h16 _

/-- **`himpl` on `pqPrimIface`**: honest primitive answers satisfy `fsWordAg … primBg`. -/
theorem primBg_primVal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag)
    (x : (pqPrimIface.dom g).denote) :
    fsWordAg w pqPrimIface (primBg w nAns) g x
      (pqPrimIface.dec g x (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x))) :=
  (primVal_encode_le hP hw g x).trans (primCap_le_primBg h12 h16 g)

/-- **`hd` on `pqPrimIface`**: the `capQ₀` default answers satisfy `fsWordAg … primBg`. -/
theorem primBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag)
    (x : (pqPrimIface.dom g).denote) :
    fsWordAg w pqPrimIface (primBg w nAns) g x
      (pqPrimIface.dec g x (default : PrimBaseSpec.Range (pqPrimIface.enc g x))) :=
  (default_encode_le hw g x).trans (primCap_le_primBg h12 h16 g)

/-- **`himpl` on `pqPrimIface` in `support` form** (`QueryCapTransfer.compileRedB_capQ_game_eq`). -/
theorem primBg_primBaseImpl {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag)
    (x : (pqPrimIface.dom g).denote) (u : PrimBaseSpec.Range (pqPrimIface.enc g x))
    (hu : u ∈ support (primBaseImpl P (pqPrimIface.enc g x))) :
    fsWordAg w pqPrimIface (primBg w nAns) g x (pqPrimIface.dec g x u) := by
  have heq : primBaseImpl P (pqPrimIface.enc g x) =
      pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x)) :=
    primImpl_eq_pure P _
  rw [heq, support_pure, Set.mem_singleton_iff] at hu
  subst hu
  exact primBg_primVal hP hw h12 h16 g x

/-- **`himpl` on the primitive tags of `pqSigAndDdhIface`.** -/
theorem sigBg_primVal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag)
    (x : (pqSigAndDdhIface.dom (.inl t)).denote) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inl t) x
      (pqSigAndDdhIface.dec (.inl t) x (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x))) :=
  (primVal_encode_le hP hw t x).trans (primCap_le_sigBg h12 h16 t)

/-- **`hd` on the primitive tags of `pqSigAndDdhIface`.** -/
theorem sigBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag)
    (x : (pqSigAndDdhIface.dom (.inl t)).denote) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inl t) x
      (pqSigAndDdhIface.dec (.inl t) x
        (default : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc (.inl t) x))) :=
  (default_encode_le hw t x).trans (primCap_le_sigBg h12 h16 t)

/-- Sign-oracle answers of at most `64` bytes satisfy `fsWordAg … sigBg`. -/
theorem sigBg_sign (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (m : ℕ+)
    (x : (pqSigAndDdhIface.dom (.inr (.inl m))).denote)
    (v : (pqSigAndDdhIface.cod (.inr (.inl m))).denote) (hv : List.length (α := UInt8) v ≤ 64) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inr (.inl m)) x v := by
  have := sig_encode_le hw m v hv
  change _ ≤ nAns
  omega

/-- Every DDH answer satisfies `fsWordAg … sigBg`. -/
theorem sigBg_ddh (hw : 0 < w) (x : (pqSigAndDdhIface.dom (.inr (.inr ()))).denote)
    (v : (pqSigAndDdhIface.cod (.inr (.inr ()))).denote) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) (.inr (.inr ())) x v :=
  ddh_encode_le hw v

/-! ## 3. Whole-interface `hd` and `himpl` on `pqSigAndDdhIface` -/

/-- **Full `hd` on `pqSigAndDdhIface`**: every `capQ₀` default answer satisfies `fsWordAg … sigBg`. -/
theorem sigBg_default_all (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x
      (pqSigAndDdhIface.dec g x
        (default : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x))) := by
  rcases g with t | (m | u)
  · exact sigBg_default hw h12 h16 t x
  · exact sigBg_sign hw h12 h16 m x [] (Nat.zero_le 64)
  · cases u
    exact sigBg_ddh hw x _

/-- **Full `himpl` on `pqSigAndDdhIface` for `gdhReal`** (`GapDhWithSign` challenger). -/
theorem sigBg_gdhReal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote)
    (u : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x))
    (hu : u ∈ support (gdhReal P isValidDhTriple sc (pqSigAndDdhIface.enc g x))) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x (pqSigAndDdhIface.dec g x u) := by
  rcases g with t | (m | u0)
  · have heq : gdhReal P isValidDhTriple sc (pqSigAndDdhIface.enc (.inl t) x) =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x)) :=
      primImpl_eq_pure P _
    rw [heq, support_pure, Set.mem_singleton_iff] at hu
    subst hu
    exact sigBg_primVal hP hw h12 h16 t x
  · change u ∈ support (SignalPqxdh.sampleRandom64 >>= fun r => pure (P.sigSign sc x r)) at hu
    rw [mem_support_bind_iff] at hu
    obtain ⟨r, -, hr⟩ := hu
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact sigBg_sign hw h12 h16 m x _ (sigSign_length hP sc x r).le
  · cases u0
    exact sigBg_ddh hw x _

/-- **Full stateful `himpl` on `pqSigAndDdhIface` for `sigReal`** (`GapSigEufCma` challenger). -/
theorem sigBg_sigReal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqSigAndDdhIface.Tag) (x : (pqSigAndDdhIface.dom g).denote) (s : List Bytes)
    (p : (PrimBaseSpec + sigAndDdhSpec).Range (pqSigAndDdhIface.enc g x) × List Bytes)
    (hp : p ∈ support ((sigReal P isValidDhTriple sk (pqSigAndDdhIface.enc g x)).run s)) :
    fsWordAg w pqSigAndDdhIface (sigBg w nAns) g x (pqSigAndDdhIface.dec g x p.1) := by
  rcases g with t | (m | u0)
  · have heq : (sigReal P isValidDhTriple sk (pqSigAndDdhIface.enc (.inl t) x)).run s =
        pure (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) t x), s) := by
      change (StateT.lift (primImpl P (PTag.enc (ℓ := 0) (Pt := Empty) t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind]
    rw [heq, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact sigBg_primVal hP hw h12 h16 t x
  · change p ∈ support ((do
        let r ← liftM SignalPqxdh.sampleRandom64
        let sig := P.sigSign sk x r
        modify (x :: ·)
        return sig : StateT (List Bytes) _ Bytes).run s) at hp
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨r, -, rfl⟩ := hp
    exact sigBg_sign hw h12 h16 m x _ (sigSign_length hP sk x r).le
  · cases u0
    exact sigBg_ddh hw x p.1

end Computational.Proofs.WordRAM.Form1.PqPrimAnsBg
