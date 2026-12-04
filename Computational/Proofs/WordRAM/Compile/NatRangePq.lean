/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# `NatRange` operator hooks for `pqAtomicOps` (`NatRangePq`)

Untrusted. The generic hooks `genOpHooks` give a nat output of an operator the shape
`2 ^ (fitB s + cost)`, which is far above `2 ^ w` when an input blob is long. Among the
`pqAtomicOps` operators reached by the PQXDH reductions only the length operators `pbytesLen w`
and `bytesLen w` need a value-level rule: `x.length ≤ w * blocks x ≤ w * s.1`. The other reached
nat-output operators (`finVal n`, `pu32ToNat`) have constant-size inputs, so the generic shape is
already small; unreached nat-output operators (`u64ToNat`, `ghostStateSplit`) keep the generic
shape, and a closed `aComp` walk certifies they do not occur with an oversize shape.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (OpHooks Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound fitB genOpHooks genOpHooks_sound lenCap ofB overrideHooks override_sound)
open ReductionDsl (AtomicPureOp OpsSizeHonest SigIoCapSound pqAtomicOps pqAtomicSig)

namespace Computational.Proofs.WordRAM.Compile.NatRangePq

open _root_.ReductionDsl (Ty Ops OpsSizeHonest SigIoCapSound pqAtomicSig pqAtomicOps AtomicPureOp)

/-- Selects the length operators. -/
@[expose] def isLenOp : AtomicPureOp → Bool
  | .pbytesLen _ | .bytesLen _ | .finVal _ => true
  | _ => false

/-- Output shape with the value-level length rule on `pbytesLen` / `bytesLen`. -/
@[expose] def lenShp (cap : pqAtomicSig.Base → Nat → Nat) :
    (o : AtomicPureOp) → Shp (pqAtomicOps.dom o) → Shp (pqAtomicOps.cod o)
  | .pbytesLen w, s => (w : Nat) * (show Nat × Nat from s).1
  | .bytesLen w, s => (w : Nat) * (show Nat × Nat from s).1
  | .finVal n, _ => n
  | o, s => (genOpHooks pqAtomicOps cap).opShp o s

/-- `genOpHooks` with the length rule on `pbytesLen` / `bytesLen`. -/
@[expose] def pqLenHooks (cap : pqAtomicSig.Base → Nat → Nat) : OpHooks pqAtomicOps where
  opShp := lenShp cap
  opIo := (genOpHooks pqAtomicOps cap).opIo

/-- The `pqAtomicOps` hooks: generic, with the length override. -/
@[expose] def pqOpHooks (cap : pqAtomicSig.Base → Nat → Nat) : OpHooks pqAtomicOps :=
  overrideHooks (genOpHooks pqAtomicOps cap) (pqLenHooks cap) isLenOp

private theorem len_le_blocks (n w : Nat) (hw : 0 < w) : n ≤ w * ((n + w - 1) / w) := by
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  omega

theorem pqOpHooks_sound (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (hcap : CapSound enc cap)
    (hO : OpsSizeHonest pqAtomicOps) (hSig : SigIoCapSound pqAtomicSig) :
    (pqOpHooks cap).Sound enc := by
  have hG := genOpHooks_sound enc pqAtomicOps cap hcap hO hSig
  refine override_sound enc _ _ isLenOp hG ?_
  intro o ho s x hx
  refine ⟨?_, (hG o s x hx).2⟩
  cases o <;> simp only [isLenOp, Bool.false_eq_true] at ho
  · rename_i w
    have h := hx.1
    show (x.length : Nat) ≤ (w : Nat) * s.1
    exact Nat.le_trans (len_le_blocks _ _ w.pos)
      (Nat.mul_le_mul_left _ (by simpa [pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.blocks] using h))
  · rename_i w
    have h := hx.1
    show (x.length : Nat) ≤ (w : Nat) * s.1
    exact Nat.le_trans (len_le_blocks _ _ w.pos)
      (Nat.mul_le_mul_left _ (by simpa [pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.blocks] using h))
  · rename_i n
    show (x.val : Nat) ≤ n
    exact Nat.le_of_lt x.isLt

/-- Projection form of `pqOpHooks` (keeps the record folded during unfolding). -/
theorem pqOpHooks_opShp (cap : pqAtomicSig.Base → Nat → Nat) (o : AtomicPureOp)
    (s : Shp (pqAtomicOps.dom o)) :
    (pqOpHooks cap).opShp o s =
      if isLenOp o then lenShp cap o s
      else ofB cap (fitB _ s + pqAtomicOps.cost o) (pqAtomicOps.cod o) := rfl

/-- Projection form of `pqOpHooks` (keeps the record folded during unfolding). -/
theorem pqOpHooks_opIo (cap : pqAtomicSig.Base → Nat → Nat) (o : AtomicPureOp)
    (s : Shp (pqAtomicOps.dom o)) :
    (pqOpHooks cap).opIo o s =
      (pqAtomicOps.dom o).ioCap (fitB _ s) +
        (pqAtomicOps.cod o).ioCap (fitB _ s + pqAtomicOps.cost o) := by
  simp only [pqOpHooks, overrideHooks, pqLenHooks, genOpHooks]; split <;> rfl

/-! ## Concrete leaf cap -/

/-- The concrete PQXDH leaf blob cap `768 * ioCap b W` (`LeafIO.len_le` at `k = 768`). -/
@[expose] def pqCap : pqAtomicSig.Base → Nat → Nat := lenCap 768

/-- `AtomicSort.ioCap` is monotone in the size bound. -/
theorem atomicSort_ioCap_mono (b : _root_.ReductionDsl.AtomicSort) {W W' : Nat} (h : W ≤ W') :
    b.ioCap W ≤ b.ioCap W' := by
  have hp : ∀ k, (W + 1) ^ k ≤ (W' + 1) ^ k := fun k => Nat.pow_le_pow_left (by omega) k
  have hd : ∀ n, (n * W + 31) / 32 ≤ (n * W' + 31) / 32 := fun n =>
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have hf : W / 256 ≤ W' / 256 := Nat.div_le_div_right h
  cases b <;> simp only [_root_.ReductionDsl.AtomicSort.ioCap] <;>
    first | omega | exact Nat.add_le_add_right (hd _) _ | exact Nat.mul_le_mul_left _ (hp _)

/-- **`pqCap` is monotone** in the size bound (the `hm` hypothesis of `unif_mono`/`ofB_le_unif`). -/
theorem pqCap_mono : ∀ b B B', B ≤ B' → pqCap b B ≤ pqCap b B' := fun b _ _ h =>
  Nat.mul_le_mul_left 768 (atomicSort_ioCap_mono b h)

/-- Byte width of a blob sort (`pbytes w`, `bytes w` ↦ `w`), `2 ^ 32` for the composite party
states (`ghostSt`, `binSt`), `0` for the other fixed-size sorts. The uniform-cap hypothesis `hCM` of
the arm records quantifies only over types with `Ty.maxW pbW t ≤ K`: `ioCap (.pbytes n) W` is
unbounded in `n`, and `ioCap .ghostSt W` is cubic in `W`, so an unrestricted `∀ t` would be
unsatisfiable (no arm reaches a party-state type). -/
@[expose] def pbW : pqAtomicSig.Base → Nat
  | .pbytes w | .bytes w => w.val
  | .ghostSt | .binSt => 2 ^ 32
  | _ => 0

/-- Non-vacuity witness for the bounded `hCM` (`K = 65536`) at `w = 192`, `B = 2 ^ 16`. -/
theorem pqCap_pbytes_65536_lt : pqCap (.pbytes 65536) (2 ^ 16) < 2 ^ 192 := by decide

/-- Non-vacuity of the bounded `hCM` at a state-level bound `Bm ≤ 2 ^ 67`, `w = 192`: every base
sort admitted by the guard `pbW b ≤ 65536` has its cap below `2 ^ 192`. -/
theorem pqCap_lt_of_pbW (b : pqAtomicSig.Base) (hb : pbW b ≤ 65536) {Bm : Nat}
    (hBm : Bm ≤ 2 ^ 67) : pqCap b Bm < 2 ^ 192 := by
  cases b with
  | pbytes n | bytes n =>
    have h1 : n.val * Bm ≤ 65536 * 2 ^ 67 := Nat.mul_le_mul hb hBm
    simp only [pqCap, lenCap, ReductionDsl.AtomicSort.ioCap]
    omega
  | ghostSt | binSt => simp [pbW] at hb
  | _ => simp only [pqCap, lenCap, ReductionDsl.AtomicSort.ioCap]; omega

end Computational.Proofs.WordRAM.Compile.NatRangePq
