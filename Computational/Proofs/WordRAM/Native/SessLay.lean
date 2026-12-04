/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc and layouts are reused by consumers
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import Ty.bitCodec appears in the statements

/-!
# Structural native layouts of `atomicSig` answer types (NativeDes, Session)

**Not trusted.**

* `aFrame ℓ b`: the payload frame of each atomic sort whose `instSigCodecAtomic` codec is frame-
  expressible: byte strings `listFixed 8`; `UInt32`, `BitVec k`, `Plain ℓ`, `PublicKey`,
  `IdentityKey` and `Pt` fixed width (`Pt` under `hPt : |encode p| = 256`). `fin`, `ghostSt` and
  `binSt` are not frame-expressible (`none`).
* `sLay t h : Lay t` for every table-free `t` (`h : t.NoTbl`): the structural layout (bases by
  `aFrame`, `nat` framed, `opt`/`sum`/`prod`/`list` structurally, no `natFix`, no `tag`).
* `sLay_layEnc`: the layout bits are the trusted structural codec `t.bitCodec h` (all `t`).
* `sLay_layOK`: every value is well-shaped when `adm ℓ Pt t` (decidable: no `fin`/`ghostSt`/`binSt`).
* `sLay_layWB : layWB = 0`; `layK (sLay t h)` is a closed constant on concrete `t` (`rfl`).
* `sLay_layW`: `LayW w` at every word size, so `DesCost.ndes_desFOKN'` applies with
  `In bs v := bs = (t.bitCodec h).encode v ∧ adm ∧ ValFitsW w aEnc t v`.

This covers every `SessOp` primitive answer type (`sessCodTy`: `PK`, `PtT`, `B k`, `BV*`, `U32`,
`PlainT`, `bool`, and their `opt`/`prod`).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)
open ReductionDsl (Sig Ty SigCodec AtomicSort atomicSig)

namespace Computational.Proofs.WordRAM.Native.SessLay

open Computational.Proofs.WordRAM.Native.Layout (Lay Frame layEnc layEncList LayOK LayOKList
  encList)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layW_of_le)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-! ## 1. Frames of atomic sorts -/

/-- Payload frame of an atomic sort (`none`: not frame-expressible). -/
@[expose] def aFrame (ℓ : ℕ) : AtomicSort → Option Frame
  | .pbytes _ => some (.listFixed 8)
  | .bytes _ => some (.listFixed 8)
  | .pu32 => some (.fixed 32)
  | .u8 => some (.fixed 8)
  | .u32 => some (.fixed 32)
  | .u64 => some (.fixed 64)
  | .bv128 => some (.fixed 128)
  | .bv256 => some (.fixed 256)
  | .bv512 => some (.fixed 512)
  | .plain => some (.fixed (8 * ℓ))
  | .pk => some (.fixed 256)
  | .idKey => some (.fixed 256)
  | .pt => some (.fixed 256)
  | .fin _ => none
  | .ghostSt => none
  | .binSt => none

/-- `encodeList` of a list whose elements all encode to `k` bits has frame `listFixed k`. -/
theorem list_frameOK {α : Type} [BitCodec α] (k : ℕ)
    (hk : ∀ a : α, (BitCodec.encode a).length = k) :
    ∀ x : List α, Frame.OK (.listFixed k) (BitCodec.encode x) := by
  have heq : ∀ x : List α, BitCodec.encode x = encList id (x.map BitCodec.encode) := by
    intro x
    induction x with
    | nil => rfl
    | cons a l ih =>
        change true :: (BitCodec.encode a ++ BitCodec.encode l) =
          true :: (BitCodec.encode a ++ encList id (l.map BitCodec.encode))
        rw [ih]
  intro x
  refine ⟨x.map BitCodec.encode, ?_, heq x⟩
  intro c hc
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
  exact hk a

theorem flatMap_bv8_length : ∀ l : List (BitVec 8),
    (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, encode_bitVec_length, flatMap_bv8_length l,
        List.length_cons]
      ring

theorem vector_bv8_length {n : ℕ} (v : List.Vector (BitVec 8) n) :
    (BitCodec.encode v).length = 8 * n := by
  change (v.toList.flatMap BitCodec.encode).length = 8 * n
  rw [flatMap_bv8_length, List.Vector.toList_length]

/-- Every payload of a frame-expressible sort has its frame. -/
theorem aFrame_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256) :
    ∀ (b : AtomicSort) (fr : Frame), aFrame ℓ b = some fr →
      ∀ v : (atomicSig ℓ Pt).den b, fr.OK (aEnc ℓ Pt b v) := by
  intro b fr hfr v
  cases b <;> simp only [aFrame, reduceCtorEq, Option.some.injEq] at hfr <;> subst hfr
  · exact list_frameOK (α := UInt8) 8 PqLay.uint8_encode_length v
  · exact encode_bitVec_length (UInt32.toBitVec v)
  · exact list_frameOK (α := BitVec 8) 8 encode_bitVec_length v
  · exact encode_bitVec_length (w := 8) v
  · exact encode_bitVec_length (w := 32) v
  · exact encode_bitVec_length (w := 64) v
  · exact encode_bitVec_length (w := 128) v
  · exact encode_bitVec_length (w := 256) v
  · exact encode_bitVec_length (w := 512) v
  · exact vector_bv8_length v.bytes
  · exact vector_bv8_length v.publicKey.bytes
  · exact vector_bv8_length (n := ℓ) v
  · exact hPt v

/-! ## 2. The structural layout -/

/-- The structural layout of a table-free type. -/
@[expose] def sLay (ℓ : ℕ) (Pt : Type) : (t : Ty (atomicSig ℓ Pt)) → t.NoTbl → Lay t
  | .base b, _ => .base b ((aFrame ℓ b).getD (.fixed 0))
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .opt t, h => .opt (sLay ℓ Pt t h)
  | .prod t u, h => .prod (sLay ℓ Pt t h.1) (sLay ℓ Pt u h.2)
  | .sum t u, h => .sum (sLay ℓ Pt t h.1) (sLay ℓ Pt u h.2)
  | .list t, h => .list (sLay ℓ Pt t h)
  | .tbl _, h => h.elim

/-- Admissible types: every base sort is frame-expressible (and no tables). -/
@[expose] def adm (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) → Bool
  | .base b => (aFrame ℓ b).isSome
  | .unit => true
  | .bool => true
  | .nat => true
  | .opt t => adm ℓ Pt t
  | .prod t u => adm ℓ Pt t && adm ℓ Pt u
  | .sum t u => adm ℓ Pt t && adm ℓ Pt u
  | .list t => adm ℓ Pt t
  | .tbl _ => false

/-! ## 3. Bits = trusted codec -/

theorem sLay_layEnc : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v = (t.bitCodec h).encode v
  | .base _, _, _ => by simp only [sLay, layEnc]; rfl
  | .unit, _, _ => by simp only [sLay, layEnc]; rfl
  | .bool, _, _ => by simp only [sLay, layEnc]; rfl
  | .nat, _, _ => by simp only [sLay, layEnc]
  | .opt _, _, none => by simp only [sLay, layEnc]; rfl
  | .opt t, h, some a => by
      simp only [sLay, layEnc]
      rw [sLay_layEnc t h a]
      rfl
  | .prod t u, h, v => by
      simp only [sLay, layEnc]
      rw [sLay_layEnc t h.1 v.1, sLay_layEnc u h.2 v.2]
      rfl
  | .sum t _, h, .inl a => by
      simp only [sLay, layEnc]
      rw [sLay_layEnc t h.1 a]
      rfl
  | .sum _ u, h, .inr b => by
      simp only [sLay, layEnc]
      rw [sLay_layEnc u h.2 b]
      rfl
  | .list t, h, l => by
      simp only [sLay, layEnc]
      induction l with
      | nil => simp only [layEncList]; rfl
      | cons a l ih =>
          simp only [layEncList]
          rw [sLay_layEnc t h a, ih]
          rfl
  | .tbl _, h, _ => h.elim

/-! ## 4. Well-shaped values, word bound -/

theorem sLay_layOK (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ v : t.denote, LayOK (aEnc ℓ Pt) (sLay ℓ Pt t h) v
  | .base b, _, ha, v => by
      obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.1 ha
      simp only [sLay, LayOK]
      rw [hfr, Option.getD_some]
      exact aFrame_ok hPt b fr hfr v
  | .unit, _, _, _ => by simp only [sLay, LayOK]
  | .bool, _, _, _ => by simp only [sLay, LayOK]
  | .nat, _, _, _ => by simp only [sLay, LayOK]
  | .opt _, _, _, none => by simp only [sLay, LayOK]
  | .opt t, h, ha, some a => by
      simp only [sLay, LayOK]
      exact sLay_layOK hPt t h ha a
  | .prod t u, h, ha, v => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLay, LayOK]
      exact ⟨sLay_layOK hPt t h.1 h1 v.1, sLay_layOK hPt u h.2 h2 v.2⟩
  | .sum t _, h, ha, .inl a => by
      simp only [sLay, LayOK]
      exact sLay_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 a
  | .sum _ u, h, ha, .inr b => by
      simp only [sLay, LayOK]
      exact sLay_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 b
  | .list t, h, ha, l => by
      simp only [sLay, LayOK]
      induction l with
      | nil => simp only [LayOKList]
      | cons a l ih =>
          simp only [LayOKList]
          exact ⟨sLay_layOK hPt t h ha a, ih⟩
  | .tbl _, h, _, _ => h.elim

omit [BitCodec Pt] in
theorem sLay_layWB : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layWB (sLay ℓ Pt t h) = 0
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .opt t, h => sLay_layWB t h
  | .prod t u, h => by
      change max (layWB (sLay ℓ Pt t h.1)) (layWB (sLay ℓ Pt u h.2)) = 0
      rw [sLay_layWB t h.1, sLay_layWB u h.2]; rfl
  | .sum t u, h => by
      change max (layWB (sLay ℓ Pt t h.1)) (layWB (sLay ℓ Pt u h.2)) = 0
      rw [sLay_layWB t h.1, sLay_layWB u h.2]; rfl
  | .list t, h => sLay_layWB t h
  | .tbl _, h => h.elim

omit [BitCodec Pt] in
theorem sLay_layW (w : ℕ) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : LayW w (sLay ℓ Pt t h) :=
  layW_of_le _ (by rw [sLay_layWB]; exact Nat.zero_le w)

end Computational.Proofs.WordRAM.Native.SessLay
