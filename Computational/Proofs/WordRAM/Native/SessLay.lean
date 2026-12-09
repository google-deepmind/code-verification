/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc and layouts are reused by consumers
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import Ty.bitCodec appears in the statements

/-! # Structural native layouts of `atomicSig` answer types (`NativeDes`, Session) -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)
open ReductionDsl (Sig Ty SigCodec AtomicSort atomicSig)

namespace Computational.Proofs.WordRAM.Native.SessLay

open Computational.Proofs.WordRAM.Native.Layout (Lay Frame layEnc layEncList LayOK LayOKList encList)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layW_of_le)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def aFrame (ℓ : ℕ) : AtomicSort → Option Frame
  | .pbytes _ | .bytes _ => some (.listFixed 8)
  | .pu32 | .u32 => some (.fixed 32)
  | .u8 => some (.fixed 8)
  | .u64 => some (.fixed 64)
  | .bv128 => some (.fixed 128)
  | .bv256 | .pk | .idKey | .pt => some (.fixed 256)
  | .bv512 => some (.fixed 512)
  | .plain => some (.fixed (8 * ℓ))
  | .fin _ | .ghostSt | .binSt => none

theorem list_frameOK {α : Type} [BitCodec α] (k : ℕ) (hk : ∀ a : α, (BitCodec.encode a).length = k) :
    ∀ x : List α, Frame.OK (.listFixed k) (BitCodec.encode x) := fun x => by
  refine ⟨x.map BitCodec.encode, fun _ hc => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc; exact hk a, ?_⟩
  induction x with | nil => rfl | cons _ _ ih => exact congrArg (fun tl => true :: (_ ++ tl)) ih

theorem flatMap_bv8_length : ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, encode_bitVec_length, flatMap_bv8_length l, List.length_cons]; ring

theorem vector_bv8_length {n : ℕ} (v : List.Vector (BitVec 8) n) : (BitCodec.encode v).length = 8 * n := by
  change (v.toList.flatMap BitCodec.encode).length = 8 * n; rw [flatMap_bv8_length, List.Vector.toList_length]

theorem aFrame_ok_nonPt {b : AtomicSort} {fr : Frame} (hb : b ≠ .pt) (hfr : aFrame ℓ b = some fr)
    (v : (atomicSig ℓ Pt).den b) : fr.OK (aEnc ℓ Pt b v) := by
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
  · exact (hb rfl).elim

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

@[expose] def adm (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) → Bool
  | .base b => (aFrame ℓ b).isSome
  | .unit | .bool | .nat => true
  | .opt t | .list t => adm ℓ Pt t
  | .prod t u | .sum t u => adm ℓ Pt t && adm ℓ Pt u
  | .tbl _ => false

theorem sLay_layEnc : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v = (t.bitCodec h).encode v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => by simp only [sLay, layEnc]; try rfl
  | .opt t, h, some a => by simp only [sLay, layEnc, sLay_layEnc t h a]; rfl
  | .prod t u, h, v => by simp only [sLay, layEnc, sLay_layEnc t h.1 v.1, sLay_layEnc u h.2 v.2]; rfl
  | .sum t _, h, .inl a => by simp only [sLay, layEnc, sLay_layEnc t h.1 a]; rfl
  | .sum _ u, h, .inr b => by simp only [sLay, layEnc, sLay_layEnc u h.2 b]; rfl
  | .list t, h, l => by
      simp only [sLay, layEnc]
      induction l with
      | nil => simp only [layEncList]; rfl
      | cons a l ih => simp only [layEncList, sLay_layEnc t h a, ih]; rfl
  | .tbl _, h, _ => h.elim

theorem sLay_layOK (hPt : ∀ p : Pt, (BitCodec.encode p).length = 256) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ v : t.denote, LayOK (aEnc ℓ Pt) (sLay ℓ Pt t h) v
  | .base b, _, ha, v => by
      obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.1 ha
      simp only [sLay, LayOK, hfr, Option.getD_some]
      by_cases hb : b = .pt
      · subst hb; cases hfr; exact hPt v
      · exact aFrame_ok_nonPt hb hfr v
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .opt _, _, _, none => by simp only [sLay, LayOK]
  | .opt t, h, ha, some a => by simp only [sLay, LayOK]; exact sLay_layOK hPt t h ha a
  | .prod t u, h, ha, v => by
      simp only [sLay, LayOK]
      exact ⟨sLay_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 v.1, sLay_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 v.2⟩
  | .sum t _, h, ha, .inl a => by simp only [sLay, LayOK]; exact sLay_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 a
  | .sum _ u, h, ha, .inr b => by simp only [sLay, LayOK]; exact sLay_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 b
  | .list t, h, ha, l => by
      simp only [sLay, LayOK]
      induction l with
      | nil => simp only [LayOKList]
      | cons a l ih => simp only [LayOKList]; exact ⟨sLay_layOK hPt t h ha a, ih⟩
  | .tbl _, h, _, _ => h.elim

omit [BitCodec Pt] in
theorem sLay_layWB : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layWB (sLay ℓ Pt t h) = 0
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .list t, h => sLay_layWB t h
  | .prod t u, h | .sum t u, h => by simp only [sLay, layWB, sLay_layWB t h.1, sLay_layWB u h.2]; rfl
  | .tbl _, h => h.elim

omit [BitCodec Pt] in
theorem sLay_layW (w : ℕ) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : LayW w (sLay ℓ Pt t h) :=
  layW_of_le _ (by rw [sLay_layWB]; exact Nat.zero_le w)

end Computational.Proofs.WordRAM.Native.SessLay
