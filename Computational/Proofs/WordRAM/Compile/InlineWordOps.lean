/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineBlobEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.UnaryWord  -- proof-setup: allow-public-import

/-! # Inline word-level entries (lane L1b): identity/copy family and byte-string length -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordOps

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.E2E (ofU8 toU8)
open Interface (Repr BlobAt)
open Prims (loadSlot storeSlot loadOff)
open ExprCompile (Gen)
open CodeSizeCompile (SmallF SmallP GenW FinW genW_un wideSum_of_smallP sp_copyFin)
open InlineOps (InlineOp InlineTbl)
open Templates.Scalar (RegOp copyFin copyFin_length)
open Templates.UnaryWord (SameReprSpec HeadSpec copyCode headCode headFin gen_copy_both gen_head_both lenOp)
open MacroWord.Ser (sEnc)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow InlineOp.OKT InlineTbl.OKT)

variable {S : Sig} {O : Ops S}

@[expose] def copyOp (o : O.Op) : InlineOp O o :=
  ⟨copyCode, (· + 6), fun ra => max 2 (ra + 1), fun _ => 6⟩

theorem copyOp_both (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : SameReprSpec enc o) : (copyOp o).OK w enc B ∧ InlineOp.OKT w enc B (copyOp o) :=
  ⟨fun _ _ a => (gen_copy_both o sp a).1, fun _ _ a => (gen_copy_both o sp a).2⟩

@[expose] def headOp {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (o : O.Op) : InlineOp O o :=
  ⟨headCode op, (· + (op.ops.length + 9)), fun ra => max 2 (ra + 1), fun _ => op.ops.length + 9⟩

theorem encode_ofU8 : ∀ x : List UInt8, BitCodec.encode (ofU8 x) = BitCodec.encode x
  | [] => rfl | _ :: xs => by show true :: (_ ++ BitCodec.encode (ofU8 xs)) = _; rw [encode_ofU8 xs]; rfl

theorem encode_toU8 : ∀ x : List (BitVec 8), BitCodec.encode (toU8 x) = BitCodec.encode x
  | [] => rfl | _ :: xs => by show true :: (_ ++ BitCodec.encode (toU8 xs)) = _; rw [encode_toU8 xs]; rfl

theorem encode_bytes_length : ∀ x : List (BitVec 8), (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: xs => by
    have ih := encode_bytes_length xs; have : (BitCodec.encode a).length = 8 := by simp [BitCodec.encode]
    show (true :: (BitCodec.encode a ++ BitCodec.encode xs)).length = _
    simp only [List.length_cons, List.length_append, ih]; omega

theorem encode_pbytes_length (x : List UInt8) : (BitCodec.encode x).length = 9 * x.length + 1 := by
  rw [← encode_ofU8, encode_bytes_length]; simp [ofU8]

private theorem head_len {w hb hp : Nat} {mem : Nat → Nat} {bs : List Bool} {n x : Nat}
    (hw : 4 ≤ w) (hl : bs.length = 9 * n + 1) (h : 0 < x ∧ Fits w bs.length ∧ BlobAt w mem hb hp x bs) :
    x < hp ∧ (Fits w 9 ∧ Fits w (mem x)) ∧ ((mem x - 1) / 9 = n ∧ Fits w n) := by
  obtain ⟨_, hf, hm, _, hx, _⟩ := h
  have : (16 : Nat) ≤ 2 ^ w := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw)
  unfold Fits at hf ⊢; rw [hm, hl]; exact ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicWordTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbytesWiden m d => some (copyOp (O := atomicPureOps ℓ Pt) (.pbytesWiden m d))
  | .bytesWiden m d => some (copyOp (O := atomicPureOps ℓ Pt) (.bytesWiden m d))
  | .pbytesToBytes m => some (copyOp (O := atomicPureOps ℓ Pt) (.pbytesToBytes m))
  | .bytesToPbytes m => some (copyOp (O := atomicPureOps ℓ Pt) (.bytesToPbytes m))
  | .pbytesLen m => some (headOp (O := atomicPureOps ℓ Pt) (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (.pbytesLen m))
  | .bytesLen m => some (headOp (O := atomicPureOps ℓ Pt) (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (.bytesLen m))
  | _ => none

theorem atomicWordTbl_both (w B : Nat) (hw : 4 ≤ w) :
    (atomicWordTbl ℓ Pt w).OK w sE B ∧ InlineTbl.OKT w sE B (atomicWordTbl ℓ Pt w) := by
  have hent : ∀ o io, atomicWordTbl ℓ Pt w o = some io → io.OK w sE B ∧ InlineOp.OKT w sE B io := fun o io h => by
    have hd : ∀ {o} (sp : HeadSpec (O := atomicPureOps ℓ Pt) w sE o (fun x => Fits w 9 ∧ Fits w x) (fun x => (x - 1) / 9)),
        (headOp (lenOp (w := w)) o).OK w sE B ∧ InlineOp.OKT w sE B (headOp (lenOp (w := w)) o) :=
      fun sp => ⟨fun _ _ a => (gen_head_both lenOp rfl (fun _ _ => by simp [lenOp, InstrsTouchedBelow, InstrTouchedBelow]) _ sp a).1,
        fun _ _ a => (gen_head_both lenOp rfl (fun _ _ => by simp [lenOp, InstrsTouchedBelow, InstrTouchedBelow]) _ sp a).2⟩
    cases o with
    | pbytesWiden _ _ | bytesWiden _ _ => cases h; exact copyOp_both w B ⟨fun _ _ _ _ _ _ h => h⟩
    | pbytesToBytes m => cases h; exact copyOp_both w B ⟨fun _ _ _ _ v _ h => by
        change Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.base (.bytes m)) (ofU8 v) _
        simpa only [Interface.Repr, sEnc, encode_ofU8 v] using h⟩
    | bytesToPbytes m => cases h; exact copyOp_both w B ⟨fun _ _ _ _ v _ h => by
        change Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.base (.pbytes m)) (toU8 v) _
        simpa only [Interface.Repr, sEnc, encode_toU8 v] using h⟩
    | pbytesLen _ => cases h; exact hd ⟨fun _ _ _ v _ h => head_len hw (encode_pbytes_length v) h⟩
    | bytesLen _ => cases h; exact hd ⟨fun _ _ _ v _ h => head_len hw (encode_bytes_length v) h⟩
    | _ => cases h
  exact ⟨fun o io h => (hent o io h).1, fun o io h => (hent o io h).2⟩

omit [BitCodec Pt] in theorem atomicWordTbl_covers_pbytesWiden (w : Nat) (m d : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesWiden m d) := Option.some_ne_none _
omit [BitCodec Pt] in theorem atomicWordTbl_covers_bytesWiden (w : Nat) (m d : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesWiden m d) := Option.some_ne_none _
omit [BitCodec Pt] in theorem atomicWordTbl_covers_pbytesToBytes (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesToBytes m) := Option.some_ne_none _
omit [BitCodec Pt] in theorem atomicWordTbl_covers_bytesToPbytes (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesToPbytes m) := Option.some_ne_none _
omit [BitCodec Pt] in theorem atomicWordTbl_covers_pbytesLen (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesLen m) := Option.some_ne_none _
omit [BitCodec Pt] in theorem atomicWordTbl_covers_bytesLen (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesLen m) := Option.some_ne_none _

omit [BitCodec Pt] in
theorem atomicWordTbl_entry (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) :
    (∀ v, io.x v ≤ 13) ∧ (∀ ra, io.req ra = max 2 (ra + 1)) ∧ (∀ la, io.len la ≤ la + 13) ∧ 1 ≤ (atomicPureOps ℓ Pt).cost o := by
  cases o with
  | pbytesWiden m _ | bytesWiden m _ => cases h; exact ⟨fun _ => by simp [copyOp], fun _ => rfl, fun _ => by simp [copyOp], Nat.le_add_right_of_le m.pos⟩
  | pbytesToBytes m | bytesToPbytes m => cases h; exact ⟨fun _ => by simp [copyOp], fun _ => rfl, fun _ => by simp [copyOp], m.pos⟩
  | pbytesLen _ | bytesLen _ => cases h; exact ⟨fun _ => by simp [headOp, lenOp], fun _ => rfl, fun _ => by simp [headOp, lenOp], by simp [AtomicPureOp.cost]⟩
  | _ => cases h

omit [BitCodec Pt] in
theorem atomicWordTbl_len_le (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) (la : Nat) : io.len la ≤ la + 13 :=
  (atomicWordTbl_entry ℓ Pt w o io h).2.2.1 la

theorem finW_copy {N : Nat} (hN : 15 ≤ N) : FinW N (fun _ dst _ => copyFin (dst + 1) dst) 6 2 0 :=
  fun _ _ _ hd _ => ⟨copyFin_length _ _, (wideSum_of_smallP hN (sp_copyFin (by omega) (by omega))).le⟩

omit [BitCodec Pt] in
theorem atomicWordTbl_genW (w : Nat) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicWordTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) : GenW N (io.code ga la) (io.len la) (io.req ra) La := by
  have fwH : FinW N (fun _ dst _ => headFin (lenOp (w := w)) dst) 13 2 0 := fun _ _ _ hd _ =>
    ⟨by simp [headFin, lenOp], (wideSum_of_smallP hN (by
      simp only [headFin, lenOp, loadSlot, storeSlot, loadOff, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega)).le⟩
  cases o with
  | pbytesWiden _ _ | bytesWiden _ _ | pbytesToBytes _ | bytesToPbytes _ => cases h; exact genW_un hA (finW_copy hN) (by omega)
  | pbytesLen _ | bytesLen _ => cases h; exact genW_un hA fwH (by omega)
  | _ => cases h

end Computational.Proofs.WordRAM.Compile.InlineWordOps
