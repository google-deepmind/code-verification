/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineBlobEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.UnaryWord  -- proof-setup: allow-public-import

/-!
# Inline word-level entries (lane L1b): identity/copy family and byte-string length
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWordOps

open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (Sig Ops Ty AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.Compile.Interface (Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (RegOp)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (SameReprSpec HeadSpec copyCode
  headCode gen_copy gen_head lenOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

variable {S : Sig} {O : Ops S}

@[expose] def copyOp (o : O.Op) : InlineOp O o where
  code := copyCode; len := fun la => la + 6; req := fun ra => max 2 (ra + 1); x := fun _ => 6

theorem copyOp_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : SameReprSpec enc o) : (copyOp o).OK w enc B :=
  fun _ _ => gen_copy o sp

@[expose] def headOp {w : Nat} {Q : Nat → Prop} {g : Nat → Nat}
    (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) (o : O.Op) : InlineOp O o where
  code := headCode op; len := fun la => la + (op.ops.length + 9); req := fun ra => max 2 (ra + 1)
  x := fun _ => op.ops.length + 9

theorem headOp_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {Q : Nat → Prop}
    {g : Nat → Nat} (op : RegOp w (fun x _ => Q x) (fun x _ => g x)) {o : O.Op}
    (sp : HeadSpec w enc o Q g) : (headOp op o).OK w enc B :=
  fun _ _ => gen_head op o sp

open CryptoVerification.E2E (ofU8 toU8)

theorem encode_ofU8 : ∀ x : List UInt8, BitCodec.encode (ofU8 x) = BitCodec.encode x
  | [] => rfl
  | a :: xs => by show true :: (BitCodec.encode a.toBitVec ++ BitCodec.encode (ofU8 xs)) = _; rw [encode_ofU8 xs]; rfl

theorem encode_toU8 : ∀ x : List (BitVec 8), BitCodec.encode (toU8 x) = BitCodec.encode x
  | [] => rfl
  | a :: xs => by show true :: (BitCodec.encode a ++ BitCodec.encode (toU8 xs)) = _; rw [encode_toU8 xs]; rfl

theorem encode_bytes_length : ∀ x : List (BitVec 8), (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: xs => by
    have ih := encode_bytes_length xs; show (true :: (BitCodec.encode a ++ BitCodec.encode xs)).length = _
    have : (BitCodec.encode a).length = 8 := by simp [BitCodec.encode]
    simp only [List.length_cons, List.length_append, ih]; omega

theorem encode_pbytes_length (x : List UInt8) : (BitCodec.encode x).length = 9 * x.length + 1 := by
  rw [← encode_ofU8, encode_bytes_length]; simp [ofU8]

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem sameRepr_pbytesWiden (m d : ℕ+) :
    SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesWiden m d) :=
  ⟨fun _ _ _ _ _ _ h => h⟩

theorem sameRepr_bytesWiden (m d : ℕ+) :
    SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesWiden m d) :=
  ⟨fun _ _ _ _ _ _ h => h⟩

theorem sameRepr_pbytesToBytes (m : ℕ+) :
    SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.pbytesToBytes m) :=
  ⟨fun _ _ _ _ v _ h => by
    change Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.base (.bytes m)) (ofU8 v) _
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at h ⊢
    rw [show @sEnc (atomicSig ℓ Pt) _ (.bytes m) (ofU8 v) = _ from encode_ofU8 v]; exact h⟩

theorem sameRepr_bytesToPbytes (m : ℕ+) :
    SameReprSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (.bytesToPbytes m) :=
  ⟨fun _ _ _ _ v _ h => by
    change Repr (S := atomicSig ℓ Pt) _ _ _ _ _ (.base (.pbytes m)) (toU8 v) _
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at h ⊢
    rw [show @sEnc (atomicSig ℓ Pt) _ (.pbytes m) (toU8 v) = _ from encode_toU8 v]; exact h⟩

private theorem head_len {w hb hp : Nat} {mem : Nat → Nat} {bs : List Bool} {n x : Nat}
    (hw : 4 ≤ w) (hl : bs.length = 9 * n + 1)
    (h : 0 < x ∧ Fits w bs.length ∧ BlobAt w mem hb hp x bs) :
    x < hp ∧ (Fits w 9 ∧ Fits w (mem x)) ∧ ((mem x - 1) / 9 = n ∧ Fits w n) := by
  obtain ⟨_, hf, hm, _, hx, _⟩ := h
  have : (16 : Nat) ≤ 2 ^ w := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw)
  unfold Fits at hf ⊢; rw [hm, hl]; exact ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem head_pbytesLen (w : Nat) (hw : 4 ≤ w) (m : ℕ+) :
    HeadSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.pbytesLen m)
      (fun x => Fits w 9 ∧ Fits w x) (fun x => (x - 1) / 9) :=
  ⟨fun _ _ _ v _ h => head_len hw (encode_pbytes_length v) h⟩

theorem head_bytesLen (w : Nat) (hw : 4 ≤ w) (m : ℕ+) :
    HeadSpec (O := atomicPureOps ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) (.bytesLen m)
      (fun x => Fits w 9 ∧ Fits w x) (fun x => (x - 1) / 9) :=
  ⟨fun _ _ _ v _ h => head_len hw (encode_bytes_length v) h⟩

@[expose] def atomicWordTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbytesWiden m d => some (copyOp (O := atomicPureOps ℓ Pt) (.pbytesWiden m d))
  | .bytesWiden m d => some (copyOp (O := atomicPureOps ℓ Pt) (.bytesWiden m d))
  | .pbytesToBytes m => some (copyOp (O := atomicPureOps ℓ Pt) (.pbytesToBytes m))
  | .bytesToPbytes m => some (copyOp (O := atomicPureOps ℓ Pt) (.bytesToPbytes m))
  | .pbytesLen m => some (headOp (O := atomicPureOps ℓ Pt) (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (.pbytesLen m))
  | .bytesLen m => some (headOp (O := atomicPureOps ℓ Pt) (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (.bytesLen m))
  | _ => none

theorem atomicWordTbl_OK (w B : Nat) (hw : 4 ≤ w) :
    (atomicWordTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> first
    | exact copyOp_OK w B (sameRepr_pbytesWiden ℓ Pt _ _)
    | exact copyOp_OK w B (sameRepr_bytesWiden ℓ Pt _ _)
    | exact copyOp_OK w B (sameRepr_pbytesToBytes ℓ Pt _)
    | exact copyOp_OK w B (sameRepr_bytesToPbytes ℓ Pt _)
    | exact headOp_OK w B (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (head_pbytesLen ℓ Pt w hw _)
    | exact headOp_OK w B (Q := fun x => Fits w 9 ∧ Fits w x) (g := fun x => (x - 1) / 9) lenOp (head_bytesLen ℓ Pt w hw _)

omit [BitCodec Pt] in
theorem atomicWordTbl_covers_pbytesWiden (w : Nat) (m d : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesWiden m d) := by simp [InlineTbl.Covers, atomicWordTbl]
omit [BitCodec Pt] in
theorem atomicWordTbl_covers_bytesWiden (w : Nat) (m d : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesWiden m d) := by simp [InlineTbl.Covers, atomicWordTbl]
omit [BitCodec Pt] in
theorem atomicWordTbl_covers_pbytesToBytes (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesToBytes m) := by simp [InlineTbl.Covers, atomicWordTbl]
omit [BitCodec Pt] in
theorem atomicWordTbl_covers_bytesToPbytes (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesToPbytes m) := by simp [InlineTbl.Covers, atomicWordTbl]
omit [BitCodec Pt] in
theorem atomicWordTbl_covers_pbytesLen (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.pbytesLen m) := by simp [InlineTbl.Covers, atomicWordTbl]
omit [BitCodec Pt] in
theorem atomicWordTbl_covers_bytesLen (w : Nat) (m : ℕ+) : (atomicWordTbl ℓ Pt w).Covers (.bytesLen m) := by simp [InlineTbl.Covers, atomicWordTbl]

omit [BitCodec Pt] in
theorem atomicWordTbl_entry (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) :
    (∀ v, io.x v ≤ 13) ∧ (∀ ra, io.req ra = max 2 (ra + 1)) ∧ (∀ la, io.len la ≤ la + 13) ∧
      1 ≤ (atomicPureOps ℓ Pt).cost o := by
  cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    refine ⟨fun _ => ?_, fun _ => rfl, fun _ => ?_, ?_⟩ <;>
    simp [copyOp, headOp, atomicPureOps, AtomicPureOp.cost] <;>
    first | omega | exact Nat.le_add_right_of_le (PNat.pos _) | exact PNat.pos _

omit [BitCodec Pt] in
theorem atomicWordTbl_req_le (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) (ra : Nat) : io.req ra ≤ ra + 7 := by
  rw [(atomicWordTbl_entry ℓ Pt w o io h).2.1 ra]; omega

omit [BitCodec Pt] in
theorem atomicWordTbl_len_le (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) (la : Nat) : io.len la ≤ la + 13 :=
  (atomicWordTbl_entry ℓ Pt w o io h).2.2.1 la

omit [BitCodec Pt] in
theorem atomicWordTbl_x_le (w : Nat) (o : AtomicPureOp) (io : InlineOp (atomicPureOps ℓ Pt) o)
    (h : atomicWordTbl ℓ Pt w o = some io) (v : ((atomicPureOps ℓ Pt).dom o).denote) (s : Nat) :
    io.x v ≤ 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s := by
  obtain ⟨hx, -, -, hc⟩ := atomicWordTbl_entry ℓ Pt w o io h
  have := hx v; have := Nat.mul_le_mul_left 1377 hc; omega

open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP GenW FinW genW_un wideSum_of_smallP sp_copyFin)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (headFin)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot loadOff)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)

theorem finW_copy {N : Nat} (hN : 15 ≤ N) :
    FinW N (fun _ dst _ => Computational.Proofs.WordRAM.Compile.Templates.Scalar.copyFin (dst + 1) dst) 6 2 0 :=
  fun _ _ _ hd _ => ⟨by simp [Computational.Proofs.WordRAM.Compile.Templates.Scalar.copyFin_length],
    (wideSum_of_smallP hN (sp_copyFin (by omega) (by omega))).le⟩

theorem finW_headLen {N w : Nat} (hN : 15 ≤ N) :
    FinW N (fun _ dst _ => headFin (lenOp (w := w)) dst) 13 2 0 := fun _ _ _ hd _ =>
  ⟨by simp [lenOp], (wideSum_of_smallP hN (by simp only [headFin, lenOp, loadSlot, storeSlot, loadOff, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega)).le⟩

omit [BitCodec Pt] in
theorem atomicWordTbl_genW (w : Nat) {N : Nat} (hN : 15 ≤ N) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicWordTbl ℓ Pt w o = some io)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (io.code ga la) (io.len la) (io.req ra) La := by
  cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> first
    | exact genW_un hA (finW_copy hN) (by omega)
    | exact genW_un hA (finW_headLen (w := w) hN) (by omega)

end Computational.Proofs.WordRAM.Compile.InlineWordOps
