/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-! # Inline clamped byte-string `append` entries (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesAppend

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp atomicSig atomicPureOps bits)
open ExprCompile (codeUn)
open MacroWord.Nav (fits_mono)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineBytesOps (finPost_of_tail proPre_both)
open Templates.BitCopy (fits_two_pow_le)
open Templates.BytesOps (enc_len)
open Templates.AppendLoop (appFin appFin_length app2_detBT4)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)

@[expose] def ax (n : Nat) : Nat := 38 * n + 77

set_option linter.unusedSimpArgs false

@[expose] def atomicBytesAppendTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesAppend8 => some ⟨fun ga la => codeUn ga la (fun _ dst oF => appFin 8 w dst oF), (· + 94), opReq, fun v => ax (v.1.length + v.2.length)⟩
  | .bytesAppend16 => some ⟨fun ga la => codeUn ga la (fun _ dst oF => appFin 16 w dst oF), (· + 94), opReq, fun v => ax (v.1.length + v.2.length)⟩
  | _ => none

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

private theorem atomicBytesAppendTbl_both (w B : Nat) (hw : 16 ≤ w) {o : AtomicPureOp} {io : InlineOp (atomicPureOps ℓ Pt) o}
    (h : atomicBytesAppendTbl ℓ Pt w o = some io) : io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  have go : ∀ (K : ℕ+) (o : AtomicPureOp), 9 * (K : Nat) < 1024 →
      (hdom : (atomicPureOps ℓ Pt).dom o = .prod (.base (.bytes 32)) (.base (.bytes K))) →
      (hcod : (atomicPureOps ℓ Pt).cod o = .base (.bytes 32)) →
      (∀ v, (InlineConvOps.castCodBase hcod ((atomicPureOps ℓ Pt).eval o v) : List (BitVec 8)) =
        (InlineBytesOps.castBB hdom v).1 ++ (InlineBytesOps.castBB hdom v).2.take K) →
      let io : InlineOp (atomicPureOps ℓ Pt) o :=
        ⟨fun ga la => codeUn ga la (fun _ dst oF => appFin K w dst oF), (· + 94), opReq,
          fun v => ax ((InlineBytesOps.castBB hdom v).1.length + (InlineBytesOps.castBB hdom v).2.length)⟩
      io.OK w sE B ∧ InlineOp.OKT w sE B io := fun K o hK hdom hcod hev =>
    proPre_both (appFin K w) 94 (appFin_length K w) (fun _ _ => rfl)
      (fun v => ax ((InlineBytesOps.castBB hdom v).1.length + (InlineBytesOps.castBB hdom v).2.length))
      fun {_ι} {spec} _ _ {M} p dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
        obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (InlineBytesOps.repr_cast_bb hdom v _).mp hR
        set xs := (InlineBytesOps.castBB hdom v).1 with hxs; set ys := (InlineBytesOps.castBB hdom v).2 with hys
        dsimp only [ax] at hfit ⊢
        have _ := Nat.div_le_self (9 * (xs.length + ys.length)) w
        have hfK : Fits w (9 * (K : Nat)) := fits_two_pow_le hw (by norm_num; omega)
        obtain ⟨g, hg⟩ := app2_detBT4 (spec := spec) (M := M) K dst oF (hp + (38 * (xs.length + ys.length) + 77)) hblk
          fp hp hb (m0 (fp + (dst + 1))) _ _ m0 q0 f0 xs ys hw rfl rfl rfl hvp hbx hby (by omega) hbh
          (fits_mono hfit (by omega)) hfK (fits_mono hfit (by omega)) (by omega)
        have htk : (ys.take K).length ≤ ys.length := by rw [List.length_take]; omega
        exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc hT => finPost_of_tail hcod ((atomicPureOps ℓ Pt).eval o v) (congrArg BitCodec.encode (hev v)) (enc_len _)
          (by omega) (by rw [← hxs, ← hys, List.length_append]; omega) hb0 hbh (fits_mono hfit (by rw [← hxs, ← hys, List.length_append]; omega)) hc hT) (by omega)⟩
  cases o with
  | bytesAppend8 => cases h; exact go 8 .bytesAppend8 (by decide) rfl rfl (fun _ => rfl)
  | bytesAppend16 => cases h; exact go 16 .bytesAppend16 (by decide) rfl rfl (fun _ => rfl)
  | _ => cases h

theorem atomicBytesAppendTbl_OK (w B : Nat) (hw : 16 ≤ w) : (atomicBytesAppendTbl ℓ Pt w).OK w sE B :=
  fun _ _ h => (atomicBytesAppendTbl_both ℓ Pt w B hw h).1
theorem atomicBytesAppendTbl_OKT (w B : Nat) (hw : 16 ≤ w) : InlineTbl.OKT w sE B (atomicBytesAppendTbl ℓ Pt w) :=
  fun _ _ h => (atomicBytesAppendTbl_both ℓ Pt w B hw h).2
theorem atomicBytesAppendTbl_covers_bytesAppend8 (w : Nat) : (atomicBytesAppendTbl ℓ Pt w).Covers .bytesAppend8 := Option.some_ne_none _
theorem atomicBytesAppendTbl_covers_bytesAppend16 (w : Nat) : (atomicBytesAppendTbl ℓ Pt w).Covers .bytesAppend16 := Option.some_ne_none _

theorem atomicBytesAppendTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicBytesAppendTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicBytesAppendTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 94 N (fun _ => 36) :=
  TblBnd.of_entry fun o _ h => by
    have hb8 : ∀ {v : Nat}, v < 256 → bits v ≤ 8 := fun {v} hv => by
      unfold bits; rcases Nat.eq_zero_or_pos v with rfl | h0; · simp
      · have := Nat.log_lt_of_lt_pow (b := 2) h0.ne' (show v < 2 ^ 8 by norm_num; omega); omega
    cases o with
    | bytesAppend8 =>
      cases h
      exact TblBnd.unEntry (fun ⟨x, y⟩ => by
        have hs' := hs .bytesAppend8 (x, y) rfl
        have hi : (x.length + 31) / 32 + 1 + ((y.length + 31) / 32 + 1) ≤ _ :=
          le_trans (le_trans (by omega) (Nat.le_add_right (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) _)) hs'
        show ax (x.length + y.length) ≤ _; unfold ax; omega) (by omega) le_rfl
        fun _ dst oF hd ho => ⟨appFin_length 8 w dst oF, by have _ := hb8 (v := 9 * 8) (by decide); widesum_auto⟩
    | bytesAppend16 =>
      cases h
      exact TblBnd.unEntry (fun ⟨x, y⟩ => by
        have hs' := hs .bytesAppend16 (x, y) rfl
        have hi : (x.length + 31) / 32 + 1 + ((y.length + 31) / 32 + 1) ≤ _ :=
          le_trans (le_trans (by omega) (Nat.le_add_right (1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1)) _)) hs'
        show ax (x.length + y.length) ≤ _; unfold ax; omega) (by omega) le_rfl
        fun _ dst oF hd ho => ⟨appFin_length 16 w dst oF, by have _ := hb8 (v := 9 * 16) (by decide); widesum_auto⟩
    | _ => cases h

end Computational.Proofs.WordRAM.Compile.InlineBytesAppend
