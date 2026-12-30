/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Semantics
public import X86.Trusted.Linux.State

/-!
# Variable-Length Instruction Decode Prefix-Invariance & Fetch Lemmas (`ProofLib.X86.Core.Decode`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Iris` imports).
- **Purpose**: Proves that `X86.decode` is invariant under appending trailing bytes (`decode_append`),
  that `readExecBytes` reads a contiguous executable prefix (`readExecBytes_eq_append`), and that
  owning a `1..15`-byte executable instruction slice `bs` at any 1-byte-aligned `rip` with
  `X86.decode bs = some (inst, bs.length)` uniquely determines `X86.fetchInst mem rip = some (inst, bs.length)`.
-/

public section

set_option autoImplicit false

namespace X86

/-! ## 1. Cursor Append Invariance -/

private abbrev Cursor.app (c : Cursor) (rest : List (BitVec 8)) : Cursor :=
  { rem := c.rem ++ rest, pos := c.pos }

private theorem Cursor.readU8_app {c c' : Cursor} {rest : List (BitVec 8)} {b : BitVec 8}
    (h : c.readU8 = some (b, c')) :
    (c.app rest).readU8 = some (b, c'.app rest) := by
  unfold Cursor.readU8 at h ⊢
  unfold Cursor.app
  split at h
  · rename_i hpos
    simp only [hpos, ↓reduceIte]
    cases hrem : c.rem with
    | nil => rw [hrem] at h; cases h
    | cons b0 tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hb hc; subst hb; subst hc; rfl
  · cases h

private theorem Cursor.readU16_app {c c' : Cursor} {rest : List (BitVec 8)} {w : BitVec 16}
    (h : c.readU16 = some (w, c')) :
    (c.app rest).readU16 = some (w, c'.app rest) := by
  unfold Cursor.readU16 at h ⊢
  unfold Cursor.app
  split at h
  · rename_i hpos
    simp only [hpos, ↓reduceIte]
    cases hrem : c.rem with
    | nil => rw [hrem] at h; cases h
    | cons b0 r1 =>
      cases r1 with
      | nil => rw [hrem] at h; cases h
      | cons b1 tl =>
        rw [hrem] at h; simp only [List.cons_append]
        injection h with hp; injection hp with hw hc; subst hw; subst hc; rfl
  · cases h

private theorem Cursor.readU32_app {c c' : Cursor} {rest : List (BitVec 8)} {d : BitVec 32}
    (h : c.readU32 = some (d, c')) :
    (c.app rest).readU32 = some (d, c'.app rest) := by
  unfold Cursor.readU32 at h ⊢
  unfold Cursor.app
  split at h
  · rename_i hpos
    simp only [hpos, ↓reduceIte]
    match hrem : c.rem with
    | b0 :: b1 :: b2 :: b3 :: tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hd hc; subst hd; subst hc; rfl
    | [] | [_] | [_, _] | [_, _, _] => rw [hrem] at h; cases h
  · cases h

private theorem Cursor.readU64_app {c c' : Cursor} {rest : List (BitVec 8)} {q : BitVec 64}
    (h : c.readU64 = some (q, c')) :
    (c.app rest).readU64 = some (q, c'.app rest) := by
  unfold Cursor.readU64 at h ⊢
  unfold Cursor.app
  split at h
  · rename_i hpos
    simp only [hpos, ↓reduceIte]
    match hrem : c.rem with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hq hc; subst hq; subst hc; rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      rw [hrem] at h; cases h
  · cases h

private theorem Cursor.readS8As64_app {c c' : Cursor} {rest : List (BitVec 8)} {v : BitVec 64}
    (h : c.readS8As64 = some (v, c')) :
    (c.app rest).readS8As64 = some (v, c'.app rest) := by
  unfold Cursor.readS8As64 at h ⊢
  cases hr : c.readU8 with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h; rw [Cursor.readU8_app hr]
    injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl

private theorem Cursor.readS16As64_app {c c' : Cursor} {rest : List (BitVec 8)} {v : BitVec 64}
    (h : c.readS16As64 = some (v, c')) :
    (c.app rest).readS16As64 = some (v, c'.app rest) := by
  unfold Cursor.readS16As64 at h ⊢
  cases hr : c.readU16 with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h; rw [Cursor.readU16_app hr]
    injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl

private theorem Cursor.readS32As64_app {c c' : Cursor} {rest : List (BitVec 8)} {v : BitVec 64}
    (h : c.readS32As64 = some (v, c')) :
    (c.app rest).readS32As64 = some (v, c'.app rest) := by
  unfold Cursor.readS32As64 at h ⊢
  cases hr : c.readU32 with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h; rw [Cursor.readU32_app hr]
    injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl

private theorem Cursor.readGpImm_app {sz : OpSize} {c c' : Cursor} {rest : List (BitVec 8)}
    {v : BitVec 64} (h : c.readGpImm sz = some (v, c')) :
    (c.app rest).readGpImm sz = some (v, c'.app rest) := by
  unfold Cursor.readGpImm at h ⊢
  cases sz with
  | B8 =>
    cases hr : c.readU8 with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h; rw [Cursor.readU8_app hr]
      injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl
  | W16 =>
    cases hr : c.readU16 with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h; rw [Cursor.readU16_app hr]
      injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl
  | D32 | Q64 => exact Cursor.readS32As64_app h

private theorem parsePrefixesAux_app (fuel : Nat) (pfx : Prefixes) (c : Cursor)
    (rest : List (BitVec 8)) (pfx' : Prefixes) (c' : Cursor)
    (h : parsePrefixesAux fuel pfx c = (pfx', c')) (hne : c'.rem ≠ []) :
    parsePrefixesAux fuel pfx (c.app rest) = (pfx', c'.app rest) := by
  induction fuel generalizing pfx c with
  | zero =>
    simp only [parsePrefixesAux] at h ⊢
    injection h with hp hc; subst hp; subst hc; rfl
  | succ fuel ih =>
    unfold parsePrefixesAux at h ⊢
    by_cases hpos : c.pos ≥ maxInstrLen
    · simp only [hpos, ↓reduceIte] at h ⊢
      injection h with hp hc; subst hp; subst hc; rfl
    · simp only [hpos, ↓reduceIte] at h ⊢
      cases hrem : c.rem with
      | nil =>
        rw [hrem] at h
        injection h with _ hc
        rw [← hc, hrem] at hne
        exact absurd rfl hne
      | cons b tl =>
        rw [hrem] at h
        simp only [List.cons_append]
        have hcStep : ({ rem := tl ++ rest, pos := (c.app rest).pos + 1 } : Cursor) =
            Cursor.app { rem := tl, pos := c.pos + 1 } rest := rfl
        dsimp only at h ⊢
        split at h
        · rename_i hc1; simp only [hc1, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
        · rename_i hc1; simp only [hc1]; split at h
          · rename_i hc2; simp only [hc2, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
          · rename_i hc2; simp only [hc2]; split at h
            · rename_i hc3; simp only [hc3, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
            · rename_i hc3; simp only [hc3]; split at h
              · rename_i hc4; simp only [hc4, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
              · rename_i hc4; simp only [hc4]; split at h
                · rename_i hc5; simp only [hc5, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
                · rename_i hc5; simp only [hc5]; split at h
                  · rename_i hc6; simp only [hc6, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
                  · rename_i hc6; simp only [hc6]; split at h
                    · rename_i hc7; simp only [hc7, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
                    · rename_i hc7; simp only [hc7]; split at h
                      · rename_i hc8; simp only [hc8, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
                      · rename_i hc8; simp only [hc8]; split at h
                        · rename_i hc9; simp only [hc9, ↓reduceIte]; rw [hcStep]; exact ih _ _ h
                        · rename_i hc9; simp only [hc9]
                          injection h with hp hc; subst hp; subst hc; rfl

private theorem decodeModRM_app {pfx : Prefixes} {c c' : Cursor} {rest : List (BitVec 8)}
    {m : DecodedModRM} (h : decodeModRM pfx c = some (m, c')) :
    decodeModRM pfx (c.app rest) = some (m, c'.app rest) := by
  unfold decodeModRM at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases h1 : c.readU8 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨modrm, c1⟩
    rw [h1] at h; rw [Cursor.readU8_app h1]; dsimp only at h ⊢
    split at h
    · rename_i hm3; simp only [hm3, ↓reduceIte]
      injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    · rename_i hm3; simp only [hm3]
      split at h
      · rename_i hrm4; simp only [hrm4, ↓reduceIte]
        cases h2 : c1.readU8 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨sib, c2⟩
          rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
          split at h
          · rename_i h05; simp only [h05, ↓reduceIte]
            cases h3 : c2.readS32As64 with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨disp, c3⟩
              rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
              injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
          · rename_i h05; simp only [h05]
            split at h
            · rename_i hm0; simp only [hm0, ↓reduceIte]
              injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
            · rename_i hm0; simp only [hm0]
              split at h
              · rename_i hm1; simp only [hm1, ↓reduceIte]
                cases h3 : c2.readS8As64 with
                | none => rw [h3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨disp, c3⟩
                  rw [h3] at h; rw [Cursor.readS8As64_app h3]; dsimp only at h ⊢
                  injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
              · rename_i hm1; simp only [hm1]
                cases h3 : c2.readS32As64 with
                | none => rw [h3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨disp, c3⟩
                  rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
                  injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
      · rename_i hrm4; simp only [hrm4]
        split at h
        · rename_i hrip; simp only [hrip, ↓reduceIte]
          cases h2 : c1.readS32As64 with
          | none => rw [h2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨disp, c2⟩
            rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        · rename_i hrip; simp only [hrip]
          split at h
          · rename_i hm0; simp only [hm0, ↓reduceIte]
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
          · rename_i hm0; simp only [hm0]
            split at h
            · rename_i hm1; simp only [hm1, ↓reduceIte]
              cases h2 : c1.readS8As64 with
              | none => rw [h2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨disp, c2⟩
                rw [h2] at h; rw [Cursor.readS8As64_app h2]; dsimp only at h ⊢
                injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
            · rename_i hm1; simp only [hm1]
              cases h2 : c1.readS32As64 with
              | none => rw [h2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨disp, c2⟩
                rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
                injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl

private theorem decodeXmmRegRm_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {mk : XmmReg → XmmRm → Instr} {res : Instr × Nat}
    (h : decodeXmmRegRm pfx c mk = some res) :
    decodeXmmRegRm pfx (c.app rest) mk = some res := by
  unfold decodeXmmRegRm at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases hm : decodeModRM pfx c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m, c1⟩
    rw [hm] at h; rw [decodeModRM_app hm]; exact h

private theorem decodePacked66_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SsePackedIntOp} {res : Instr × Nat}
    (h : decodePacked66 pfx c op = some res) :
    decodePacked66 pfx (c.app rest) op = some res := by
  unfold decodePacked66 at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; exact decodeXmmRegRm_app h
  · cases h

private theorem decodeScalarFpBin_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SseFpBinOp} {res : Instr × Nat}
    (h : decodeScalarFpBin pfx c op = some res) :
    decodeScalarFpBin pfx (c.app rest) op = some res := by
  unfold decodeScalarFpBin at h ⊢
  split at h <;> first | exact decodeXmmRegRm_app h | cases h

private theorem decodeXmmRegRmExt_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {mk : XmmReg → XmmRm → Instr} {res : Instr × Nat}
    (h : decodeXmmRegRmExt pfx c mk = some res) :
    decodeXmmRegRmExt pfx (c.app rest) mk = some res := by
  unfold decodeXmmRegRmExt at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases hm : decodeModRM pfx c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m, c1⟩
    rw [hm] at h; rw [decodeModRM_app hm]; exact h

private theorem decodeXmmRegRmImm_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {mk : XmmReg → XmmRm → BitVec 8 → Instr} {res : Instr × Nat}
    (h : decodeXmmRegRmImm pfx c mk = some res) :
    decodeXmmRegRmImm pfx (c.app rest) mk = some res := by
  unfold decodeXmmRegRmImm at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases hm : decodeModRM pfx c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m, c1⟩
    rw [hm] at h; rw [decodeModRM_app hm]; dsimp only at h ⊢
    cases hu : c1.readU8 with
    | none => rw [hu] at h; cases h
    | some p2 =>
      rcases p2 with ⟨imm, c2⟩
      rw [hu] at h; rw [Cursor.readU8_app hu]; exact h

private theorem decodePackedExt66_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SsePackedIntExtOp} {res : Instr × Nat}
    (h : decodePackedExt66 pfx c op = some res) :
    decodePackedExt66 pfx (c.app rest) op = some res := by
  unfold decodePackedExt66 at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; exact decodeXmmRegRmExt_app h
  · cases h

private theorem decodePackedFp0F_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SsePackedFpOp} {res : Instr × Nat}
    (h : decodePackedFp0F pfx c op = some res) :
    decodePackedFp0F pfx (c.app rest) op = some res := by
  unfold decodePackedFp0F at h ⊢
  split at h <;> first | exact decodeXmmRegRmExt_app h | cases h

private theorem decodeVexUnary_app {vpfx : Prefixes} {vex : VexPrefix} {c : Cursor}
    {rest : List (BitVec 8)} {mk : XmmReg → XmmRm → Instr} {res : Instr × Nat}
    (h : decodeVexUnary vpfx vex c mk = some res) :
    decodeVexUnary vpfx vex (c.app rest) mk = some res := by
  unfold decodeVexUnary at h ⊢
  split at h
  · cases h
  · rename_i hc; simp only [hc]
    simp only [bind, Option.bind, pure] at h ⊢
    cases hm : decodeModRM vpfx c with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨m, c1⟩
      rw [hm] at h; rw [decodeModRM_app hm]; exact h

private theorem decodeVexRvm_app {vpfx : Prefixes} {vex : VexPrefix} {c : Cursor}
    {rest : List (BitVec 8)} {mk : XmmReg → XmmReg → XmmRm → Instr} {res : Instr × Nat}
    (h : decodeVexRvm vpfx vex c mk = some res) :
    decodeVexRvm vpfx vex (c.app rest) mk = some res := by
  unfold decodeVexRvm at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases hm : decodeModRM vpfx c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m, c1⟩
    rw [hm] at h; rw [decodeModRM_app hm]; exact h

private theorem decodeVexRvmi_app {vpfx : Prefixes} {vex : VexPrefix} {c : Cursor}
    {rest : List (BitVec 8)} {mk : XmmReg → XmmReg → XmmRm → BitVec 8 → Instr} {res : Instr × Nat}
    (h : decodeVexRvmi vpfx vex c mk = some res) :
    decodeVexRvmi vpfx vex (c.app rest) mk = some res := by
  unfold decodeVexRvmi at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases hm : decodeModRM vpfx c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m, c1⟩
    rw [hm] at h; rw [decodeModRM_app hm]; dsimp only at h ⊢
    cases hu : c1.readU8 with
    | none => rw [hu] at h; cases h
    | some p2 =>
      rcases p2 with ⟨imm, c2⟩
      rw [hu] at h; rw [Cursor.readU8_app hu]; exact h

private theorem decodeVexRmi_app {vpfx : Prefixes} {vex : VexPrefix} {c : Cursor}
    {rest : List (BitVec 8)} {mk : XmmReg → XmmRm → BitVec 8 → Instr} {res : Instr × Nat}
    (h : decodeVexRmi vpfx vex c mk = some res) :
    decodeVexRmi vpfx vex (c.app rest) mk = some res := by
  unfold decodeVexRmi at h ⊢
  split at h
  · cases h
  · rename_i hc; simp only [hc]
    simp only [bind, Option.bind, pure] at h ⊢
    cases hm : decodeModRM vpfx c with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨m, c1⟩
      rw [hm] at h; rw [decodeModRM_app hm]; dsimp only at h ⊢
      cases hu : c1.readU8 with
      | none => rw [hu] at h; cases h
      | some p2 =>
        rcases p2 with ⟨imm, c2⟩
        rw [hu] at h; rw [Cursor.readU8_app hu]; exact h

private theorem decodeVexFpArith0F_app {vpfx : Prefixes} {vex : VexPrefix} {op : SsePackedFpOp}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexFpArith0F vpfx vex op c = some res) :
    decodeVexFpArith0F vpfx vex op (c.app rest) = some res := by
  unfold decodeVexFpArith0F at h ⊢
  split at h <;> exact decodeVexRvm_app h

private theorem bind_cursor_step {α β : Type} {f : Cursor → Option (α × Cursor)}
    {g : α × Cursor → Option β} {c : Cursor} {rest : List (BitVec 8)} {y : β}
    (hf : ∀ {c a c'}, f c = some (a, c') → f (c.app rest) = some (a, c'.app rest))
    (h : (f c >>= g) = some y)
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (f (c.app rest) >>= g) = some y := by
  simp only [bind, Option.bind] at h ⊢
  cases hfc : f c with
  | none => rw [hfc] at h; cases h
  | some p =>
    rcases p with ⟨a, c'⟩
    rw [hfc] at h
    rw [hf hfc]
    exact hg a c' h

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem bind_const_step {α β : Type} {o : Option α} {g g' : α → Option β} {y : β}
    (h : (o >>= g) = some y) (hg : ∀ a, g a = some y → g' a = some y) :
    (o >>= g') = some y := by
  cases o with
  | none => cases h
  | some a => exact hg a h

private theorem bind_none_elim {α β : Type} {g : α → Option β} {y : β}
    (h : ((none : Option α) >>= g) = some y) : False := nomatch h

private theorem ite_app {α : Type} {P : Prop} [Decidable P] {t e t' e' : Option α} {y : α}
    (h : (if P then t else e) = some y)
    (ht : P → t = some y → t' = some y)
    (he : ¬ P → e = some y → e' = some y) :
    (if P then t' else e') = some y := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h ⊢; exact ht hp h
  · simp only [hp, ↓reduceIte] at h ⊢; exact he hp h

local macro "close_decode_step" h:ident : tactic =>
  `(tactic| first
    | (with_reducible apply ite_app $h; all_goals (clear $h; intro _ $h))
    | (with_reducible exact $h)
    | rfl
    | (exact Option.noConfusion $h)
    | (exact False.elim (bind_none_elim $h))
    | (with_reducible exact decodeXmmRegRm_app $h)
    | (with_reducible exact decodePacked66_app $h)
    | (with_reducible exact decodeScalarFpBin_app $h)
    | (with_reducible exact decodeXmmRegRmExt_app $h)
    | (with_reducible exact decodeXmmRegRmImm_app $h)
    | (with_reducible exact decodePackedExt66_app $h)
    | (with_reducible exact decodePackedFp0F_app $h)
    | (with_reducible exact decodeVexUnary_app $h)
    | (with_reducible exact decodeVexRvm_app $h)
    | (with_reducible exact decodeVexRvmi_app $h)
    | (with_reducible exact decodeVexRmi_app $h)
    | (with_reducible exact decodeVexFpArith0F_app $h)
    | (with_reducible apply bind_cursor_step (f := decodeModRM _) (fun h' => decodeModRM_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readGpImm _) (fun h' => Cursor.readGpImm_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readS32As64) (fun h' => Cursor.readS32As64_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readS8As64) (fun h' => Cursor.readS8As64_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readU16) (fun h' => Cursor.readU16_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readU32) (fun h' => Cursor.readU32_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readU64) (fun h' => Cursor.readU64_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readS16As64) (fun h' => Cursor.readS16As64_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_const_step (o := ShiftOp.ofBits3? _) $h; clear $h; intro _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_const_step $h; clear $h; intro _ $h; dsimp only at $h ⊢))

local macro "close_decode_app" h:ident : tactic =>
  `(tactic| repeat (any_goals close_decode_step $h))

private theorem decodeSse0F_app {pfx : Prefixes} {op2 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0F pfx op2 c = some res) :
    decodeSse0F pfx op2 (c.app rest) = some res := by
  unfold decodeSse0F at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  generalize op2.toNat = opNat at h ⊢
  generalize pfx.ssePfx = sp at h ⊢
  split at h <;> first
    | cases h
    | (close_decode_app h; all_goals (cases sp <;> (try dsimp only at *; first | cases h | close_decode_app h)))
  all_goals
    (split at h <;> first
      | exact Option.noConfusion h
      | exact False.elim (bind_none_elim h)
      | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)
      | (split <;> first | contradiction | omega | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)))

private theorem decodeSse0FExt_app {pfx : Prefixes} {op2 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0FExt pfx op2 c = some res) :
    decodeSse0FExt pfx op2 (c.app rest) = some res := by
  unfold decodeSse0FExt at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  generalize op2.toNat = opNat at h ⊢
  generalize pfx.ssePfx = sp at h ⊢
  split at h <;> first
    | cases h
    | (close_decode_app h; all_goals (cases sp <;> (try dsimp only at *; first | cases h | close_decode_app h)))
  all_goals
    (split at h <;> first
      | exact Option.noConfusion h
      | exact False.elim (bind_none_elim h)
      | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)
      | (split <;> first | contradiction | omega | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)))

private theorem decodeSse0F_none_of_decodeSse0FExt_some {pfx : Prefixes} {op2 : BitVec 8}
    {c c2 : Cursor} {res : Instr × Nat}
    (h : decodeSse0FExt pfx op2 c = some res) :
    decodeSse0F pfx op2 c2 = none := by
  unfold decodeSse0FExt at h
  unfold decodeSse0F
  dsimp only at h ⊢
  by_cases hlock : pfx.hasLock = true
  · simp [hlock] at h
  · simp only [hlock, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize op2.toNat = opNat at h ⊢
    split at h
    all_goals first
      | exact Option.noConfusion h
      | rfl
      | (unfold decodePackedFp0F at h; cases hsp : pfx.ssePfx <;> simp [hsp, decodeScalarFpBin] at h ⊢)
      | (cases hsp : pfx.ssePfx <;> simp [hsp] at h ⊢)

private theorem decodeSse0FAll_app {pfx : Prefixes} {op2 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0FAll pfx op2 c = some res) :
    decodeSse0FAll pfx op2 (c.app rest) = some res := by
  unfold decodeSse0FAll at h ⊢
  cases hbase : decodeSse0F pfx op2 c with
  | some r =>
    rw [hbase] at h; rw [decodeSse0F_app hbase]; exact h
  | none =>
    rw [hbase] at h
    rw [decodeSse0F_none_of_decodeSse0FExt_some h]
    exact decodeSse0FExt_app h

private theorem decodeSse0F38_app {pfx : Prefixes} {op3 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0F38 pfx op3 c = some res) :
    decodeSse0F38 pfx op3 (c.app rest) = some res := by
  unfold decodeSse0F38 at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  generalize op3.toNat = opNat at h ⊢
  split at h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · close_decode_app h
  · with_reducible apply ite_app h
    · intro _ h'; cases h'
    clear h; intro _ h
    split at h <;> first
      | exact Option.noConfusion h
      | (close_decode_app h; all_goals (try (split at h <;> first | exact Option.noConfusion h | (close_decode_app h; done))))

private theorem decodeSse0F3A_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0F3A pfx c = some res) :
    decodeSse0F3A pfx (c.app rest) = some res := by
  unfold decodeSse0F3A at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op3 c1 h
  dsimp only at h ⊢
  generalize op3.toNat = opNat at h ⊢
  split at h <;> first
    | exact h
    | exact Option.noConfusion h
    | (split at h <;> first
        | exact Option.noConfusion h
        | (close_decode_app h; done))

private theorem decode0F38_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode0F38 pfx c = some res) :
    decode0F38 pfx (c.app rest) = some res := by
  unfold decode0F38 at h ⊢
  dsimp only at h ⊢
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op3 c1 h
  dsimp only at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | exact decodeSse0F38_app h
    | (close_decode_app h; all_goals first
        | exact decodeSse0F38_app h
        | (split at h <;> first | exact Option.noConfusion h | (close_decode_app h; done)))

private theorem decodeVex3_app {c c' : Cursor} {rest : List (BitVec 8)} {vex : VexPrefix}
    (h : decodeVex3 c = some (vex, c')) :
    decodeVex3 (c.app rest) = some (vex, c'.app rest) := by
  unfold decodeVex3 at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases h1 : c.readU8 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨b1, c1⟩
    rw [h1] at h; rw [Cursor.readU8_app h1]; dsimp only at h ⊢
    cases h2 : c1.readU8 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨b2, c2⟩
      rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
      injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl

private theorem decodeVex2_app {c c' : Cursor} {rest : List (BitVec 8)} {vex : VexPrefix}
    (h : decodeVex2 c = some (vex, c')) :
    decodeVex2 (c.app rest) = some (vex, c'.app rest) := by
  unfold decodeVex2 at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases h1 : c.readU8 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨b1, c1⟩
    rw [h1] at h; rw [Cursor.readU8_app h1]; dsimp only at h ⊢
    injection h with hp; injection hp with hv hc; subst hv; subst hc; rfl

private theorem decodeVexMap0F_app {vpfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexMap0F vpfx vex op c = some res) :
    decodeVexMap0F vpfx vex op (c.app rest) = some res := by
  unfold decodeVexMap0F at h ⊢
  dsimp only at h ⊢
  generalize op.toNat = opNat at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | (close_decode_app h;
       all_goals (try (split at h <;> first
         | exact Option.noConfusion h
         | exact False.elim (bind_none_elim h)
         | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h;
            all_goals (try (split at h <;> first
              | exact Option.noConfusion h
              | exact False.elim (bind_none_elim h)
              | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)))))))

private theorem decodeVexMap0F38_app {vpfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexMap0F38 vpfx vex op c = some res) :
    decodeVexMap0F38 vpfx vex op (c.app rest) = some res := by
  unfold decodeVexMap0F38 at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  generalize op.toNat = opNat at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | (close_decode_app h;
       all_goals (try (split at h <;> first
         | exact Option.noConfusion h
         | (close_decode_app h; done))))

private theorem decodeVexMap0F3A_app {vpfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexMap0F3A vpfx vex op c = some res) :
    decodeVexMap0F3A vpfx vex op (c.app rest) = some res := by
  unfold decodeVexMap0F3A at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  generalize op.toNat = opNat at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | (close_decode_app h; done)

private theorem decodeVexVectorInstr_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexVectorInstr pfx vex op c = some res) :
    decodeVexVectorInstr pfx vex op (c.app rest) = some res := by
  unfold decodeVexVectorInstr at h ⊢
  dsimp only at h ⊢
  split at h
  · exact decodeVexMap0F_app h
  · exact decodeVexMap0F38_app h
  · exact decodeVexMap0F3A_app h
  · cases h

private theorem decodeVexOpmaskInstr_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexOpmaskInstr pfx vex op c = some res) :
    decodeVexOpmaskInstr pfx vex op (c.app rest) = some res := by
  unfold decodeVexOpmaskInstr at h ⊢
  dsimp only at h ⊢
  split at h
  all_goals first
    | exact Option.noConfusion h
    | (close_decode_app h;
       all_goals (
         simp only [bind, Option.bind, pure] at h ⊢;
         first
         | (cases hsz : decodeOpmaskSize vex.pp vex.w <;> rw [hsz] at h <;> first
             | cases h
             | (dsimp only at h ⊢;
                cases hm : decodeModRM (vex.toModRmPrefixes pfx) c with
                | none => rw [hm] at h; cases h
                | some p => rcases p with ⟨m, c1⟩; rw [hm] at h; rw [decodeModRM_app hm]; exact h))
         | (cases hsz : decodeOpmaskGprSize vex.pp vex.w <;> rw [hsz] at h <;> first
             | cases h
             | (dsimp only at h ⊢;
                cases hm : decodeModRM (vex.toModRmPrefixes pfx) c with
                | none => rw [hm] at h; cases h
                | some p => rcases p with ⟨m, c1⟩; rw [hm] at h; rw [decodeModRM_app hm]; exact h))))

private theorem decodeVexOpmaskInstr_none_of_decodeVexVectorInstr_some
    {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8} {c c2 : Cursor} {res : Instr × Nat}
    (h : decodeVexVectorInstr pfx vex op c = some res) :
    decodeVexOpmaskInstr pfx vex op c2 = none := by
  unfold decodeVexVectorInstr at h
  unfold decodeVexOpmaskInstr
  dsimp only at h ⊢
  split at h
  · rename_i hm
    unfold decodeVexMap0F at h
    dsimp only at h
    rw [hm]
    generalize op.toNat = opNat at h ⊢
    split at h <;> first | cases h | rfl
  · rename_i hm
    rw [hm]; rfl
  · rename_i hm
    unfold decodeVexMap0F3A at h
    dsimp only at h
    rw [hm]
    by_cases hpp : (vex.pp.toNat != 1) = true
    · simp [hpp] at h
    · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at h
      generalize op.toNat = opNat at h ⊢
      split at h <;> first | cases h | rfl
  · cases h

private theorem decodeVexOpmaskOrVector_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : (match decodeVexOpmaskInstr pfx vex op c with
          | some r => some r
          | none   => decodeVexVectorInstr pfx vex op c) = some res) :
    (match decodeVexOpmaskInstr pfx vex op (c.app rest) with
     | some r => some r
     | none   => decodeVexVectorInstr pfx vex op (c.app rest)) = some res := by
  cases ho : decodeVexOpmaskInstr pfx vex op c with
  | some r =>
    rw [ho] at h
    rw [decodeVexOpmaskInstr_app ho]
    exact h
  | none =>
    rw [ho] at h
    rw [decodeVexOpmaskInstr_none_of_decodeVexVectorInstr_some h]
    exact decodeVexVectorInstr_app h

private theorem decodeVex3Instr_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVex3Instr pfx c = some res) :
    decodeVex3Instr pfx (c.app rest) = some res := by
  unfold decodeVex3Instr at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeVex3) (fun h' => decodeVex3_app h') h
  clear h; intro vex c1 h
  dsimp only at h ⊢
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op c2 h
  dsimp only at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | exact decodeVexOpmaskOrVector_app h
    | (close_decode_app h; all_goals (try (split at h <;> first | exact Option.noConfusion h | (close_decode_app h; done))))

private theorem decodeVex2Instr_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVex2Instr pfx c = some res) :
    decodeVex2Instr pfx (c.app rest) = some res := by
  unfold decodeVex2Instr at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeVex2) (fun h' => decodeVex2_app h') h
  clear h; intro vex c1 h
  dsimp only at h ⊢
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op c2 h
  dsimp only at h ⊢
  exact decodeVexOpmaskOrVector_app h

private theorem decodeEvexPrefix_app {c c' : Cursor} {rest : List (BitVec 8)} {e : EvexPrefix}
    (h : decodeEvexPrefix c = some (e, c')) :
    decodeEvexPrefix (c.app rest) = some (e, c'.app rest) := by
  unfold decodeEvexPrefix at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases h1 : c.readU8 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨b0, c1⟩
    rw [h1] at h; rw [Cursor.readU8_app h1]; dsimp only at h ⊢
    cases h2 : c1.readU8 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨b1, c2⟩
      rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
      cases h3 : c2.readU8 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨b2, c3⟩
        rw [h3] at h; rw [Cursor.readU8_app h3]; dsimp only at h ⊢
        split at h
        · cases h
        · rename_i hc; simp only [hc]
          injection h with hp; injection hp with he hc3; subst he; subst hc3; rfl

private theorem decodeEvexModRM_app {pfx : Prefixes} {disp8Scale : Nat}
    {c c' : Cursor} {rest : List (BitVec 8)} {m : DecodedModRM}
    (h : decodeEvexModRM pfx disp8Scale c = some (m, c')) :
    decodeEvexModRM pfx disp8Scale (c.app rest) = some (m, c'.app rest) := by
  unfold decodeEvexModRM at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  cases h1 : c.readU8 with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨modrm, c1⟩
    rw [h1] at h; rw [Cursor.readU8_app h1]; dsimp only at h ⊢
    split at h
    · rename_i hm3; simp only [hm3, ↓reduceIte]
      injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    · rename_i hm3; simp only [hm3]
      split at h
      · rename_i hrm4; simp only [hrm4, ↓reduceIte]
        cases h2 : c1.readU8 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨sib, c2⟩
          rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
          split at h
          · rename_i h05; simp only [h05, ↓reduceIte]
            cases h3 : c2.readS32As64 with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨disp, c3⟩
              rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
              injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
          · rename_i h05; simp only [h05]
            split at h
            · rename_i hm0; simp only [hm0, ↓reduceIte]
              injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
            · rename_i hm0; simp only [hm0]
              split at h
              · rename_i hm1; simp only [hm1, ↓reduceIte]
                cases h3 : c2.readS8As64 with
                | none => rw [h3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨disp, c3⟩
                  rw [h3] at h; rw [Cursor.readS8As64_app h3]; dsimp only at h ⊢
                  injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
              · rename_i hm1; simp only [hm1]
                cases h3 : c2.readS32As64 with
                | none => rw [h3] at h; cases h
                | some p3 =>
                  rcases p3 with ⟨disp, c3⟩
                  rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
                  injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
      · rename_i hrm4; simp only [hrm4]
        split at h
        · rename_i hrip; simp only [hrip, ↓reduceIte]
          cases h2 : c1.readS32As64 with
          | none => rw [h2] at h; cases h
          | some p2 =>
            rcases p2 with ⟨disp, c2⟩
            rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        · rename_i hrip; simp only [hrip]
          split at h
          · rename_i hm0; simp only [hm0, ↓reduceIte]
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
          · rename_i hm0; simp only [hm0]
            split at h
            · rename_i hm1; simp only [hm1, ↓reduceIte]
              cases h2 : c1.readS8As64 with
              | none => rw [h2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨disp, c2⟩
                rw [h2] at h; rw [Cursor.readS8As64_app h2]; dsimp only at h ⊢
                injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
            · rename_i hm1; simp only [hm1]
              cases h2 : c1.readS32As64 with
              | none => rw [h2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨disp, c2⟩
                rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
                injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl

private theorem decodeEvexRm_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {c c' : Cursor} {rest : List (BitVec 8)} {m : DecodedModRM}
    (h : decodeEvexRm pfx e t c = some (m, c')) :
    decodeEvexRm pfx e t (c.app rest) = some (m, c'.app rest) := by
  unfold decodeEvexRm at h ⊢
  simp only [bind, Option.bind, pure] at h ⊢
  split at h
  · cases h
  · rename_i hc1; simp only [hc1]
    cases hm : decodeEvexModRM (e.toModRmPrefixes pfx) (t.disp8Scale e.width e.bcst) c with
    | none => rw [hm] at h; cases h
    | some p =>
      rcases p with ⟨m0, c1⟩
      rw [hm] at h; rw [decodeEvexModRM_app hm]; dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hc2; simp only [hc2]
        injection h with hp; injection hp with hm0 hc1; subst hm0; subst hc1; rfl

private theorem decodeEvexBin_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBin pfx e t op c = some res) :
    decodeEvexBin pfx e t op (c.app rest) = some res := by
  unfold decodeEvexBin at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  intro _ _ h'; exact h'

private theorem decodeEvexBinNoMask_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBinNoMask pfx e t op c = some res) :
    decodeEvexBinNoMask pfx e t op (c.app rest) = some res := by
  unfold decodeEvexBinNoMask at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  intro _ _ h'; exact h'

private theorem decodeEvexBinImm_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinImmOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBinImm pfx e t op c = some res) :
    decodeEvexBinImm pfx e t op (c.app rest) = some res := by
  unfold decodeEvexBinImm at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  clear h; intro _ c1 h
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  intro _ _ h'; exact h'

private theorem decodeEvexTernary_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexTernaryOp} {hasImm : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexTernary pfx e t op hasImm c = some res) :
    decodeEvexTernary pfx e t op hasImm (c.app rest) = some res := by
  unfold decodeEvexTernary at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  clear h; intro _ c1 h
  cases hasImm
  · exact h
  · dsimp only at h ⊢
    apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
    intro _ _ h'; exact h'

private theorem decodeEvexUnary_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexUnaryOp} {hasImm : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexUnary pfx e t op hasImm c = some res) :
    decodeEvexUnary pfx e t op hasImm (c.app rest) = some res := by
  unfold decodeEvexUnary at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  clear h; intro _ c1 h
  cases hasImm
  · exact h
  · dsimp only at h ⊢
    apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
    intro _ _ h'; exact h'

private theorem decodeEvexCmp_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {mkKind : BitVec 8 → EvexCmpKind} {hasImm : Bool} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexCmp pfx e t mkKind hasImm c = some res) :
    decodeEvexCmp pfx e t mkKind hasImm (c.app rest) = some res := by
  unfold decodeEvexCmp at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e t) (fun h' => decodeEvexRm_app h') h
  clear h; intro _ c1 h
  cases hasImm
  · exact h
  · dsimp only at h ⊢
    apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
    intro _ _ h'; exact h'

private theorem decodeEvexMove_app {pfx : Prefixes} {e : EvexPrefix} {kind : EvexMoveKind}
    {isStoreOp : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexMove pfx e kind isStoreOp c = some res) :
    decodeEvexMove pfx e kind isStoreOp (c.app rest) = some res := by
  unfold decodeEvexMove at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexRm pfx e .fullMem) (fun h' => decodeEvexRm_app h') h
  intro _ _ h'; exact h'

local macro "close_evex_step" h:ident : tactic =>
  `(tactic| first
    | (with_reducible apply ite_app $h; all_goals (clear $h; intro _ $h))
    | (with_reducible exact $h)
    | rfl
    | (exact Option.noConfusion $h)
    | (with_reducible exact decodeEvexBin_app $h)
    | (with_reducible exact decodeEvexBinNoMask_app $h)
    | (with_reducible exact decodeEvexBinImm_app $h)
    | (with_reducible exact decodeEvexTernary_app $h)
    | (with_reducible exact decodeEvexUnary_app $h)
    | (with_reducible exact decodeEvexCmp_app $h)
    | (with_reducible exact decodeEvexMove_app $h)
    | (with_reducible apply bind_cursor_step (f := decodeEvexRm _ _ _) (fun h' => decodeEvexRm_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := decodeEvexModRM _ _) (fun h' => decodeEvexModRM_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢)
    | (with_reducible apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') $h; clear $h; intro _ _ $h; dsimp only at $h ⊢))

local macro "close_evex_app" h:ident : tactic =>
  `(tactic| repeat (any_goals close_evex_step $h))

private theorem bind_peek_u8_step {β : Type}
    {g g' : BitVec 8 × Cursor → Option β} {c : Cursor} {rest : List (BitVec 8)} {y : β}
    (h : (c.readU8 >>= g) = some y)
    (hg : ∀ b c0, g (b, c0) = some y → g' (b, c0.app rest) = some y) :
    ((c.app rest).readU8 >>= g') = some y := by
  simp only [bind, Option.bind] at h ⊢
  cases hr : c.readU8 with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨b, c0⟩
    rw [hr] at h; rw [Cursor.readU8_app hr]; exact hg b c0 h

private theorem decodeEvexShiftImm_app {pfx : Prefixes} {e : EvexPrefix} {opByte : Nat}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexShiftImm pfx e opByte c = some res) :
    decodeEvexShiftImm pfx e opByte (c.app rest) = some res := by
  unfold decodeEvexShiftImm at h ⊢
  dsimp only at h ⊢
  apply bind_peek_u8_step h
  clear h; intro modrm _ h
  dsimp only at h ⊢
  split at h <;> first | exact Option.noConfusion h | (close_evex_app h; done)

private theorem decodeEvex0F_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F pfx e op c = some res) :
    decodeEvex0F pfx e op (c.app rest) = some res := by
  unfold decodeEvex0F at h ⊢
  dsimp only at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | exact decodeEvexShiftImm_app h
    | (close_evex_app h; done)

private theorem decodeEvex0F38_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F38 pfx e op c = some res) :
    decodeEvex0F38 pfx e op (c.app rest) = some res := by
  unfold decodeEvex0F38 at h ⊢
  dsimp only at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | (close_evex_app h; all_goals (try (split at h <;> first | exact Option.noConfusion h | (close_evex_app h; done))))

private theorem decodeEvex0F3A_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F3A pfx e op c = some res) :
    decodeEvex0F3A pfx e op (c.app rest) = some res := by
  unfold decodeEvex0F3A at h ⊢
  dsimp only at h ⊢
  split at h <;> first
    | exact Option.noConfusion h
    | (close_evex_app h; done)

private theorem decodeEvexInstr_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexInstr pfx c = some res) :
    decodeEvexInstr pfx (c.app rest) = some res := by
  unfold decodeEvexInstr at h ⊢
  dsimp only at h ⊢
  with_reducible apply ite_app h
  · intro _ h'; cases h'
  clear h; intro _ h
  apply bind_cursor_step (f := decodeEvexPrefix) (fun h' => decodeEvexPrefix_app h') h
  clear h; intro e c1 h
  dsimp only at h ⊢
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op c2 h
  dsimp only at h ⊢
  split at h
  · exact decodeEvex0F_app h
  · exact decodeEvex0F38_app h
  · exact decodeEvex0F3A_app h
  · cases h

private theorem decode0F_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode0F pfx c = some res) :
    decode0F pfx (c.app rest) = some res := by
  unfold decode0F at h ⊢
  dsimp only at h ⊢
  apply bind_cursor_step (f := Cursor.readU8) (fun h' => Cursor.readU8_app h') h
  clear h; intro op2 c1 h
  dsimp only at h ⊢
  close_decode_app h
  all_goals
    (first
      | exact decode0F38_app h
      | exact decodeSse0F3A_app h
      | exact decodeSse0FAll_app h
      | (split at h <;> first
          | exact Option.noConfusion h
          | exact False.elim (bind_none_elim h)
          | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)
          | (split <;> first | contradiction | omega | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done))))

private theorem decode1Byte_app {pfx : Prefixes} {op : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode1Byte pfx op c = some res) :
    decode1Byte pfx op (c.app rest) = some res := by
  unfold decode1Byte at h ⊢
  dsimp only at h ⊢
  repeat (with_reducible apply ite_app h; rotate_left 1; clear h; intro _ h)
  all_goals (try (clear h; intro _ h))
  all_goals (close_decode_app h)
  all_goals
    (first
      | exact decode0F_app h
      | exact decodeVex3Instr_app h
      | exact decodeVex2Instr_app h
      | exact decodeEvexInstr_app h
      | (split at h <;> first
          | exact Option.noConfusion h
          | exact False.elim (bind_none_elim h)
          | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)
          | (split <;> first
              | contradiction | omega
              | ((try simp only [opt_bind_some] at h ⊢); close_decode_app h; done)
              | (cases hso : ShiftOp.ofBits3? _ <;> simp only [hso, opt_bind_some] at h ⊢ <;> first | exact False.elim (bind_none_elim h) | (close_decode_app h; done))
              | (rename_i h2; first
                  | (have h1' := Cursor.readU32_app (rest := rest) ‹c.readU32 = some _›; rw [h1'] at h2; cases h2; try exact h)
                  | (have h1' := Cursor.readU64_app (rest := rest) ‹c.readU64 = some _›; rw [h1'] at h2; cases h2; try exact h)))))

/-- `X86.decode` is invariant under appending arbitrary trailing bytes. -/
theorem decode_append {bs rest : List (BitVec 8)} {inst : Instr} {len : Nat}
    (h : X86.decode bs = some (inst, len)) :
    X86.decode (bs ++ rest) = some (inst, len) := by
  unfold X86.decode at h ⊢
  simp only [bind, Option.bind] at h ⊢
  rcases hp : parsePrefixes (Cursor.init bs) with ⟨pfx, c1⟩
  rw [hp] at h
  dsimp only at h
  cases hu : c1.readU8 with
  | none => rw [hu] at h; cases h
  | some p2 =>
    rcases p2 with ⟨op, c2⟩
    rw [hu] at h
    have hne : c1.rem ≠ [] := by
      intro hnil
      unfold Cursor.readU8 at hu
      split at hu
      · rw [hnil] at hu; cases hu
      · cases hu
    have hpApp : parsePrefixes (Cursor.init (bs ++ rest)) = (pfx, c1.app rest) :=
      parsePrefixesAux_app maxInstrLen {} (Cursor.init bs) rest pfx c1 hp hne
    rw [hpApp]
    dsimp only
    rw [Cursor.readU8_app hu]
    exact decode1Byte_app h

/-! ## 2. Executable-Memory Prefix & `fetchInst` Bridge -/

/-- If `[rip, rip + bs.length)` (`bs.length ≤ n`) is mapped executable with contents `bs`, then
    `readExecBytes mem rip n = bs ++ rest` for some trailing list `rest`. -/
theorem readExecBytes_eq_append {VmExt : Type} {mem : AsmCore.Mem VmExt}
    {rip : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length ≤ n)
    (hbytes : ∀ (i : Nat) (hi : i < bs.length),
      (mem.perm (rip + BitVec.ofNat 64 i)).x = true ∧
      mem.read8 (rip + BitVec.ofNat 64 i) = bs[i]'hi) :
    ∃ rest : List (BitVec 8), readExecBytes mem rip n = bs ++ rest := by
  induction bs generalizing rip n with
  | nil => exact ⟨readExecBytes mem rip n, rfl⟩
  | cons b tl ih =>
    cases n with
    | zero => simp at hlen
    | succ n' =>
      have h0 := hbytes 0 (Nat.zero_lt_succ _)
      have hx0 : (mem.perm rip).x = true := by simpa using h0.1
      have hr0 : mem.read8 rip = b := by simpa using h0.2
      have htl : ∀ (i : Nat) (hi : i < tl.length),
          (mem.perm (rip + 1#64 + BitVec.ofNat 64 i)).x = true ∧
          mem.read8 (rip + 1#64 + BitVec.ofNat 64 i) = tl[i]'hi := by
        intro i hi
        have hadd : rip + 1#64 + BitVec.ofNat 64 i = rip + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1
          change BitVec.ofNat 64 1 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1)
          rw [← BitVec.ofNat_add, Nat.add_comm]
        rw [hadd]
        exact hbytes (i + 1) (Nat.succ_lt_succ hi)
      obtain ⟨rest, hrest⟩ := ih (rip := rip + 1#64) (n := n') (by simp at hlen; omega) htl
      refine ⟨rest, ?_⟩
      simp only [readExecBytes, hx0, ↓reduceIte, hr0, hrest, List.cons_append]

/-- Contiguous `Perm.rx` bytes satisfy `mem.canExec rip len = true`. -/
theorem canExec_of_rx {mem : X86.Memory} {rip : BitVec 64} {n : Nat}
    (hbytes : ∀ (i : Nat), i < n →
      mem.perm (rip + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      mem.isLazyFree (rip + BitVec.ofNat 64 i) = false) :
    mem.canExec rip n = true := by
  unfold AsmCore.Mem.canExec
  have hallP : ∀ (k : Nat) (addr : BitVec 64),
      (∀ i < k, mem.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rx) →
      mem.allPerm (·.x) addr k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k' ih =>
      intro addr h
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true]
      refine ⟨?_, ih (addr + 1#64) fun i hi => ?_⟩
      · have h0 := h 0 (Nat.zero_lt_succ _); simp only [BitVec.add_zero] at h0; rw [h0]; rfl
      · have hadd : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1
          change BitVec.ofNat 64 1 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1)
          rw [← BitVec.ofNat_add, Nat.add_comm]
        rw [hadd]; exact h (i + 1) (Nat.succ_lt_succ hi)
  exact hallP n rip (fun i hi => (hbytes i hi).1)

/-- Any `1..15`-byte instruction `bs` loaded as `Perm.rx`, `!isLazyFree` at `rip` with
    `X86.decode bs = some (inst, bs.length)` fetches via `X86.fetchInst mem rip`. -/
theorem fetchInst_of_rx_bytes {mem : X86.Memory} {rip : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hbytes : ∀ (i : Nat) (hi : i < bs.length),
      mem.perm (rip + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      mem.isLazyFree (rip + BitVec.ofNat 64 i) = false ∧
      mem.read8 (rip + BitVec.ofNat 64 i) = bs[i]'hi) :
    X86.fetchInst mem rip = some (inst, bs.length) := by
  unfold X86.fetchInst
  obtain ⟨rest, hread⟩ := readExecBytes_eq_append hle15 fun i hi => by
    obtain ⟨hp, _, hr⟩ := hbytes i hi
    exact ⟨by rw [hp]; rfl, hr⟩
  dsimp only
  rw [hread, decode_append hdec]
  have hce : mem.canExec rip bs.length = true :=
    canExec_of_rx fun i hi => ⟨(hbytes i hi).1, (hbytes i hi).2.1⟩
  simp [hpos, hce]

end X86
