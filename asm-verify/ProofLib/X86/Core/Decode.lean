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
  by_cases hpos : c.pos + 1 ≤ maxInstrLen
  · rw [ite_eq_left hpos] at h ⊢
    cases hrem : c.rem with
    | nil => rw [hrem] at h; cases h
    | cons b0 tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hb hc; subst hb; subst hc; rfl
  · rw [ite_eq_right hpos] at h; cases h

private theorem Cursor.readU16_app {c c' : Cursor} {rest : List (BitVec 8)} {w : BitVec 16}
    (h : c.readU16 = some (w, c')) :
    (c.app rest).readU16 = some (w, c'.app rest) := by
  unfold Cursor.readU16 at h ⊢
  unfold Cursor.app
  by_cases hpos : c.pos + 2 ≤ maxInstrLen
  · rw [ite_eq_left hpos] at h ⊢
    cases hrem : c.rem with
    | nil => rw [hrem] at h; cases h
    | cons b0 r1 =>
      cases r1 with
      | nil => rw [hrem] at h; cases h
      | cons b1 tl =>
        rw [hrem] at h; simp only [List.cons_append]
        injection h with hp; injection hp with hw hc; subst hw; subst hc; rfl
  · rw [ite_eq_right hpos] at h; cases h

private theorem Cursor.readU32_app {c c' : Cursor} {rest : List (BitVec 8)} {d : BitVec 32}
    (h : c.readU32 = some (d, c')) :
    (c.app rest).readU32 = some (d, c'.app rest) := by
  unfold Cursor.readU32 at h ⊢
  unfold Cursor.app
  by_cases hpos : c.pos + 4 ≤ maxInstrLen
  · rw [ite_eq_left hpos] at h ⊢
    match hrem : c.rem with
    | b0 :: b1 :: b2 :: b3 :: tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hd hc; subst hd; subst hc; rfl
    | [] | [_] | [_, _] | [_, _, _] => rw [hrem] at h; cases h
  · rw [ite_eq_right hpos] at h; cases h

private theorem Cursor.readU64_app {c c' : Cursor} {rest : List (BitVec 8)} {q : BitVec 64}
    (h : c.readU64 = some (q, c')) :
    (c.app rest).readU64 = some (q, c'.app rest) := by
  unfold Cursor.readU64 at h ⊢
  unfold Cursor.app
  by_cases hpos : c.pos + 8 ≤ maxInstrLen
  · rw [ite_eq_left hpos] at h ⊢
    match hrem : c.rem with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl =>
      rw [hrem] at h; simp only [List.cons_append]
      injection h with hp; injection hp with hq hc; subst hq; subst hc; rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
      rw [hrem] at h; cases h
  · rw [ite_eq_right hpos] at h; cases h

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

private theorem ite_eq_rel {α β : Type} {P : Prop} [Decidable P] {t e : α} {t' e' : β}
    {v : α} {v' : β}
    (h : (if P then t else e) = v)
    (ht : P → t = v → t' = v')
    (he : ¬ P → e = v → e' = v') :
    (if P then t' else e') = v' := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h ⊢; exact ht hp h
  · rw [ite_eq_right hp] at h ⊢; exact he hp h

private theorem parsePrefixesAux_app (fuel : Nat) (pfx : Prefixes) (c : Cursor)
    (rest : List (BitVec 8)) (pfx' : Prefixes) (c' : Cursor)
    (h : parsePrefixesAux fuel pfx c = (pfx', c')) (hne : c'.rem ≠ []) :
    parsePrefixesAux fuel pfx (c.app rest) = (pfx', c'.app rest) := by
  induction fuel generalizing pfx c with
  | zero =>
    unfold parsePrefixesAux at h ⊢
    injection h with hp hc; subst hp; subst hc; rfl
  | succ fuel ih =>
    unfold parsePrefixesAux at h ⊢
    by_cases hpos : c.pos ≥ maxInstrLen
    · rw [ite_eq_left hpos] at h ⊢
      injection h with hp hc; subst hp; subst hc; rfl
    · rw [ite_eq_right hpos] at h ⊢
      dsimp only [Cursor.app]
      cases hrem : c.rem with
      | nil =>
        rw [hrem] at h
        injection h with _ hc
        rw [← hc, hrem] at hne
        exact absurd rfl hne
      | cons b tl =>
        rw [hrem] at h
        simp only [List.cons_append]
        have hcStep : ({ rem := tl ++ rest, pos := c.pos + 1 } : Cursor) =
            Cursor.app { rem := tl, pos := c.pos + 1 } rest := rfl
        dsimp only at h ⊢
        repeat ((with_reducible apply ite_eq_rel h); (focus (clear h; intro _ h; rw [hcStep]; exact ih _ _ h)); clear h; intro _ h)
        injection h with hp hc; subst hp; subst hc; rw [hrem]; rfl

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
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readU8 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨sib, c2⟩
        rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h
          cases h3 : c2.readS32As64 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨disp, c3⟩
            rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h
          cases h3 : c2.readS8As64 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨disp, c3⟩
            rw [h3] at h; rw [Cursor.readS8As64_app h3]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        cases h3 : c2.readS32As64 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨disp, c3⟩
          rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
          injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readS32As64 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨disp, c2⟩
        rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
        injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readS8As64 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨disp, c2⟩
        rw [h2] at h; rw [Cursor.readS8As64_app h2]; dsimp only at h ⊢
        injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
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
  with_reducible apply ite_eq_rel h
  · intro _ h'; exact decodeXmmRegRm_app h'
  · intro _ h'; cases h'

private theorem decodeScalarFpBin_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SseFpBinOp} {res : Instr × Nat}
    (h : decodeScalarFpBin pfx c op = some res) :
    decodeScalarFpBin pfx (c.app rest) op = some res := by
  unfold decodeScalarFpBin at h ⊢
  generalize pfx.ssePfx = sp at h ⊢
  cases sp <;> first | exact decodeXmmRegRm_app h | cases h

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
  with_reducible apply ite_eq_rel h
  · intro _ h'; exact decodeXmmRegRmExt_app h'
  · intro _ h'; cases h'

private theorem decodePackedFp0F_app {pfx : Prefixes} {c : Cursor} {rest : List (BitVec 8)}
    {op : SsePackedFpOp} {res : Instr × Nat}
    (h : decodePackedFp0F pfx c op = some res) :
    decodePackedFp0F pfx (c.app rest) op = some res := by
  unfold decodePackedFp0F at h ⊢
  generalize pfx.ssePfx = sp at h ⊢
  cases sp <;> first | exact decodeXmmRegRmExt_app h | cases h

private theorem decodeVexUnary_app {vpfx : Prefixes} {vex : VexPrefix} {c : Cursor}
    {rest : List (BitVec 8)} {mk : XmmReg → XmmRm → Instr} {res : Instr × Nat}
    (h : decodeVexUnary vpfx vex c mk = some res) :
    decodeVexUnary vpfx vex (c.app rest) mk = some res := by
  unfold decodeVexUnary at h ⊢
  with_reducible apply ite_eq_rel h
  · intro _ h'; cases h'
  clear h; intro _ h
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
  with_reducible apply ite_eq_rel h
  · intro _ h'; cases h'
  clear h; intro _ h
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
  unfold decodeVexFpArith0F decodeVexFpArith0F.match_1 at h ⊢
  dsimp only at h ⊢
  generalize vex.pp.toNat = pp at h ⊢
  by_cases h0 : pp = 0
  · rw [dite_eq_left h0] at h ⊢; cases h0; exact decodeVexRvm_app h
  · rw [dite_eq_right h0] at h ⊢
    by_cases h1 : pp = 1
    · rw [dite_eq_left h1] at h ⊢; cases h1; exact decodeVexRvm_app h
    · rw [dite_eq_right h1] at h ⊢
      by_cases h2 : pp = 2
      · rw [dite_eq_left h2] at h ⊢; cases h2; exact decodeVexRvm_app h
      · rw [dite_eq_right h2] at h ⊢; exact decodeVexRvm_app h

private theorem bind_cursor_step {α β : Type} {f : Cursor → Option (α × Cursor)}
    {g : α × Cursor → Option β} {c : Cursor} {rest : List (BitVec 8)} {y : β}
    (hf : ∀ {c a c'}, f c = some (a, c') → f (c.app rest) = some (a, c'.app rest))
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (f c >>= g) = some y → (f (c.app rest) >>= g) = some y := by
  intro h
  simp only [bind, Option.bind] at h ⊢
  cases hfc : f c with
  | none => rw [hfc] at h; cases h
  | some p =>
    rcases p with ⟨a, c'⟩
    rw [hfc] at h
    rw [hf hfc]
    exact hg a c' h

private theorem bind_const_step {α β : Type} {o : Option α} {g g' : α → Option β} {y : β}
    (hg : ∀ a, g a = some y → g' a = some y) :
    (o >>= g) = some y → (o >>= g') = some y := by
  intro h
  cases o with
  | none => cases h
  | some a => exact hg a h

private theorem bind_none_elim {α β : Type} {g : α → Option β} {y : β} {P : Prop} :
    ((none : Option α) >>= g) = some y → P := fun h => nomatch h

private theorem option_none_elim {α : Type} {y : α} {P : Prop} :
    (none : Option α) = some y → P := fun h => nomatch h

private theorem ite_app {α : Type} {P : Prop} {inst : Decidable P} {t e t' e' : Option α} {y : α}
    (ht : t = some y → t' = some y)
    (he : e = some y → e' = some y) :
    @ite (Option α) P inst t e = some y → @ite (Option α) P inst t' e' = some y := by
  intro h; by_cases hp : P
  · rw [ite_eq_left hp] at h ⊢; exact ht h
  · rw [ite_eq_right hp] at h ⊢; exact he h

private theorem dite_eq_ndrec_app {α β : Type} {x c : α} {inst : Decidable (x = c)}
    {t t' e e' : Option β} {y : β}
    (ht : t = some y → t' = some y)
    (he : e = some y → e' = some y) :
    @dite (Option β) (x = c) inst (Eq.ndrec_symm (motive := fun _ => Option β) t) (fun _ => e) = some y →
    @dite (Option β) (x = c) inst (Eq.ndrec_symm (motive := fun _ => Option β) t') (fun _ => e') = some y := by
  intro h; by_cases hxc : x = c
  · rw [dite_eq_left hxc] at h ⊢; cases hxc; exact ht h
  · rw [dite_eq_right hxc] at h ⊢; exact he h

private theorem dite_eq_ndrec_elim_eq {α β γ : Type} {x c : α} {inst : Decidable (x = c)}
    {t e : Option β} {y : β} {z w : γ}
    (ht : x = c → t = some y → z = w)
    (he : e = some y → z = w) :
    @dite (Option β) (x = c) inst (Eq.ndrec_symm (motive := fun _ => Option β) t) (fun _ => e) = some y →
    z = w := by
  intro h; by_cases hxc : x = c
  · rw [dite_eq_left hxc] at h; cases hxc; exact ht rfl h
  · rw [dite_eq_right hxc] at h; exact he h

private theorem option_casesOn_app {α β : Type} {o : Option α}
    {n n' : Option β} {s s' : α → Option β} {y : β}
    (hn : Unit → n = some y → n' = some y)
    (hs : ∀ a, s a = some y → s' a = some y) :
    Option.rec (motive := fun _ => Option β) n s o = some y →
    Option.rec (motive := fun _ => Option β) n' s' o = some y := by
  intro h; cases o with
  | none => exact hn () h
  | some a => exact hs a h

private theorem option_casesOn_cursor_app {α β : Type} {f : Cursor → Option (α × Cursor)}
    {c : Cursor} {rest : List (BitVec 8)}
    {n n' : Option β} {s s' : α × Cursor → Option β} {y : β}
    (hf : ∀ {c a c'}, f c = some (a, c') → f (c.app rest) = some (a, c'.app rest))
    (hn : n = some y → False)
    (hs : ∀ a c', s (a, c') = some y → s' (a, c'.app rest) = some y) :
    Option.rec (motive := fun _ => Option β) n s (f c) = some y →
    Option.rec (motive := fun _ => Option β) n' s' (f (c.app rest)) = some y := by
  intro h; cases hfc : f c with
  | none => rw [hfc] at h; exact False.elim (hn h)
  | some p =>
    rcases p with ⟨a, c'⟩
    rw [hfc] at h; rw [hf hfc]; exact hs a c' h

private theorem ssePfx_casesOn_app {β : Type} {sp : SsePfx}
    {a0 a1 a2 a3 a0' a1' a2' a3' : Option β} {y : β}
    (h0 : a0 = some y → a0' = some y)
    (h1 : a1 = some y → a1' = some y)
    (h2 : a2 = some y → a2' = some y)
    (h3 : a3 = some y → a3' = some y) :
    SsePfx.casesOn (motive := fun _ => Option β) sp a0 a1 a2 a3 = some y →
    SsePfx.casesOn (motive := fun _ => Option β) sp a0' a1' a2' a3' = some y := by
  intro h; cases sp
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

private theorem ssePfx_sparse_app {β : Type} {mask : Nat} {sp : SsePfx}
    {a0 a0' : (Nat.hasNotBit mask SsePfx.none.ctorIdx → Option β) → Option β}
    {a1 a1' : (Nat.hasNotBit mask SsePfx.p66.ctorIdx → Option β) → Option β}
    {a2 a2' : (Nat.hasNotBit mask SsePfx.pF3.ctorIdx → Option β) → Option β}
    {a3 a3' : (Nat.hasNotBit mask SsePfx.pF2.ctorIdx → Option β) → Option β}
    {e e' : Option β} {y : β}
    (h0 : a0 (fun _ => e) = some y → a0' (fun _ => e') = some y)
    (h1 : a1 (fun _ => e) = some y → a1' (fun _ => e') = some y)
    (h2 : a2 (fun _ => e) = some y → a2' (fun _ => e') = some y)
    (h3 : a3 (fun _ => e) = some y → a3' (fun _ => e') = some y) :
    SsePfx.rec (motive := fun t => (Nat.hasNotBit mask t.ctorIdx → Option β) → Option β)
      a0 a1 a2 a3 sp (fun _ => e) = some y →
    SsePfx.rec (motive := fun t => (Nat.hasNotBit mask t.ctorIdx → Option β) → Option β)
      a0' a1' a2' a3' sp (fun _ => e') = some y := by
  intro h; cases sp
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

private theorem option_sparse_app {α β : Type} {mask : Nat} {o : Option α}
    {n n' : (Nat.hasNotBit mask (@Option.none α).ctorIdx → Option β) → Option β}
    {s s' : ∀ a, (Nat.hasNotBit mask (Option.some a).ctorIdx → Option β) → Option β}
    {e e' : Option β} {y : β}
    (hn : Unit → n (fun _ => e) = some y → n' (fun _ => e') = some y)
    (hs : ∀ a, s a (fun _ => e) = some y → s' a (fun _ => e') = some y) :
    Option.rec (motive := fun t => (Nat.hasNotBit mask t.ctorIdx → Option β) → Option β)
      n s o (fun _ => e) = some y →
    Option.rec (motive := fun t => (Nat.hasNotBit mask t.ctorIdx → Option β) → Option β)
      n' s' o (fun _ => e') = some y := by
  intro h; cases o with
  | none => exact hn () h
  | some a => exact hs a h

private theorem bind_some_app {α β : Type} {a a' : α} {g g' : α → Option β} {y : β}
    (hg : g a = some y → g' a' = some y) :
    (some a >>= g) = some y → (some a' >>= g') = some y := hg

private theorem bind_modrm_step {pfx : Prefixes} {g : DecodedModRM × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (decodeModRM pfx c >>= g) = some y → (decodeModRM pfx (c.app rest) >>= g) = some y :=
  bind_cursor_step decodeModRM_app hg

private theorem bind_readU8_step {g : BitVec 8 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readU8 >>= g) = some y → ((c.app rest).readU8 >>= g) = some y :=
  bind_cursor_step Cursor.readU8_app hg

private theorem bind_readGpImm_step {sz : OpSize} {g : BitVec 64 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readGpImm sz >>= g) = some y → ((c.app rest).readGpImm sz >>= g) = some y :=
  bind_cursor_step Cursor.readGpImm_app hg

private theorem bind_readS32_step {g : BitVec 64 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readS32As64 >>= g) = some y → ((c.app rest).readS32As64 >>= g) = some y :=
  bind_cursor_step Cursor.readS32As64_app hg

private theorem bind_readS8_step {g : BitVec 64 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readS8As64 >>= g) = some y → ((c.app rest).readS8As64 >>= g) = some y :=
  bind_cursor_step Cursor.readS8As64_app hg

private theorem bind_readU16_step {g : BitVec 16 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readU16 >>= g) = some y → ((c.app rest).readU16 >>= g) = some y :=
  bind_cursor_step Cursor.readU16_app hg

private theorem bind_readU32_step {g : BitVec 32 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readU32 >>= g) = some y → ((c.app rest).readU32 >>= g) = some y :=
  bind_cursor_step Cursor.readU32_app hg

private theorem bind_readU64_step {g : BitVec 64 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readU64 >>= g) = some y → ((c.app rest).readU64 >>= g) = some y :=
  bind_cursor_step Cursor.readU64_app hg

private theorem bind_readS16_step {g : BitVec 64 × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (c.readS16As64 >>= g) = some y → ((c.app rest).readS16As64 >>= g) = some y :=
  bind_cursor_step Cursor.readS16As64_app hg

private theorem opt_readU32_step {c : Cursor} {rest : List (BitVec 8)}
    {n n' : Option (Instr × Nat)} {s s' : BitVec 32 × Cursor → Option (Instr × Nat)} {y : Instr × Nat}
    (hn : n = some y → False)
    (hs : ∀ a c', s (a, c') = some y → s' (a, c'.app rest) = some y) :
    Option.rec (motive := fun _ => Option (Instr × Nat)) n s c.readU32 = some y →
    Option.rec (motive := fun _ => Option (Instr × Nat)) n' s' (c.app rest).readU32 = some y :=
  option_casesOn_cursor_app Cursor.readU32_app hn hs

private theorem opt_readU64_step {c : Cursor} {rest : List (BitVec 8)}
    {n n' : Option (Instr × Nat)} {s s' : BitVec 64 × Cursor → Option (Instr × Nat)} {y : Instr × Nat}
    (hn : n = some y → False)
    (hs : ∀ a c', s (a, c') = some y → s' (a, c'.app rest) = some y) :
    Option.rec (motive := fun _ => Option (Instr × Nat)) n s c.readU64 = some y →
    Option.rec (motive := fun _ => Option (Instr × Nat)) n' s' (c.app rest).readU64 = some y :=
  option_casesOn_cursor_app Cursor.readU64_app hn hs

local macro "close_sse_step" : tactic =>
  `(tactic| first
    | with_reducible apply dite_eq_ndrec_app
    | with_reducible apply ite_app
    | with_reducible exact option_none_elim
    | with_reducible exact id
    | with_reducible exact decodeXmmRegRm_app
    | with_reducible exact decodePacked66_app
    | with_reducible exact decodeScalarFpBin_app
    | with_reducible exact decodeXmmRegRmExt_app
    | with_reducible exact decodeXmmRegRmImm_app
    | with_reducible exact decodePackedExt66_app
    | with_reducible exact decodePackedFp0F_app
    | (with_reducible apply bind_modrm_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU8_step; intro _ _; try dsimp only)
    | ((with_reducible apply ssePfx_casesOn_app) <;> try dsimp only)
    | ((with_reducible apply ssePfx_sparse_app) <;> try dsimp only)
    | ((with_reducible apply option_casesOn_app) <;> (intro _; try dsimp only))
    | ((with_reducible apply option_sparse_app) <;> (intro _; try dsimp only))
    | with_reducible exact bind_none_elim
    | (with_reducible apply bind_some_app; try dsimp only))

local macro "close_sse_app" : tactic =>
  `(tactic| repeat close_sse_step)

local macro "close_sse_app_with" "(" extra:tacticSeq ")" : tactic =>
  `(tactic| repeat (first | close_sse_step | ($extra)))

local macro "close_vex_step" : tactic =>
  `(tactic| first
    | with_reducible apply dite_eq_ndrec_app
    | with_reducible apply ite_app
    | with_reducible exact option_none_elim
    | with_reducible exact id
    | with_reducible exact decodeVexRvm_app
    | with_reducible exact decodeVexUnary_app
    | with_reducible exact decodeVexRvmi_app
    | with_reducible exact decodeVexRmi_app
    | with_reducible exact decodeVexFpArith0F_app
    | (with_reducible apply bind_modrm_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU8_step; intro _ _; try dsimp only)
    | ((with_reducible apply option_casesOn_app) <;> (intro _; try dsimp only))
    | with_reducible exact bind_none_elim
    | (with_reducible apply bind_some_app; try dsimp only)
    | (with_reducible apply bind_const_step; intro _; try dsimp only))

local macro "close_vex_app" : tactic =>
  `(tactic| repeat close_vex_step)

local macro "close_vex_app_with" "(" extra:tacticSeq ")" : tactic =>
  `(tactic| repeat (first | close_vex_step | ($extra)))

local macro "close_gp_step" : tactic =>
  `(tactic| first
    | with_reducible apply ite_app
    | with_reducible apply dite_eq_ndrec_app
    | with_reducible exact option_none_elim
    | with_reducible exact id
    | (with_reducible apply bind_modrm_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU8_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readGpImm_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readS32_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readS8_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU16_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU32_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU64_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readS16_step; intro _ _; try dsimp only)
    | (with_reducible apply opt_readU32_step; (focus exact bind_none_elim); intro _ _; try dsimp only)
    | (with_reducible apply opt_readU64_step; (focus exact bind_none_elim); intro _ _; try dsimp only)
    | ((with_reducible apply option_casesOn_app) <;> (intro _; try dsimp only))
    | ((with_reducible apply ssePfx_sparse_app) <;> try dsimp only)
    | ((with_reducible apply option_sparse_app) <;> (intro _; try dsimp only))
    | with_reducible exact bind_none_elim
    | (with_reducible apply bind_some_app; try dsimp only)
    | (with_reducible apply bind_const_step; intro _; try dsimp only))

local macro "close_gp_app_with" "(" extra:tacticSeq ")" : tactic =>
  `(tactic| repeat (first | close_gp_step | ($extra)))

private theorem decodeSse0F_app {pfx : Prefixes} {op2 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0F pfx op2 c = some res) :
    decodeSse0F pfx op2 (c.app rest) = some res := by
  revert h
  delta decodeSse0F decodeSse0F.match_19 decodeSse0F.match_1 decodeSse0F.match_3
    decodeSse0F._sparseCasesOn_3 decodeSse0F.match_6 decodeSse0F._sparseCasesOn_6
    decodeSse0F.match_9 decodeSse0F.match_13 decodeSse0F.match_15 decodeSse0F.match_17
    decodeScalarFpBin.match_1 decodeScalarFpBin._sparseCasesOn_1
  dsimp only
  close_sse_app

private theorem decodeSse0FExt_app {pfx : Prefixes} {op2 : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0FExt pfx op2 c = some res) :
    decodeSse0FExt pfx op2 (c.app rest) = some res := by
  revert h
  delta decodeSse0FExt decodeSse0FExt.match_12 decodeSse0FExt.match_1 decodeSse0FExt.match_3
    decodeSse0FExt.match_5 decodeSse0FExt._sparseCasesOn_5 decodeSse0FExt.match_8
    decodeSse0FExt.match_10 decodePackedFp0F.match_1 decodePackedFp0F._sparseCasesOn_1
  dsimp only
  close_sse_app

private theorem decodePackedFp0F_ssePfx {pfx : Prefixes} {c : Cursor} {op : SsePackedFpOp}
    {res : Instr × Nat} (h : decodePackedFp0F pfx c op = some res) :
    pfx.ssePfx = .none ∨ pfx.ssePfx = .p66 := by
  unfold decodePackedFp0F at h
  cases hsp : pfx.ssePfx <;> rw [hsp] at h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · cases h
  · cases h

private theorem decodeScalarFpBin_none_of_decodePackedFp0F_some
    {pfx : Prefixes} {c c2 : Cursor} {op : SseFpBinOp} {op2 : SsePackedFpOp} {res : Instr × Nat}
    (h : decodePackedFp0F pfx c op2 = some res) :
    decodeScalarFpBin pfx c2 op = none := by
  unfold decodeScalarFpBin
  rcases decodePackedFp0F_ssePfx h with hsp | hsp <;> rw [hsp] <;> rfl

private theorem decodeSse0F_none_of_decodeSse0FExt_some {pfx : Prefixes} {op2 : BitVec 8}
    {c c2 : Cursor} {res : Instr × Nat}
    (h : decodeSse0FExt pfx op2 c = some res) :
    decodeSse0F pfx op2 c2 = none := by
  revert h
  delta decodeSse0FExt decodeSse0FExt.match_12 decodeSse0F
  dsimp only
  intro h
  by_cases hlock : pfx.hasLock = true
  · rw [ite_eq_left hlock] at h; cases h
  · rw [ite_eq_right hlock] at h ⊢
    generalize op2.toNat = opNat at h ⊢
    generalize hsp_eq : pfx.ssePfx = sp at h ⊢
    revert h
    repeat (
      (with_reducible apply dite_eq_ndrec_elim_eq)
      (focus (intro hop; subst hop; first
        | (intro _; rfl)
        | exact decodeScalarFpBin_none_of_decodePackedFp0F_some
        | (intro h; cases sp <;> first | rfl | exact option_none_elim h)
        | (intro h; rcases decodePackedFp0F_ssePfx h with h2 | h2 <;> (rw [hsp_eq] at h2; cases h2; rfl)))))
    exact option_none_elim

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
  revert h
  delta decodeSse0F38 decodeSse0F38.match_5 decodeSse0F38.match_3 decodeSse0F38.match_1
    decodeSse0FExt.match_1
  dsimp only
  close_sse_app

private theorem decodeSse0F3A_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeSse0F3A pfx c = some res) :
    decodeSse0F3A pfx (c.app rest) = some res := by
  revert h
  delta decodeSse0F3A decodeSse0F3A.match_1 decodeSse0F3A.match_3
    decodePackedFp0F.match_1 decodePackedFp0F._sparseCasesOn_1
  dsimp only
  close_sse_app

private theorem decode0F38_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode0F38 pfx c = some res) :
    decode0F38 pfx (c.app rest) = some res := by
  revert h
  delta decode0F38 decode0F38.match_5 decode0F38.match_1
  dsimp only
  close_sse_app_with (with_reducible exact decodeSse0F38_app)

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
  revert h
  delta decodeVexMap0F decodeVexMap0F.match_22 decodeVexMap0F.match_3 decodeVexMap0F.match_8
    decodeVexMap0F.match_10 decodeVexMap0F.match_14 decodeVexMap0F.match_16 decodeVexMap0F.match_18
    decodeVexMap0F.match_20 decodeVexFpArith0F.match_1
  dsimp only
  close_vex_app

private theorem decodeVexMap0F38_app {vpfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexMap0F38 vpfx vex op c = some res) :
    decodeVexMap0F38 vpfx vex op (c.app rest) = some res := by
  revert h
  delta decodeVexMap0F38 decodeVexMap0F38.match_3 decodeVexMap0F38.match_1
  dsimp only
  close_vex_app

private theorem decodeVexMap0F3A_app {vpfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexMap0F3A vpfx vex op c = some res) :
    decodeVexMap0F3A vpfx vex op (c.app rest) = some res := by
  revert h
  delta decodeVexMap0F3A decodeVexMap0F3A.match_1
  dsimp only
  close_vex_app

private theorem decodeVexVectorInstr_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexVectorInstr pfx vex op c = some res) :
    decodeVexVectorInstr pfx vex op (c.app rest) = some res := by
  revert h
  delta decodeVexVectorInstr decodeVexMap0F.match_20
  dsimp only
  with_reducible apply dite_eq_ndrec_app
  · exact decodeVexMap0F_app
  with_reducible apply dite_eq_ndrec_app
  · exact decodeVexMap0F38_app
  with_reducible apply dite_eq_ndrec_app
  · exact decodeVexMap0F3A_app
  exact option_none_elim

private theorem decodeVexOpmaskInstr_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVexOpmaskInstr pfx vex op c = some res) :
    decodeVexOpmaskInstr pfx vex op (c.app rest) = some res := by
  revert h
  delta decodeVexOpmaskInstr decodeVexOpmaskInstr.match_9 decodeVexOpmaskInstr.match_1
    decodeVexOpmaskInstr.match_5
  dsimp only
  close_vex_app

private theorem decodeVexOpmaskInstr_none_map1 {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c2 : Cursor} (hm : vex.mmmmm.toNat = 1)
    (hop : (op.toNat != 0x90 && op.toNat != 0x91 && op.toNat != 0x92 && op.toNat != 0x93 &&
            op.toNat != 0x41 && op.toNat != 0x42 && op.toNat != 0x45 && op.toNat != 0x46 &&
            op.toNat != 0x47 && op.toNat != 0x4A && op.toNat != 0x44 && op.toNat != 0x98 &&
            op.toNat != 0x99) = true) :
    decodeVexOpmaskInstr pfx vex op c2 = none := by
  delta decodeVexOpmaskInstr decodeVexOpmaskInstr.match_9
  dsimp only
  rw [hm, dite_eq_left rfl]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hop
  rcases hop with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8,
      dite_eq_right h9, dite_eq_right h10, dite_eq_right h11, dite_eq_right h12,
      dite_eq_right h13]

private theorem decodeVexOpmaskInstr_none_map3 {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c2 : Cursor} (hm : vex.mmmmm.toNat = 3)
    (hop : (op.toNat != 0x30 && op.toNat != 0x31 && op.toNat != 0x32 && op.toNat != 0x33) = true) :
    decodeVexOpmaskInstr pfx vex op c2 = none := by
  delta decodeVexOpmaskInstr decodeVexOpmaskInstr.match_9
  dsimp only
  rw [hm, dite_eq_right (by decide : (3 : Nat) ≠ 1), dite_eq_left rfl]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hop
  rcases hop with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]

private theorem decodeVexOpmaskInstr_none_of_decodeVexVectorInstr_some
    {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8} {c c2 : Cursor} {res : Instr × Nat}
    (h : decodeVexVectorInstr pfx vex op c = some res) :
    decodeVexOpmaskInstr pfx vex op c2 = none := by
  revert h
  delta decodeVexVectorInstr decodeVexMap0F.match_20
  dsimp only
  with_reducible apply dite_eq_ndrec_elim_eq
  · intro hm h
    apply decodeVexOpmaskInstr_none_map1 hm
    revert h
    delta decodeVexMap0F decodeVexMap0F.match_22
    dsimp only
    intro h
    generalize op.toNat = opNat at h ⊢
    revert h
    repeat ((with_reducible apply dite_eq_ndrec_elim_eq); (focus (intro hop _; subst hop; rfl)))
    exact option_none_elim
  with_reducible apply dite_eq_ndrec_elim_eq
  · intro hm _
    delta decodeVexOpmaskInstr decodeVexOpmaskInstr.match_9; dsimp only; rw [hm]; rfl
  with_reducible apply dite_eq_ndrec_elim_eq
  · intro hm h
    apply decodeVexOpmaskInstr_none_map3 hm
    revert h
    delta decodeVexMap0F3A decodeVexMap0F3A.match_1
    dsimp only
    intro h
    by_cases hpp : (vex.pp.toNat != 1) = true
    · rw [ite_eq_left hpp] at h; cases h
    · rw [ite_eq_right hpp] at h
      generalize op.toNat = opNat at h ⊢
      revert h
      repeat ((with_reducible apply dite_eq_ndrec_elim_eq); (focus (intro hop _; subst hop; rfl)))
      exact option_none_elim
  exact option_none_elim

private theorem decodeVexOpmaskOrVector_app {pfx : Prefixes} {vex : VexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : Option.rec (motive := fun _ => Option (Instr × Nat))
          (decodeVexVectorInstr pfx vex op c) (fun r => some r)
          (decodeVexOpmaskInstr pfx vex op c) = some res) :
    Option.rec (motive := fun _ => Option (Instr × Nat))
      (decodeVexVectorInstr pfx vex op (c.app rest)) (fun r => some r)
      (decodeVexOpmaskInstr pfx vex op (c.app rest)) = some res := by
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
  revert h
  delta decodeVex3Instr decodeVex3Instr.match_5 decodeVex3Instr.match_3 decodeVex3Instr.match_1
  dsimp only
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_cursor_step decodeVex3_app
  intro vex c1
  dsimp only
  apply bind_readU8_step
  intro op c2
  dsimp only
  close_vex_app_with (with_reducible exact decodeVexOpmaskOrVector_app)

private theorem decodeVex2Instr_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeVex2Instr pfx c = some res) :
    decodeVex2Instr pfx (c.app rest) = some res := by
  revert h
  delta decodeVex2Instr
  dsimp only
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_cursor_step decodeVex2_app
  intro vex c1
  dsimp only
  apply bind_readU8_step
  intro op c2 h
  dsimp only at h ⊢
  cases ho : decodeVexOpmaskInstr pfx vex op c2 with
  | some r =>
    rw [ho] at h
    rw [decodeVexOpmaskInstr_app ho]
    exact h
  | none =>
    rw [ho] at h
    rw [decodeVexOpmaskInstr_none_of_decodeVexVectorInstr_some h]
    exact decodeVexVectorInstr_app h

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
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h; cases h
        clear h; intro _ h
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
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readU8 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨sib, c2⟩
        rw [h2] at h; rw [Cursor.readU8_app h2]; dsimp only at h ⊢
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h
          cases h3 : c2.readS32As64 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨disp, c3⟩
            rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        with_reducible apply ite_eq_rel h
        · clear h; intro _ h
          cases h3 : c2.readS8As64 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rcases p3 with ⟨disp, c3⟩
            rw [h3] at h; rw [Cursor.readS8As64_app h3]; dsimp only at h ⊢
            injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
        clear h; intro _ h
        cases h3 : c2.readS32As64 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨disp, c3⟩
          rw [h3] at h; rw [Cursor.readS32As64_app h3]; dsimp only at h ⊢
          injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readS32As64 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨disp, c2⟩
        rw [h2] at h; rw [Cursor.readS32As64_app h2]; dsimp only at h ⊢
        injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h; injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h
      cases h2 : c1.readS8As64 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨disp, c2⟩
        rw [h2] at h; rw [Cursor.readS8As64_app h2]; dsimp only at h ⊢
        injection h with hp; injection hp with hm hc; subst hm; subst hc; rfl
    clear h; intro _ h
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
  with_reducible apply ite_eq_rel h
  · clear h; intro _ h; cases h
  clear h; intro _ h
  cases hm : decodeEvexModRM (e.toModRmPrefixes pfx) (t.disp8Scale e.width e.bcst) c with
  | none => rw [hm] at h; cases h
  | some p =>
    rcases p with ⟨m0, c1⟩
    rw [hm] at h; rw [decodeEvexModRM_app hm]; dsimp only at h ⊢
    with_reducible apply ite_eq_rel h
    · clear h; intro _ h; cases h
    clear h; intro _ h
    injection h with hp; injection hp with hm0 hc1; subst hm0; subst hc1; rfl

private theorem bind_evexRm_step {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {g : DecodedModRM × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (decodeEvexRm pfx e t c >>= g) = some y → (decodeEvexRm pfx e t (c.app rest) >>= g) = some y :=
  bind_cursor_step decodeEvexRm_app hg

private theorem bind_evexModRM_step {pfx : Prefixes} {disp8Scale : Nat}
    {g : DecodedModRM × Cursor → Option (Instr × Nat)}
    {c : Cursor} {rest : List (BitVec 8)} {y : Instr × Nat}
    (hg : ∀ a c', g (a, c') = some y → g (a, c'.app rest) = some y) :
    (decodeEvexModRM pfx disp8Scale c >>= g) = some y →
    (decodeEvexModRM pfx disp8Scale (c.app rest) >>= g) = some y :=
  bind_cursor_step decodeEvexModRM_app hg

private theorem decodeEvexBin_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBin pfx e t op c = some res) :
    decodeEvexBin pfx e t op (c.app rest) = some res := by
  revert h
  delta decodeEvexBin
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _; exact id

private theorem decodeEvexBinNoMask_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBinNoMask pfx e t op c = some res) :
    decodeEvexBinNoMask pfx e t op (c.app rest) = some res := by
  revert h
  delta decodeEvexBinNoMask
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _; exact id

private theorem decodeEvexBinImm_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexBinImmOp} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexBinImm pfx e t op c = some res) :
    decodeEvexBinImm pfx e t op (c.app rest) = some res := by
  revert h
  delta decodeEvexBinImm
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _
  apply bind_readU8_step; intro _ _; exact id

private theorem decodeEvexTernary_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexTernaryOp} {hasImm : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexTernary pfx e t op hasImm c = some res) :
    decodeEvexTernary pfx e t op hasImm (c.app rest) = some res := by
  revert h
  delta decodeEvexTernary
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _
  cases hasImm
  · exact id
  · dsimp only; apply bind_readU8_step; intro _ _; exact id

private theorem decodeEvexUnary_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {op : EvexUnaryOp} {hasImm : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexUnary pfx e t op hasImm c = some res) :
    decodeEvexUnary pfx e t op hasImm (c.app rest) = some res := by
  revert h
  delta decodeEvexUnary
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _
  cases hasImm
  · exact id
  · dsimp only; apply bind_readU8_step; intro _ _; exact id

private theorem decodeEvexCmp_app {pfx : Prefixes} {e : EvexPrefix} {t : EvexTuple}
    {mkKind : BitVec 8 → EvexCmpKind} {hasImm : Bool} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexCmp pfx e t mkKind hasImm c = some res) :
    decodeEvexCmp pfx e t mkKind hasImm (c.app rest) = some res := by
  revert h
  delta decodeEvexCmp
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _
  cases hasImm
  · exact id
  · dsimp only; apply bind_readU8_step; intro _ _; exact id

private theorem decodeEvexMove_app {pfx : Prefixes} {e : EvexPrefix} {kind : EvexMoveKind}
    {isStoreOp : Bool} {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexMove pfx e kind isStoreOp c = some res) :
    decodeEvexMove pfx e kind isStoreOp (c.app rest) = some res := by
  revert h
  delta decodeEvexMove
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_evexRm_step; intro _ _; exact id

local macro "close_evex_step" : tactic =>
  `(tactic| first
    | with_reducible apply dite_eq_ndrec_app
    | with_reducible apply ite_app
    | with_reducible exact option_none_elim
    | with_reducible exact id
    | ((with_reducible apply option_casesOn_app) <;> (intro _; try dsimp only))
    | with_reducible exact decodeEvexBin_app
    | with_reducible exact decodeEvexBinNoMask_app
    | with_reducible exact decodeEvexBinImm_app
    | with_reducible exact decodeEvexTernary_app
    | with_reducible exact decodeEvexUnary_app
    | with_reducible exact decodeEvexCmp_app
    | with_reducible exact decodeEvexMove_app
    | (with_reducible apply bind_evexRm_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_evexModRM_step; intro _ _; try dsimp only)
    | (with_reducible apply bind_readU8_step; intro _ _; try dsimp only))

local macro "close_evex_app" : tactic =>
  `(tactic| repeat close_evex_step)

local macro "close_evex_app_with" "(" extra:tacticSeq ")" : tactic =>
  `(tactic| repeat (first | close_evex_step | ($extra)))

private theorem bind_peek_u8_step {β : Type}
    {g g' : BitVec 8 × Cursor → Option β} {c : Cursor} {rest : List (BitVec 8)} {y : β}
    (hg : ∀ b c0, g (b, c0) = some y → g' (b, c0.app rest) = some y) :
    (c.readU8 >>= g) = some y → ((c.app rest).readU8 >>= g') = some y := by
  intro h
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
  revert h
  delta decodeEvexShiftImm decodeEvexShiftImm.match_3
  dsimp only
  apply bind_peek_u8_step
  intro modrm _
  dsimp only
  close_evex_app

private theorem decodeEvex0F_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F pfx e op c = some res) :
    decodeEvex0F pfx e op (c.app rest) = some res := by
  revert h
  delta decodeEvex0F decodeEvex0F.match_1
  dsimp only
  close_evex_app_with (with_reducible exact decodeEvexShiftImm_app)

private theorem decodeEvex0F38_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F38 pfx e op c = some res) :
    decodeEvex0F38 pfx e op (c.app rest) = some res := by
  revert h
  delta decodeEvex0F38 decodeEvex0F38.match_7 decodeEvex0F38.match_5 decodeEvex0F38.match_3
    decodeEvex0F38.match_1
  dsimp only
  close_evex_app

private theorem decodeEvex0F3A_app {pfx : Prefixes} {e : EvexPrefix} {op : BitVec 8}
    {c : Cursor} {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvex0F3A pfx e op c = some res) :
    decodeEvex0F3A pfx e op (c.app rest) = some res := by
  revert h
  delta decodeEvex0F3A decodeEvex0F3A.match_3 decodeEvex0F3A.match_1 decodeEvex0F38.match_1
  dsimp only
  close_evex_app

private theorem decodeEvexInstr_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decodeEvexInstr pfx c = some res) :
    decodeEvexInstr pfx (c.app rest) = some res := by
  revert h
  delta decodeEvexInstr decodeEvexInstr.match_1
  dsimp only
  with_reducible apply ite_app
  · exact option_none_elim
  apply bind_cursor_step decodeEvexPrefix_app
  intro e c1
  dsimp only
  apply bind_readU8_step
  intro op c2
  dsimp only
  with_reducible apply dite_eq_ndrec_app
  · exact decodeEvex0F_app
  with_reducible apply dite_eq_ndrec_app
  · exact decodeEvex0F38_app
  with_reducible apply dite_eq_ndrec_app
  · exact decodeEvex0F3A_app
  exact option_none_elim

private theorem decode0F_app {pfx : Prefixes} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode0F pfx c = some res) :
    decode0F pfx (c.app rest) = some res := by
  revert h
  delta decode0F decode0F.match_1 decode0F.match_3 decode0F.match_5 decode0F.match_8
    decode0F.match_10 decode0F.match_12 decode0F.match_14 decode0F._sparseCasesOn_14
    decode0F38.match_1
  dsimp only
  apply bind_readU8_step
  intro op2 c1
  dsimp only
  close_gp_app_with (first
    | with_reducible exact decode0F38_app
    | with_reducible exact decodeSse0F3A_app
    | with_reducible exact decodeSse0FAll_app)

private theorem decode1Byte_app {pfx : Prefixes} {op : BitVec 8} {c : Cursor}
    {rest : List (BitVec 8)} {res : Instr × Nat}
    (h : decode1Byte pfx op c = some res) :
    decode1Byte pfx op (c.app rest) = some res := by
  revert h
  delta decode1Byte decode1Byte.match_1 decode1Byte.match_3 decode1Byte.match_5
    decode1Byte.match_7 decode1Byte.match_9 decode1Byte.match_12 decode1Byte.match_14
    decode1Byte.match_16 decode1Byte.match_18 decode1Byte.match_20 decode1Byte.match_22
    decode0F.match_8 decode0F38.match_1
  dsimp only
  close_gp_app_with (first
    | with_reducible exact decode0F_app
    | with_reducible exact decodeVex3Instr_app
    | with_reducible exact decodeVex2Instr_app
    | with_reducible exact decodeEvexInstr_app)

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
      by_cases hpos : c1.pos + 1 ≤ maxInstrLen
      · rw [ite_eq_left hpos, hnil] at hu; cases hu
      · rw [ite_eq_right hpos] at hu; cases hu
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
