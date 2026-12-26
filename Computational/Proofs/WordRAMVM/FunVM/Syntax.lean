/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
import VCVio.OracleComp.Support

/-!
# High-Level Functional/Imperative AST and Semantics (`WordRAMVM.FunVM.Syntax`)

Universal high-level source language `FunVM` targeting `WordRAMVM`:
* Uniform tagged values `FVal`, word-width fit `FVal.fitsW`, and heap footprint `FVal.heapWords`.
* Binary operators `FBinOp` matching `MainSecurity.RAMBinOp.eval`.
* Generic wire codec schema `WireSchema` covering all canonical `BitCodec` types in the repo.
* Structured statements `FStmt`, functions `FFunc`, and programs `FProg` with variable bounds
  `FStmt.maxVar`, AST sizes `FStmt.size` / `FProg.size`, and well-formedness `wf`.
* Cost model `FCost`, byte sampler `sampleBytes` matching `VMInstr.rand`, polymorphic fuel-indexed
  big-step operational semantics `evalFStmt`, and compositional + fuel-monotonicity lemmas.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Syntax

open MainSecurity (Fits RAMBinOp)
open OracleComp OracleSpec

/-! ## 1. Uniform Tagged Values (`FVal`) -/
/-- Uniform tagged runtime values manipulated by `FunVM` programs. -/
inductive FVal : Type where
  | unit | bool (b : Bool) | nat (n : Nat) | bytes (bs : List UInt8)
  | tuple (vs : List FVal) | tagged (tag : Nat) (val : FVal) | list (xs : List FVal)
mutual
/-- Word-width fit predicate: every numeric payload, tag, and container length fits in `w` bits. -/
@[expose] def FVal.fitsW (w : Nat) : FVal → Prop
  | .unit | .bool _ => True
  | .nat n => Fits w n
  | .bytes bs => Fits w bs.length
  | .tuple vs => Fits w vs.length ∧ FVal.fitsWList w vs
  | .tagged t v => Fits w t ∧ FVal.fitsW w v
  | .list xs => FVal.fitsWList w xs
/-- Elementwise `FVal.fitsW` on a list of values. -/
@[expose] def FVal.fitsWList (w : Nat) : List FVal → Prop
  | [] => True | v :: vs => FVal.fitsW w v ∧ FVal.fitsWList w vs
end
theorem FVal.fitsWList_iff (w : Nat) (vs : List FVal) :
    FVal.fitsWList w vs ↔ ∀ v ∈ vs, FVal.fitsW w v := by
  induction vs with
  | nil => simp [FVal.fitsWList]
  | cons v vs ih => simp only [FVal.fitsWList, List.mem_cons, forall_eq_or_imp, ih]
theorem FVal.fitsWList_iff_getElem (w : Nat) (vs : List FVal) :
    FVal.fitsWList w vs ↔ ∀ i (hi : i < vs.length), FVal.fitsW w vs[i] := by
  rw [FVal.fitsWList_iff]
  exact ⟨fun h i hi => h vs[i] (List.getElem_mem hi),
    fun h v hv => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact h i hi⟩
mutual
/-- Exact heap word footprint of a freshly allocated `FVal` tree (`0` for nil `list []`). -/
@[expose] def FVal.heapWords : FVal → Nat
  | .unit => 1 | .bool _ | .nat _ => 2 | .bytes bs => 2 + bs.length
  | .tuple vs => 2 + vs.length + FVal.heapWordsList vs
  | .tagged _ v => 3 + FVal.heapWords v | .list xs => FVal.heapWordsListCons xs
/-- Sum of `FVal.heapWords` across tuple elements. -/
@[expose] def FVal.heapWordsList : List FVal → Nat
  | [] => 0 | v :: vs => FVal.heapWords v + FVal.heapWordsList vs
/-- Heap word footprint of a cons-list (`3` words per cons cell plus element footprints). -/
@[expose] def FVal.heapWordsListCons : List FVal → Nat
  | [] => 0 | x :: xs => 3 + FVal.heapWords x + FVal.heapWordsListCons xs
end

/-! ## 2. Binary Operators (`FBinOp`) -/
/-- Natural-number arithmetic, bitwise, shift, and comparison operators. -/
inductive FBinOp : Type where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shl | shr | eq | lt | le
  deriving DecidableEq, Repr
/-- Map arithmetic/bitwise/shift `FBinOp`s to their underlying `MainSecurity.RAMBinOp`. -/
@[expose] def FBinOp.toRAMBinOp? : FBinOp → Option RAMBinOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | .bitAnd => some .and | .bitOr => some .or | .bitXor => some .xor
  | .shl => some .shiftLeft | .shr => some .shiftRight | .eq | .lt | .le => none
/-- Pure evaluation of `FBinOp`, matching `MainSecurity.RAMBinOp.eval` verbatim. -/
@[expose] def FBinOp.eval (op : FBinOp) (a b : Nat) : FVal :=
  match op with
  | .add => .nat (RAMBinOp.eval .add a b) | .sub => .nat (RAMBinOp.eval .sub a b)
  | .mul => .nat (RAMBinOp.eval .mul a b) | .div => .nat (RAMBinOp.eval .div a b)
  | .mod => .nat (RAMBinOp.eval .mod a b) | .bitAnd => .nat (RAMBinOp.eval .and a b)
  | .bitOr => .nat (RAMBinOp.eval .or a b) | .bitXor => .nat (RAMBinOp.eval .xor a b)
  | .shl => .nat (RAMBinOp.eval .shiftLeft a b) | .shr => .nat (RAMBinOp.eval .shiftRight a b)
  | .eq => .bool (decide (a = b)) | .lt => .bool (decide (a < b)) | .le => .bool (decide (a ≤ b))
theorem FBinOp.eval_of_toRAMBinOp? {op : FBinOp} {rop : RAMBinOp} (a b : Nat)
    (h : op.toRAMBinOp? = some rop) : op.eval a b = .nat (rop.eval a b) := by
  cases op <;> simp only [FBinOp.toRAMBinOp?, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

/-! ## 3. Generic Wire Codec Schema (`WireSchema`) -/
/-- Generic self-delimiting wire codec schema covering every `MainSecurity.BitCodec` in the repo. -/
inductive WireSchema : Type where
  | unit | bool | nat | fin (bound : Nat) | uint8 | uint32 | bytes | fixedBytes (len : Nat)
  | opt (inner : WireSchema) | sum (a b : WireSchema) | pair (a b : WireSchema)
  | list (elem : WireSchema) | natTagged (branches : List WireSchema)
mutual
/-- AST node count of a `WireSchema`. -/
@[expose] def WireSchema.size : WireSchema → Nat
  | .unit | .bool | .nat | .fin _ | .uint8 | .uint32 | .bytes | .fixedBytes _ => 1
  | .opt inner | .list inner => 1 + inner.size | .sum a b | .pair a b => 1 + a.size + b.size
  | .natTagged branches => 1 + WireSchema.sizeList branches
/-- Sum of `WireSchema.size` across `natTagged` branches. -/
@[expose] def WireSchema.sizeList : List WireSchema → Nat
  | [] => 0 | s :: ss => s.size + WireSchema.sizeList ss
end
mutual
/-- Word-width fit predicate for schema constants (`fin`, `fixedBytes`, `natTagged`). -/
@[expose] def WireSchema.fitsW (w : Nat) : WireSchema → Prop
  | .unit | .bool | .nat | .uint8 | .uint32 | .bytes => True
  | .fin bound | .fixedBytes bound => Fits w bound | .opt inner | .list inner => inner.fitsW w
  | .sum a b | .pair a b => a.fitsW w ∧ b.fitsW w
  | .natTagged branches => Fits w branches.length ∧ WireSchema.fitsWList w branches
/-- Elementwise `WireSchema.fitsW` on a list of branch schemas. -/
@[expose] def WireSchema.fitsWList (w : Nat) : List WireSchema → Prop
  | [] => True | s :: ss => s.fitsW w ∧ WireSchema.fitsWList w ss
end

/-! ## 4. Statements (`FStmt`), Functions (`FFunc`), and Programs (`FProg`) -/

/-- Local variable slot index within a function frame. -/
abbrev FVar := Nat

/-- Structured high-level statements of `FunVM`. -/
inductive FStmt : Type where
  | skip
  | seq            (s1 s2 : FStmt)
  | mov            (dst src : FVar)
  | constUnit      (dst : FVar)
  | constBool      (dst : FVar) (b : Bool)
  | constNat       (dst : FVar) (n : Nat)
  | constZeroBytes (dst lenVar : FVar)
  | constBytesLit  (dst : FVar) (bs : List UInt8)
  | natOp          (dst : FVar) (op : FBinOp) (a b : FVar)
  | boolNot        (dst src : FVar)
  | mkTuple        (dst : FVar) (args : List FVar)
  | getField       (dst src : FVar) (idx : Nat)
  | setField       (dst src : FVar) (idx : Nat) (val : FVar)
  | mkTag          (dst : FVar) (tagNum : Nat) (payload : FVar)
  | getTag         (dst src : FVar)
  | getPay         (dst src : FVar)
  | mkNil          (dst : FVar)
  | mkCons         (dst hd tl : FVar)
  | isNil          (dst src : FVar)
  | head           (dst src : FVar)
  | tail           (dst src : FVar)
  | bytesLen       (dst src : FVar)
  | bytesEq        (dst a b : FVar)
  | bytesLt        (dst a b : FVar)
  | bytesConcat    (dst a b : FVar)
  | bytesSlice     (dst src off len : FVar)
  | bytesXor       (dst a b : FVar)
  | bytesAt        (dst src idx : FVar)
  | bytesOfByte    (dst byteVar : FVar)
  | ifTrue         (cond : FVar) (sThen sElse : FStmt)
  | whileTrue      (cond : FVar) (body : FStmt)
  | call           (dst : FVar) (fnId : Nat) (args : List FVar)
  | randBytes      (dst : FVar) (nBytes : Nat)
  | oracle         (dst : FVar) (qSchema aSchema : WireSchema) (qVar qCapVar aCapVar : FVar)

/-- A `FunVM` function: arguments arrive in `0 .. arity - 1`, frame has `nLocals` slots
(`1 ≤ nLocals`, `arity ≤ nLocals`), and the return value is read from local `0`. -/
structure FFunc where
  arity   : Nat
  nLocals : Nat
  body    : FStmt

/-- A `FunVM` program: a flat table of functions indexed by `fnId`. -/
abbrev FProg := Array FFunc

/-- Strict upper bound (`1 + max`) over a list of variable indices (`0` if empty). -/
@[expose] def listVarBound : List FVar → Nat
  | [] => 0 | v :: vs => max (v + 1) (listVarBound vs)
theorem listVarBound_le_iff (vs : List FVar) (n : Nat) :
    listVarBound vs ≤ n ↔ ∀ v ∈ vs, v < n := by
  induction vs with
  | nil => simp [listVarBound]
  | cons v vs ih =>
      simp only [listVarBound, Nat.max_le, Nat.succ_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Strict upper bound on all variable indices appearing in `s` (`∀ v` in `s`, `v < s.maxVar`). -/
@[expose] def FStmt.maxVar : FStmt → Nat
  | .skip => 0
  | .seq s1 s2 => max s1.maxVar s2.maxVar
  | .mov d s | .constZeroBytes d s | .boolNot d s | .getField d s _ | .mkTag d _ s
  | .getTag d s | .getPay d s | .isNil d s | .head d s | .tail d s
  | .bytesLen d s | .bytesOfByte d s => max d s + 1
  | .constUnit d | .constBool d _ | .constNat d _ | .constBytesLit d _
  | .mkNil d | .randBytes d _ => d + 1
  | .natOp d _ a b | .setField d a _ b | .mkCons d a b | .bytesEq d a b
  | .bytesLt d a b | .bytesConcat d a b | .bytesXor d a b | .bytesAt d a b =>
      max d (max a b) + 1
  | .bytesSlice d s o l | .oracle d _ _ s o l => max d (max s (max o l)) + 1
  | .mkTuple d args | .call d _ args => max (d + 1) (listVarBound args)
  | .ifTrue cond sT sE => max (cond + 1) (max sT.maxVar sE.maxVar)
  | .whileTrue cond body => max (cond + 1) body.maxVar

/-- Weighted AST node size of `s`, proportional to compiled bytecode length. -/
@[expose] def FStmt.size : FStmt → Nat
  | .seq s1 s2 => 1 + s1.size + s2.size
  | .constBytesLit _ bs => 1 + bs.length
  | .mkTuple _ args | .call _ _ args => 1 + args.length
  | .ifTrue _ sT sE => 1 + sT.size + sE.size
  | .whileTrue _ body => 1 + body.size
  | .oracle _ qS aS _ _ _ => 1 + qS.size + aS.size
  | _ => 1

/-- Total weighted AST size across all functions of `p` (`Array.size p` is function count). -/
@[expose] def FProg.size (p : FProg) : Nat := p.foldl (fun acc f => acc + f.body.size) 0

/-- Non-variable static side conditions on `s` (word-width fit and valid callee arities). -/
@[expose] def FStmt.wfMeta (arities : Array Nat) (w : Nat) : FStmt → Prop
  | .seq s1 s2 => s1.wfMeta arities w ∧ s2.wfMeta arities w
  | .constNat _ n | .getField _ _ n | .setField _ _ n _ | .mkTag _ n _ | .randBytes _ n => Fits w n
  | .constBytesLit _ bs => Fits w bs.length
  | .mkTuple _ args => Fits w args.length
  | .ifTrue _ sT sE => sT.wfMeta arities w ∧ sE.wfMeta arities w
  | .whileTrue _ body => body.wfMeta arities w
  | .call _ fnId args => ∃ ar, arities[fnId]? = some ar ∧ args.length = ar
  | .oracle _ qS aS _ _ _ => qS.fitsW w ∧ aS.fitsW w
  | _ => True

/-- Static well-formedness of a statement: every variable `< nLocals`, all immediates/schemas fit
in `w` bits, and every `call` targets a valid `fnId` with matching arity. -/
@[expose] def FStmt.wf (arities : Array Nat) (w nLocals : Nat) (s : FStmt) : Prop :=
  s.maxVar ≤ nLocals ∧ s.wfMeta arities w

theorem FStmt.wf_seq {arities : Array Nat} {w nLocals : Nat} {s1 s2 : FStmt} :
    (FStmt.seq s1 s2).wf arities w nLocals ↔ s1.wf arities w nLocals ∧ s2.wf arities w nLocals := by
  simp only [FStmt.wf, FStmt.maxVar, FStmt.wfMeta, Nat.max_le]; tauto
theorem FStmt.wf_ifTrue {arities : Array Nat} {w nLocals : Nat} {c : FVar} {sT sE : FStmt} :
    (FStmt.ifTrue c sT sE).wf arities w nLocals ↔
      c < nLocals ∧ sT.wf arities w nLocals ∧ sE.wf arities w nLocals := by
  simp only [FStmt.wf, FStmt.maxVar, FStmt.wfMeta, Nat.max_le, Nat.succ_le_iff]; tauto
theorem FStmt.wf_whileTrue {arities : Array Nat} {w nLocals : Nat} {c : FVar} {body : FStmt} :
    (FStmt.whileTrue c body).wf arities w nLocals ↔ c < nLocals ∧ body.wf arities w nLocals := by
  simp only [FStmt.wf, FStmt.maxVar, FStmt.wfMeta, Nat.max_le, Nat.succ_le_iff]; tauto
/-- Well-formedness of a single `FFunc` relative to an arity table and word width `w`. -/
@[expose] def FFunc.wf (arities : Array Nat) (w : Nat) (f : FFunc) : Prop :=
  1 ≤ f.nLocals ∧ f.arity ≤ f.nLocals ∧ Fits w f.nLocals ∧ f.body.wf arities w f.nLocals
/-- Well-formedness of an `FProg` at word width `w`. -/
@[expose] def FProg.wf (w : Nat) (p : FProg) : Prop :=
  Fits w (Array.size p) ∧ ∀ i (hi : i < Array.size p), p[i].wf (p.map FFunc.arity) w

/-! ## 5. Cost Model, Byte Helpers, and Operational Semantics -/

/-- Abstract resource cost accounted by `evalFStmt`. -/
structure FCost where
  steps : Nat := 0
  bulk  : Nat := 0
  q     : Nat := 0
  heap  : Nat := 0
  deriving DecidableEq, Repr

/-- Componentwise addition of `FCost`. -/
@[expose] def FCost.add (a b : FCost) : FCost :=
  { steps := a.steps + b.steps, bulk := a.bulk + b.bulk, q := a.q + b.q, heap := a.heap + b.heap }

instance instAddFCost : Add FCost := ⟨FCost.add⟩

theorem FCost.add_zero_left (c : FCost) : ({} : FCost) + c = c := by
  cases c; change FCost.mk _ _ _ _ = FCost.mk _ _ _ _; simp only [Nat.zero_add]
theorem FCost.add_zero_right (c : FCost) : c + ({} : FCost) = c := by
  cases c; change FCost.mk _ _ _ _ = FCost.mk _ _ _ _; simp only [Nat.add_zero]
theorem FCost.add_assoc (a b c : FCost) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change FCost.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    FCost.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp only [Nat.add_assoc]

/-- Local variable environment mapping `FVar` indices to `FVal`s. -/
abbrev FEnv := Nat → FVal

/-- Initial callee environment placing `argVals` in `0 .. argVals.length - 1` and `.unit` elsewhere. -/
@[expose] def mkCalleeEnv (argVals : List FVal) : FEnv := fun i => argVals.getD i .unit

/-- Bytewise lexicographic `<` on equal-length byte lists. -/
@[expose] def bytesLexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | a :: as, b :: bs =>
      if a.toNat < b.toNat then true else if a = b then bytesLexLt as bs else false
  | _, _ => false

/-- Total strict shortlex `<` on `List UInt8` (shorter first, then byte-lexicographic), matching
`WordRAMVM.Stdlib.Bytes.BytesLt` and `VMBulkOp.memLt`. -/
@[expose] def bytesLtBool (a b : List UInt8) : Bool :=
  if a.length < b.length then true else if a.length = b.length then bytesLexLt a b else false

/-- Sample `n` uniform random bytes via `unifSpec` queries of bound `255`, matching `VMInstr.rand`
in `WordRAMVM.ISA` byte-for-byte in query order. -/
@[expose] def sampleBytes {ι : Type} {W : OracleSpec ι} :
    Nat → OracleComp (unifSpec + W) (List UInt8)
  | 0 => pure []
  | n + 1 => do
      let v ← (query (spec := unifSpec + W) (.inl 255) : OracleComp (unifSpec + W) (Fin 256))
      let bs ← sampleBytes n
      pure (UInt8.ofNat v.val :: bs)

theorem sampleBytes_length {ι : Type} {W : OracleSpec ι} (n : Nat) {bs : List UInt8}
    (h : bs ∈ support (sampleBytes (W := W) n)) : bs.length = n := by
  induction n generalizing bs with
  | zero => simp [eq_of_mem_support_pure ([] : List UInt8) h]
  | succ n ih =>
      obtain ⟨v, _, h1⟩ := mem_support_bind_peel _ _ h
      obtain ⟨rest, hrest, h2⟩ := mem_support_bind_peel _ _ h1
      rw [eq_of_mem_support_pure (UInt8.ofNat v.val :: rest) h2, List.length_cons, ih hrest]

/-- Option-lifting bind for `FunVM` operational semantics. -/
@[expose] def fOptBind {ι : Type} {W : OracleSpec ι} {α β : Type}
    (m : OracleComp (unifSpec + W) (Option α)) (k : α → OracleComp (unifSpec + W) (Option β)) :
    OracleComp (unifSpec + W) (Option β) :=
  m >>= fun | none => pure none | some a => k a

/-- Option-lifting map for `FunVM` operational semantics. -/
@[expose] def fOptMap {ι : Type} {W : OracleSpec ι} {α β : Type}
    (f : α → β) (m : OracleComp (unifSpec + W) (Option α)) :
    OracleComp (unifSpec + W) (Option β) :=
  m >>= fun | none => pure none | some a => pure (some (f a))

/-- Abstract oracle handler for `FStmt.oracle`: receives `(qSchema, aSchema, qVal, qCap, aCap)` and
produces `Option (ansVal × cost)` over `OracleComp (unifSpec + W)`. -/
abbrev OracleHandler {ι : Type} (W : OracleSpec ι) :=
  WireSchema → WireSchema → FVal → Nat → Nat → OracleComp (unifSpec + W) (Option (FVal × FCost))

/-- Pure deterministic semantics of atomic non-control, non-effectful `FStmt` primitives. -/
@[expose] def evalPureAtom (s : FStmt) (env : FEnv) : Option (FEnv × FCost) :=
  match s with
  | .mov d s => some (Function.update env d (env s), { steps := 1 })
  | .constUnit d => some (Function.update env d .unit, { steps := 1, heap := 1 })
  | .constBool d b => some (Function.update env d (.bool b), { steps := 1, heap := 2 })
  | .constNat d n => some (Function.update env d (.nat n), { steps := 1, heap := 2 })
  | .constZeroBytes d lv => match env lv with
      | .nat n => some (Function.update env d (.bytes (List.replicate n 0)),
          { steps := n + 1, heap := 2 + n }) | _ => none
  | .constBytesLit d bs =>
      some (Function.update env d (.bytes bs), { steps := bs.length + 1, heap := 2 + bs.length })
  | .natOp d op a b => match env a, env b with
      | .nat va, .nat vb => some (Function.update env d (op.eval va vb), { steps := 1, heap := 2 })
      | _, _ => none
  | .boolNot d s => match env s with
      | .bool b => some (Function.update env d (.bool !b), { steps := 1, heap := 2 }) | _ => none
  | .mkTuple d args => some (Function.update env d (.tuple (args.map env)),
      { steps := args.length + 1, heap := 2 + args.length })
  | .getField d s idx => match env s with
      | .tuple vs => (vs[idx]?).map fun v => (Function.update env d v, { steps := 1 }) | _ => none
  | .setField d s idx val => match env s with
      | .tuple vs => if idx < vs.length then
          some (Function.update env d (.tuple (vs.set idx (env val))),
            { steps := 1, bulk := vs.length, heap := 2 + vs.length }) else none
      | _ => none
  | .mkTag d t p => some (Function.update env d (.tagged t (env p)), { steps := 1, heap := 3 })
  | .getTag d s => match env s with
      | .tagged t _ => some (Function.update env d (.nat t), { steps := 1, heap := 2 }) | _ => none
  | .getPay d s => match env s with
      | .tagged _ v => some (Function.update env d v, { steps := 1 }) | _ => none
  | .mkNil d => some (Function.update env d (.list []), { steps := 1 })
  | .mkCons d hd tl => match env tl with
      | .list xs => some (Function.update env d (.list (env hd :: xs)), { steps := 1, heap := 3 })
      | _ => none
  | .isNil d s => match env s with
      | .list xs => some (Function.update env d (.bool xs.isEmpty), { steps := 1, heap := 2 })
      | _ => none
  | .head d s => match env s with
      | .list (x :: _) => some (Function.update env d x, { steps := 1 }) | _ => none
  | .tail d s => match env s with
      | .list (_ :: xs) => some (Function.update env d (.list xs), { steps := 1 }) | _ => none
  | .bytesLen d s => match env s with
      | .bytes bs => some (Function.update env d (.nat bs.length), { steps := 1, heap := 2 })
      | _ => none
  | .bytesEq d a b => match env a, env b with
      | .bytes ba, .bytes bb => some (Function.update env d (.bool (decide (ba = bb))),
          { steps := 1, bulk := min ba.length bb.length, heap := 2 }) | _, _ => none
  | .bytesLt d a b => match env a, env b with
      | .bytes ba, .bytes bb => some (Function.update env d (.bool (bytesLtBool ba bb)),
          { steps := 1, bulk := min ba.length bb.length, heap := 2 }) | _, _ => none
  | .bytesConcat d a b => match env a, env b with
      | .bytes ba, .bytes bb => some (Function.update env d (.bytes (ba ++ bb)),
          { steps := 1, bulk := ba.length + bb.length, heap := 2 + ba.length + bb.length })
      | _, _ => none
  | .bytesSlice d s off len => match env s, env off, env len with
      | .bytes bs, .nat o, .nat l => if o + l ≤ bs.length then
          some (Function.update env d (.bytes ((bs.drop o).take l)),
            { steps := 1, bulk := l, heap := 2 + l }) else none
      | _, _, _ => none
  | .bytesXor d a b => match env a, env b with
      | .bytes ba, .bytes bb => if ba.length = bb.length then
          some (Function.update env d (.bytes (List.zipWith (· ^^^ ·) ba bb)),
            { steps := ba.length + 1, heap := 2 + ba.length }) else none
      | _, _ => none
  | .bytesAt d s idx => match env s, env idx with
      | .bytes bs, .nat i =>
          (bs[i]?).map fun b => (Function.update env d (.nat b.toNat), { steps := 1, heap := 2 })
      | _, _ => none
  | .bytesOfByte d bv => match env bv with
      | .nat b => if b < 256 then
          some (Function.update env d (.bytes [UInt8.ofNat b]), { steps := 1, heap := 3 }) else none
      | _ => none
  | _ => none

/-- One structural evaluation layer for `FStmt`, delegating loop iterations and calls to `recEval`. -/
@[expose] def evalFStmtStep {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (p : FProg)
    (recEval : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) :
    FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))
  | .skip, env => pure (some (env, {}))
  | .seq s1 s2, env =>
      fOptBind (evalFStmtStep oracleSem p recEval s1 env) fun (env1, c1) =>
        fOptMap (fun (env2, c2) => (env2, c1 + c2)) (evalFStmtStep oracleSem p recEval s2 env1)
  | .ifTrue cond sT sE, env =>
      match env cond with
      | .bool true => fOptMap (fun (env', c) => (env', { steps := 1 } + c))
          (evalFStmtStep oracleSem p recEval sT env)
      | .bool false => fOptMap (fun (env', c) => (env', { steps := 1 } + c))
          (evalFStmtStep oracleSem p recEval sE env)
      | _ => pure none
  | .whileTrue cond body, env =>
      match env cond with
      | .bool false => pure (some (env, { steps := 1 }))
      | .bool true =>
          fOptBind (recEval body env) fun (env1, c1) =>
            fOptMap (fun (env2, c2) => (env2, { steps := 1 } + c1 + c2))
              (recEval (.whileTrue cond body) env1)
      | _ => pure none
  | .call dst fnId args, env =>
      match p[fnId]? with
      | some fn =>
          if args.length = fn.arity then
            fOptMap (fun (env', c) =>
                (Function.update env dst (env' 0), { steps := args.length + 2 } + c))
              (recEval fn.body (mkCalleeEnv (args.map env)))
          else pure none
      | none => pure none
  | .randBytes dst nBytes, env =>
      (sampleBytes (W := W) nBytes) >>= fun bs =>
        pure (some (Function.update env dst (.bytes bs),
          { steps := nBytes + 1, heap := 2 + nBytes }))
  | .oracle dst qSchema aSchema qVar qCapVar aCapVar, env =>
      match env qCapVar, env aCapVar with
      | .nat qCap, .nat aCap =>
          fOptMap (fun (ansVal, c) => (Function.update env dst ansVal, c))
            (oracleSem qSchema aSchema (env qVar) qCap aCap)
      | _, _ => pure none
  | s, env => pure (evalPureAtom s env)

/-- Fuel-indexed big-step operational semantics of `FunVM` over `OracleComp (unifSpec + W)`. Fuel is
decremented only at `whileTrue` loop iterations and `call` invocations. -/
@[expose] def evalFStmt {ι : Type} {W : OracleSpec ι}
    (oracleSem : OracleHandler W) (p : FProg) :
    Nat → FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))
  | 0, s, env => evalFStmtStep oracleSem p (fun _ _ => pure none) s env
  | fuel + 1, s, env => evalFStmtStep oracleSem p (evalFStmt oracleSem p fuel) s env

/-! ## 6. Compositional Evaluation and Fuel-Monotonicity Lemmas -/

section EvalLemmas

variable {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg)

theorem evalFStmt_skip (fuel : Nat) (env : FEnv) :
    evalFStmt oracleSem p fuel .skip env = pure (some (env, {})) := by cases fuel <;> rfl
theorem evalFStmt_seq (fuel : Nat) (s1 s2 : FStmt) (env : FEnv) :
    evalFStmt oracleSem p fuel (.seq s1 s2) env =
      fOptBind (evalFStmt oracleSem p fuel s1 env) fun (env1, c1) =>
        fOptMap (fun (env2, c2) => (env2, c1 + c2)) (evalFStmt oracleSem p fuel s2 env1) := by
  cases fuel <;> rfl
theorem evalFStmt_ifTrue_true (fuel : Nat) (cond : FVar) (sThen sElse : FStmt) (env : FEnv)
    (hc : env cond = .bool true) :
    evalFStmt oracleSem p fuel (.ifTrue cond sThen sElse) env =
      fOptMap (fun (env', c) => (env', { steps := 1 } + c))
        (evalFStmt oracleSem p fuel sThen env) := by
  cases fuel <;> simp only [evalFStmt, evalFStmtStep, hc]
theorem evalFStmt_ifTrue_false (fuel : Nat) (cond : FVar) (sThen sElse : FStmt) (env : FEnv)
    (hc : env cond = .bool false) :
    evalFStmt oracleSem p fuel (.ifTrue cond sThen sElse) env =
      fOptMap (fun (env', c) => (env', { steps := 1 } + c))
        (evalFStmt oracleSem p fuel sElse env) := by
  cases fuel <;> simp only [evalFStmt, evalFStmtStep, hc]
theorem evalFStmt_whileTrue_false (fuel : Nat) (cond : FVar) (body : FStmt) (env : FEnv)
    (hc : env cond = .bool false) :
    evalFStmt oracleSem p fuel (.whileTrue cond body) env = pure (some (env, { steps := 1 })) := by
  cases fuel <;> simp only [evalFStmt, evalFStmtStep, hc]
theorem evalFStmt_whileTrue_true (fuel : Nat) (cond : FVar) (body : FStmt) (env : FEnv)
    (hc : env cond = .bool true) :
    evalFStmt oracleSem p (fuel + 1) (.whileTrue cond body) env =
      fOptBind (evalFStmt oracleSem p fuel body env) fun (env1, c1) =>
        fOptMap (fun (env2, c2) => (env2, { steps := 1 } + c1 + c2))
          (evalFStmt oracleSem p fuel (.whileTrue cond body) env1) := by
  simp only [evalFStmt, evalFStmtStep, hc]
theorem evalFStmt_call (fuel : Nat) (dst fnId : Nat) (args : List FVar) (env : FEnv)
    {fn : FFunc} (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity) :
    evalFStmt oracleSem p (fuel + 1) (.call dst fnId args) env =
      fOptMap (fun (env', c) =>
          (Function.update env dst (env' 0), { steps := args.length + 2 } + c))
        (evalFStmt oracleSem p fuel fn.body (mkCalleeEnv (args.map env))) := by
  simp only [evalFStmt, evalFStmtStep, hfn, harity, ↓reduceIte]

private theorem no_none_of_fOptBind {α β : Type}
    {m : OracleComp (unifSpec + W) (Option α)} {k : α → OracleComp (unifSpec + W) (Option β)}
    (hno : none ∉ support (fOptBind m k)) :
    none ∉ support m ∧ ∀ a, some a ∈ support m → none ∉ support (k a) :=
  ⟨fun hm => hno ((mem_support_bind_iff m _ none).mpr ⟨none, hm, (mem_support_pure_iff _ _).mpr rfl⟩),
   fun a ha hk => hno ((mem_support_bind_iff m _ none).mpr ⟨some a, ha, hk⟩)⟩

private theorem no_none_of_fOptMap {α β : Type} {f : α → β}
    {m : OracleComp (unifSpec + W) (Option α)} (hno : none ∉ support (fOptMap f m)) :
    none ∉ support m :=
  fun hm => hno ((mem_support_bind_iff m _ none).mpr ⟨none, hm, (mem_support_pure_iff _ _).mpr rfl⟩)

private theorem evalFStmtStep_congr_of_no_none
    (rec1 rec2 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (hRec : ∀ s' env', none ∉ support (rec1 s' env') → rec2 s' env' = rec1 s' env')
    (s : FStmt) (env : FEnv)
    (hno : none ∉ support (evalFStmtStep oracleSem p rec1 s env)) :
    evalFStmtStep oracleSem p rec2 s env = evalFStmtStep oracleSem p rec1 s env := by
  induction s generalizing env with
  | seq s1 s2 ih1 ih2 =>
      dsimp only [evalFStmtStep] at hno ⊢
      obtain ⟨hno1, hno2⟩ := no_none_of_fOptBind hno
      unfold fOptBind
      rw [ih1 env hno1]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
      cases r with
      | none => exact absurd hr hno1
      | some ec1 => dsimp only; rw [ih2 ec1.1 (no_none_of_fOptMap (hno2 ec1 hr))]
  | ifTrue cond sT sE ihT ihE =>
      dsimp only [evalFStmtStep] at hno ⊢
      cases hc : env cond with
      | bool b =>
          rw [hc] at hno
          cases b <;> dsimp only at hno ⊢
          · rw [ihE env (no_none_of_fOptMap hno)]
          · rw [ihT env (no_none_of_fOptMap hno)]
      | _ => rfl
  | whileTrue cond body _ =>
      dsimp only [evalFStmtStep] at hno ⊢
      cases hc : env cond with
      | bool b =>
          rw [hc] at hno
          cases b with
          | false => rfl
          | true =>
              dsimp only at hno ⊢
              obtain ⟨hnoB, hnoL⟩ := no_none_of_fOptBind hno
              unfold fOptBind
              rw [hRec body env hnoB]
              refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
              cases r with
              | none => exact absurd hr hnoB
              | some ec1 =>
                  dsimp only
                  rw [hRec (.whileTrue cond body) ec1.1 (no_none_of_fOptMap (hnoL ec1 hr))]
      | _ => rfl
  | call dst fnId args =>
      dsimp only [evalFStmtStep] at hno ⊢
      cases hfn : p[fnId]? with
      | none => rfl
      | some fn =>
          rw [hfn] at hno; dsimp only at hno ⊢
          split_ifs at hno ⊢
          · rw [hRec fn.body (mkCalleeEnv (args.map env)) (no_none_of_fOptMap hno)]
          · rfl
  | _ => rfl

/-- Fuel monotonicity: if `evalFStmt` at `fuel1` never faults (`none ∉ support`), increasing fuel
to any `fuel2 ≥ fuel1` yields the identical `OracleComp`. -/
theorem evalFStmt_fuel_mono {fuel1 fuel2 : Nat} {s : FStmt} {env : FEnv}
    (hno : none ∉ support (evalFStmt oracleSem p fuel1 s env)) (hle : fuel1 ≤ fuel2) :
    evalFStmt oracleSem p fuel2 s env = evalFStmt oracleSem p fuel1 s env := by
  induction fuel1 generalizing fuel2 s env with
  | zero =>
      cases fuel2 with
      | zero => rfl
      | succ f2 =>
          exact evalFStmtStep_congr_of_no_none oracleSem p _ _
            (fun _ _ h => absurd ((mem_support_pure_iff _ _).mpr rfl) h) s env hno
  | succ f1 ih =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
          exact evalFStmtStep_congr_of_no_none oracleSem p _ _
            (fun s' env' h => ih h (by omega)) s env hno

end EvalLemmas

end Computational.Proofs.WordRAMVM.FunVM.Syntax
