/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.FunctionalizeBlock

import ProofLib.Arm64.Sep.Tactics

/-!
# Certified Static-Offset Block Functionalization & Secret-Independent Trace Extraction
(`ProofLib.Arm64.V5.FunctionalizeStatic`)

- **Layer / Role**: Untrusted AArch64 V5 metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Core Idea**:
  For straight-line memory + pure + SIMD blocks whose load/store addresses are static constant
  offsets `base[slot] + off` from block-parameter pointers or stack allocas, a decidable abstract
  interpreter (`checkStaticOps`) certifies at compile time (`by decide`):
  1. Every load/store address statically resolves to `(slot, off : Nat)` with `off + w.bytes ≤ len`
     and `off + w.bytes ≤ 2^64`;
  2. Every load reads exclusively initialized bytes (tracked via per-byte `initMask : List Bool`),
     and every store targets a writable slot and marks its written byte range initialized;
  3. Every `Op.isaRaw` is deterministic (and `.ditSafe` in CT mode).

  Once `checkStaticOps` succeeds (`by decide`), **zero** symbolic `(addr - base).toNat` address
  cancellations, **zero** `ptsToUninit` splits, **zero** `sep_perm`s, and **zero** `ptsTo_append`s
  are needed: execution lifts in a single step into `evalStaticOps` (indexing `FuncMem` directly by
  compile-time literal `(slot, off)`). In `.traced` CT mode, `staticOpsTrace` computes the exact
  hardware `List Arm64.Effect` solely from public buffer base pointers — syntactically independent
  of all secret buffer contents.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

public section

open _root_.Arm64 AtomSep AtomSep.Effects AtomSep.IPM ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. Static Abstract Values, Buffer Layouts, & Decidable Checker -/

/-- Static abstract value tracked per SSA variable during static-offset analysis. -/
inductive AbsStaticVal where
  | other
  | const64 (v : BitVec 64)
  | ptr (slot : Nat) (off : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Static descriptor for one `FuncMem` buffer slot: writability, fixed byte length, and per-byte
    initialization mask (`true` = guaranteed initialized). -/
structure StaticSlotSpec where
  writable : Bool
  len : Nat
  initMask : List Bool
  deriving DecidableEq, Repr, Inhabited

namespace StaticSlotSpec

/-- Static descriptor for a read-only initialized buffer of `len` bytes. -/
@[expose] def ro (len : Nat) : StaticSlotSpec :=
  { writable := false, len := len, initMask := List.replicate len true }

/-- Static descriptor for a writable fully-initialized buffer of `len` bytes. -/
@[expose] def rwInit (len : Nat) : StaticSlotSpec :=
  { writable := true, len := len, initMask := List.replicate len true }

/-- Static descriptor for a writable uninitialized buffer of `len` bytes. -/
@[expose] def rwUninit (len : Nat) : StaticSlotSpec :=
  { writable := true, len := len, initMask := List.replicate len false }

/-- Check that every byte in `[off, off + n)` is statically initialized. -/
@[expose] def rangeInit (s : StaticSlotSpec) (off n : Nat) : Bool :=
  decide (s.len ≤ 2 ^ 64 ∧ off + n ≤ s.len ∧ s.initMask.length = s.len) &&
    ((s.initMask.drop off).take n).all id

/-- Mark `[off, off + n)` as initialized in `s.initMask`. -/
@[expose] def markInit (s : StaticSlotSpec) (off n : Nat) : StaticSlotSpec :=
  { s with initMask := updateSlice s.initMask off (List.replicate n true) }

end StaticSlotSpec

/-- Resolved static address `(slot, off)` emitted per op by `checkStaticOps`. -/
abbrev StaticAddrHint := Option (Nat × Nat)

/-- Static abstract step for one `CorePureOp`. -/
@[expose] def stepStaticPure (allocaSlot : AllocaId → Option Nat) (aenv : List AbsStaticVal)
    (pop : CorePureOp) (args : List VarId) : AbsStaticVal :=
  let getA (i : Nat) : AbsStaticVal :=
    match args[i]? with
    | some v => aenv.getD v .other
    | none => .other
  match pop with
  | .const .w64 v => .const64 v
  | .allocaAddr a off =>
      if 0 ≤ off ∧ off.toNat < 2 ^ 64 then
        match allocaSlot a with
        | some slot => .ptr slot off.toNat
        | none => .other
      else .other
  | .bin .add .w64 =>
      match getA 0, getA 1 with
      | .ptr s off, .const64 c =>
          if off + c.toNat < 2 ^ 64 then .ptr s (off + c.toNat) else .other
      | .const64 c, .ptr s off =>
          if off + c.toNat < 2 ^ 64 then .ptr s (off + c.toNat) else .other
      | .const64 a, .const64 b => .const64 (a + b)
      | _, _ => .other
  | .bin .sub .w64 =>
      match getA 0, getA 1 with
      | .ptr s off, .const64 c =>
          if c.toNat ≤ off then .ptr s (off - c.toNat) else .other
      | .const64 a, .const64 b => .const64 (a - b)
      | _, _ => .other
  | _ => .other

/-- Decidable static-offset analyzer & checker over an op list:
    verifies every load/store resolves to a static `(slot, off)` with in-bounds initialized read
    or in-bounds writable store, and every `isaRaw` is deterministic (or `.ditSafe` when
    `ditOnly = true`, also forbidding `div`). Returns `(finalSpecs, finalAbsEnv, addrHints)`. -/
@[expose] def checkStaticOps (ditOnly : Bool) (allocaSlot : AllocaId → Option Nat)
    (specs : List StaticSlotSpec) (aenv : List AbsStaticVal) :
    List Op → Option (List StaticSlotSpec × List AbsStaticVal × List StaticAddrHint)
  | [] => some (specs, aenv, [])
  | op :: rest =>
      match op with
      | .pure pop args =>
          let okDiv :=
            if ditOnly then
              match pop with
              | .bin bop _ => !bop.isDiv
              | _ => true
            else true
          if !okDiv then none
          else
            let a' := stepStaticPure allocaSlot aenv pop args
            match checkStaticOps ditOnly allocaSlot specs (a' :: aenv) rest with
            | some (sp', ae', hs) => some (sp', ae', none :: hs)
            | none => none
      | .load w addrVar =>
          match aenv.getD addrVar .other with
          | .ptr slot off =>
              match specs[slot]? with
              | some sp =>
                  if sp.rangeInit off w.bytes then
                    match checkStaticOps ditOnly allocaSlot specs (.other :: aenv) rest with
                    | some (sp', ae', hs) => some (sp', ae', some (slot, off) :: hs)
                    | none => none
                  else none
              | none => none
          | _ => none
      | .store w addrVar _ =>
          match aenv.getD addrVar .other with
          | .ptr slot off =>
              match specs[slot]? with
              | some sp =>
                  if sp.writable && decide (sp.len ≤ 2 ^ 64 ∧ off + w.bytes ≤ sp.len ∧ sp.initMask.length = sp.len) then
                    let specs1 := specs.set slot (sp.markInit off w.bytes)
                    match checkStaticOps ditOnly allocaSlot specs1 aenv rest with
                    | some (sp', ae', hs) => some (sp', ae', some (slot, off) :: hs)
                    | none => none
                  else none
              | none => none
          | _ => none
      | .isaRaw id _ =>
          let rawOk := if ditOnly then isDitSafeDetArm64Raw id else isDetArm64Raw id
          if !rawOk then none
          else
            match arm64RawTable id with
            | some (_, _, retTys) =>
                match checkStaticOps ditOnly allocaSlot specs (List.replicate retTys.length .other ++ aenv) rest with
                | some (sp', ae', hs) => some (sp', ae', none :: hs)
                | none => none
            | none => none
      | _ => none

/-! ## 2. Static-Offset Pure Evaluator & Secret-Independent Trace Generator -/

/-- Pure static-offset single-op evaluator: reads/writes `FuncMem` directly at the compile-time
    certified `(slot, off : Nat)` without any runtime `(addr - base).toNat` subtraction! -/
@[expose] def evalStaticOp (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : Op) (hint : StaticAddrHint) (env : List Val) (mem : FuncMem) :
    Option (List Val × FuncMem) :=
  match op with
  | .pure pop args =>
      some (evalCorePureOpCtor symAddr ab tls pop (envGetList env args) :: env, mem)
  | .load w _ =>
      match hint with
      | some (slot, off) =>
          match mem[slot]? with
          | some c =>
              match c.readAt off w with
              | some v => some (v :: env, mem)
              | none => none
          | none => none
      | none => none
  | .store w _ valVar =>
      match hint with
      | some (slot, off) =>
          match mem[slot]? with
          | some c =>
              match c.writeAt off w (envGet env valVar) with
              | some c' => forceList (mem.set slot c') fun mem' => some (env, mem')
              | none => none
          | none => none
      | none => none
  | .isaRaw id args =>
      match arm64RawTable id, arm64RawDetEval id (envGetList env args) with
      | some (_, _, retTys), some outs =>
          if outs.length == retTys.length then some (outs.reverse ++ env, mem) else none
      | _, _ => none
  | _ => none

/-- Pure static-offset op-list evaluator. -/
@[expose] def evalStaticOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List Op → List StaticAddrHint → List Val → FuncMem → Option (List Val × FuncMem)
  | [], _, env, mem => some (env, mem)
  | op :: rest, hints, env, mem =>
      let (h, hRest) := match hints with | h :: t => (h, t) | [] => (none, [])
      match evalStaticOp symAddr ab tls op h env mem with
      | some (env', mem') => evalStaticOps symAddr ab tls rest hRest env' mem'
      | none => none

/-- Secret-independent hardware effect trace generated purely from public slot base pointers
    `bases : List (BitVec 64)` and compile-time `hints : List StaticAddrHint` (zero dependence
    on buffer contents or register values!). -/
@[expose] def staticOpsTrace (bases : List (BitVec 64)) :
    List Op → List StaticAddrHint → List _root_.Arm64.Effect
  | [], _ => []
  | op :: rest, hints =>
      let (h, hRest) := match hints with | h :: t => (h, t) | [] => (none, [])
      let evs :=
        match op, h with
        | .load w _, some (slot, off) =>
            [.memRead (bases.getD slot 0#64 + BitVec.ofNat 64 off) w.bytes]
        | .store w _ _, some (slot, off) =>
            [.memWrite (bases.getD slot 0#64 + BitVec.ofNat 64 off) w.bytes]
        | _, _ => []
      evs ++ staticOpsTrace bases rest hRest

/-! ## 3. Soundness Invariants & One-Time Metatheorems -/

/-- Agreement between a concrete `FuncCell` and its `StaticSlotSpec` + base pointer `base`. -/
@[expose] def FuncCellMatchesSpec (base : BitVec 64) (c : FuncCell) (sp : StaticSlotSpec) : Prop :=
  c.base = base ∧ c.len = sp.len ∧ sp.len ≤ 2 ^ 64 ∧ sp.initMask.length = sp.len ∧
  match c with
  | .ro _ _ _ => sp.writable = false
  | .rw _ obs =>
      ∀ i (hi : i < obs.length), sp.initMask[i]? = some true → (obs[i]'hi).isSome = true

/-- Pointwise agreement between `bases`, `mem`, and `specs`. -/
@[expose] def FuncMemMatchesSpecs (bases : List (BitVec 64)) (mem : FuncMem)
    (specs : List StaticSlotSpec) : Prop :=
  bases.length = specs.length ∧ mem.length = specs.length ∧
  ∀ slot (h : slot < specs.length) (hB : slot < bases.length) (hM : slot < mem.length),
    FuncCellMatchesSpec (bases[slot]'hB) (mem[slot]'hM) (specs[slot]'h)

/-- Agreement between runtime SSA values `env` and static abstract values `aenv`. -/
@[expose] def EnvMatchesStatic (bases : List (BitVec 64)) (env : List Val)
    (aenv : List AbsStaticVal) : Prop :=
  env.length = aenv.length ∧
  ∀ v : VarId,
    match aenv.getD v .other with
    | .other => True
    | .const64 c => envGet env v = .int .w64 c
    | .ptr slot off =>
        slot < bases.length ∧ off < 2 ^ 64 ∧
        envGet env v = .int .w64 (bases.getD slot 0#64 + BitVec.ofNat 64 off)

/-- Agreement between concrete `ab : AllocaId → BitVec 64` and `allocaSlot : AllocaId → Option Nat`. -/
@[expose] def AllocaSlotsMatch (bases : List (BitVec 64)) (ab : AllocaId → BitVec 64)
    (allocaSlot : AllocaId → Option Nat) : Prop :=
  ∀ a slot, allocaSlot a = some slot → slot < bases.length ∧ ab a = bases.getD slot 0#64

private theorem envMatchesStatic_cons {bases : List (BitVec 64)} {env : List Val}
    {aenv : List AbsStaticVal} {v : Val} {a : AbsStaticVal}
    (hEnv : EnvMatchesStatic bases env aenv)
    (hHead : match a with
             | .other => True
             | .const64 c => v = .int .w64 c
             | .ptr slot off =>
                 slot < bases.length ∧ off < 2 ^ 64 ∧
                 v = .int .w64 (bases.getD slot 0#64 + BitVec.ofNat 64 off)) :
    EnvMatchesStatic bases (v :: env) (a :: aenv) := by
  refine ⟨by simp [hEnv.1], fun idx => ?_⟩
  cases idx with
  | zero =>
      cases a with
      | other => trivial
      | const64 _ => simpa [envGet, List.getD] using hHead
      | ptr _ _ => simpa [envGet, List.getD] using hHead
  | succ k => simpa [envGet, List.getD] using hEnv.2 k

private theorem envMatchesStatic_append_other {bases : List (BitVec 64)} {env vs : List Val}
    {aenv : List AbsStaticVal}
    (hEnv : EnvMatchesStatic bases env aenv) :
    EnvMatchesStatic bases (vs ++ env) (List.replicate vs.length .other ++ aenv) := by
  induction vs with
  | nil => simpa using hEnv
  | cons x xs ih =>
      simp only [List.length_cons, List.replicate_succ, List.cons_append]
      exact envMatchesStatic_cons ih trivial

private theorem stepStaticPure_sound {bases : List (BitVec 64)}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {allocaSlot : AllocaId → Option Nat} {env : List Val} {aenv : List AbsStaticVal}
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hEnv : EnvMatchesStatic bases env aenv) (pop : CorePureOp) (args : List VarId) :
    let v := evalCorePureOp symAddr ab tls pop (envGetList env args)
    match stepStaticPure allocaSlot aenv pop args with
    | .other => True
    | .const64 c => v = .int .w64 c
    | .ptr slot off =>
        slot < bases.length ∧ off < 2 ^ 64 ∧
        v = .int .w64 (bases.getD slot 0#64 + BitVec.ofNat 64 off) := by
  have hGet : ∀ (i : Nat),
      match (match args[i]? with | some idx => aenv[idx]?.getD AbsStaticVal.other | none => AbsStaticVal.other) with
      | AbsStaticVal.other => True
      | AbsStaticVal.const64 c => argAt (envGetList env args) i = Val.int .w64 c
      | AbsStaticVal.ptr slot off =>
          slot < bases.length ∧ off < 2 ^ 64 ∧
          argAt (envGetList env args) i = Val.int .w64 (bases.getD slot 0#64 + BitVec.ofNat 64 off) := by
    intro i
    cases hIdx : args[i]? with
    | none => trivial
    | some idx =>
        have hArg : argAt (envGetList env args) i = envGet env idx := by
          simp [argAt, envGetList, List.getD_eq_getElem?_getD, hIdx]
        rw [hArg]
        dsimp only []
        have h := hEnv.2 idx
        rw [List.getD_eq_getElem?_getD] at h
        cases hA : aenv[idx]?.getD AbsStaticVal.other <;> rw [hA] at h <;> exact h
  cases pop with
  | const w c =>
      cases w <;> simp [stepStaticPure, evalCorePureOp]
  | allocaAddr a off =>
      dsimp only [stepStaticPure]
      by_cases hOff : 0 ≤ off ∧ off.toNat < 2 ^ 64
      · simp only [hOff, and_self, ↓reduceIte]
        cases hAl : allocaSlot a with
        | none => trivial
        | some slot =>
            obtain ⟨hLt, hAb⟩ := hAlloca a slot hAl
            refine ⟨hLt, hOff.2, ?_⟩
            simp only [evalCorePureOp, hAb]
            congr 2
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
            have hNonNeg : 0 ≤ off := hOff.1
            have hMod : off.toNat < 2 ^ 64 := hOff.2
            have hInt : (off % ((2 ^ 64 : Nat) : Int)).toNat = off.toNat := by omega
            simpa [Nat.mod_eq_of_lt hMod] using hInt
      · simp only [hOff, ↓reduceIte]
  | bin bop w =>
      cases w with
      | w64 =>
          cases bop with
          | add =>
              dsimp only [stepStaticPure]
              simp only [List.getD_eq_getElem?_getD]
              have h0 := hGet 0
              have h1 := hGet 1
              cases hA0 : (match args[0]? with | some idx => aenv[idx]?.getD AbsStaticVal.other | none => AbsStaticVal.other) <;>
                cases hA1 : (match args[1]? with | some idx => aenv[idx]?.getD AbsStaticVal.other | none => AbsStaticVal.other)
              · trivial
              · trivial
              · trivial
              · trivial
              · simp only [hA0, hA1] at h0 h1
                simp only [evalCorePureOp, evalBinOp, h0, h1, Val.asInt, ↓reduceDIte]
              · rename_i c s off
                simp only [hA0, hA1] at h0 h1
                by_cases hSum : off + c.toNat < 2 ^ 64
                · simp only [hSum, ↓reduceIte]
                  rcases h1 with ⟨hLt, _, hEq1⟩
                  refine ⟨hLt, trivial, ?_⟩
                  simp only [evalCorePureOp, evalBinOp, h0, hEq1, Val.asInt, ↓reduceDIte,
                    List.getD_eq_getElem?_getD]
                  congr 1
                  rw [BitVec.add_comm c, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]
                  simp
                · simp only [hSum, ↓reduceIte]
              · trivial
              · rename_i s off c
                simp only [hA0, hA1] at h0 h1
                by_cases hSum : off + c.toNat < 2 ^ 64
                · simp only [hSum, ↓reduceIte]
                  rcases h0 with ⟨hLt, _, hEq0⟩
                  refine ⟨hLt, trivial, ?_⟩
                  simp only [evalCorePureOp, evalBinOp, hEq0, h1, Val.asInt, ↓reduceDIte,
                    List.getD_eq_getElem?_getD]
                  congr 1
                  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]
                  simp
                · simp only [hSum, ↓reduceIte]
              · trivial
          | sub =>
              dsimp only [stepStaticPure]
              simp only [List.getD_eq_getElem?_getD]
              have h0 := hGet 0
              have h1 := hGet 1
              cases hA0 : (match args[0]? with | some idx => aenv[idx]?.getD AbsStaticVal.other | none => AbsStaticVal.other) <;>
                cases hA1 : (match args[1]? with | some idx => aenv[idx]?.getD AbsStaticVal.other | none => AbsStaticVal.other)
              · trivial
              · trivial
              · trivial
              · trivial
              · simp only [hA0, hA1] at h0 h1
                simp only [evalCorePureOp, evalBinOp, h0, h1, Val.asInt, ↓reduceDIte]
              · trivial
              · trivial
              · rename_i s off c
                simp only [hA0, hA1] at h0 h1
                by_cases hLe : c.toNat ≤ off
                · simp only [hLe, ↓reduceIte]
                  rcases h0 with ⟨hLt, hOffLt, hEq0⟩
                  refine ⟨hLt, by omega, ?_⟩
                  simp only [evalCorePureOp, evalBinOp, hEq0, h1, Val.asInt, ↓reduceDIte,
                    List.getD_eq_getElem?_getD]
                  congr 1
                  have hSub : BitVec.ofNat 64 off - c = BitVec.ofNat 64 (off - c.toNat) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                    have hc := c.isLt
                    rw [Nat.mod_eq_of_lt hOffLt, Nat.mod_eq_of_lt (by omega : off - c.toNat < 2 ^ 64)]
                    omega
                  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, hSub]
                · simp only [hLe, ↓reduceIte]
              · trivial
          | _ => simp [stepStaticPure]
      | _ => simp [stepStaticPure]
  | _ => simp [stepStaticPure]

private theorem mapM_id_isSome_of_all_isSome (xs : List (Option (BitVec 8)))
    (h : ∀ i (hi : i < xs.length), (xs[i]'hi).isSome = true) :
    ∃ bs : List (BitVec 8), xs.mapM id = some bs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
      have h0 := h 0 (by simp)
      cases x with
      | none => simp at h0
      | some b =>
          obtain ⟨tl, htl⟩ := ih fun i hi => h (i + 1) (by simp; omega)
          exact ⟨b :: tl, by simp [List.mapM_cons, htl]⟩

private theorem funcCellMatchesSpec_readAt {base : BitVec 64} {c : FuncCell} {sp : StaticSlotSpec}
    {off : Nat} {w : MemW}
    (hMatch : FuncCellMatchesSpec base c sp)
    (hInit : sp.rangeInit off w.bytes = true) :
    ∃ v : Val, c.readAt off w = some v ∧ c.read (base + BitVec.ofNat 64 off) w = some v := by
  rcases hMatch with ⟨hBase, hLen, hLe, hMaskLen, hBody⟩
  unfold StaticSlotSpec.rangeInit at hInit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hInit
  rcases hInit with ⟨⟨_, hRange, _⟩, hAll⟩
  have hOffLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
  have hReadEq : c.read (base + BitVec.ofNat 64 off) w = c.readAt off w := by
    simp only [FuncCell.read, hBase, bv64_add_ofNat_sub_toNat base hOffLt]
  rw [hReadEq]
  cases c with
  | ro b dq bs =>
      simp only [FuncCell.len] at hLen
      refine ⟨Val.decodeLE w ((bs.drop off).take w.bytes), ?_, ?_⟩ <;>
        simp [FuncCell.readAt, hLen, hLe, hRange]
  | rw b obs =>
      simp only [FuncCell.len] at hLen
      have hSliceSome : ∀ i (hi : i < ((obs.drop off).take w.bytes).length),
          (((obs.drop off).take w.bytes)[i]'hi).isSome = true := by
        intro i hi
        have hiW : i < w.bytes := by
          simp only [List.length_take, List.length_drop] at hi; omega
        have hIdxLt : off + i < obs.length := by omega
        have hGetObs : ((obs.drop off).take w.bytes)[i]'hi = obs[off + i]'hIdxLt := by
          simp [List.getElem_take, List.getElem_drop]
        rw [hGetObs]
        apply hBody (off + i) hIdxLt
        have hMaskDrop : i < ((sp.initMask.drop off).take w.bytes).length := by
          simp only [List.length_take, List.length_drop]; omega
        have hMem : ((sp.initMask.drop off).take w.bytes)[i]'hMaskDrop ∈
            (sp.initMask.drop off).take w.bytes := List.getElem_mem hMaskDrop
        have hTrue := hAll _ hMem
        simp only [id_eq] at hTrue
        have hEqIdx : ((sp.initMask.drop off).take w.bytes)[i]'hMaskDrop =
            sp.initMask[off + i]'(by omega) := by
          simp [List.getElem_take, List.getElem_drop]
        rw [List.getElem?_eq_getElem (by omega), ← hEqIdx, hTrue]
      obtain ⟨bs, hMap⟩ := mapM_id_isSome_of_all_isSome ((obs.drop off).take w.bytes) hSliceSome
      refine ⟨Val.decodeLE w bs, ?_, ?_⟩ <;>
        simp [FuncCell.readAt, hLen, hLe, hRange, hMap]

private theorem funcCellMatchesSpec_writeAt {base : BitVec 64} {c : FuncCell} {sp : StaticSlotSpec}
    {off : Nat} {w : MemW} {v : Val}
    (hMatch : FuncCellMatchesSpec base c sp)
    (hWr : sp.writable = true)
    (hRange : off + w.bytes ≤ sp.len) :
    ∃ c' : FuncCell,
      c.writeAt off w v = some c' ∧
      c.write (base + BitVec.ofNat 64 off) w v = some c' ∧
      FuncCellMatchesSpec base c' (sp.markInit off w.bytes) := by
  rcases hMatch with ⟨hBase, hLen, hLe, hMaskLen, hBody⟩
  have hOffLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
  have hWriteEq : c.write (base + BitVec.ofNat 64 off) w v = c.writeAt off w v := by
    simp only [FuncCell.write, hBase, bv64_add_ofNat_sub_toNat base hOffLt]
  rw [hWriteEq]
  cases c with
  | ro _ _ _ => simp [hWr] at hBody
  | rw b obs =>
      simp only [FuncCell.base, FuncCell.len] at hBase hLen
      subst hBase
      let patch := (Val.encodeLE w v).map some
      have hPatchLen : patch.length = w.bytes := by simp [patch, Val.encodeLE_length]
      let obs' := updateSlice obs off patch
      have hObsLen : obs'.length = sp.len := by
        rw [updateSlice_length obs patch off (by omega), hLen]
      refine ⟨.rw b obs', ?_, ?_, ?_⟩
      · simp [FuncCell.writeAt, hLen, hLe, hRange, obs', patch]
      · simp [FuncCell.writeAt, hLen, hLe, hRange, obs', patch]
      · refine ⟨rfl, hObsLen, hLe, ?_, ?_⟩
        · simp only [StaticSlotSpec.markInit]
          rw [updateSlice_length sp.initMask (List.replicate w.bytes true) off (by simp; omega), hMaskLen]
        · intro i hi hMaskI
          have hMaskUpd : sp.markInit off w.bytes =
              { sp with initMask := sp.initMask.take off ++ List.replicate w.bytes true ++
                  sp.initMask.drop (off + w.bytes) } := by
            simp only [StaticSlotSpec.markInit]
            rw [updateSlice_eq_take_drop sp.initMask (List.replicate w.bytes true) off (by simp; omega)]
            simp only [List.length_replicate]
          have hObsUpd : obs' = obs.take off ++ patch ++ obs.drop (off + w.bytes) := by
            simp only [obs']
            rw [updateSlice_eq_take_drop obs patch off (by omega), hPatchLen]
          rw [hMaskUpd] at hMaskI
          by_cases hLt : i < off
          · have hTakeM : (sp.initMask.take off ++ List.replicate w.bytes true ++
                sp.initMask.drop (off + w.bytes))[i]? = sp.initMask[i]? := by
              rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
                List.getElem?_take_of_lt hLt]
            have hTakeO : obs'[i]'hi = obs[i]'(by omega) := by
              have hLenTake : (obs.take off).length = off := by simp; omega
              simp only [hObsUpd, List.append_assoc,
                List.getElem_append_left (show i < (obs.take off).length by omega), List.getElem_take]
            rw [hTakeM] at hMaskI
            rw [hTakeO]
            exact hBody i (by omega) hMaskI
          · by_cases hMid : i < off + w.bytes
            · have hO : obs'[i]'hi = patch[i - off]'(by omega) := by
                simp only [hObsUpd]
                have hLenTake : (obs.take off).length = off := by simp; omega
                rw [List.getElem_append_left (by simp [hLenTake, hPatchLen]; omega),
                  List.getElem_append_right (by omega)]
                simp [hLenTake]
              rw [hO]
              simp [patch]
            · have hLen1 : (sp.initMask.take off ++ List.replicate w.bytes true).length = off + w.bytes := by
                simp; omega
              have hDropM : (sp.initMask.take off ++ List.replicate w.bytes true ++
                  sp.initMask.drop (off + w.bytes))[i]? = sp.initMask[i]? := by
                rw [List.getElem?_append_right (by omega), hLen1, List.getElem?_drop]
                congr 1; omega
              have hDropO : obs'[i]'hi = obs[i]'(by omega) := by
                simp only [hObsUpd]
                have hLenO : (obs.take off ++ patch).length = off + w.bytes := by
                  simp [hPatchLen]; omega
                rw [List.getElem_append_right (by omega)]
                simp [hLenO, List.getElem_drop, show off + w.bytes + (i - (off + w.bytes)) = i by omega]
              rw [hDropM] at hMaskI
              rw [hDropO]
              exact hBody i (by omega) hMaskI

private theorem staticOps_eval_bridge {ditOnly : Bool}
    {bases : List (BitVec 64)} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {allocaSlot : AllocaId → Option Nat}
    {specs specs' : List StaticSlotSpec} {aenv aenv' : List AbsStaticVal}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val} {mem mem' : FuncMem}
    (hChk : checkStaticOps ditOnly allocaSlot specs aenv ops = some (specs', aenv', hints))
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hMem : FuncMemMatchesSpecs bases mem specs)
    (hEnv : EnvMatchesStatic bases env aenv)
    (hEv : evalStaticOps symAddr ab tls ops hints env mem = some (env', mem')) :
    (if ditOnly then checkCtFuncOps ops else checkFuncOps ops) = true ∧
    evalFuncOps symAddr ab tls ops (hints.map (Option.map Prod.fst)) env mem = some (env', mem') ∧
    (ditOnly = true →
      ∀ tr, evalCtFuncOps symAddr ab tls ops (hints.map (Option.map Prod.fst)) env mem tr =
        some (env', mem', tr ++ staticOpsTrace bases ops hints)) ∧
    FuncMemMatchesSpecs bases mem' specs' ∧
    EnvMatchesStatic bases env' aenv' := by
  induction ops generalizing specs aenv hints env mem with
  | nil =>
      simp only [checkStaticOps, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl, rfl⟩
      simp only [evalStaticOps, Option.some.injEq, Prod.mk.injEq] at hEv
      rcases hEv with ⟨rfl, rfl⟩
      refine ⟨by cases ditOnly <;> rfl, rfl, fun _ tr => by simp [evalCtFuncOps, staticOpsTrace], hMem, hEnv⟩
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          unfold checkStaticOps at hChk
          dsimp only [] at hChk
          have hOkDiv : (if ditOnly = true then
              match pop with
              | .bin bop _ => !bop.isDiv
              | _ => true
            else true) = true := by
            cases ditOnly with
            | false => rfl
            | true =>
                cases pop with
                | bin bop w =>
                    cases hb : bop.isDiv with
                    | false => simp [hb]
                    | true => simp [hb] at hChk
                | _ => rfl
          have hChk' : (match checkStaticOps ditOnly allocaSlot specs
              (stepStaticPure allocaSlot aenv pop args :: aenv) rest with
              | some (sp', ae', hs) => some (sp', ae', none :: hs)
              | none => none) = some (specs', aenv', hints) := by
            cases ditOnly with
            | false => simpa using hChk
            | true =>
                cases pop with
                | bin bop w =>
                    simp only [↓reduceIte, Bool.not_eq_true'] at hOkDiv
                    simpa [hOkDiv] using hChk
                | _ => simpa using hChk
          cases hRec : checkStaticOps ditOnly allocaSlot specs
              (stepStaticPure allocaSlot aenv pop args :: aenv) rest with
          | none => simp [hRec] at hChk'
          | some triple =>
              rcases triple with ⟨sp1, ae1, hs1⟩
              simp only [hRec] at hChk'
              injection hChk' with hEq
              injection hEq with hSpEq hPairEq
              injection hPairEq with hAeEq hHsEq
              subst hSpEq; subst hAeEq; subst hHsEq
              simp only [evalStaticOps, evalStaticOp, evalCorePureOpCtor_eq] at hEv
              have hEnv1 := envMatchesStatic_cons hEnv
                (stepStaticPure_sound (symAddr := symAddr) (tls := tls) hAlloca hEnv pop args)
              obtain ⟨hRestChk, hRestEv, hRestCt, hMem', hEnv'⟩ := ih hRec hMem hEnv1 hEv
              have hPopOk : (if ditOnly then checkCtFuncOp (.pure pop args) else checkFuncOp (.pure pop args)) = true := by
                cases ditOnly with
                | false => rfl
                | true =>
                    cases pop with
                    | bin bop w =>
                        simp only [↓reduceIte, Bool.not_eq_true'] at hOkDiv
                        simp [checkCtFuncOp, hOkDiv]
                    | _ => rfl
              refine ⟨by
                cases ditOnly with
                | false => simp only [Bool.false_eq_true, ↓reduceIte, checkFuncOps, List.all_cons, Bool.and_eq_true] at hPopOk hRestChk ⊢; exact ⟨hPopOk, hRestChk⟩
                | true => simp only [↓reduceIte, checkCtFuncOps, List.all_cons, Bool.and_eq_true] at hPopOk hRestChk ⊢; exact ⟨hPopOk, hRestChk⟩,
                by simpa [evalFuncOps, evalFuncOp] using hRestEv, ?_, hMem', hEnv'⟩
              intro hDit tr
              subst hDit
              have hCt := hRestCt rfl tr
              cases pop with
              | bin bop w =>
                  simp only [↓reduceIte, Bool.not_eq_true'] at hOkDiv
                  simpa [evalCtFuncOps, evalCtFuncOp, staticOpsTrace, hOkDiv] using hCt
              | _ => simpa [evalCtFuncOps, evalCtFuncOp, staticOpsTrace] using hCt
      | load w addrVar =>
          unfold checkStaticOps at hChk
          dsimp only [] at hChk
          rw [List.getD_eq_getElem?_getD] at hChk
          cases hA : aenv[addrVar]?.getD AbsStaticVal.other with
          | other => simp [hA] at hChk
          | const64 _ => simp [hA] at hChk
          | ptr slot off =>
              simp only [hA] at hChk
              cases hSp : specs[slot]? with
              | none => simp [hSp] at hChk
              | some sp =>
                  simp only [hSp] at hChk
                  cases hRangeInit : sp.rangeInit off w.bytes with
                  | false => simp [hRangeInit] at hChk
                  | true =>
                      simp only [hRangeInit, ↓reduceIte] at hChk
                      cases hRec : checkStaticOps ditOnly allocaSlot specs (.other :: aenv) rest with
                      | none => simp [hRec] at hChk
                      | some triple =>
                          rcases triple with ⟨sp1, ae1, hs1⟩
                          simp only [hRec] at hChk
                          injection hChk with hEq
                          injection hEq with hSpEq hPairEq
                          injection hPairEq with hAeEq hHsEq
                          subst hSpEq; subst hAeEq; subst hHsEq
                          have hAddr := hEnv.2 addrVar
                          rw [List.getD_eq_getElem?_getD, hA] at hAddr
                          rcases hAddr with ⟨hSlotBases, hOffLt, hAddrEq⟩
                          have hSlotSp : slot < specs.length := by
                            rcases List.getElem?_eq_some_iff.mp hSp with ⟨hLt, _⟩; exact hLt
                          have hMemLen : mem.length = specs.length := hMem.2.1
                          have hSlotMem : slot < mem.length := by omega
                          have hCellMatch := hMem.2.2 slot hSlotSp hSlotBases hSlotMem
                          have hSpEq2 : specs[slot]'hSlotSp = sp := (List.getElem?_eq_some_iff.mp hSp).2
                          rw [hSpEq2] at hCellMatch
                          have hBaseEq : bases[slot]'hSlotBases = bases.getD slot 0#64 := by
                            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSlotBases]
                          rw [hBaseEq] at hCellMatch
                          obtain ⟨v, hRdAt, hRdAddr⟩ := funcCellMatchesSpec_readAt hCellMatch hRangeInit
                          have hMemGet : mem[slot]? = some (mem[slot]'hSlotMem) :=
                            List.getElem?_eq_getElem hSlotMem
                          simp only [evalStaticOps, evalStaticOp, hMemGet, hRdAt] at hEv
                          have hEnv1 := envMatchesStatic_cons hEnv (v := v) (a := .other) trivial
                          obtain ⟨hRestChk, hRestEv, hRestCt, hMem', hEnv'⟩ := ih hRec hMem hEnv1 hEv
                          have hRdFuncAddr : mem.readAt slot (bases.getD slot 0#64 + BitVec.ofNat 64 off) w = some v := by
                            rw [FuncMem.readAt, hMemGet]; exact hRdAddr
                          have hFuncStep : evalFuncOps symAddr ab tls (.load w addrVar :: rest)
                              (List.map (Option.map Prod.fst) (some (slot, off) :: hs1)) env mem = some (env', mem') := by
                            simp only [List.map_cons, Option.map_some, evalFuncOps, evalFuncOp,
                              List.head?_cons, Option.join_some, List.tail_cons, hAddrEq, Val.as64, hRdFuncAddr]
                            exact hRestEv
                          refine ⟨by
                            cases ditOnly with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, checkFuncOps, checkFuncOp, List.all_cons, Bool.true_and] at hRestChk ⊢; exact hRestChk
                            | true => simp only [↓reduceIte, checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.true_and] at hRestChk ⊢; exact hRestChk,
                            hFuncStep, ?_, hMem', hEnv'⟩
                          intro hDit tr
                          subst hDit
                          have hCt := hRestCt rfl (tr ++ [.memRead (bases.getD slot 0#64 + BitVec.ofNat 64 off) w.bytes])
                          simp only [List.map_cons, Option.map_some, evalCtFuncOps, evalCtFuncOp, staticOpsTrace,
                            List.head?_cons, Option.join_some, List.tail_cons,
                            hAddrEq, Val.as64, hRdFuncAddr, List.cons_append, List.nil_append, List.append_assoc] at hCt ⊢
                          exact hCt
      | store w addrVar valVar =>
          unfold checkStaticOps at hChk
          dsimp only [] at hChk
          rw [List.getD_eq_getElem?_getD] at hChk
          cases hA : aenv[addrVar]?.getD AbsStaticVal.other with
          | other => simp [hA] at hChk
          | const64 _ => simp [hA] at hChk
          | ptr slot off =>
              simp only [hA] at hChk
              cases hSp : specs[slot]? with
              | none => simp [hSp] at hChk
              | some sp =>
                  simp only [hSp] at hChk
                  cases hWrCond : (sp.writable && decide (sp.len ≤ 2 ^ 64 ∧ off + w.bytes ≤ sp.len ∧ sp.initMask.length = sp.len)) with
                  | false =>
                      simp only [hWrCond, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases hChk
                  | true =>
                      simp only [hWrCond, ↓reduceIte] at hChk
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hWrCond
                      rcases hWrCond with ⟨hWritable, _, hRange, _⟩
                      cases hRec : checkStaticOps ditOnly allocaSlot (specs.set slot (sp.markInit off w.bytes)) aenv rest with
                      | none => simp [hRec] at hChk
                      | some triple =>
                          rcases triple with ⟨sp1, ae1, hs1⟩
                          simp only [hRec] at hChk
                          injection hChk with hEq
                          injection hEq with hSpEq hPairEq
                          injection hPairEq with hAeEq hHsEq
                          subst hSpEq; subst hAeEq; subst hHsEq
                          have hAddr := hEnv.2 addrVar
                          rw [List.getD_eq_getElem?_getD, hA] at hAddr
                          rcases hAddr with ⟨hSlotBases, hOffLt, hAddrEq⟩
                          have hSlotSp : slot < specs.length := by
                            rcases List.getElem?_eq_some_iff.mp hSp with ⟨hLt, _⟩; exact hLt
                          have hMemLen : mem.length = specs.length := hMem.2.1
                          have hSlotMem : slot < mem.length := by omega
                          have hCellMatch := hMem.2.2 slot hSlotSp hSlotBases hSlotMem
                          have hSpEq2 : specs[slot]'hSlotSp = sp := (List.getElem?_eq_some_iff.mp hSp).2
                          rw [hSpEq2] at hCellMatch
                          have hBaseEq : bases[slot]'hSlotBases = bases.getD slot 0#64 := by
                            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSlotBases]
                          rw [hBaseEq] at hCellMatch
                          obtain ⟨c', hWrAt, hWrAddr, hCellMatch'⟩ :=
                            funcCellMatchesSpec_writeAt (v := envGet env valVar) hCellMatch hWritable hRange
                          have hMemGet : mem[slot]? = some (mem[slot]'hSlotMem) :=
                            List.getElem?_eq_getElem hSlotMem
                          simp only [evalStaticOps, evalStaticOp, hMemGet, hWrAt, forceList_eq] at hEv
                          have hMem1 : FuncMemMatchesSpecs bases (mem.set slot c')
                              (specs.set slot (sp.markInit off w.bytes)) := by
                            refine ⟨by simp [hMem.1], by simp [hMem.2.1], fun j hj hBj hMj => ?_⟩
                            simp only [List.length_set] at hj hMj
                            by_cases hEq : j = slot
                            · subst hEq
                              simp only [List.getElem_set_self]
                              rwa [hBaseEq]
                            · simp only [List.getElem_set_ne (Ne.symm hEq)]
                              exact hMem.2.2 j hj hBj hMj
                          obtain ⟨hRestChk, hRestEv, hRestCt, hMem', hEnv'⟩ := ih hRec hMem1 hEnv hEv
                          have hWrFuncAddr : mem.writeAt slot (bases.getD slot 0#64 + BitVec.ofNat 64 off) w (envGet env valVar) =
                              some (mem.set slot c') := by
                            rw [FuncMem.writeAt, hMemGet]; simp only [hWrAddr, Option.map_some]
                          have hFuncStep : evalFuncOps symAddr ab tls (.store w addrVar valVar :: rest)
                              (List.map (Option.map Prod.fst) (some (slot, off) :: hs1)) env mem = some (env', mem') := by
                            simp only [List.map_cons, Option.map_some, evalFuncOps, evalFuncOp,
                              List.head?_cons, Option.join_some, List.tail_cons, hAddrEq, Val.as64, hWrFuncAddr]
                            exact hRestEv
                          refine ⟨by
                            cases ditOnly with
                            | false => simp only [Bool.false_eq_true, ↓reduceIte, checkFuncOps, checkFuncOp, List.all_cons, Bool.true_and] at hRestChk ⊢; exact hRestChk
                            | true => simp only [↓reduceIte, checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.true_and] at hRestChk ⊢; exact hRestChk,
                            hFuncStep, ?_, hMem', hEnv'⟩
                          intro hDit tr
                          subst hDit
                          have hCt := hRestCt rfl (tr ++ [.memWrite (bases.getD slot 0#64 + BitVec.ofNat 64 off) w.bytes])
                          simp only [List.map_cons, Option.map_some, evalCtFuncOps, evalCtFuncOp, staticOpsTrace,
                            List.head?_cons, Option.join_some, List.tail_cons,
                            hAddrEq, Val.as64, hWrFuncAddr, List.cons_append, List.nil_append, List.append_assoc] at hCt ⊢
                          exact hCt
      | isaRaw id args =>
          unfold checkStaticOps at hChk
          dsimp only [] at hChk
          cases hRawTrue : (if ditOnly then isDitSafeDetArm64Raw id else isDetArm64Raw id) with
          | false =>
              simp only [hRawTrue, Bool.not_false, ↓reduceIte] at hChk
              cases hChk
          | true =>
              simp only [hRawTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
              cases hTab : arm64RawTable id with
              | none => simp [hTab] at hChk
              | some t3 =>
                  rcases t3 with ⟨eff, timing, retTys⟩
                  simp only [hTab] at hChk
                  cases hRec : checkStaticOps ditOnly allocaSlot specs
                      (List.replicate retTys.length .other ++ aenv) rest with
                  | none => simp [hRec] at hChk
                  | some triple =>
                      rcases triple with ⟨sp1, ae1, hs1⟩
                      simp only [hRec] at hChk
                      injection hChk with hEq
                      injection hEq with hSpEq hPairEq
                      injection hPairEq with hAeEq hHsEq
                      subst hSpEq; subst hAeEq; subst hHsEq
                      simp only [evalStaticOps, evalStaticOp, hTab] at hEv
                      cases hDetEv : arm64RawDetEval id (envGetList env args) with
                      | none => simp [hDetEv] at hEv
                      | some outs =>
                          simp only [hDetEv] at hEv
                          cases hLenEq : (outs.length == retTys.length) with
                          | false => simp [hLenEq] at hEv
                          | true =>
                              simp only [hLenEq, ↓reduceIte] at hEv
                              have hOutsLen : outs.length = retTys.length := beq_iff_eq.mp hLenEq
                              have hRevLen : outs.reverse.length = outs.length := List.length_reverse
                              have hEnv1 : EnvMatchesStatic bases (outs.reverse ++ env)
                                  (List.replicate retTys.length .other ++ aenv) := by
                                rw [← hOutsLen, ← hRevLen]
                                exact envMatchesStatic_append_other hEnv
                              obtain ⟨hRestChk, hRestEv, hRestCt, hMem', hEnv'⟩ := ih hRec hMem hEnv1 hEv
                              refine ⟨?_, by simpa [evalFuncOps, evalFuncOp, hDetEv] using hRestEv, ?_, hMem', hEnv'⟩
                              · cases ditOnly with
                                | false =>
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hRawTrue hRestChk ⊢
                                    simp only [checkFuncOps, checkFuncOp, List.all_cons, Bool.and_eq_true]
                                    exact ⟨hRawTrue, hRestChk⟩
                                | true =>
                                    simp only [↓reduceIte] at hRawTrue hRestChk ⊢
                                    obtain ⟨_, hTabD, hNe⟩ := arm64RawTable_of_isDitSafeDetArm64Raw hRawTrue
                                    have hTr : isTracedDetArm64Raw id = true := by
                                      unfold isTracedDetArm64Raw; simp [hTabD, hNe]
                                    simp only [checkCtFuncOps, checkCtFuncOp, List.all_cons, Bool.and_eq_true]
                                    exact ⟨hTr, hRestChk⟩
                              · intro hDit tr
                                subst hDit
                                simp only [↓reduceIte] at hRawTrue
                                obtain ⟨_, hTabD, hNe⟩ := arm64RawTable_of_isDitSafeDetArm64Raw hRawTrue
                                have hCt := hRestCt rfl tr
                                simpa [evalCtFuncOps, evalCtFuncOp, staticOpsTrace, hTabD, hDetEv, hNe] using hCt
      | _ => simp [checkStaticOps] at hChk

/-- One-time `.erased` Static-Offset Straight-Line Block Functionalization Metatheorem:
    discharges all bounds, initialization, and address-offset arithmetic via `by decide` on
    `checkStaticOps`, lifting the entire block directly to `evalStaticOps`. -/
theorem wpOps_of_evalStaticOps {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {bases : List (BitVec 64)} {allocaSlot : AllocaId → Option Nat}
    {specs specs' : List StaticSlotSpec} {aenv aenv' : List AbsStaticVal}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val}
    {mem mem' : FuncMem} {k : List Val → SepProp} {F : SepProp}
    (hChk : checkStaticOps false allocaSlot specs aenv ops = some (specs', aenv', hints))
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hMem : FuncMemMatchesSpecs bases mem specs)
    (hEnv : EnvMatchesStatic bases env aenv)
    (hEv : evalStaticOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops hints env mem = some (env', mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ k env') :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit ops env k := by
  obtain ⟨hFuncChk, hFuncEv, _, _, _⟩ := staticOps_eval_bridge hChk hAlloca hMem hEnv hEv
  exact wpOps_of_evalFuncOps hFuncChk hFuncEv hK

/-- One-time `.traced` Constant-Time Static-Offset Block Functionalization Metatheorem:
    lifts a `.ditSafe` static-offset op list to `evalStaticOps` AND proves its exact hardware
    effect trace equals `staticOpsTrace bases ops hints` (syntactically independent of all
    secret buffer contents!). -/
theorem wpTracedOps_of_evalStaticOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {bases : List (BitVec 64)} {allocaSlot : AllocaId → Option Nat}
    {specs specs' : List StaticSlotSpec} {aenv aenv' : List AbsStaticVal}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val}
    {mem mem' : FuncMem} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {F : SepProp}
    (hChk : checkStaticOps true allocaSlot specs aenv ops = some (specs', aenv', hints))
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hMem : FuncMemMatchesSpecs bases mem specs)
    (hEnv : EnvMatchesStatic bases env aenv)
    (hEv : evalStaticOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      ops hints env mem = some (env', mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      k env' (tr ++ staticOpsTrace bases ops hints)) :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr k := by
  obtain ⟨hCtChk, _, hCtEv, _, _⟩ := staticOps_eval_bridge hChk hAlloca hMem hEnv hEv
  exact wpTracedOps_of_evalCtFuncOps hCtChk (hCtEv rfl tr) hK

/-! ## 4. Reusable Two-Buffer & Typed Read Helpers for Static-Offset Proofs -/

/-- Exact 64-bit little-endian read from a read-only `FuncCell.ro` slot. -/
theorem FuncCell.readAt_ro_w64 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hLen : bs.length ≤ 2 ^ 64) (h : off + 8 ≤ bs.length) :
    (FuncCell.ro base dq bs).readAt off .w64 = some (.int .w64 (Arm64.word64OfBytesLE bs off)) := by
  simp only [FuncCell.readAt, MemW.bytes, hLen, h, and_self, ↓reduceIte, Option.some.injEq,
    Val.decodeLE, Val.int.injEq, heq_eq_eq]
  simp only [Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have hDrop : ∀ k, k < 8 → ((bs.drop off).take 8)[k]? = bs[off + k]? := by
    intro k hk; rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
  have h0 := hDrop 0 (by omega); have h1 := hDrop 1 (by omega)
  have h2 := hDrop 2 (by omega); have h3 := hDrop 3 (by omega)
  have h4 := hDrop 4 (by omega); have h5 := hDrop 5 (by omega)
  have h6 := hDrop 6 (by omega); have h7 := hDrop 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add, h0, h1, h2, h3, h4, h5, h6, h7, Nat.add_assoc, and_self]

/-- Exact 128-bit little-endian read from a read-only `FuncCell.ro` slot. -/
theorem FuncCell.readAt_ro_w128 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hLen : bs.length ≤ 2 ^ 64) (h : off + 16 ≤ bs.length) :
    (FuncCell.ro base dq bs).readAt off .w128 = some (.v128 (AsmCore.word128OfBytesLE bs off)) := by
  simp only [FuncCell.readAt, MemW.bytes, hLen, h, and_self, ↓reduceIte, Option.some.injEq,
    Val.decodeLE, Val.v128.injEq]
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  have hDrop : ∀ k, k < 16 → ((bs.drop off).take 16)[k]? = bs[off + k]? := by
    intro k hk; rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
  have h0 := hDrop 0 (by omega); have h1 := hDrop 1 (by omega)
  have h2 := hDrop 2 (by omega); have h3 := hDrop 3 (by omega)
  have h4 := hDrop 4 (by omega); have h5 := hDrop 5 (by omega)
  have h6 := hDrop 6 (by omega); have h7 := hDrop 7 (by omega)
  have h8 := hDrop 8 (by omega); have h9 := hDrop 9 (by omega)
  have h10 := hDrop 10 (by omega); have h11 := hDrop 11 (by omega)
  have h12 := hDrop 12 (by omega); have h13 := hDrop 13 (by omega)
  have h14 := hDrop 14 (by omega); have h15 := hDrop 15 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Nat.add_assoc]

/-- Pack `(ptsTo inPtr dq bs ∗ ptsToUninit outPtr n)` into a 2-slot `FuncMem`. -/
theorem interpFuncMem_two_uninit_ro (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hn : n ≤ 2 ^ 64) :
    (ptsTo inPtr dq bs ∗ ptsToUninit outPtr n) ⊢
      (interpFuncMem arm64V4Arch.logic [FuncCell.ofUninit outPtr n, FuncCell.ro inPtr dq bs] ∗ emp) := by
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofUninit,
    interpOptBytes_none_replicate arm64V4Arch.logic outPtr n hn]
  change (ptsTo inPtr dq bs ∗ ptsToUninit outPtr n) ⊢
    ((ptsToUninit outPtr n ∗ (ptsTo inPtr dq bs ∗ emp)) ∗ emp)
  sep_perm

/-- Unpack a 2-slot `FuncMem` `[ofInit outPtr outBs, ro inPtr dq bs]` back to
    `ptsTo inPtr dq bs ∗ ptsTo outPtr .full outBs`. -/
theorem interpFuncMem_two_init_ro (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (outBs bs : List (BitVec 8)) (hLen : outBs.length ≤ 2 ^ 64) :
    (interpFuncMem arm64V4Arch.logic [FuncCell.ofInit outPtr outBs, FuncCell.ro inPtr dq bs] ∗ emp) ⊢
      (ptsTo inPtr dq bs ∗ ptsTo outPtr .full outBs) := by
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofInit,
    interpOptBytes_some_map arm64V4Arch.logic outPtr outBs hLen]
  change ((ptsTo outPtr .full outBs ∗ (ptsTo inPtr dq bs ∗ emp)) ∗ emp) ⊢
    (ptsTo inPtr dq bs ∗ ptsTo outPtr .full outBs)
  sep_perm

/-- Unpack a 2-slot `FuncMem` `[ofUninit outPtr n, ro inPtr dq bs]` back to
    `ptsToUninit outPtr n ∗ ptsTo inPtr dq bs`. -/
theorem interpFuncMem_two_uninit_ro_out (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ 2 ^ 64) :
    (interpFuncMem arm64V4Arch.logic [FuncCell.ofUninit outPtr n, FuncCell.ro inPtr dq bs] ∗ emp) ⊢
      (ptsToUninit outPtr n ∗ ptsTo inPtr dq bs) := by
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofUninit,
    interpOptBytes_none_replicate arm64V4Arch.logic outPtr n hn]
  change ((ptsToUninit outPtr n ∗ (ptsTo inPtr dq bs ∗ emp)) ∗ emp) ⊢
    (ptsToUninit outPtr n ∗ ptsTo inPtr dq bs)
  sep_perm

/-- Standard `FuncMemMatchesSpecs` witness for `[ofUninit outPtr n, ro inPtr dq bs]`. -/
theorem funcMemMatchesSpecs_two_uninit_ro (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (n m : Nat) (hn : n ≤ 2 ^ 64) (hbs : bs.length = m) (hm : m ≤ 2 ^ 64) :
    FuncMemMatchesSpecs [outPtr, inPtr] [FuncCell.ofUninit outPtr n, FuncCell.ro inPtr dq bs]
      [StaticSlotSpec.rwUninit n, StaticSlotSpec.ro m] := by
  refine ⟨rfl, rfl, fun slot hSlot hB hM => ?_⟩
  simp only [List.length_cons, List.length_nil] at hSlot
  rcases (by omega : slot = 0 ∨ slot = 1) with rfl | rfl
  · refine ⟨rfl, by simp [FuncCell.ofUninit, FuncCell.len, StaticSlotSpec.rwUninit], hn,
      by simp [StaticSlotSpec.rwUninit], fun i _ hM' => ?_⟩
    simp only [List.getElem_cons_zero, StaticSlotSpec.rwUninit, List.getElem?_replicate] at hM'
    split at hM' <;> cases hM'
  · exact ⟨rfl, by simp [FuncCell.len, StaticSlotSpec.ro, hbs], hm,
      by simp [StaticSlotSpec.ro], rfl⟩

/-- Standard `EnvMatchesStatic` witness for 2-pointer arguments `(outPtr, inPtr)` (reversed). -/
theorem envMatchesStatic_ptr2 (outPtr inPtr : BitVec 64) :
    EnvMatchesStatic [outPtr, inPtr] [.int .w64 inPtr, .int .w64 outPtr] [.ptr 1 0, .ptr 0 0] := by
  refine ⟨rfl, fun v => ?_⟩
  cases v with
  | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
  | succ k =>
      cases k with
      | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
      | succ _ => trivial

/-- Standard `EnvMatchesStatic` witness for `(outPtr, inPtr, extra)` (reversed). -/
theorem envMatchesStatic_ptr2_extra (outPtr inPtr : BitVec 64) (v2 : Val) :
    EnvMatchesStatic [outPtr, inPtr] [v2, .int .w64 inPtr, .int .w64 outPtr]
      [.other, .ptr 1 0, .ptr 0 0] := by
  refine ⟨rfl, fun v => ?_⟩
  cases v with
  | zero => trivial
  | succ k =>
      cases k with
      | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
      | succ j =>
          cases j with
          | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
          | succ _ => trivial

/-- Standard `EnvMatchesStatic` witness for 1-slot `(outPtr, extra...)` (reversed). -/
theorem envMatchesStatic_out_last (outPtr : BitVec 64) (vs : List Val) :
    EnvMatchesStatic [outPtr] (vs ++ [.int .w64 outPtr])
      (List.replicate vs.length .other ++ [.ptr 0 0]) := by
  have hBase : EnvMatchesStatic [outPtr] [.int .w64 outPtr] [.ptr 0 0] := by
    refine ⟨rfl, fun v => ?_⟩
    cases v with
    | zero => exact ⟨by simp, by simp, by simp [envGet]⟩
    | succ _ => trivial
  exact envMatchesStatic_append_other hBase

/-- Standard `FuncMemMatchesSpecs` witness for single uninitialized buffer `[ofUninit outPtr n]`. -/
theorem funcMemMatchesSpecs_one_uninit (outPtr : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) :
    FuncMemMatchesSpecs [outPtr] [FuncCell.ofUninit outPtr n] [StaticSlotSpec.rwUninit n] := by
  refine ⟨rfl, rfl, fun slot hSlot hB hM => ?_⟩
  simp only [List.length_cons, List.length_nil] at hSlot
  have h0 : slot = 0 := by omega
  subst h0
  refine ⟨rfl, by simp [FuncCell.ofUninit, FuncCell.len, StaticSlotSpec.rwUninit], hn,
    by simp [StaticSlotSpec.rwUninit], fun i _ hM' => ?_⟩
  simp only [List.getElem_cons_zero, StaticSlotSpec.rwUninit, List.getElem?_replicate] at hM'
  split at hM' <;> cases hM'

/-- Pack `ptsToUninit outPtr n ∗ F` into a 1-slot `FuncMem`. -/
theorem interpFuncMem_one_uninit (outPtr : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) (F : SepProp) :
    (ptsToUninit outPtr n ∗ F) ⊢
      (interpFuncMem arm64V4Arch.logic [FuncCell.ofUninit outPtr n] ∗ F) := by
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofUninit,
    interpOptBytes_none_replicate arm64V4Arch.logic outPtr n hn]
  change (ptsToUninit outPtr n ∗ F) ⊢ ((ptsToUninit outPtr n ∗ emp) ∗ F)
  sep_perm

/-- Unpack a 1-slot `FuncMem` `[ofInit outPtr outBs]` back to `ptsTo outPtr .full outBs ∗ F`. -/
theorem interpFuncMem_one_init (outPtr : BitVec 64) (outBs : List (BitVec 8))
    (hLen : outBs.length ≤ 2 ^ 64) (F : SepProp) :
    (interpFuncMem arm64V4Arch.logic [FuncCell.ofInit outPtr outBs] ∗ F) ⊢
      (ptsTo outPtr .full outBs ∗ F) := by
  simp only [interpFuncMem, interpFuncCell, FuncCell.ofInit,
    interpOptBytes_some_map arm64V4Arch.logic outPtr outBs hLen]
  change ((ptsTo outPtr .full outBs ∗ emp) ∗ F) ⊢ (ptsTo outPtr .full outBs ∗ F)
  sep_perm

/-! ## 5. Symbolic-Read Static Evaluator (Zero-`simp` `rfl` Reduction for Read-Only Buffers) -/

/-- Single-op static evaluator identical to `evalStaticOp`, except reads from `.ro` slots dispatch
    to a caller-supplied concrete oracle `roRead slot off w` so kernel reduction (`rfl`) never gets
    stuck on symbolic `List (BitVec 8)` input buffers. -/
@[expose] def evalStaticOpWithRo (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (roRead : Nat → Nat → MemW → Option Val)
    (op : Op) (hint : StaticAddrHint) (env : List Val) (mem : FuncMem) :
    Option (List Val × FuncMem) :=
  match op with
  | .load w _ =>
      match hint with
      | some (slot, off) =>
          match mem[slot]? with
          | some (.ro _ _ _) =>
              match roRead slot off w with
              | some v => some (v :: env, mem)
              | none => none
          | some c =>
              match c.readAt off w with
              | some v => some (v :: env, mem)
              | none => none
          | none => none
      | none => none
  | _ => evalStaticOp symAddr ab tls op hint env mem

/-- Op-list static evaluator with symbolic `.ro` read oracle `roRead`. -/
@[expose] def evalStaticOpsWithRo (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (roRead : Nat → Nat → MemW → Option Val) :
    List Op → List StaticAddrHint → List Val → FuncMem → Option (List Val × FuncMem)
  | [], _, env, mem => some (env, mem)
  | op :: rest, hints, env, mem =>
      let (h, hRest) := match hints with | h :: t => (h, t) | [] => (none, [])
      match evalStaticOpWithRo symAddr ab tls roRead op h env mem with
      | some (env', mem') => evalStaticOpsWithRo symAddr ab tls roRead rest hRest env' mem'
      | none => none

/-- Compositionality of `evalStaticOpsWithRo` across op-list concatenation (enables DAG-checkpoint
    splitting on large blocks with zero `wpOps` proof-term growth). -/
theorem evalStaticOpsWithRo_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (roRead : Nat → Nat → MemW → Option Val)
    (ops1 ops2 : List Op) (hints : List StaticAddrHint) (env : List Val) (mem : FuncMem) :
    evalStaticOpsWithRo symAddr ab tls roRead (ops1 ++ ops2) hints env mem =
      (evalStaticOpsWithRo symAddr ab tls roRead ops1 (hints.take ops1.length) env mem).bind
        fun p => evalStaticOpsWithRo symAddr ab tls roRead ops2 (hints.drop ops1.length) p.1 p.2 := by
  induction ops1 generalizing hints env mem with
  | nil => rfl
  | cons op rest ih =>
      cases hints with
      | nil =>
          simp only [List.cons_append, evalStaticOpsWithRo, List.take_nil, List.drop_nil,
            List.length_cons]
          cases evalStaticOpWithRo symAddr ab tls roRead op none env mem with
          | none => rfl
          | some p => dsimp only []; simpa [List.take_nil, List.drop_nil] using ih [] p.1 p.2
      | cons h t =>
          simp only [List.cons_append, evalStaticOpsWithRo, List.length_cons,
            List.take_succ_cons, List.drop_succ_cons]
          cases evalStaticOpWithRo symAddr ab tls roRead op h env mem with
          | none => rfl
          | some p => dsimp only []; exact ih t p.1 p.2

private theorem evalStaticOp_of_evalStaticOpWithRo
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {roRead : Nat → Nat → MemW → Option Val}
    {op : Op} {h : StaticAddrHint} {env env1 : List Val} {mem mem1 : FuncMem}
    (hRo : ∀ slot off w v base dq bs,
      mem[slot]? = some (.ro base dq bs) → roRead slot off w = some v →
      (FuncCell.ro base dq bs).readAt off w = some v)
    (hStep : evalStaticOpWithRo symAddr ab tls roRead op h env mem = some (env1, mem1)) :
    evalStaticOp symAddr ab tls op h env mem = some (env1, mem1) ∧
    (∀ slot off w v base dq bs,
      mem1[slot]? = some (.ro base dq bs) → roRead slot off w = some v →
      (FuncCell.ro base dq bs).readAt off w = some v) := by
  cases op with
  | pure pop args =>
      simp only [evalStaticOpWithRo, evalStaticOp, evalCorePureOpCtor_eq, Option.some.injEq, Prod.mk.injEq] at hStep ⊢
      rcases hStep with ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hRo⟩
  | load w addrVar =>
      cases h with
      | none => simp [evalStaticOpWithRo] at hStep
      | some p =>
          rcases p with ⟨slot, off⟩
          simp only [evalStaticOpWithRo] at hStep
          cases hM : mem[slot]? with
          | none => simp [hM] at hStep
          | some c =>
              cases c with
              | ro base dq bs =>
                  simp only [hM] at hStep
                  cases hR : roRead slot off w with
                  | none => simp [hR] at hStep
                  | some v =>
                      simp only [hR, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl⟩
                      have hRd := hRo slot off w v base dq bs hM hR
                      exact ⟨by simp [evalStaticOp, hM, hRd], hRo⟩
              | rw base obs =>
                  simp only [hM] at hStep
                  cases hR : (FuncCell.rw base obs).readAt off w with
                  | none => simp [hR] at hStep
                  | some v =>
                      simp only [hR, Option.some.injEq, Prod.mk.injEq] at hStep
                      rcases hStep with ⟨rfl, rfl⟩
                      exact ⟨by simp [evalStaticOp, hM, hR], hRo⟩
  | store w addrVar valVar =>
      simp only [evalStaticOpWithRo] at hStep
      refine ⟨hStep, fun s' o' w' v' b' dq' bs' hM1 hR' => ?_⟩
      cases h with
      | none => simp [evalStaticOp] at hStep
      | some p2 =>
          rcases p2 with ⟨sl, of⟩
          unfold evalStaticOp at hStep
          dsimp only [] at hStep
          cases hC : mem[sl]? with
          | none => simp [hC] at hStep
          | some c =>
              simp only [hC] at hStep
              cases hW : c.writeAt of w (envGet env valVar) with
              | none => rw [hW] at hStep; cases hStep
              | some c' =>
                  rw [hW] at hStep
                  simp only [forceList_eq, Option.some.injEq, Prod.mk.injEq] at hStep
                  rcases hStep with ⟨_, rfl⟩
                  by_cases hEq : s' = sl
                  · subst hEq
                    cases c with
                    | ro _ _ _ => simp [FuncCell.writeAt] at hW
                    | rw _ _ =>
                        simp only [FuncCell.writeAt] at hW
                        split at hW
                        · simp only [forceList_eq, Option.some.injEq] at hW
                          subst hW
                          have hLt : s' < mem.length := (List.getElem?_eq_some_iff.mp hC).1
                          rw [List.getElem?_set_self hLt] at hM1
                          cases hM1
                        · cases hW
                  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hM1
                    exact hRo s' o' w' v' b' dq' bs' hM1 hR'
  | isaRaw id args =>
      simp only [evalStaticOpWithRo] at hStep
      refine ⟨hStep, ?_⟩
      simp only [evalStaticOp] at hStep
      cases hT : arm64RawTable id with
      | none => simp [hT] at hStep
      | some t3 =>
          rcases t3 with ⟨_, _, retTys⟩
          cases hD : arm64RawDetEval id (envGetList env args) with
          | none => simp [hT, hD] at hStep
          | some outs =>
              simp only [hT, hD] at hStep
              split at hStep
              · simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                rcases hStep with ⟨_, rfl⟩; exact hRo
              · cases hStep
  | _ => simp [evalStaticOpWithRo, evalStaticOp] at hStep

/-- Bridge from `evalStaticOpsWithRo` to `evalStaticOps`: because `.ro` slots are never modified
    by `writeAt`, a one-directional soundness check on `roRead` suffices for the whole block. -/
theorem evalStaticOps_of_evalStaticOpsWithRo
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {roRead : Nat → Nat → MemW → Option Val}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val} {mem mem' : FuncMem}
    (hRo : ∀ slot off w v base dq bs,
      mem[slot]? = some (.ro base dq bs) → roRead slot off w = some v →
      (FuncCell.ro base dq bs).readAt off w = some v)
    (hEv : evalStaticOpsWithRo symAddr ab tls roRead ops hints env mem = some (env', mem')) :
    evalStaticOps symAddr ab tls ops hints env mem = some (env', mem') := by
  induction ops generalizing hints env mem with
  | nil => simpa [evalStaticOpsWithRo, evalStaticOps] using hEv
  | cons op rest ih =>
      simp only [evalStaticOpsWithRo] at hEv
      simp only [evalStaticOps]
      cases hStep : evalStaticOpWithRo symAddr ab tls roRead op
          (match hints with | h :: t => (h, t) | [] => (none, [])).1 env mem with
      | none => simp [hStep] at hEv
      | some p =>
          rcases p with ⟨env1, mem1⟩
          simp only [hStep] at hEv
          obtain ⟨hEq, hRo1⟩ := evalStaticOp_of_evalStaticOpWithRo hRo hStep
          simp only [hEq]
          exact ih hRo1 hEv

/-- One-time `.erased` Static-Offset Metatheorem via `evalStaticOpsWithRo` (`rfl`-reducible!). -/
theorem wpOps_of_evalStaticOpsWithRo {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {bases : List (BitVec 64)} {allocaSlot : AllocaId → Option Nat}
    {specs specs' : List StaticSlotSpec} {aenv aenv' : List AbsStaticVal}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val}
    {mem mem' : FuncMem} {k : List Val → SepProp} {F : SepProp}
    {roRead : Nat → Nat → MemW → Option Val}
    (hChk : checkStaticOps false allocaSlot specs aenv ops = some (specs', aenv', hints))
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hMem : FuncMemMatchesSpecs bases mem specs)
    (hEnv : EnvMatchesStatic bases env aenv)
    (hRo : ∀ slot off w v base dq bs,
      mem[slot]? = some (.ro base dq bs) → roRead slot off w = some v →
      (FuncCell.ro base dq bs).readAt off w = some v)
    (hEv : evalStaticOpsWithRo (A.symAddr envCtx) ab (A.tlsBase cfg) roRead ops hints env mem =
      some (env', mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ F) ⊢ k env') :
    (interpFuncMem arm64V4Arch.logic mem ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit ops env k :=
  wpOps_of_evalStaticOps hChk hAlloca hMem hEnv (evalStaticOps_of_evalStaticOpsWithRo hRo hEv) hK

/-- One-time `.traced` CT Static-Offset Metatheorem via `evalStaticOpsWithRo` (`rfl`-reducible!). -/
theorem wpTracedOps_of_evalStaticOpsWithRo
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {bases : List (BitVec 64)} {allocaSlot : AllocaId → Option Nat}
    {specs specs' : List StaticSlotSpec} {aenv aenv' : List AbsStaticVal}
    {ops : List Op} {hints : List StaticAddrHint} {env env' : List Val}
    {mem mem' : FuncMem} {tr : List _root_.Arm64.Effect}
    {k : List Val → List _root_.Arm64.Effect → SepProp} {F : SepProp}
    {roRead : Nat → Nat → MemW → Option Val}
    (hChk : checkStaticOps true allocaSlot specs aenv ops = some (specs', aenv', hints))
    (hAlloca : AllocaSlotsMatch bases ab allocaSlot)
    (hMem : FuncMemMatchesSpecs bases mem specs)
    (hEnv : EnvMatchesStatic bases env aenv)
    (hRo : ∀ slot off w v base dq bs,
      mem[slot]? = some (.ro base dq bs) → roRead slot off w = some v →
      (FuncCell.ro base dq bs).readAt off w = some v)
    (hEv : evalStaticOpsWithRo (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
      roRead ops hints env mem = some (env', mem'))
    (hK : (interpFuncMem arm64V4Arch.logic mem' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      k env' (tr ++ staticOpsTrace bases ops hints)) :
    (interpFuncMem arm64V4Arch.logic mem ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedOps arm64TracedArch envCtx cfg callRec callInd ab onExit ops env tr k :=
  wpTracedOps_of_evalStaticOps hChk hAlloca hMem hEnv (evalStaticOps_of_evalStaticOpsWithRo hRo hEv) hK

/-- Read-only 64-bit word-array oracle for `evalStaticOpsWithRo` on slot `roSlot`:
    serves 8-byte-aligned `.w64` loads from `vals` via `vals[off / 8]?`. -/
@[expose] def roReadU64s (roSlot : Nat) (vals : List (BitVec 64))
    (slot off : Nat) (w : MemW) : Option Val :=
  match w with
  | .w64 =>
      if slot == roSlot && off % 8 == 0 then
        (vals[off / 8]?).map (Val.int .w64)
      else none
  | _ => none

/-- Soundness of `roReadU64s 1 vals` on the 2-slot memory `[FuncCell.ofUninit out n, FuncCell.ro inPtr dq bs]`. -/
theorem roReadU64s_sound_two_uninit_ro (out inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (n : Nat) (vals : List (BitVec 64))
    (hLen : bs.length ≤ 2 ^ 64)
    (hVals : ∀ i (hi : i < vals.length),
      8 * i + 8 ≤ bs.length ∧ vals[i]'hi = Arm64.word64OfBytesLE bs (8 * i)) :
    ∀ slot off w v base dq' bs',
      ([FuncCell.ofUninit out n, FuncCell.ro inPtr dq bs])[slot]? = some (.ro base dq' bs') →
      roReadU64s 1 vals slot off w = some v →
      (FuncCell.ro base dq' bs').readAt off w = some v := by
  intro slot off w v base dq' bs' hM hR
  cases w with
  | w64 =>
      cases slot with
      | zero => simp [FuncCell.ofUninit] at hM
      | succ s =>
          cases s with
          | succ _ => simp at hM
          | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                FuncCell.ro.injEq] at hM
              rcases hM with ⟨rfl, rfl, rfl⟩
              simp only [roReadU64s, beq_self_eq_true, Bool.true_and] at hR
              split at hR
              · rename_i hMod
                have hMod0 : off % 8 = 0 := beq_iff_eq.mp hMod
                have hMul : 8 * (off / 8) = off := by omega
                cases hGet : vals[off / 8]? with
                | none => simp [hGet] at hR
                | some x =>
                    simp only [hGet, Option.map_some, Option.some.injEq] at hR
                    subst hR
                    obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hGet
                    obtain ⟨hInBnd, hWord⟩ := hVals (off / 8) hLt
                    rw [← hEq, hWord, hMul]
                    exact FuncCell.readAt_ro_w64 hLen (by omega)
              · cases hR
  | _ => simp [roReadU64s] at hR

end

end ProofLib.Arm64.V5
