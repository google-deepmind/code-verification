/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.MidProg.TracedRules
public import ProofLib.Arm64.V5.Arm64RawStep
public import ProofLib.Arm64.V5.Arm64CtBridge

import ProofLib.Arm64.Sep.Tactics

/-!
# Certified Block & Counted-Loop Functionalization Core (`ProofLib.Arm64.V5.FunctionalizeCore`)

- **Layer / Role**: Untrusted AArch64 V5 metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  1. **Unified Deterministic AArch64 Raw Evaluator**: `isDetArm64Raw`, `isDitSafeDetArm64Raw`,
     `arm64RawDetEval`, and one-time soundness `arm64RawDetEval_sound` covering all deterministic
     legacy crypto/integer/FP islands (`0..11`) and parameterized SIMD/FP islands (`≥ 0x100`,
     excluding nondeterministic `preserveLow64` `0x118`).
  2. **Mixed Init/Uninit Byte-Granular Functional Memory (`FuncCell`, `FuncMem`)**: fixed-index
     read-only (`ro`) and byte-option read-write (`rw`) buffer cells supporting uninitialized,
     initialized, and partially initialized writes/reads without splitting cells or shifting slot
     indices, with exact separation-logic bridges (`interpOptBytes_none_replicate`,
     `interpOptBytes_some_map`, `interpOptBytes_reclaim`) and single-op `.erased`/`.traced`
     soundness rules.
  3. **Decidable Static Slot-Routing & WHNF Helpers**: `AddrOrigin`, `inferOpsSlots`,
     `inferBlockSlots`, linear `updateSlice` / `forceList`, and constructor-exposing
     `evalCorePureOpCtor`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

public section

open _root_.Arm64 AtomSep AtomSep.Effects AtomSep.IPM ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. Unified Deterministic AArch64 Raw Island Evaluator -/

/-- Decidable check that `r : RawId` denotes a registered deterministic AArch64 pure-only island
    (all legacy IDs `0..11` plus deterministic `Arm64RawSimd` IDs `≥ 0x100`, excluding
    nondeterministic `preserveLow64` at `0x118`). -/
@[expose] def isDetArm64Raw (r : RawId) : Bool :=
  match arm64RawTable r with
  | some (.pureDet, _, _) => r != 0x118
  | _ => false

/-- Decidable check that `r : RawId` denotes a deterministic, hardware-DIT-safe AArch64 raw island
    (zero leakage events emitted in `.traced` constant-time mode). -/
@[expose] def isDitSafeDetArm64Raw (r : RawId) : Bool :=
  match arm64RawTable r with
  | some (.pureDet, .ditSafe, _) => r != 0x118
  | _ => false

/-- Decidable check that `r : RawId` denotes a deterministic AArch64 raw island safe under
    `.traced` mode (`.ditSafe` or `.leakInputs`, never `.varTime`). -/
@[expose] def isTracedDetArm64Raw (r : RawId) : Bool :=
  match arm64RawTable r with
  | some (.pureDet, .ditSafe, _) => r != 0x118
  | some (.pureDet, .leakInputs, _) => r != 0x118
  | _ => false

/-- Unified pure executable evaluator for all deterministic AArch64 `Op.isaRaw` islands:
    legacy crypto/SIMD/FP/high-mul IDs `0..11` plus every deterministic `Arm64RawSimd` island
    `≥ 0x100` (`≠ 0x118`). -/
@[expose] def arm64RawDetEval (r : RawId) (ins : List Val) : Option (List Val) :=
  match Arm64RawId.ofRawId? r with
  | some .aese =>
      match ins with
      | [.v128 vd, .v128 vn] => some [.v128 (evalAesOp .AESE vd vn)]
      | _ => none
  | some .aesd =>
      match ins with
      | [.v128 vd, .v128 vn] => some [.v128 (evalAesOp .AESD vd vn)]
      | _ => none
  | some .aesmc =>
      match ins with
      | [.v128 vn] => some [.v128 (evalAesOp .AESMC 0#128 vn)]
      | _ => none
  | some .aesimc =>
      match ins with
      | [.v128 vn] => some [.v128 (evalAesOp .AESIMC 0#128 vn)]
      | _ => none
  | some .pmull64 =>
      match ins with
      | [.v128 vn, .v128 vm] => some [.v128 (evalPmull false true vn vm)]
      | _ => none
  | some .sha256h =>
      match ins with
      | [.v128 vd, .v128 vn, .v128 vm] => some [.v128 (sha256Hash vd vn vm true)]
      | _ => none
  | some .simdCnt16B =>
      match ins with
      | [.v128 vn] =>
          some [.v128 (mapSimdLanes true 8 vn (fun a =>
            BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))))]
      | _ => none
  | some .fdivF64 =>
      match ins with
      | [.v128 vn, .v128 vm] =>
          some [.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .fsqrtF64 =>
      match ins with
      | [.v128 vn] =>
          some [.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128)]
      | _ => none
  | some .smulh =>
      match ins with
      | [.int .w64 vn, .int .w64 vm] =>
          some [.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64)]
      | _ => none
  | some .umulh =>
      match ins with
      | [.int .w64 vn, .int .w64 vm] =>
          some [.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64)]
      | _ => none
  | some .simdSqadd16B =>
      match ins with
      | [.v128 vn, .v128 vm, .v128 _vd] =>
          some [.v128 (zipSimdLanes true 8 vn vm (fun a b =>
            aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false))]
      | _ => none
  | none =>
      if 0x100 ≤ r && r ≠ 0x118 then arm64RawSimdEval r ins else none

private theorem arm64RawId_eq_toRawId {r : RawId} {id : Arm64RawId}
    (h : Arm64RawId.ofRawId? r = some id) : r = id.toRawId := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [Arm64RawId.ofRawId?, Option.some.injEq] at h
      subst h; rfl
  | n + 12 => simp [Arm64RawId.ofRawId?] at h

private theorem arm64RawDetEval_of_legacy {r : RawId} {id : Arm64RawId}
    (hId : Arm64RawId.ofRawId? r = some id) {ins outs : List Val}
    (hEv : arm64RawDetEval r ins = some outs) (cfg : Arm64CallCfg) (outs' : List Val)
    (hRel : arm64RawRel cfg r ins outs') : outs' = outs := by
  have hr : r = id.toRawId := arm64RawId_eq_toRawId hId
  subst hr
  unfold arm64RawDetEval at hEv
  cases id with
  | aese =>
      rcases (arm64RawRel_aese cfg ins outs').mp hRel with ⟨vd, vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | aesd =>
      rcases (arm64RawRel_aesd cfg ins outs').mp hRel with ⟨vd, vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | aesmc =>
      rcases (arm64RawRel_aesmc cfg ins outs').mp hRel with ⟨vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | aesimc =>
      rcases (arm64RawRel_aesimc cfg ins outs').mp hRel with ⟨vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | pmull64 =>
      rcases (arm64RawRel_pmull64 cfg ins outs').mp hRel with ⟨vn, vm, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | sha256h =>
      rcases (arm64RawRel_sha256h cfg ins outs').mp hRel with ⟨vd, vn, vm, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | simdCnt16B =>
      rcases (arm64RawRel_simdCnt16B cfg ins outs').mp hRel with ⟨vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | fdivF64 =>
      rcases (arm64RawRel_fdivF64 cfg ins outs').mp hRel with ⟨vn, vm, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | fsqrtF64 =>
      rcases (arm64RawRel_fsqrtF64 cfg ins outs').mp hRel with ⟨vn, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | smulh =>
      rcases (arm64RawRel_smulh cfg ins outs').mp hRel with ⟨vn, vm, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | umulh =>
      rcases (arm64RawRel_umulh cfg ins outs').mp hRel with ⟨vn, vm, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv
  | simdSqadd16B =>
      rcases (arm64RawRel_simdSqadd16B cfg ins outs').mp hRel with ⟨vn, vm, vd, rfl, rfl⟩
      simp only [Arm64RawId.toRawId, Arm64RawId.ofRawId?, Option.some.injEq] at hEv; exact hEv

/-- One-time determinism theorem for `arm64RawDetEval`: whenever `arm64RawDetEval r ins = some outs`,
    every output admitted by `arm64RawRel cfg r ins` equals `outs`. -/
theorem arm64RawDetEval_det {r : RawId} {ins outs : List Val}
    (hEv : arm64RawDetEval r ins = some outs) (cfg : Arm64CallCfg) (outs' : List Val)
    (hRel : arm64RawRel cfg r ins outs') : outs' = outs := by
  cases hId : Arm64RawId.ofRawId? r with
  | some id => exact arm64RawDetEval_of_legacy hId hEv cfg outs' hRel
  | none =>
      unfold arm64RawDetEval at hEv
      simp only [hId] at hEv
      split at hEv
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact arm64RawRel_simd_eq_of_eval cfg hCond.1 hRel hEv
      · cases hEv

/-- Extract `arm64RawTable r = some (.pureDet, timing, retTys)` from `isDetArm64Raw r = true`. -/
theorem arm64RawTable_of_isDetArm64Raw {r : RawId} (h : isDetArm64Raw r = true) :
    ∃ timing retTys, arm64RawTable r = some (.pureDet, timing, retTys) ∧ r ≠ 0x118 := by
  unfold isDetArm64Raw at h
  cases hTab : arm64RawTable r with
  | none => simp [hTab] at h
  | some triple =>
      rcases triple with ⟨eff, timing, retTys⟩
      cases eff with
      | pureDet =>
          simp only [hTab, bne_iff_ne, ne_eq] at h
          exact ⟨timing, retTys, rfl, h⟩
      | pureUndef => simp [hTab] at h

/-- Extract `arm64RawTable r = some (.pureDet, .ditSafe, retTys)` from `isDitSafeDetArm64Raw`. -/
theorem arm64RawTable_of_isDitSafeDetArm64Raw {r : RawId} (h : isDitSafeDetArm64Raw r = true) :
    ∃ retTys, arm64RawTable r = some (.pureDet, .ditSafe, retTys) ∧ r ≠ 0x118 := by
  unfold isDitSafeDetArm64Raw at h
  cases hTab : arm64RawTable r with
  | none => simp [hTab] at h
  | some triple =>
      rcases triple with ⟨eff, timing, retTys⟩
      cases eff <;> cases timing <;> simp [hTab] at h
      exact ⟨retTys, rfl, h⟩

/-- Extract `arm64RawTable r` metadata from `isTracedDetArm64Raw r = true`. -/
theorem arm64RawTable_of_isTracedDetArm64Raw {r : RawId} (h : isTracedDetArm64Raw r = true) :
    ∃ timing retTys,
      arm64RawTable r = some (.pureDet, timing, retTys) ∧
      (timing = .ditSafe ∨ timing = .leakInputs) ∧
      r ≠ 0x118 := by
  unfold isTracedDetArm64Raw at h
  cases hTab : arm64RawTable r with
  | none => simp [hTab] at h
  | some triple =>
      rcases triple with ⟨eff, timing, retTys⟩
      cases eff <;> cases timing <;> simp [hTab] at h
      · exact ⟨.ditSafe, retTys, rfl, Or.inl rfl, h⟩
      · exact ⟨.leakInputs, retTys, rfl, Or.inr rfl, h⟩

/-- `wpOp` `.erased` stepping lemma for any `[HasArm64Raw A]` using `arm64RawDetEval`. -/
theorem wpOp_isaRaw_arm64DetEval {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {id : RawId} {argVars : List VarId} {env outs : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hDet : isDetArm64Raw id = true)
    (hEv : arm64RawDetEval id (envGetList env argVars) = some outs)
    (hCont : P ⊢ k (outs.reverse ++ env)) :
    P ⊢ wpOp A .erased envCtx cfg ab onExit (.isaRaw id argVars) env k := by
  obtain ⟨timing, retTys, hTab, _⟩ := arm64RawTable_of_isDetArm64Raw hDet
  have hATab : A.rawTable id = some (.pureDet, timing, retTys) := by
    rw [hRaw.rawTable_eq]; exact hTab
  have hL : A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.isaRaw id argVars) env k) := by
    dsimp only [wpOp]
    rw [hATab]
    have hBody :
        A.logic.Entails P
          (A.logic.sepForallT fun outs' =>
            A.logic.sepImp
              (A.logic.pure (A.rawRel cfg id (envGetList env argVars) outs' ∧ outs'.length = retTys.length))
              (k (outs'.reverse ++ env))) := by
      refine A.logic.sepForallT_intro fun outs' => A.logic.sepImp_intro ?_
      rw [A.logic.sepConj_comm]
      refine A.logic.pure_sepConj_elim_left fun ⟨hRel, _⟩ => ?_
      obtain ⟨c, hc⟩ := hRaw.rawRel_imp cfg id (envGetList env argVars) outs' hRel
      have hEq := arm64RawDetEval_det hEv c outs' hc
      subst hEq
      rw [hRaw.logic_eq]; exact hCont
    cases timing <;> simp only [A.emitLeak_erased, A.logic.emp_sepConj] <;> exact hBody
  rw [hRaw.logic_eq] at hL; exact hL

/-! ## 2. Mixed Init/Uninit Byte-Granular Functional Memory (`FuncCell`, `FuncMem`) -/

/-- A fixed-slot functional memory region:
    - `ro base dq bs`: read-only initialized byte slice (`ptsTo base dq bs`);
    - `rw base obs`: full-ownership byte-option buffer (`Option (BitVec 8)` per byte), supporting
      uninitialized (`none`), initialized (`some b`), and arbitrary mixed writes/reads without
      splitting cells or shifting slot indices. -/
inductive FuncCell : Type where
  | ro (base : BitVec 64) (dq : Dfrac) (bytes : List (BitVec 8))
  | rw (base : BitVec 64) (bytes : List (Option (BitVec 8)))
  deriving DecidableEq, Repr

/-- Fixed-slot list of disjoint functional memory cells. -/
abbrev FuncMem := List FuncCell

namespace FuncCell

/-- Base virtual address of a `FuncCell`. -/
@[expose] def base : FuncCell → BitVec 64
  | .ro b _ _ => b
  | .rw b _ => b

/-- Byte length of a `FuncCell`. -/
@[expose] def len : FuncCell → Nat
  | .ro _ _ bs => bs.length
  | .rw _ obs => obs.length

/-- Construct a fully initialized writable `FuncCell` from `bs`. -/
@[expose] def ofInit (base : BitVec 64) (bs : List (BitVec 8)) : FuncCell :=
  .rw base (bs.map some)

/-- Construct a fully uninitialized writable `FuncCell` of length `n`. -/
@[expose] def ofUninit (base : BitVec 64) (n : Nat) : FuncCell :=
  .rw base (List.replicate n none)

/-- Extract the initialized byte list of a `FuncCell` when every byte is initialized. -/
@[expose] def toBytes? : FuncCell → Option (List (BitVec 8))
  | .ro _ _ bs => some bs
  | .rw _ obs => obs.mapM id

end FuncCell

/-- Separation-logic interpretation of a single optional byte at `addr`. -/
@[expose] def interpOptByte {Prop_ : Type} (L : IpmLogic Prop_) (addr : BitVec 64) :
    Option (BitVec 8) → Prop_
  | none => L.ptsToUninit addr 1
  | some b => L.ptsTo addr .full [b]

/-- Separation-logic interpretation of a contiguous list of optional bytes starting at `base`. -/
@[expose] def interpOptBytes {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64) :
    List (Option (BitVec 8)) → Prop_
  | [] => L.emp
  | ob :: rest => L.sepConj (interpOptByte L base ob) (interpOptBytes L (base + 1#64) rest)

/-- Separation-logic interpretation of a single `FuncCell`. -/
@[expose] def interpFuncCell {Prop_ : Type} (L : IpmLogic Prop_) : FuncCell → Prop_
  | .ro base dq bs => L.ptsTo base dq bs
  | .rw base obs => interpOptBytes L base obs

/-- Separation-logic interpretation of a `FuncMem`. -/
@[expose] def interpFuncMem {Prop_ : Type} (L : IpmLogic Prop_) : FuncMem → Prop_
  | [] => L.emp
  | c :: rest => L.sepConj (interpFuncCell L c) (interpFuncMem L rest)

private theorem bv64_add_one_add_ofNat (base : BitVec 64) (n : Nat) :
    (base + 1#64) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    ← BitVec.ofNat_add, Nat.add_comm 1 n]

private theorem bv64_add_sub_toNat_eq (base addr : BitVec 64) :
    base + BitVec.ofNat 64 (addr - base).toNat = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have hb := base.isLt
  have ha := addr.isLt
  omega

/-- Pure address subtraction cancellation: `((base + BitVec.ofNat 64 off) - base).toNat = off`. -/
theorem bv64_add_ofNat_sub_toNat (base : BitVec 64) {off : Nat} (hLt : off < 2 ^ 64) :
    ((base + BitVec.ofNat 64 off) - base).toNat = off := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb := base.isLt
  rw [Nat.mod_eq_of_lt hLt]
  omega

/-- Concatenation law for `interpOptBytes`. -/
theorem interpOptBytes_append {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (obs1 obs2 : List (Option (BitVec 8))) :
    interpOptBytes L base (obs1 ++ obs2) =
      L.sepConj (interpOptBytes L base obs1)
        (interpOptBytes L (base + BitVec.ofNat 64 obs1.length) obs2) := by
  induction obs1 generalizing base with
  | nil =>
      simp only [List.nil_append, List.length_nil, interpOptBytes, L.emp_sepConj]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | cons ob rest ih =>
      simp only [List.cons_append, List.length_cons, interpOptBytes]
      rw [ih (base + 1#64), bv64_add_one_add_ofNat, L.sepConj_assoc]

/-- Exact equivalence between `List.replicate len none` and `L.ptsToUninit base len`. -/
theorem interpOptBytes_none_replicate {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (len : Nat) (hLen : len ≤ 2 ^ 64) :
    interpOptBytes L base (List.replicate len none) = L.ptsToUninit base len := by
  induction len generalizing base with
  | zero => simp [interpOptBytes, L.ptsToUninit_zero]
  | succ n ih =>
      simp only [List.replicate_succ, interpOptBytes, interpOptByte]
      rw [ih (base + 1#64) (by omega)]
      have hAdd := L.ptsToUninit_add (addr := base) (n := 1) (m := n) (by omega)
      rw [Nat.add_comm 1 n] at hAdd
      exact hAdd.symm

/-- Exact equivalence between `bs.map some` and `L.ptsTo base .full bs`. -/
theorem interpOptBytes_some_map {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (bs : List (BitVec 8)) (hLen : bs.length ≤ 2 ^ 64) :
    interpOptBytes L base (bs.map some) = L.ptsTo base .full bs := by
  induction bs generalizing base with
  | nil => simp [interpOptBytes, L.ptsTo_nil]
  | cons b rest ih =>
      simp only [List.map_cons, interpOptBytes, interpOptByte, List.length_cons] at hLen ⊢
      rw [ih (base + 1#64) (by omega)]
      have hApp := L.ptsTo_append (addr := base) (dq := .full) (bs1 := [b]) (bs2 := rest) (by simp; omega)
      simpa using hApp.symm

/-- Any optional-byte buffer (uninit, initialized, or mixed) reclaims into `|==> ptsToUninit`. -/
theorem interpOptBytes_reclaim {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (hLen : obs.length ≤ 2 ^ 64) :
    L.Entails (interpOptBytes L base obs) (L.bupd (L.ptsToUninit base obs.length)) := by
  induction obs generalizing base with
  | nil =>
      simp only [interpOptBytes, List.length_nil, L.ptsToUninit_zero]
      exact L.bupd_intro L.emp
  | cons ob rest ih =>
      simp only [interpOptBytes, List.length_cons] at hLen ⊢
      have hHead : L.Entails (interpOptByte L base ob) (L.bupd (L.ptsToUninit base 1)) := by
        cases ob with
        | none => exact L.bupd_intro _
        | some b => exact L.ptsTo_uninit_of_full base [b]
      have hTail := ih (base + 1#64) (by omega)
      have hJoin := L.entails_trans (L.sepConj_mono hHead hTail) (L.bupd_sepConj _ _)
      have hAdd := L.ptsToUninit_add (addr := base) (n := 1) (m := rest.length) (by omega)
      rw [Nat.add_comm 1 rest.length] at hAdd
      rw [hAdd]
      exact hJoin

/-- Functional `interpOptBytes` implies `interpOptBytes` length bound when materialized; conversely
    reclaiming a `FuncCell.rw` directly produces `|==> ptsToUninit`. -/
theorem interpFuncCell_rw_reclaim {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (hLen : obs.length ≤ 2 ^ 64) :
    L.Entails (interpFuncCell L (.rw base obs)) (L.bupd (L.ptsToUninit base obs.length)) :=
  interpOptBytes_reclaim L base obs hLen

private theorem mapM_id_some_eq {obs : List (Option (BitVec 8))} {bs : List (BitVec 8)}
    (h : obs.mapM id = some bs) : obs = bs.map some := by
  induction obs generalizing bs with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; rfl
  | cons ob rest ih =>
      cases ob with
      | none => simp [List.mapM_cons] at h
      | some b =>
          simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def] at h
          cases hRest : rest.mapM id with
          | none => simp [hRest] at h
          | some tl =>
              simp only [hRest, Option.bind_some, Option.some.injEq] at h
              subst h
              simp [ih hRest]

private theorem mapM_id_length {obs : List (Option (BitVec 8))} {bs : List (BitVec 8)}
    (h : obs.mapM id = some bs) : bs.length = obs.length := by
  have hEq := mapM_id_some_eq h
  rw [hEq, List.length_map]

/-- Force the outer `List` spine in WHNF before passing to continuation `k`.
    Prevents call-by-name WHNF from building exponential `2^k` thunk trees across
    repeated in-place byte-buffer updates in `FuncCell.writeAt`. -/
@[expose] def forceList {α β : Type _} (xs : List α) (k : List α → β) : β :=
  match xs with
  | [] => k []
  | x :: rest => forceList rest fun rest' => k (x :: rest')

@[simp] theorem forceList_eq {α β : Type _} (xs : List α) (k : List α → β) :
    forceList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x rest ih => exact ih (fun rest' => k (x :: rest'))

/-- Linear one-pass functional slice update on a generic list (never duplicates `xs`). -/
@[expose] def updateSlice {α : Type} : List α → Nat → List α → List α
  | xs, _, [] => xs
  | [], _, _ => []
  | _ :: xs, 0, p :: ps => p :: updateSlice xs 0 ps
  | x :: xs, off + 1, ps => x :: updateSlice xs off ps

theorem updateSlice_eq_take_drop {α : Type} (xs patch : List α) (off : Nat)
    (hRange : off + patch.length ≤ xs.length) :
    updateSlice xs off patch = xs.take off ++ patch ++ xs.drop (off + patch.length) := by
  induction xs generalizing off patch with
  | nil =>
      cases patch with
      | nil => simp at hRange; subst hRange; rfl
      | cons _ _ => simp at hRange
  | cons x rest ih =>
      cases patch with
      | nil =>
          simp only [updateSlice, List.length_nil, Nat.add_zero, List.append_nil,
            List.take_append_drop]
      | cons p ps =>
          cases off with
          | zero =>
              simp only [updateSlice, List.take_zero, List.nil_append, List.cons_append,
                Nat.zero_add, List.length_cons, List.drop_succ_cons]
              have hRec := ih ps 0 (by simp at hRange; omega)
              simpa only [List.take_zero, List.nil_append, Nat.zero_add] using congrArg (p :: ·) hRec
          | succ o =>
              simp only [updateSlice, List.take_succ_cons, List.cons_append,
                Nat.succ_add, List.drop_succ_cons]
              have hRec := ih (p :: ps) o (by simp only [List.length_cons] at hRange ⊢; omega)
              simpa only [List.cons_append] using congrArg (x :: ·) hRec

theorem updateSlice_length {α : Type} (xs patch : List α) (off : Nat)
    (hRange : off + patch.length ≤ xs.length) :
    (updateSlice xs off patch).length = xs.length := by
  rw [updateSlice_eq_take_drop xs patch off hRange]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Pure read of `w` bytes at byte offset `off` from a single `FuncCell`. -/
@[expose] def FuncCell.readAt (c : FuncCell) (off : Nat) (w : MemW) : Option Val :=
  match c with
  | .ro _ _ bs =>
      if bs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ bs.length then
        some (Val.decodeLE w ((bs.drop off).take w.bytes))
      else none
  | .rw _ obs =>
      if obs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ obs.length then
        match ((obs.drop off).take w.bytes).mapM id with
        | some bs => some (Val.decodeLE w bs)
        | none => none
      else none

/-- Pure read of `w` bytes at address `addr` from a single `FuncCell`. -/
@[expose] def FuncCell.read (c : FuncCell) (addr : BitVec 64) (w : MemW) : Option Val :=
  c.readAt (addr - c.base).toNat w

/-- Pure write of `w` bytes of `v` at byte offset `off` into a single `FuncCell` (fixed slot,
    preserving length). -/
@[expose] def FuncCell.writeAt (c : FuncCell) (off : Nat) (w : MemW) (v : Val) : Option FuncCell :=
  match c with
  | .ro _ _ _ => none
  | .rw base obs =>
      if obs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ obs.length then
        forceList (updateSlice obs off ((Val.encodeLE w v).map some)) fun obs' =>
          some (.rw base obs')
      else none

/-- Pure write of `w` bytes of `v` at address `addr` into a single `FuncCell`. -/
@[expose] def FuncCell.write (c : FuncCell) (addr : BitVec 64) (w : MemW) (v : Val) :
    Option FuncCell :=
  c.writeAt (addr - c.base).toNat w v

/-- Indexed read from slot `slot` of `FuncMem`. -/
@[expose] def FuncMem.readAt (m : FuncMem) (slot : Nat) (addr : BitVec 64) (w : MemW) :
    Option Val :=
  match m[slot]? with
  | some c => c.read addr w
  | none => none

/-- Indexed write into slot `slot` of `FuncMem` (preserving `m.length` and all other slots). -/
@[expose] def FuncMem.writeAt (m : FuncMem) (slot : Nat) (addr : BitVec 64) (w : MemW) (v : Val) :
    Option FuncMem :=
  match m[slot]? with
  | some c => (c.write addr w v).map (m.set slot)
  | none => none

/-- Simplification of `FuncCell.read` on `.ro` at `base + BitVec.ofNat 64 off`. -/
theorem FuncCell.read_ro_add_ofNat (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (w : MemW) (hBound : bs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ bs.length) :
    (FuncCell.ro base dq bs).read (base + BitVec.ofNat 64 off) w =
      some (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
  have hLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
  simp only [FuncCell.read, FuncCell.base, FuncCell.readAt, bv64_add_ofNat_sub_toNat base hLt,
    hBound, hRange, and_self, ↓reduceIte]

/-- Simplification of `FuncCell.write` on `.rw` at `base + BitVec.ofNat 64 off`. -/
theorem FuncCell.write_rw_add_ofNat (base : BitVec 64) (obs : List (Option (BitVec 8)))
    (off : Nat) (w : MemW) (v : Val) (hBound : obs.length ≤ 2 ^ 64)
    (hRange : off + w.bytes ≤ obs.length) :
    (FuncCell.rw base obs).write (base + BitVec.ofNat 64 off) w v =
      some (.rw base (updateSlice obs off ((Val.encodeLE w v).map some))) := by
  have hLt : off < 2 ^ 64 := by have := w.bytes_pos; omega
  simp only [FuncCell.write, FuncCell.base, FuncCell.writeAt, bv64_add_ofNat_sub_toNat base hLt,
    hBound, hRange, and_self, ↓reduceIte, forceList_eq]

/-! ### 2a. Separation-Logic Focus & Single-Op Soundness for `FuncCell` / `FuncMem` -/

private theorem sepConj_swap_l {Prop_ : Type} (L : IpmLogic Prop_) (A B C : Prop_) :
    L.sepConj A (L.sepConj B C) = L.sepConj B (L.sepConj A C) := by
  rw [← L.sepConj_assoc, L.sepConj_comm A B, L.sepConj_assoc]

private theorem sepConj_pull_mid {Prop_ : Type} (L : IpmLogic Prop_) (A B C P : Prop_) :
    L.sepConj (L.sepConj A (L.sepConj B C)) P =
      L.sepConj B (L.sepConj A (L.sepConj C P)) := by
  rw [L.sepConj_assoc, L.sepConj_assoc, sepConj_swap_l L A B (L.sepConj C P)]

private theorem sepConj_restore_mid {Prop_ : Type} (L : IpmLogic Prop_) (A B C P : Prop_) :
    L.sepConj (L.sepConj A (L.sepConj C P)) B =
      L.sepConj (L.sepConj A (L.sepConj B C)) P := by
  rw [L.sepConj_comm, ← sepConj_pull_mid L A B C P]

private theorem interpFuncMem_append {Prop_ : Type} (L : IpmLogic Prop_) (m₁ m₂ : FuncMem) :
    interpFuncMem L (m₁ ++ m₂) = L.sepConj (interpFuncMem L m₁) (interpFuncMem L m₂) := by
  induction m₁ with
  | nil => simp only [List.nil_append, interpFuncMem, L.emp_sepConj]
  | cons c rest ih => simp only [List.cons_append, interpFuncMem, ih, L.sepConj_assoc]

theorem interpFuncMem_focusAt {Prop_ : Type} (L : IpmLogic Prop_) (m : FuncMem) (slot : Nat)
    {c : FuncCell} (h : m[slot]? = some c) :
    interpFuncMem L m =
      L.sepConj (interpFuncCell L c) (interpFuncMem L (m.take slot ++ m.drop (slot + 1))) := by
  induction m generalizing slot with
  | nil => simp at h
  | cons x rest ih =>
      cases slot with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h; simp [interpFuncMem]
      | succ k =>
          simp only [List.getElem?_cons_succ] at h
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, interpFuncMem]
          rw [ih k h, sepConj_swap_l L]

theorem interpFuncMem_set {Prop_ : Type} (L : IpmLogic Prop_) (m : FuncMem) (slot : Nat)
    {c : FuncCell} (h : m[slot]? = some c) (c' : FuncCell) :
    interpFuncMem L (m.set slot c') =
      L.sepConj (interpFuncCell L c') (interpFuncMem L (m.take slot ++ m.drop (slot + 1))) := by
  induction m generalizing slot with
  | nil => simp at h
  | cons x rest ih =>
      cases slot with
      | zero => simp [interpFuncMem]
      | succ k =>
          simp only [List.getElem?_cons_succ] at h
          simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons,
            List.cons_append, interpFuncMem]
          rw [ih k h, sepConj_swap_l L]

private theorem ptsTo_split3 {Prop_ : Type} (L : IpmLogic Prop_)
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off len : Nat}
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + len ≤ bs.length) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo base dq (bs.take off))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hDrop : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hEq : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← hDrop, List.take_append_drop]
  have hl0 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hl1 : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  conv => lhs; rw [hEq]
  rw [L.ptsTo_append (by simp only [List.length_append, List.length_drop, hl0, hl1]; omega), hl0,
    L.ptsTo_append (by simp only [List.length_drop, hl1]; omega), hl1,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem interpOptBytes_split3 {Prop_ : Type} (L : IpmLogic Prop_)
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {off len : Nat}
    (hRange : off + len ≤ obs.length) :
    interpOptBytes L base obs =
      L.sepConj (interpOptBytes L base (obs.take off))
        (L.sepConj (interpOptBytes L (base + BitVec.ofNat 64 off) ((obs.drop off).take len))
          (interpOptBytes L (base + BitVec.ofNat 64 (off + len)) (obs.drop (off + len)))) := by
  have hDrop : obs.drop off = (obs.drop off).take len ++ obs.drop (off + len) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hEq : obs = obs.take off ++ ((obs.drop off).take len ++ obs.drop (off + len)) := by
    rw [← hDrop, List.take_append_drop]
  have hl0 : (obs.take off).length = off := by simp [List.length_take]; omega
  have hl1 : ((obs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  conv => lhs; rw [hEq]
  rw [interpOptBytes_append, hl0, interpOptBytes_append, hl1,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem interpOptBytes_updateSlice {Prop_ : Type} (L : IpmLogic Prop_)
    {base : BitVec 64} {obs patch : List (Option (BitVec 8))} {off : Nat}
    (hRange : off + patch.length ≤ obs.length) :
    interpOptBytes L base (updateSlice obs off patch) =
      L.sepConj (interpOptBytes L base (obs.take off))
        (L.sepConj (interpOptBytes L (base + BitVec.ofNat 64 off) patch)
          (interpOptBytes L (base + BitVec.ofNat 64 (off + patch.length))
            (obs.drop (off + patch.length)))) := by
  rw [updateSlice_eq_take_drop obs patch off hRange, List.append_assoc]
  have hl0 : (obs.take off).length = off := by simp [List.length_take]; omega
  rw [interpOptBytes_append, hl0, interpOptBytes_append, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem memW_bytes_le16 (w : MemW) : w.bytes ≤ 16 := by
  cases w <;> decide

private theorem FuncCell.read_ro_eq_some {base addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {w : MemW} {v : Val}
    (h : (FuncCell.ro base dq bs).read addr w = some v) :
    bs.length ≤ 2 ^ 64 ∧ (addr - base).toNat + w.bytes ≤ bs.length ∧
    v = Val.decodeLE w ((bs.drop (addr - base).toNat).take w.bytes) := by
  simp only [FuncCell.read, FuncCell.base, FuncCell.readAt] at h
  by_cases h1 : bs.length ≤ 2 ^ 64
  · by_cases h2 : (addr - base).toNat + w.bytes ≤ bs.length
    · simp only [h1, h2, and_self, ↓reduceIte, Option.some.injEq] at h
      exact ⟨h1, h2, h.symm⟩
    · simp only [h1, h2, and_false, ↓reduceIte] at h; cases h
  · simp only [h1, false_and, ↓reduceIte] at h; cases h

private theorem FuncCell.read_rw_eq_some {base addr : BitVec 64}
    {obs : List (Option (BitVec 8))} {w : MemW} {v : Val}
    (h : (FuncCell.rw base obs).read addr w = some v) :
    ∃ bs : List (BitVec 8),
      obs.length ≤ 2 ^ 64 ∧ (addr - base).toNat + w.bytes ≤ obs.length ∧
      ((obs.drop (addr - base).toNat).take w.bytes).mapM id = some bs ∧
      v = Val.decodeLE w bs := by
  simp only [FuncCell.read, FuncCell.base, FuncCell.readAt] at h
  by_cases h1 : obs.length ≤ 2 ^ 64
  · by_cases h2 : (addr - base).toNat + w.bytes ≤ obs.length
    · simp only [h1, h2, and_self, ↓reduceIte] at h
      cases hMap : ((obs.drop (addr - base).toNat).take w.bytes).mapM id with
      | none => simp only [hMap] at h; cases h
      | some bs =>
          simp only [hMap, Option.some.injEq] at h
          exact ⟨bs, h1, h2, rfl, h.symm⟩
    · simp only [h1, h2, and_false, ↓reduceIte] at h; cases h
  · simp only [h1, false_and, ↓reduceIte] at h; cases h

private theorem FuncCell.write_rw_eq_some {base addr : BitVec 64}
    {obs : List (Option (BitVec 8))} {w : MemW} {v : Val} {c' : FuncCell}
    (h : (FuncCell.rw base obs).write addr w v = some c') :
    obs.length ≤ 2 ^ 64 ∧ (addr - base).toNat + w.bytes ≤ obs.length ∧
    c' = .rw base (updateSlice obs (addr - base).toNat ((Val.encodeLE w v).map some)) := by
  simp only [FuncCell.write, FuncCell.base, FuncCell.writeAt] at h
  by_cases h1 : obs.length ≤ 2 ^ 64
  · by_cases h2 : (addr - base).toNat + w.bytes ≤ obs.length
    · simp only [h1, h2, and_self, ↓reduceIte, forceList_eq, Option.some.injEq] at h
      exact ⟨h1, h2, h.symm⟩
    · simp only [h1, h2, and_false, ↓reduceIte] at h; cases h
  · simp only [h1, false_and, ↓reduceIte] at h; cases h

/-- Single-cell `.erased` soundness of `FuncCell.read` into `wpOp (.load w addrVar)`. -/
theorem FuncCell.read_wpOp_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {c : FuncCell} {w : MemW} {addrVar : VarId} {env : List Val} {v : Val}
    {k : List Val → Prop_} {R : Prop_}
    (hRd : c.read (envGet env addrVar).as64 w = some v)
    (hK : A.logic.Entails (A.logic.sepConj (interpFuncCell A.logic c) R) (k (v :: env))) :
    A.logic.Entails (A.logic.sepConj (interpFuncCell A.logic c) R)
      (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env k) := by
  let L := A.logic
  change L.Entails (L.sepConj (interpFuncCell L c) R)
    (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env k)
  rw [wpOp_load_erased_eq]
  refine L.entails_trans ?_ (uninitBupd_intro L _)
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  cases c with
  | ro base dq bs =>
      obtain ⟨hBound, hRange, hv⟩ := FuncCell.read_ro_eq_some hRd
      subst hv
      have hSplit := ptsTo_split3 L (base := base) (dq := dq) hBound hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      simp only [interpFuncCell] at hK ⊢
      rw [hSplit, sepConj_pull_mid L]
      refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ ((bs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes))
      refine L.pure_sepConj_intro_left (by simp only [List.length_take, List.length_drop]; omega) ?_
      refine L.sepConj_mono (L.entails_refl _) (L.sepImp_intro ?_)
      rw [sepConj_restore_mid L, ← hSplit]
      exact hK
  | rw base obs =>
      obtain ⟨bs, hBound, hRange, hMap, hv⟩ := FuncCell.read_rw_eq_some hRd
      subst hv
      have hBsLen : bs.length = w.bytes := by
        rw [mapM_id_length hMap, List.length_take, List.length_drop]; omega
      have hSplit := interpOptBytes_split3 L (base := base) (obs := obs) hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      have hMid : interpOptBytes L (envGet env addrVar).as64
          ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes) =
          L.ptsTo (envGet env addrVar).as64 .full bs := by
        have hW := memW_bytes_le16 w
        rw [mapM_id_some_eq hMap, interpOptBytes_some_map L (envGet env addrVar).as64 bs (by omega)]
      simp only [interpFuncCell] at hK ⊢
      rw [hSplit, hMid, sepConj_pull_mid L]
      refine L.entails_trans ?_ (L.sepExistsT_intro _ .full)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine L.pure_sepConj_intro_left hBsLen ?_
      refine L.sepConj_mono (L.entails_refl _) (L.sepImp_intro ?_)
      rw [sepConj_restore_mid L, ← hMid, ← hSplit]
      exact hK

/-- Single-cell `.erased` soundness of `FuncCell.write` into `wpOp (.store w addrVar valVar)`. -/
theorem FuncCell.write_wpOp_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {c c' : FuncCell} {w : MemW} {addrVar valVar : VarId} {env : List Val}
    {k : List Val → Prop_} {R : Prop_}
    (hWr : c.write (envGet env addrVar).as64 w (envGet env valVar) = some c')
    (hK : A.logic.Entails (A.logic.sepConj (interpFuncCell A.logic c') R) (k env)) :
    A.logic.Entails (A.logic.sepConj (interpFuncCell A.logic c) R)
      (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env k) := by
  let L := A.logic
  change L.Entails (L.sepConj (interpFuncCell L c) R)
    (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env k)
  rw [wpOp_store_erased_eq]
  cases c with
  | ro _ _ _ => simp [FuncCell.write, FuncCell.writeAt] at hWr
  | rw base obs =>
      obtain ⟨hBound, hRange, hc'⟩ := FuncCell.write_rw_eq_some hWr
      subst hc'
      have hSplit := interpOptBytes_split3 L (base := base) (obs := obs) hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      have hEncLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes := Val.encodeLE_length w _
      have hUpd := interpOptBytes_updateSlice L (base := base) (obs := obs)
        (patch := (Val.encodeLE w (envGet env valVar)).map some)
        (off := ((envGet env addrVar).as64 - base).toNat)
        (by rw [List.length_map, hEncLen]; exact hRange)
      rw [List.length_map, hEncLen, bv64_add_sub_toNat_eq] at hUpd
      have hMidLen : ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes).length = w.bytes := by
        simp only [List.length_take, List.length_drop]; omega
      have hRec := interpOptBytes_reclaim L (envGet env addrVar).as64
        ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes) (by omega)
      rw [hMidLen] at hRec
      simp only [interpFuncCell] at hK ⊢
      rw [hSplit, sepConj_pull_mid L]
      refine L.entails_trans (L.sepConj_mono hRec (L.entails_refl _)) ?_
      refine L.entails_trans (L.bupd_frame_r _ _) (L.bupd_mono ?_)
      refine L.sepConj_mono (L.sepOr_intro_left _ _) (L.sepImp_intro ?_)
      have hW := memW_bytes_le16 w
      rw [← interpOptBytes_some_map L (envGet env addrVar).as64 (Val.encodeLE w (envGet env valVar))
            (by rw [hEncLen]; omega),
        sepConj_restore_mid L, ← hUpd]
      exact hK

/-- Indexed `FuncMem` `.erased` soundness for `Op.load`. -/
theorem FuncMem.readAt_wpOp_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {m : FuncMem} {slot : Nat} {w : MemW} {addrVar : VarId} {env : List Val} {v : Val}
    {k : List Val → Prop_} {F : Prop_}
    (hRd : m.readAt slot (envGet env addrVar).as64 w = some v)
    (hK : A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic m) F) (k (v :: env))) :
    A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic m) F)
      (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env k) := by
  unfold FuncMem.readAt at hRd
  cases hGet : m[slot]? with
  | none => simp [hGet] at hRd
  | some c =>
      simp only [hGet] at hRd
      rw [interpFuncMem_focusAt A.logic m slot hGet, A.logic.sepConj_assoc] at hK ⊢
      exact FuncCell.read_wpOp_erased A envCtx cfg ab onExit hRd hK

/-- Indexed `FuncMem` `.erased` soundness for `Op.store`. -/
theorem FuncMem.writeAt_wpOp_erased {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {m m' : FuncMem} {slot : Nat} {w : MemW} {addrVar valVar : VarId} {env : List Val}
    {k : List Val → Prop_} {F : Prop_}
    (hWr : m.writeAt slot (envGet env addrVar).as64 w (envGet env valVar) = some m')
    (hK : A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic m') F) (k env)) :
    A.logic.Entails (A.logic.sepConj (interpFuncMem A.logic m) F)
      (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env k) := by
  unfold FuncMem.writeAt at hWr
  cases hGet : m[slot]? with
  | none => simp [hGet] at hWr
  | some c =>
      simp only [hGet] at hWr
      obtain ⟨c', hCell, rfl⟩ := Option.map_eq_some_iff.mp hWr
      rw [interpFuncMem_focusAt A.logic m slot hGet, A.logic.sepConj_assoc]
      rw [interpFuncMem_set A.logic m slot hGet c', A.logic.sepConj_assoc] at hK
      exact FuncCell.write_wpOp_erased A envCtx cfg ab onExit hCell hK

/-- Single-cell `.traced` soundness of `FuncCell.read` into `wpTracedOp arm64TracedArch`
    under `ctUnboundedCtx ∗ ditOwn .discarded true`. -/
theorem FuncCell.read_wpTracedOp_unbounded
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {c : FuncCell} {w : MemW} {addrVar : VarId} {env : List Val} {v : Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp} {R : SepProp}
    (hRd : c.read (envGet env addrVar).as64 w = some v)
    (hK : (interpFuncCell arm64V4Arch.logic c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
      k (v :: env) (tr ++ [.memRead (envGet env addrVar).as64 w.bytes])) :
    (interpFuncCell arm64V4Arch.logic c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar) env tr k := by
  let L := arm64V4Arch.logic
  let a := (envGet env addrVar).as64
  change (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
    effStep arm64TracedArch (.memRead a w) tr fun tr' => _
  unfold effStep
  change (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
    (arm64V4Arch.emitLeak .traced (.memRead a w) ∗ _)
  have hMint := arm64EmitLeak_traced_unbounded_mint (.memRead a w) rfl
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono hMint (Entails.refl (interpFuncCell L c ∗ R)))) ?_
  refine Entails.trans (by sep_perm :
    (((ctUnboundedCtx ∗ ditOwn .discarded true) ∗ arm64V4Arch.emitLeak .traced (.memRead a w)) ∗
      (interpFuncCell L c ∗ R)) ⊢
    (arm64V4Arch.emitLeak .traced (.memRead a w) ∗
      (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R))) ?_
  refine sepConj_mono_right _ ?_
  dsimp only []
  refine Entails.trans ?_ (L.sepOr_intro_left _ _)
  cases c with
  | ro base dq bs =>
      obtain ⟨hBound, hRange, hv⟩ := FuncCell.read_ro_eq_some hRd
      subst hv
      have hSplit := ptsTo_split3 L (base := base) (dq := dq) hBound hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      simp only [interpFuncCell] at hK ⊢
      change L.Entails (L.sepConj (L.ptsTo base dq bs) _) _
      rw [hSplit, sepConj_pull_mid L]
      refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ ((bs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes))
      refine L.pure_sepConj_intro_left (by simp only [List.length_take, List.length_drop]; omega) ?_
      refine L.sepConj_mono (L.entails_refl _) (L.sepImp_intro ?_)
      refine L.entails_trans (IpmLogic.entails_of_eq ?_) hK
      exact (sepConj_restore_mid L _ _ _ _).trans (congrArg (fun X => L.sepConj X _) hSplit.symm)
  | rw base obs =>
      obtain ⟨bs, hBound, hRange, hMap, hv⟩ := FuncCell.read_rw_eq_some hRd
      subst hv
      have hBsLen : bs.length = w.bytes := by
        rw [mapM_id_length hMap, List.length_take, List.length_drop]; omega
      have hSplit := interpOptBytes_split3 L (base := base) (obs := obs) hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      have hMid : interpOptBytes L (envGet env addrVar).as64
          ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes) =
          L.ptsTo (envGet env addrVar).as64 .full bs := by
        have hW := memW_bytes_le16 w
        rw [mapM_id_some_eq hMap, interpOptBytes_some_map L (envGet env addrVar).as64 bs (by omega)]
      simp only [interpFuncCell] at hK ⊢
      change L.Entails (L.sepConj (interpOptBytes L base obs) _) _
      rw [hSplit, hMid, sepConj_pull_mid L]
      refine L.entails_trans ?_ (L.sepExistsT_intro _ .full)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine L.pure_sepConj_intro_left hBsLen ?_
      refine L.sepConj_mono (L.entails_refl _) (L.sepImp_intro ?_)
      refine L.entails_trans (IpmLogic.entails_of_eq ?_) hK
      refine (congrArg (fun X => L.sepConj _ X) hMid.symm).trans ?_
      exact (sepConj_restore_mid L _ _ _ _).trans (congrArg (fun X => L.sepConj X _) hSplit.symm)

/-- Single-cell `.traced` soundness of `FuncCell.write` into `wpTracedOp arm64TracedArch`
    under `ctUnboundedCtx ∗ ditOwn .discarded true`. -/
theorem FuncCell.write_wpTracedOp_unbounded
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {c c' : FuncCell} {w : MemW} {addrVar valVar : VarId} {env : List Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp} {R : SepProp}
    (hWr : c.write (envGet env addrVar).as64 w (envGet env valVar) = some c')
    (hK : (interpFuncCell arm64V4Arch.logic c' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
      k env (tr ++ [.memWrite (envGet env addrVar).as64 w.bytes])) :
    (interpFuncCell arm64V4Arch.logic c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.store w addrVar valVar) env tr k := by
  let L := arm64V4Arch.logic
  let a := (envGet env addrVar).as64
  let v := envGet env valVar
  change (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
    effStep arm64TracedArch (.memWrite a w) tr fun tr' => _
  unfold effStep
  change (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R) ⊢
    (arm64V4Arch.emitLeak .traced (.memWrite a w) ∗ _)
  have hMint := arm64EmitLeak_traced_unbounded_mint (.memWrite a w) rfl
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono hMint (Entails.refl (interpFuncCell L c ∗ R)))) ?_
  refine Entails.trans (by sep_perm :
    (((ctUnboundedCtx ∗ ditOwn .discarded true) ∗ arm64V4Arch.emitLeak .traced (.memWrite a w)) ∗
      (interpFuncCell L c ∗ R)) ⊢
    (arm64V4Arch.emitLeak .traced (.memWrite a w) ∗
      (interpFuncCell L c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ R))) ?_
  refine sepConj_mono_right _ ?_
  dsimp only []
  cases c with
  | ro _ _ _ => simp [FuncCell.write, FuncCell.writeAt] at hWr
  | rw base obs =>
      obtain ⟨hBound, hRange, hc'⟩ := FuncCell.write_rw_eq_some hWr
      subst hc'
      have hSplit := interpOptBytes_split3 L (base := base) (obs := obs) hRange
      rw [bv64_add_sub_toNat_eq] at hSplit
      have hEncLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes := Val.encodeLE_length w _
      have hUpd := interpOptBytes_updateSlice L (base := base) (obs := obs)
        (patch := (Val.encodeLE w (envGet env valVar)).map some)
        (off := ((envGet env addrVar).as64 - base).toNat)
        (by rw [List.length_map, hEncLen]; exact hRange)
      rw [List.length_map, hEncLen, bv64_add_sub_toNat_eq] at hUpd
      have hMidLen : ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes).length = w.bytes := by
        simp only [List.length_take, List.length_drop]; omega
      have hRec := interpOptBytes_reclaim L (envGet env addrVar).as64
        ((obs.drop ((envGet env addrVar).as64 - base).toNat).take w.bytes) (by omega)
      rw [hMidLen] at hRec
      simp only [interpFuncCell] at hK ⊢
      change L.Entails (L.sepConj (interpOptBytes L base obs) _) _
      rw [hSplit, sepConj_pull_mid L]
      refine L.entails_trans (L.sepConj_mono hRec (L.entails_refl _)) ?_
      refine L.entails_trans (L.bupd_frame_r _ _) (L.bupd_mono ?_)
      refine L.sepConj_mono (L.sepOr_intro_left _ _) (L.sepImp_intro ?_)
      refine L.entails_trans (IpmLogic.entails_of_eq ?_) hK
      have hW := memW_bytes_le16 w
      have hMap := interpOptBytes_some_map L (envGet env addrVar).as64 (Val.encodeLE w (envGet env valVar))
        (by rw [hEncLen]; omega)
      refine (congrArg (fun X => L.sepConj _ X) hMap.symm).trans ?_
      exact (sepConj_restore_mid L _ _ _ _).trans (congrArg (fun X => L.sepConj X _) hUpd.symm)

/-- Indexed `FuncMem` `.traced` soundness for `Op.load` under `ctUnboundedCtx ∗ ditOwn`. -/
theorem FuncMem.readAt_wpTracedOp_unbounded
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {m : FuncMem} {slot : Nat} {w : MemW} {addrVar : VarId} {env : List Val} {v : Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp} {F : SepProp}
    (hRd : m.readAt slot (envGet env addrVar).as64 w = some v)
    (hK : (interpFuncMem arm64V4Arch.logic m ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      k (v :: env) (tr ++ [.memRead (envGet env addrVar).as64 w.bytes])) :
    (interpFuncMem arm64V4Arch.logic m ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.load w addrVar) env tr k := by
  unfold FuncMem.readAt at hRd
  cases hGet : m[slot]? with
  | none => simp [hGet] at hRd
  | some c =>
      simp only [hGet] at hRd
      rw [interpFuncMem_focusAt arm64V4Arch.logic m slot hGet] at hK ⊢
      let Rest := interpFuncMem arm64V4Arch.logic (m.take slot ++ m.drop (slot + 1))
      change ((interpFuncCell arm64V4Arch.logic c ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢ _
      change ((interpFuncCell arm64V4Arch.logic c ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢ _ at hK
      refine Entails.trans (by sep_perm :
        ((interpFuncCell arm64V4Arch.logic c ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
        (interpFuncCell arm64V4Arch.logic c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ (Rest ∗ F))) ?_
      exact FuncCell.read_wpTracedOp_unbounded (R := Rest ∗ F) hRd
        (Entails.trans (by sep_perm) hK)

/-- Indexed `FuncMem` `.traced` soundness for `Op.store` under `ctUnboundedCtx ∗ ditOwn`. -/
theorem FuncMem.writeAt_wpTracedOp_unbounded
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {callRec : TracedCallHandler SepProp arm64TracedArch.arch.DivW}
    {callInd : TracedCallIndEnv SepProp arm64TracedArch.arch.DivW}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List _root_.Arm64.Effect → Prop}
    {m m' : FuncMem} {slot : Nat} {w : MemW} {addrVar valVar : VarId} {env : List Val}
    {tr : List _root_.Arm64.Effect} {k : List Val → List _root_.Arm64.Effect → SepProp} {F : SepProp}
    (hWr : m.writeAt slot (envGet env addrVar).as64 w (envGet env valVar) = some m')
    (hK : (interpFuncMem arm64V4Arch.logic m' ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      k env (tr ++ [.memWrite (envGet env addrVar).as64 w.bytes])) :
    (interpFuncMem arm64V4Arch.logic m ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
      wpTracedOp arm64TracedArch envCtx cfg callRec callInd ab onExit (.store w addrVar valVar) env tr k := by
  unfold FuncMem.writeAt at hWr
  cases hGet : m[slot]? with
  | none => simp [hGet] at hWr
  | some c =>
      simp only [hGet] at hWr
      obtain ⟨c', hCell, rfl⟩ := Option.map_eq_some_iff.mp hWr
      rw [interpFuncMem_focusAt arm64V4Arch.logic m slot hGet]
      rw [interpFuncMem_set arm64V4Arch.logic m slot hGet c'] at hK
      let Rest := interpFuncMem arm64V4Arch.logic (m.take slot ++ m.drop (slot + 1))
      change ((interpFuncCell arm64V4Arch.logic c ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢ _
      change ((interpFuncCell arm64V4Arch.logic c' ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢ _ at hK
      refine Entails.trans (by sep_perm :
        ((interpFuncCell arm64V4Arch.logic c ∗ Rest) ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ F) ⊢
        (interpFuncCell arm64V4Arch.logic c ∗ ctUnboundedCtx ∗ ditOwn .discarded true ∗ (Rest ∗ F))) ?_
      exact FuncCell.write_wpTracedOp_unbounded (R := Rest ∗ F) hCell
        (Entails.trans (by sep_perm) hK)

/-! ## 3. Decidable Static Slot-Routing Abstract Interpreter (`AddrOrigin`, `inferOpsSlots`) -/

/-- Static buffer-slot provenance tracked per SSA variable to route symbolic loads and stores
    directly to their `FuncMem` index without runtime base comparisons. -/
inductive AddrOrigin where
  | unknown
  | slot (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract step for `AddrOrigin` over one `CorePureOp`. -/
@[expose] def stepOriginPure (allocaSlot : AllocaId → Option Nat) (oenv : List AddrOrigin)
    (pop : CorePureOp) (args : List VarId) : AddrOrigin :=
  let getO (i : Nat) : AddrOrigin :=
    match args[i]? with
    | some v => oenv.getD v .unknown
    | none => .unknown
  match pop with
  | .allocaAddr a _ =>
      match allocaSlot a with
      | some idx => .slot idx
      | none => .unknown
  | .bin .add .w64 =>
      match getO 0, getO 1 with
      | .slot i, .unknown => .slot i
      | .unknown, .slot i => .slot i
      | _, _ => .unknown
  | .bin .sub .w64 =>
      match getO 0, getO 1 with
      | .slot i, .unknown => .slot i
      | _, _ => .unknown
  | .select (.int .w64) =>
      match getO 1, getO 2 with
      | .slot i, .slot j => if i == j then .slot i else .unknown
      | _, _ => .unknown
  | _ => .unknown

/-- Decidable static slot-router for a list of V4 `Op`s: given initial parameter origins
    (in block-parameter order, reversed internally to match De Bruijn `env`), returns a
    per-op `Option Nat` slot hint (used by `Op.load` / `Op.store`) and the exit origin env. -/
@[expose] def inferOpsSlots (allocaSlot : AllocaId → Option Nat)
    (oenv : List AddrOrigin) : List Op → List (Option Nat) × List AddrOrigin
  | [] => ([], oenv)
  | op :: rest =>
      match op with
      | .pure pop args =>
          let o' := stepOriginPure allocaSlot oenv pop args
          let (hs, oenv') := inferOpsSlots allocaSlot (o' :: oenv) rest
          (none :: hs, oenv')
      | .load _ addrVar =>
          let h := match oenv.getD addrVar .unknown with
                   | .slot i => some i
                   | .unknown => none
          let (hs, oenv') := inferOpsSlots allocaSlot (.unknown :: oenv) rest
          (h :: hs, oenv')
      | .store _ addrVar _ =>
          let h := match oenv.getD addrVar .unknown with
                   | .slot i => some i
                   | .unknown => none
          let (hs, oenv') := inferOpsSlots allocaSlot oenv rest
          (h :: hs, oenv')
      | .assert _ =>
          let (hs, oenv') := inferOpsSlots allocaSlot oenv rest
          (none :: hs, oenv')
      | .isaRaw id _ =>
          let nRet := match arm64RawTable id with
                      | some (_, _, retTys) => retTys.length
                      | none => 0
          let (hs, oenv') := inferOpsSlots allocaSlot (List.replicate nRet .unknown ++ oenv) rest
          (none :: hs, oenv')
      | _ => ([], oenv)

/-- Convenience wrapper inferring per-op slot hints for a `V4Block` from block-parameter origins
    (in `blk.params` order). -/
@[expose] def inferBlockSlots (allocaSlot : AllocaId → Option Nat)
    (paramOrigins : List AddrOrigin) (blk : V4Block) : List (Option Nat) :=
  (inferOpsSlots allocaSlot paramOrigins.reverse blk.ops).1

/-- Constructor-exposing variant of `evalCorePureOp`: pushes symbolic `.select` branches inside
    the `Val` constructor (`.int w`, `.v128`, `.bool`) so downstream `.asInt`/`.as128`/`.asBool`
    projections reduce by `rfl` on symbolic `CSEL`/`CINC` selects. -/
@[expose] def evalCorePureOpCtor (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (pop : CorePureOp) (args : List Val) : Val :=
  match pop with
  | .select (.int w) =>
      let v1 := match argAt args 1 with | .int w' x => if h : w' = w then h ▸ x else 0#w.bits | _ => 0#w.bits
      let v2 := match argAt args 2 with | .int w' x => if h : w' = w then h ▸ x else 0#w.bits | _ => 0#w.bits
      .int w (if (argAt args 0).asBool then v1 else v2)
  | .select .v128 =>
      let v1 := match argAt args 1 with | .v128 x => x | _ => 0#128
      let v2 := match argAt args 2 with | .v128 x => x | _ => 0#128
      .v128 (if (argAt args 0).asBool then v1 else v2)
  | .select .bool =>
      let v1 := match argAt args 1 with | .bool x => x | _ => false
      let v2 := match argAt args 2 with | .bool x => x | _ => false
      .bool (if (argAt args 0).asBool then v1 else v2)
  | _ => evalCorePureOp symAddr ab tls pop args

@[simp] theorem evalCorePureOpCtor_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (pop : CorePureOp) (args : List Val) :
    evalCorePureOpCtor symAddr ab tls pop args = evalCorePureOp symAddr ab tls pop args := by
  cases pop with
  | select ty =>
      cases ty with
      | int w =>
          simp only [evalCorePureOpCtor, evalCorePureOp]
          cases (argAt args 0).asBool
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases argAt args 2 with
            | int w' v =>
                by_cases hw : w' = w
                · subst hw; simp [Val.ty]
                · simp [Val.ty, Val.default, hw]
            | v128 _ => simp [Val.ty, Val.default]
            | bool _ => simp [Val.ty, Val.default]
          · simp only [↓reduceIte]
            cases argAt args 1 with
            | int w' v =>
                by_cases hw : w' = w
                · subst hw; simp [Val.ty]
                · simp [Val.ty, Val.default, hw]
            | v128 _ => simp [Val.ty, Val.default]
            | bool _ => simp [Val.ty, Val.default]
      | v128 =>
          simp only [evalCorePureOpCtor, evalCorePureOp]
          cases (argAt args 0).asBool
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases argAt args 2 <;> simp [Val.ty, Val.default]
          · simp only [↓reduceIte]
            cases argAt args 1 <;> simp [Val.ty, Val.default]
      | bool =>
          simp only [evalCorePureOpCtor, evalCorePureOp]
          cases (argAt args 0).asBool
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases argAt args 2 <;> simp [Val.ty, Val.default]
          · simp only [↓reduceIte]
            cases argAt args 1 <;> simp [Val.ty, Val.default]
  | _ => rfl

end

end ProofLib.Arm64.V5
