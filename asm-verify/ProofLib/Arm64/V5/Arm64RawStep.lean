/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.Tier1.Tactics
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64RawSimd

/-!
# `progArch`-Polymorphic AArch64 `Op.isaRaw` & NEON SIMD Steppers (`Arm64RawStep`)

- **Layer / Role**: AArch64 V5 proof infrastructure (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  - `HasArm64Raw A`: typeclass satisfied by `arm64V4Arch`, `arm64V4ArchNoTpidr`, `midArch A _`,
    and `progArch A _ _ _ _ _`, enabling one uniform set of `Op.isaRaw` steppers across standalone
    `wpOps` and multi-function `MidProg` (`progArch`) goals with concrete `AtomSep.Entails` (`⊢`).
  - Named `@[prog_isa_raw <id>]` deterministic steppers for legacy crypto/SIMD (`0..6`, `11`:
    `aese`, `aesd`, `aesmc`, `aesimc`, `pmull64`, `sha256h`, `simdCnt16B`, `simdSqadd16B`),
    scalar FP, `FMOV`, `SMULH`/`UMULH` (`7..10`), and 8B/16B NEON SIMD ops (`dupGpr8b`, `dupGpr16b`,
    `scalarToV128`, `v128ToScalar`, `cmeq8b`,
    `cmeq16b`, `umaxv8b`, `umaxv16b`, `and8b`, `and16b`, `orr8b`, `orr16b`, `eor8b`, `eor16b`,
    `cmltZero8b`, `cmgeZero{8b,16b,4s,2d}` / `cmgeZero`, `cmge{8b,16b,4h,8h,2s,4s,2d}` / `cmge`,
    `fmovWFromS`, `fmovXFromD`, `fmovXFromVD1`, `fmovSFromW`,
    `fmovDFromX`, `fmovVD1FromX`, `fmovSFromS`, `fmovDFromD`, `fmovZero`, `fdivF64`, `fsqrtF64`,
    `fmulF32`, `fmulF64`, `faddF64`, `fsubF64`, `fnegF32`, `fnegF64`, `fmovF32`, `fmovF64`,
    `ucvtf*`, `scvtf*`, `fcvta` / `fcvtas` / `fcvtau` (`0x188..0x18f`), `smulh`, `umulh`,
    plus parameterized `acrossLanes` / `addv`, `umov`,
    `dupGpr`, `immShift` / `shrn`, `modImmRmw` / `movi`, scalar `rbit`/`clz`, and `DMB`/barrier
    no-op notes (`execInstPure_dmb_barrier`, `execInstPure_dmb`).
  - Non-deterministic `@[prog_isa_raw 0x118]` stepper `wpOps_isaRaw_preserveLow64` for AAPCS64
    callee-saved `d8..d15` low-64-bit preservation across calls (`0x118`).
  - Universal `@[prog_isa_raw]` fallback `wpOps_isaRaw_arm64_simd_eval` covering every
    deterministic `RawId ≥ 0x100` (`≠ 0x118`) evaluated by `arm64RawSimdEval`, automatically wired
    into `prog_isa_raw`, `prog_steps`, and `prog_steps_block`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V5

public section

open _root_.Arm64 AtomSep ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5

/-! ## 1. `HasArm64Raw` Polymorphism Over `arm64V4Arch`, `midArch`, & `progArch` -/

/-- Any `V4Arch SepProp` sharing `arm64V4Arch`'s logic, `arm64RawTable`, and `arm64RawRel`
    (automatically satisfied by `arm64V4Arch`, `arm64V4ArchNoTpidr`, `midArch`, and `progArch`). -/
class HasArm64Raw (A : V4Arch SepProp) : Prop where
  logic_eq : A.logic = arm64V4Arch.logic
  rawTable_eq : ∀ r : RawId, A.rawTable r = arm64RawTable r
  rawRel_imp : ∀ (cfg : A.CallCfg) (r : RawId) (ins outs : List Val),
    A.rawRel cfg r ins outs → ∃ c : Arm64CallCfg, arm64RawRel c r ins outs

instance : HasArm64Raw arm64V4Arch where
  logic_eq := rfl
  rawTable_eq _ := by simp [arm64V4Arch_rawTable]
  rawRel_imp cfg _ _ _ h := ⟨cfg, by rwa [arm64V4Arch_rawRel] at h⟩

instance : HasArm64Raw arm64V4ArchNoTpidr where
  logic_eq := rfl
  rawTable_eq _ := by simp [arm64V4ArchNoTpidr_rawTable]
  rawRel_imp cfg _ _ _ h := ⟨cfg, by rwa [arm64V4ArchNoTpidr_rawRel] at h⟩

instance instHasArm64RawMidArch {A : V4Arch SepProp} [h : HasArm64Raw A]
    (callRec : CallHandler SepProp) : HasArm64Raw (midArch A callRec) where
  logic_eq := h.logic_eq
  rawTable_eq := h.rawTable_eq
  rawRel_imp := h.rawRel_imp

instance instHasArm64RawProgArch {A : V4Arch SepProp} [h : HasArm64Raw A]
    (lm : LeakModel) (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    HasArm64Raw (progArch A lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

-- Concrete `arm64V4Arch` / `arm64V4ArchNoTpidr` instances so typeclass synthesis matches
-- `Arm64EnvCtx` / `Arm64CallCfg` / `RegWidth` at `.reducible` transparency without unfolding `arm64V4Arch`.
instance instHasArm64RawProgArchArm64 (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64Mix (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64Proj (lm : LeakModel) (P : MidProg)
    (ext : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4Arch lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidr (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidrMix (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4ArchNoTpidr.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

instance instHasArm64RawProgArchArm64NoTpidrProj (lm : LeakModel) (P : MidProg)
    (ext : arm64V4ArchNoTpidr.EnvCtx) (cfg : arm64V4ArchNoTpidr.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4ArchNoTpidr.DivW) → Prop) :
    HasArm64Raw (progArch arm64V4ArchNoTpidr lm P ext cfg onExit) :=
  instHasArm64RawMidArch _

/-- Concrete AArch64 `BufRawSem` (`arm64RawTable` + `arm64RawRel`) for verifying pure
    NEON/SIMD/FP/crypto leaves directly in Tier-1 `BufReaches` / `BufFuncMReaches`. -/
@[expose] def arm64BufRawSem : BufRawSem where
  rawTable := arm64RawTable
  rawRel id ins outs := ∃ c : Arm64CallCfg, arm64RawRel c id ins outs

instance (priority := 1000) instBufRawSoundArm64 {A : V4Arch SepProp} [h : HasArm64Raw A]
    (cfg : A.CallCfg) : BufRawSound arm64BufRawSem A cfg where
  rawTable_ok id eff timing retTys hTab :=
    ⟨eff, timing, retTys, by rw [h.rawTable_eq]; exact hTab, rfl⟩
  rawRel_ok id _ _ _ _ ins outs hRel := h.rawRel_imp cfg id ins outs hRel

instance (priority := 1050) instBufRawSoundArm64Concrete (cfg : Arm64CallCfg) :
    BufRawSound arm64BufRawSem arm64V4Arch cfg :=
  instBufRawSoundArm64 (A := arm64V4Arch) cfg

instance (priority := 1050) instBufRawSoundArm64NoTpidrConcrete (cfg : Arm64CallCfg) :
    BufRawSound arm64BufRawSem arm64V4ArchNoTpidr cfg :=
  instBufRawSoundArm64 (A := arm64V4ArchNoTpidr) cfg

instance (priority := 600) instBufRawSoundEmptyArm64Concrete (cfg : Arm64CallCfg) :
    BufRawSound BufRawSem.empty arm64V4Arch cfg :=
  instBufRawSoundEmpty arm64V4Arch cfg

instance (priority := 600) instBufRawSoundEmptyArm64NoTpidrConcrete (cfg : Arm64CallCfg) :
    BufRawSound BufRawSem.empty arm64V4ArchNoTpidr cfg :=
  instBufRawSoundEmpty arm64V4ArchNoTpidr cfg

/-- 128-bit bit-clear mask for `BIC Vd.8H, #imm8{, LSL #8}` (`shift8 = false` for `cmode = 0b1001`,
    `shift8 = true` for `cmode = 0b1011`). -/
@[expose] def bic8hMask (shift8 : Bool) (imm8 : BitVec 8) : BitVec 128 :=
  let d64 := ~~~(AsmCore.advSimdExpandImm true (if shift8 then 0b1011#4 else 0b1001#4) imm8)
  d64 ++ d64

/-- Clean `List.foldl` closed form for `USHLL Vd.8H, Vn.8B, #shift` (`q = false`) and
    `USHLL2 Vd.8H, Vn.16B, #shift` (`q = true`). -/
@[expose] def ushll8hVal (q : Bool) (shift : Nat) (vn : BitVec 128) : BitVec 128 :=
  let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
  (List.range 8).foldl (fun acc i =>
    let lane64 := (half >>> (i * 8)) &&& 0xff#64
    let wide128 := (lane64.zeroExtend 128) <<< shift
    acc ||| (wide128 <<< (i * 16))) 0#128

private theorem forIn_range_foldl {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (init : β),
      Id.run (forIn (m := Id) xs init fun a b => pure (ForInStep.yield (f a b))) =
        xs.foldl (fun b a => f a b) init
  | [], _ => rfl
  | x :: xs, init => by simpa [Id.run] using forIn_range_foldl f xs (f x init)

private theorem immhb_1_toNat (immb : BitVec 3) : (0b0001#4 ++ immb).toNat = 8 + immb.toNat := by
  revert immb; decide

private theorem evalSimdImmShiftVal_shl16b (immb : BitVec 3) (vn : BitVec 128) :
    evalSimdImmShiftVal true false 0b0001#4 immb 0b01010#5 0#128 vn =
      some (mapSimdLanes true 8 vn (fun lane => lane <<< immb.toNat)) := by
  have hLt := immb.isLt
  have hGe64 : ¬ (8 + immb.toNat ≥ 64) := by omega
  have hGe32 : ¬ (8 + immb.toNat ≥ 32) := by omega
  have hGe16 : ¬ (8 + immb.toNat ≥ 16) := by omega
  have hCond1 : (0b0001#4 == 0#4) = false := by decide
  have hCond2 : (!false && 0b01010#5 == 0b01010#5 && !((0b0001#4).getLsbD 3 && !true)) = true := by decide
  simp only [evalSimdImmShiftVal, immhb_1_toNat, hCond1, hCond2, Bool.false_eq_true,
    hGe64, hGe32, hGe16, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem evalSimdImmShiftVal_ushll8h (q : Bool) (immb : BitVec 3) (vn : BitVec 128) :
    evalSimdImmShiftVal q true 0b0001#4 immb 0b10100#5 0#128 vn =
      some (ushll8hVal q immb.toNat vn) := by
  have hLt := immb.isLt
  have hGe64 : ¬ (8 + immb.toNat ≥ 64) := by omega
  have hGe32 : ¬ (8 + immb.toNat ≥ 32) := by omega
  have hGe16 : ¬ (8 + immb.toNat ≥ 16) := by omega
  have hCond1 : (0b0001#4 == 0#4) = false := by decide
  have hCond2 : (!true && 0b10100#5 == 0b01010#5 && !((0b0001#4).getLsbD 3 && !q)) = false := by
    cases q <;> decide
  have hCond3 : (true && 0b10100#5 == 0b10100#5 && !(0b0001#4).getLsbD 3) = true := by decide
  have hMask64 : (1#64 <<< 8) - 1#64 = 0xff#64 := by decide
  simp only [evalSimdImmShiftVal, ushll8hVal, immhb_1_toNat, hCond1, hCond2, hCond3,
    Bool.false_eq_true, hGe64, hGe32, hGe16, ↓reduceIte, Nat.add_sub_cancel_left,
    hMask64, Nat.reduceDiv, Nat.reduceMul, bind_pure]
  congr 1
  let half : BitVec 64 := if q = true then vn.extractLsb' 64 64 else vn.truncate 64
  have h1 :
      Id.run (do
        let __s ← forIn (m := Id) [:8] 0#128 fun i __s =>
          Pure.pure (ForInStep.yield (__s |||
            (((half >>> (i * 8) &&& 255#64).zeroExtend 128) <<< immb.toNat) <<< (i * 16)))
        Pure.pure __s) =
      Id.run (forIn (m := Id) (List.range' 0 8) 0#128 fun i acc =>
        pure (ForInStep.yield (acc |||
          (((half >>> (i * 8) &&& 0xff#64).zeroExtend 128) <<< immb.toNat) <<< (i * 16)))) := by
    simp [Id.run]
  have hR : List.range' 0 8 = List.range 8 := rfl
  rw [h1, hR, forIn_range_foldl (fun i acc =>
    acc ||| (((half >>> (i * 8) &&& 0xff#64).zeroExtend 128) <<< immb.toNat) <<< (i * 16))
    (List.range 8) 0#128]

/-! ## 2. Core Deterministic Arm64 `Op.isaRaw` Step Combinators -/

section CoreSteppers

variable {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

private theorem wpOps_isaRaw_arm64_det
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = outs)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) :=
    wpOps_isaRaw_det_erased (A := A)
      (hTab := by rw [hRaw.rawTable_eq]; exact hTab)
      (hIns := hIns)
      (hDet := fun outs' hRel =>
        let ⟨c, hc⟩ := hRaw.rawRel_imp cfg id ins outs' hRel
        hDet c outs' hc)
      (hCont := by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL
  exact hL

private theorem wpOps_isaRaw_arm64_rel
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hCont : ∀ c outs', arm64RawRel c id ins outs' →
      P ⊢ wpOps A .erased envCtx cfg ab onExit rest (outs'.reverse ++ env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) := by
    refine wpOps_isaRaw_erased (A := A) (by rw [hRaw.rawTable_eq]; exact hTab)
      fun outs' hRel _ => ?_
    rw [hIns] at hRel
    rcases hRaw.rawRel_imp cfg id ins outs' hRel with ⟨c, hc⟩
    rw [hRaw.logic_eq]
    exact hCont c outs' hc
  rw [hRaw.logic_eq] at hL
  exact hL

private theorem wpOps_isaRaw_arm64_det1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = [out])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (out :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det hTab hIns hDet hCont

/-- Parameterized `BIC Vd.8H, #imm8{, LSL #8}` (`q = true, op = true, cmode ∈ {0b1001, 0b1011}`)
    stepper returning `vd &&& bic8hMask shift8 imm8`. -/
theorem wpOps_isaRaw_bic8h (shift8 : Bool) (imm8 : BitVec 8) {vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vd &&& bic8hMask shift8 imm8) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    cases shift8 <;> (unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [simdModImmRmwValid])
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_modImmRmw c true true (if shift8 then 0b1011#4 else 0b1001#4) imm8 [.v128 vd] outs').mp h with ⟨_, v, hv, hOut⟩
  cases hv; simpa [evalSimdModImmRmwVal, bic8hMask] using hOut

private theorem modImmRmw_bic8h_toRawId (shift8 : Bool) (imm8 : BitVec 8) :
    (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId =
      (if shift8 then 0xbb00 else 0xb900) + imm8.toNat := by
  revert shift8 imm8; decide

private theorem modImmRmw_bic8h_id_eq {id : RawId} {imm8 : BitVec 8} (shift8 : Bool)
    (hRange : (if shift8 then 0xbb00 else 0xb900) ≤ id ∧ id < (if shift8 then 0xbc00 else 0xba00))
    (hImm : BitVec.ofNat 8 (id - (if shift8 then 0xbb00 else 0xb900)) = imm8) :
    (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId = id := by
  have hEq := modImmRmw_bic8h_toRawId shift8 imm8
  rcases hRange with ⟨hLo, hHi⟩; subst hImm
  cases shift8
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hEq hLo hHi ⊢
    rw [hEq, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hLo hHi), Nat.add_sub_of_le hLo]
  · simp only [↓reduceIte, BitVec.toNat_ofNat] at hEq hLo hHi ⊢
    rw [hEq, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hLo hHi), Nat.add_sub_of_le hLo]

@[prog_isa_raw]
theorem wpOps_isaRaw_bic8h_lsl0 {id : RawId} {imm8 : BitVec 8} {vd : BitVec 128}
    (hRange : 0xb900 ≤ id ∧ id < 0xba00)
    (hImm : BitVec.ofNat 8 (id - 0xb900) = imm8)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vd &&& bic8hMask false imm8) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k := by
  rw [← modImmRmw_bic8h_id_eq false hRange hImm]
  exact wpOps_isaRaw_bic8h false imm8 hIns hCont

@[prog_isa_raw]
theorem wpOps_isaRaw_bic8h_lsl8 {id : RawId} {imm8 : BitVec 8} {vd : BitVec 128}
    (hRange : 0xbb00 ≤ id ∧ id < 0xbc00)
    (hImm : BitVec.ofNat 8 (id - 0xbb00) = imm8)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vd &&& bic8hMask true imm8) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k := by
  rw [← modImmRmw_bic8h_id_eq true hRange hImm]
  exact wpOps_isaRaw_bic8h true imm8 hIns hCont

/-- Single-output universal deterministic stepper for AArch64 SIMD / scalar-FP `Op.isaRaw`
    (`r ≥ 0x100`, `r ≠ 0x118`) evaluated by `arm64RawSimdEval`, pushing `out :: env` directly
    without leaving `[out].reverse ++ env`. -/
@[prog_isa_raw]
theorem wpOps_isaRaw_arm64_simd_eval1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hEv : arm64RawSimdEval id ins = some [out])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (out :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 hTab hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv)
    (by have _ := hNe; exact hCont)

/-- Universal deterministic stepper for ANY AArch64 SIMD / scalar-FP `Op.isaRaw` (`r ≥ 0x100`,
    `r ≠ 0x118`) evaluated by `arm64RawSimdEval`. Registered as the `@[prog_isa_raw]` fallback so
    `prog_isa_raw` / `prog_steps` handle all remaining deterministic `SimdRawKey` ops cleanly. -/
@[prog_isa_raw]
theorem wpOps_isaRaw_arm64_simd_eval
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hEv : arm64RawSimdEval id ins = some outs)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det hTab hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv)
    (by have _ := hNe; exact hCont)

/-! ## 3. Scalar Conversion & `FMOV` GPR ↔ SIMD Steppers (`0x100..0x117`, `0x127`) -/

@[prog_isa_raw 0x100]
theorem wpOps_isaRaw_scalarToV128_w8 {x : BitVec 8}
    (hIns : envGetList env argVars = [.int .w8 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x100 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w8 [.int .w8 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x101]
theorem wpOps_isaRaw_scalarToV128_w16 {x : BitVec 16}
    (hIns : envGetList env argVars = [.int .w16 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x101 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w16 [.int .w16 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x102]
theorem wpOps_isaRaw_scalarToV128_w32 {x : BitVec 32}
    (hIns : envGetList env argVars = [.int .w32 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x102 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w32 [.int .w32 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x103]
theorem wpOps_isaRaw_scalarToV128_w64 {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x103 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scalarToV128 c .w64 [.int .w64 x] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

theorem wpOps_isaRaw_scalarToV128 (w : W) {x : BitVec w.bits}
    (hIns : envGetList env argVars = [.int w x])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.scalarToV128 w).toRawId argVars :: rest) env k := by
  cases w with
  | w8  => exact wpOps_isaRaw_scalarToV128_w8 hIns hCont
  | w16 => exact wpOps_isaRaw_scalarToV128_w16 hIns hCont
  | w32 => exact wpOps_isaRaw_scalarToV128_w32 hIns hCont
  | w64 => exact wpOps_isaRaw_scalarToV128_w64 hIns hCont

@[prog_isa_raw 0x104]
theorem wpOps_isaRaw_v128ToScalar_w8 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w8 (vn.truncate 8) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x104 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w8 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x105]
theorem wpOps_isaRaw_v128ToScalar_w16 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w16 (vn.truncate 16) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x105 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w16 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x106]
theorem wpOps_isaRaw_v128ToScalar_w32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w32 (vn.truncate 32) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x106 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w32 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x107]
theorem wpOps_isaRaw_v128ToScalar_w64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x107 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_v128ToScalar c .w64 [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x110]
theorem wpOps_isaRaw_fmovWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x110 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovWFromS c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x111]
theorem wpOps_isaRaw_fmovXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x111 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovXFromD c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x112]
theorem wpOps_isaRaw_fmovXFromVD1 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (vn.extractLsb' 64 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x112 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovXFromVD1 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x113]
theorem wpOps_isaRaw_fmovSFromW {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((xn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x113 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovSFromW c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x114]
theorem wpOps_isaRaw_fmovDFromX {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x114 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovDFromX c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x115]
theorem wpOps_isaRaw_fmovVD1FromX {vd : BitVec 128} {xn : BitVec 64}
    (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (xn ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x115 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovVD1FromX c [.v128 vd, .int .w64 xn] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x116]
theorem wpOps_isaRaw_fmovSFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x116 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovS32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x117]
theorem wpOps_isaRaw_fmovDFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x117 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovD64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Non-deterministic stepper for AAPCS64 callee-saved `d8..d15` low-64-bit preservation
    (`RawId = 0x118`, emitted after `.call26` for live callee-saved SIMD registers).
    Quantifies over any output `v' : BitVec 128` preserving `v.truncate 64` (equivalently
    `v.extractLsb' 0 64` via `bv_extractLsb'_zero_eq_truncate`). -/
@[prog_isa_raw 0x118]
theorem wpOps_isaRaw_preserveLow64 {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 v' :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x118 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_rel rfl hIns fun c outs' h => by
    rcases (arm64RawRel_preserveLow64 c [.v128 v] outs').mp h with ⟨vIn, vOut, hv, hOut, hLo⟩
    cases hv
    subst hOut
    exact hCont vOut hLo

/-- Variant of `wpOps_isaRaw_preserveLow64` expressing low-64-bit preservation via
    `BitVec.extractLsb' 0 64`. -/
theorem wpOps_isaRaw_preserveLow64_extractLsb' {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.extractLsb' 0 64 = v.extractLsb' 0 64 →
      P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 v' :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x118 argVars :: rest) env k :=
  wpOps_isaRaw_preserveLow64 hIns fun v' hLo =>
    hCont v' (by simpa [bv_extractLsb'_zero_eq_truncate] using hLo)

@[prog_isa_raw 0x127]
theorem wpOps_isaRaw_fmovZero
    (hIns : envGetList env argVars = [])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 0#128 :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x127 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c (by decide) hRel rfl) hCont

/-! ## 4. NEON 8B / 16B Vector Steppers (`dupGpr`, `cmeq`, `umaxv`, `addv`, `and`, `orr`, `eor`, `umov`, `shrn`, `movi`) -/

@[prog_isa_raw 0x1011]
theorem wpOps_isaRaw_dupGpr8b {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1011 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_dupGpr8b c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1411]
theorem wpOps_isaRaw_dupGpr16b {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 0#128 (fun _ => xn.zeroExtend 128 &&& 0xff#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1411 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.int .w64 xn] outs').mp h
    change arm64RawSimdRel (SimdRawKey.insDup true false 0b00001#5 0b0001#4).toRawId [.int .w64 xn] outs' at h0
    rw [arm64RawSimdRel_insDup_dupGpr_iff (by decide)] at h0
    simpa [simdInsDupEsize] using h0) hCont

@[prog_isa_raw 0x291]
theorem wpOps_isaRaw_cmeq8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x291 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmeq8b c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x391]
theorem wpOps_isaRaw_cmeq16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x391 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b10001#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; simpa [beq_iff_eq] using hOut) hCont

@[prog_isa_raw 0x68a]
theorem wpOps_isaRaw_umaxv8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((List.range 8).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x68a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umaxv8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x78a]
theorem wpOps_isaRaw_umaxv16b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((List.range 16).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x78a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn] outs').mp h
    change arm64RawSimdRel (SimdRawKey.acrossLanes true true 0#2 0b01010#5).toRawId [.v128 vn] outs' at h0
    rw [arm64RawSimdRel_acrossLanes_iff (by decide) vn outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    have hForIn : ∀ (f : Nat → BitVec 128) (xs : List Nat) (init : BitVec 128),
        Id.run (forIn xs init fun i s =>
          if BitVec.ult s (f i) then pure (ForInStep.yield (f i)) else pure (ForInStep.yield s)) =
        xs.foldl (fun cur i => if BitVec.ult cur (f i) then f i else cur) init := by
      intro f xs; induction xs with
      | nil => intro init; rfl
      | cons x xs ih => intro init; cases hC : BitVec.ult init (f x) <;> simp [hC, ih]
    have hMask : (1#128 <<< 8) - 1#128 = 0xff#128 := by decide
    have hCond : (true && 10#5 == 10#5 && !(0#2 == 2#2 && !true) && 0#2 != 3#2) = true := by decide
    simp only [evalSimdAcrossLanesVal, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftLeft_zero, Nat.reduceDiv, Nat.reducePow, hCond, ↓reduceIte,
      hMask, Option.some.injEq, bind_pure] at hv
    have h1 :
        Id.run (do
          let __s ← forIn (m := Id) [:16] 0#128 fun i __s =>
            if __s.ult (vn >>> (i * 8) &&& 255#128) = true then
              Pure.pure (ForInStep.yield (vn >>> (i * 8) &&& 255#128))
            else Pure.pure (ForInStep.yield __s)
          Pure.pure __s) =
        Id.run (forIn (m := Id) (List.range' 0 16) 0#128 fun i s =>
          if BitVec.ult s ((vn >>> (i * 8)) &&& 0xff#128) then
            pure (ForInStep.yield ((vn >>> (i * 8)) &&& 0xff#128))
          else pure (ForInStep.yield s)) := by simp [Id.run]
    have hR : List.range' 0 16 = List.range 16 := rfl
    rw [h1, hR, hForIn (fun i => (vn >>> (i * 8)) &&& 0xff#128) (List.range 16) 0#128] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x203]
theorem wpOps_isaRaw_and8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn &&& vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x203 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame false false 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; rw [hOut]; congr 2
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_and, BitVec.getElem_setWidth]
    by_cases h64 : i < 64 <;> simp [h64]) hCont

@[prog_isa_raw 0x303]
theorem wpOps_isaRaw_and16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn &&& vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x303 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x243]
theorem wpOps_isaRaw_orr8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn ||| vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x243 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_orr8b c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x343]
theorem wpOps_isaRaw_orr16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn ||| vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x343 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 2#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x283]
theorem wpOps_isaRaw_eor8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (((vn ^^^ vm).truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x283 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame false true 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; rw [hOut]; congr 2
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_xor, BitVec.getElem_setWidth]
    by_cases h64 : i < 64 <;> simp [h64]) hCont

@[prog_isa_raw 0x383]
theorem wpOps_isaRaw_eor16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn ^^^ vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x383 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    simp [evalSimdThreeSameVal] at hv
    subst hv; exact hOut) hCont

@[prog_isa_raw 0x40a]
theorem wpOps_isaRaw_cmltZero8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x40a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmltZero8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Stepper for `CMGE Vd.8B, Vn.8B, #0` (`0x488`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x488]
theorem wpOps_isaRaw_cmgeZero8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x488 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_cmgeZero8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Parameterized stepper for `CMGE Vd.<T>, Vn.<T>, #0` (`simdTwoRegMisc`, `u = true`,
    `opc = 0b01000`) across all valid arrangements (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
theorem wpOps_isaRaw_cmgeZero (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (let esize := 8 <<< size.toNat
        let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
        mapSimdLanes q esize vn (fun a => if !a.getLsbD (esize - 1) then laneMask else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId argVars :: rest) env k := by
  have hv : simdTwoRegMiscValid q true size 0b01000#5 = true := by
    simp [simdTwoRegMiscValid]; simpa using hValid
  have hTab : arm64RawTable (SimdRawKey.twoRegMisc q true size 0b01000#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hv, simdTwoRegMiscTiming]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_cmgeZero c q size hValid [.v128 vn] outs').mp h with ⟨v, hv', hOut⟩
  cases hv'; exact hOut

/-- Stepper for `CMGE Vd.16B, Vn.16B, #0` (`0x588`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x588]
theorem wpOps_isaRaw_cmgeZero16b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x588 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 0#2 (by decide) hIns hCont

/-- Stepper for `CMGE Vd.4S, Vn.4S, #0` (`0x5c8`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x5c8]
theorem wpOps_isaRaw_cmgeZero4s {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 32 vn (fun a => if !a.getLsbD 31 then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5c8 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 2#2 (by decide) hIns hCont

/-- Stepper for `CMGE Vd.2D, Vn.2D, #0` (`0x5e8`, `simdTwoRegMisc`, `opc = 0b01000`). -/
@[prog_isa_raw 0x5e8]
theorem wpOps_isaRaw_cmgeZero2d {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 64 vn (fun a =>
        if !a.getLsbD 63 then 0xffffffffffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5e8 argVars :: rest) env k :=
  wpOps_isaRaw_cmgeZero true 3#2 (by decide) hIns hCont

/-- Parameterized stepper for 3-register signed `CMGE Vd.<T>, Vn.<T>, Vm.<T>`
    (`simdThreeSame`, `u = false`, `opc = 0b00111`) across all valid arrangements
    (`8B`/`16B`/`4H`/`8H`/`2S`/`4S`/`2D`). -/
theorem wpOps_isaRaw_cmge (q : Bool) (size : BitVec 2)
    (hValid : !(size == 0b11#2 && !q)) {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (let esize := 8 <<< size.toNat
        let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
        let signBit : BitVec 128 := 1#128 <<< (esize - 1)
        zipSimdLanes q esize vn vm (fun a b =>
          if BitVec.ule (b ^^^ signBit) (a ^^^ signBit) then laneMask else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.threeSame q false size 0b00111#5).toRawId argVars :: rest) env k := by
  have hv : simdThreeSameValid q false size 0b00111#5 = true := by
    simp [simdThreeSameValid]; simpa using hValid
  have hTab : arm64RawTable (SimdRawKey.threeSame q false size 0b00111#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hv, simdThreeSameTiming]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_cmge c q size hValid [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv', hOut⟩
  cases hv'; exact hOut

/-- Stepper for 3-register signed `CMGE Vd.8B, Vn.8B, Vm.8B` (`0x207`). -/
@[prog_isa_raw 0x207]
theorem wpOps_isaRaw_cmge8b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 8 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x207 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 0#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.16B, Vn.16B, Vm.16B` (`0x307`). -/
@[prog_isa_raw 0x307]
theorem wpOps_isaRaw_cmge16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80#128) (a ^^^ 0x80#128) then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x307 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 0#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.4H, Vn.4H, Vm.4H` (`0x227`). -/
@[prog_isa_raw 0x227]
theorem wpOps_isaRaw_cmge4h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 16 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000#128) (a ^^^ 0x8000#128) then 0xffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x227 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 1#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.8H, Vn.8H, Vm.8H` (`0x327`). -/
@[prog_isa_raw 0x327]
theorem wpOps_isaRaw_cmge8h {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 16 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000#128) (a ^^^ 0x8000#128) then 0xffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x327 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 1#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.2S, Vn.2S, Vm.2S` (`0x247`). -/
@[prog_isa_raw 0x247]
theorem wpOps_isaRaw_cmge2s {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes false 32 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128)
        then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x247 argVars :: rest) env k :=
  wpOps_isaRaw_cmge false 2#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.4S, Vn.4S, Vm.4S` (`0x347`). -/
@[prog_isa_raw 0x347]
theorem wpOps_isaRaw_cmge4s {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 32 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x80000000#128) (a ^^^ 0x80000000#128)
        then 0xffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x347 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 2#2 (by decide) hIns hCont

/-- Stepper for 3-register signed `CMGE Vd.2D, Vn.2D, Vm.2D` (`0x367`). -/
@[prog_isa_raw 0x367]
theorem wpOps_isaRaw_cmge2d {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 64 vn vm (fun a b =>
        if BitVec.ule (b ^^^ 0x8000000000000000#128) (a ^^^ 0x8000000000000000#128)
        then 0xffffffffffffffff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x367 argVars :: rest) env k :=
  wpOps_isaRaw_cmge true 3#2 (by decide) hIns hCont

/-- Parameterized `ADDV` / across-lanes stepper (`addv8b` = `0x61b`, `addv16b` = `0x71b`, etc.). -/
theorem wpOps_isaRaw_acrossLanes (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    {vn res : BitVec 128}
    (hValid : simdAcrossLanesValid q u size opcode = true)
    (hIns : envGetList env argVars = [.v128 vn])
    (hEval : evalSimdAcrossLanesVal q u size opcode vn = some res)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.acrossLanes q u size opcode).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.acrossLanes q u size opcode).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_acrossLanes c q u size opcode [.v128 vn] outs').mp h with ⟨_, v, r, hv, hr, hOut⟩
  cases hv; rw [hEval] at hr; cases hr; exact hOut

/-- Parameterized `UMOV Rd, Vn.<T>[idx]` stepper for any valid `(q, op, imm5, imm4)`. -/
theorem wpOps_isaRaw_umov (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) {vn : BitVec 128}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .umov)
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (let elem := (getSimdLane vn (simdInsDupEsize imm5) (simdInsDupDstIdx imm5)).truncate 64
        if q then elem else (elem.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.insDup q op imm5 imm4).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.insDup q op imm5 imm4).toRawId =
      some (.pureDet, .ditSafe, [.int .w64]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hKind]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  exact (arm64RawSimdRel_insDup_umov_iff hKind vn outs').mp h0

/-- Parameterized `DUP Vd.<T>, Rn` stepper for any valid `(q, op, imm5, imm4)`. -/
theorem wpOps_isaRaw_dupGpr (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) {xn : BitVec 64}
    (hKind : simdInsDupKind? q op imm5 imm4 = some .dupGpr)
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes q (simdInsDupEsize imm5) 0#128
        (fun _ => (xn.zeroExtend 128) &&& ((1#128 <<< simdInsDupEsize imm5) - 1#128))) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.insDup q op imm5 imm4).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.insDup q op imm5 imm4).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hKind]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.int .w64 xn] outs').mp h
  exact (arm64RawSimdRel_insDup_dupGpr_iff hKind xn outs').mp h0

/-- Parameterized NEON immediate-shift (`SHRN`, `SHL`, `USHR`, `SSHLL`, ...) stepper (non-RMW). -/
theorem wpOps_isaRaw_immShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    {vn res : BitVec 128}
    (hValid : simdImmShiftValid q op immh opc = true)
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (hIns : envGetList env argVars = [.v128 vn])
    (hEval : evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.immShift q op immh immb opc).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.immShift q op immh immb opc).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  rcases (arm64RawSimdRel_immShift_iff hValid hNoRd vn outs').mp h0 with ⟨v, hv, hOut⟩
  rw [hEval] at hv; cases hv; exact hOut

/-- Parameterized NEON modified-immediate RMW (`ORR`/`BIC` vector immediate / `movi` RMW) stepper. -/
theorem wpOps_isaRaw_modImmRmw (q op : Bool) (cmode : BitVec 4) (imm8 : BitVec 8)
    {vd : BitVec 128}
    (hValid : simdModImmRmwValid cmode = true)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalSimdModImmRmwVal q op cmode imm8 vd) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.modImmRmw q op cmode imm8).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.modImmRmw q op cmode imm8).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_modImmRmw c q op cmode imm8 [.v128 vd] outs').mp h with ⟨_, v, hv, hOut⟩
  cases hv; exact hOut

/-! ## 5. Legacy `Arm64RawId` (`0..11`: Crypto, `CNT.16B`, `SQADD.16B`, Scalar FP, `SMULH`/`UMULH`) & Scalar FP (`f32`/`f64`) Steppers -/

@[prog_isa_raw 0]
theorem wpOps_isaRaw_aese {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalAesOp .AESE vd vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aese c [.v128 vd, .v128 vn] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 1]
theorem wpOps_isaRaw_aesd {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalAesOp .AESD vd vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 1 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesd c [.v128 vd, .v128 vn] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 2]
theorem wpOps_isaRaw_aesmc {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalAesOp .AESMC 0#128 vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 2 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesmc c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 3]
theorem wpOps_isaRaw_aesimc {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalAesOp .AESIMC 0#128 vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesimc c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 4]
theorem wpOps_isaRaw_pmull64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (evalPmull false true vn vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 4 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_pmull64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 5]
theorem wpOps_isaRaw_sha256h {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (sha256Hash vd vn vm true) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 5 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_sha256h c [.v128 vd, .v128 vn, .v128 vm] outs').mp h with
      ⟨v1, v2, v3, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 6]
theorem wpOps_isaRaw_simdCnt16B {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 vn (fun a =>
        BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 6 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_simdCnt16B c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 7]
theorem wpOps_isaRaw_fdivF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 7 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fdivF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 8]
theorem wpOps_isaRaw_fsqrtF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 8 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsqrtF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 9]
theorem wpOps_isaRaw_smulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 9 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_smulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 10]
theorem wpOps_isaRaw_umulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 10 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 11]
theorem wpOps_isaRaw_simdSqadd16B {vn vm vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm, .v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b =>
        aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 11 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_simdSqadd16B c [.v128 vn, .v128 vm, .v128 vd] outs').mp h with
      ⟨v1, v2, v3, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x119]
theorem wpOps_isaRaw_fnegF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x119 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fnegF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11a]
theorem wpOps_isaRaw_fmovF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11b]
theorem wpOps_isaRaw_fmovF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((vn.truncate 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11b argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x120]
theorem wpOps_isaRaw_fmulF32 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x120 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmulF32 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x121]
theorem wpOps_isaRaw_fmulF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x121 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmulF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x122]
theorem wpOps_isaRaw_fnegF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x122 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fnegF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x123]
theorem wpOps_isaRaw_faddF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x123 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_faddF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x124]
theorem wpOps_isaRaw_fsubF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x124 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsubF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11c]
theorem wpOps_isaRaw_ucvtfF32U32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 true (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11c argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF32U32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11d]
theorem wpOps_isaRaw_ucvtfF32U64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 true xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11d argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF32U64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11e]
theorem wpOps_isaRaw_ucvtfF64U32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 true (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11e argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF64U32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x11f]
theorem wpOps_isaRaw_ucvtfF64U64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 true xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x11f argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_ucvtfF64U64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x125]
theorem wpOps_isaRaw_scvtfF64S32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 false (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x125 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF64S32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x126]
theorem wpOps_isaRaw_scvtfF64S64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 false xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x126 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF64S64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x128]
theorem wpOps_isaRaw_fmovVD1Zero {vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (0#64 ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x128 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fmovVD1Zero c [.v128 vd] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x129]
theorem wpOps_isaRaw_fabsF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x129 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabsF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12a]
theorem wpOps_isaRaw_fabsF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12a argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabsF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12b]
theorem wpOps_isaRaw_fsqrtF32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12b argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsqrtF32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12c]
theorem wpOps_isaRaw_fcvt32To64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12c argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fcvt32To64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12d]
theorem wpOps_isaRaw_fcvt64To32 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12d argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fcvt64To32 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12e]
theorem wpOps_isaRaw_scvtfF32S32 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 false (xn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12e argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF32S32 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x12f]
theorem wpOps_isaRaw_scvtfF32S64 {xn : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 xn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 false xn).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x12f argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_scvtfF32S64 c [.int .w64 xn] outs').mp h with ⟨v, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1ac]
theorem wpOps_isaRaw_fabdF32 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1ac argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabdF32 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

@[prog_isa_raw 0x1ad]
theorem wpOps_isaRaw_fabdF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x1ad argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fabdF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩
    cases hv; exact hOut) hCont

/-- Parameterized stepper for `FCVTAS` (`unsigned = false`, `fcvtas`) and `FCVTAU`
    (`unsigned = true`, `fcvtau`) — floating-point to integer conversion with round-to-nearest
    ties away from zero (`.RNA`, raw IDs `0x188..0x18f` across `f32`/`f64` and `W`/`X`). -/
theorem wpOps_isaRaw_fcvta (isF64 sf unsigned : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 unsigned .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 unsigned .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 unsigned .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf unsigned).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.fcvta isF64 sf unsigned).toRawId =
      some (.pureDet, .varTime, [.int .w64]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_fcvta c isF64 sf unsigned [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩
  cases hv; exact hOut

/-- Parameterized stepper for signed `FCVTAS Rd, {Sn,Dn}` (`fcvtas`, `.RNA`, `0x188`/`0x18a`/`0x18c`/`0x18e`). -/
theorem wpOps_isaRaw_fcvtas (isF64 sf : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 false .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 false .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 false .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf false).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_fcvta isF64 sf false hIns hCont

/-- Parameterized stepper for unsigned `FCVTAU Rd, {Sn,Dn}` (`fcvtau`, `.RNA`, `0x189`/`0x18b`/`0x18d`/`0x18f`). -/
theorem wpOps_isaRaw_fcvtau (isF64 sf : Bool) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 true .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 true .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 true .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.fcvta isF64 sf true).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_fcvta isF64 sf true hIns hCont

/-- Stepper for `FCVTAS Wd, Sn` (`0x188`, signed f32 → i32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x188]
theorem wpOps_isaRaw_fcvtasWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x188 argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false false false hIns hCont

/-- Stepper for `FCVTAU Wd, Sn` (`0x189`, unsigned f32 → u32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x189]
theorem wpOps_isaRaw_fcvtauWFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_32 true .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x189 argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false false true hIns hCont

/-- Stepper for `FCVTAS Xd, Sn` (`0x18a`, signed f32 → i64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18a]
theorem wpOps_isaRaw_fcvtasXFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_32 false .RNA 0 (vn.truncate 32)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18a argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false true false hIns hCont

/-- Stepper for `FCVTAU Xd, Sn` (`0x18b`, unsigned f32 → u64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18b]
theorem wpOps_isaRaw_fcvtauXFromS {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_32 true .RNA 0 (vn.truncate 32)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18b argVars :: rest) env k :=
  wpOps_isaRaw_fcvta false true true hIns hCont

/-- Stepper for `FCVTAS Wd, Dn` (`0x18c`, signed f64 → i32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18c]
theorem wpOps_isaRaw_fcvtasWFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_64 false .RNA 0 (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18c argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true false false hIns hCont

/-- Stepper for `FCVTAU Wd, Dn` (`0x18d`, unsigned f64 → u32 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18d]
theorem wpOps_isaRaw_fcvtauWFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 ((evalFpToIntRound32_64 true .RNA 0 (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18d argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true false true hIns hCont

/-- Stepper for `FCVTAS Xd, Dn` (`0x18e`, signed f64 → i64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18e]
theorem wpOps_isaRaw_fcvtasXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_64 false .RNA 0 (vn.truncate 64)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18e argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true true false hIns hCont

/-- Stepper for `FCVTAU Xd, Dn` (`0x18f`, unsigned f64 → u64 round-to-nearest ties-away). -/
@[prog_isa_raw 0x18f]
theorem wpOps_isaRaw_fcvtauXFromD {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int .w64 (evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x18f argVars :: rest) env k :=
  wpOps_isaRaw_fcvta true true true hIns hCont

/-! ## 6. Scalar `RBIT` / `CLZ` Direct Steppers (`CorePureOp.un`) -/

/-- Direct concrete-`⊢` stepper for `Op.pure (.un .rbit w) [v]` over any `HasArm64Raw A`
    (also stepped automatically by `prog_steps` via `CorePureEval`). -/
theorem wpOps_pure_rbit_erased {w : W} {v : VarId} {a : BitVec w.bits}
    (hArg : envGet env v = .int w a)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.int w (bvRbit a) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.pure (.un .rbit w) [v] :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.pure (.un .rbit w) [v] :: rest) env k) :=
    wpOps_pure_erased_step_val (A := A)
      (hVal := by simp only [envGetList, List.map, hArg]; exact evalCorePureOp_un_rbit _ _ _ w a)
      (by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL; exact hL

/-- Direct concrete-`⊢` stepper for `Op.pure (.un .clz w) [v]` over any `HasArm64Raw A`
    (also stepped automatically by `prog_steps` via `CorePureEval`). -/
theorem wpOps_pure_clz_erased {w : W} {v : VarId} {a : BitVec w.bits}
    (hArg : envGet env v = .int w a)
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.int w (BitVec.ofNat w.bits (bvClz a)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.pure (.un .clz w) [v] :: rest) env k := by
  have hL : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.pure (.un .clz w) [v] :: rest) env k) :=
    wpOps_pure_erased_step_val (A := A)
      (hVal := by simp only [envGetList, List.map, hArg]; exact evalCorePureOp_un_clz _ _ _ w a)
      (by rw [hRaw.logic_eq]; exact hCont)
  rw [hRaw.logic_eq] at hL; exact hL

end CoreSteppers

/-! ## 6b. Common 16B NEON `@[prog_isa_raw]` Steppers (`ADD`/`SUB`, `CMHI`/`CMHS`, `BIC`/`BSL`/`BIT`/`BIF`,
         `UZP1`/`UZP2`/`ZIP1`/`ZIP2`, `SHL 16B`, `USHLL`/`USHLL2 8H`) -/

section Neon16BSteppers

variable {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
  {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

@[prog_isa_raw 0x310]
theorem wpOps_isaRaw_add16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => a + b)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x310 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b10000#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x390]
theorem wpOps_isaRaw_sub16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => a - b)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x390 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b10000#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x386]
theorem wpOps_isaRaw_cmhi16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if BitVec.ult b a then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x386 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00110#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x387]
theorem wpOps_isaRaw_cmhs16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if BitVec.ule b a then 0xff#128 else 0#128)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x387 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00111#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x323]
theorem wpOps_isaRaw_bic16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vn &&& ~~~vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x323 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0b01#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x3a3]
theorem wpOps_isaRaw_bsl16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (((vn ^^^ vm) &&& vd) ^^^ vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x3a3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b01#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x3c3]
theorem wpOps_isaRaw_bit16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vd ^^^ ((vd ^^^ vn) &&& vm)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x3c3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b10#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal, evalSimdThreeSameExt, Except.toOption] at hv; subst hv; exact hOut) hCont

@[prog_isa_raw 0x3e3]
theorem wpOps_isaRaw_bif16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (vd ^^^ ((vd ^^^ vn) &&& ~~~vm)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x3e3 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b11#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal, evalSimdThreeSameExt, Except.toOption] at hv; subst hv; exact hOut) hCont

/-- Parameterized NEON permute (`UZP1`/`UZP2`/`ZIP1`/`ZIP2`/`TRN1`/`TRN2`) stepper. -/
theorem wpOps_isaRaw_permute (q : Bool) (size : BitVec 2) (opc : BitVec 3)
    {vn vm : BitVec 128} (hValid : simdPermuteValid q size opc = true)
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (AtomSep.evalSimdPermuteVal q size opc vn vm) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.permute q size opc).toRawId argVars :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.permute q size opc).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine wpOps_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn, .v128 vm] outs').mp h
  exact (arm64RawSimdRel_permute_iff hValid vn vm outs').mp h0

@[prog_isa_raw 0x801] theorem wpOps_isaRaw_uzp1_8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal false 0#2 0b001#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x801 argVars :: rest) env k := wpOps_isaRaw_permute false 0#2 0b001#3 rfl hIns hCont
@[prog_isa_raw 0x803] theorem wpOps_isaRaw_zip1_8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal false 0#2 0b011#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x803 argVars :: rest) env k := wpOps_isaRaw_permute false 0#2 0b011#3 rfl hIns hCont
@[prog_isa_raw 0x805] theorem wpOps_isaRaw_uzp2_8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal false 0#2 0b101#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x805 argVars :: rest) env k := wpOps_isaRaw_permute false 0#2 0b101#3 rfl hIns hCont
@[prog_isa_raw 0x807] theorem wpOps_isaRaw_zip2_8b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal false 0#2 0b111#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x807 argVars :: rest) env k := wpOps_isaRaw_permute false 0#2 0b111#3 rfl hIns hCont

@[prog_isa_raw 0x821] theorem wpOps_isaRaw_uzp1_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b001#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x821 argVars :: rest) env k := wpOps_isaRaw_permute true 0#2 0b001#3 rfl hIns hCont
@[prog_isa_raw 0x823] theorem wpOps_isaRaw_zip1_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b011#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x823 argVars :: rest) env k := wpOps_isaRaw_permute true 0#2 0b011#3 rfl hIns hCont
@[prog_isa_raw 0x825] theorem wpOps_isaRaw_uzp2_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b101#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x825 argVars :: rest) env k := wpOps_isaRaw_permute true 0#2 0b101#3 rfl hIns hCont
@[prog_isa_raw 0x827] theorem wpOps_isaRaw_zip2_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b111#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x827 argVars :: rest) env k := wpOps_isaRaw_permute true 0#2 0b111#3 rfl hIns hCont

@[prog_isa_raw 0x829] theorem wpOps_isaRaw_uzp1_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 1#2 0b001#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x829 argVars :: rest) env k := wpOps_isaRaw_permute true 1#2 0b001#3 rfl hIns hCont
@[prog_isa_raw 0x82b] theorem wpOps_isaRaw_zip1_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 1#2 0b011#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x82b argVars :: rest) env k := wpOps_isaRaw_permute true 1#2 0b011#3 rfl hIns hCont
@[prog_isa_raw 0x82d] theorem wpOps_isaRaw_uzp2_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 1#2 0b101#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x82d argVars :: rest) env k := wpOps_isaRaw_permute true 1#2 0b101#3 rfl hIns hCont
@[prog_isa_raw 0x82f] theorem wpOps_isaRaw_zip2_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 1#2 0b111#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x82f argVars :: rest) env k := wpOps_isaRaw_permute true 1#2 0b111#3 rfl hIns hCont

@[prog_isa_raw 0x831] theorem wpOps_isaRaw_uzp1_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 2#2 0b001#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x831 argVars :: rest) env k := wpOps_isaRaw_permute true 2#2 0b001#3 rfl hIns hCont
@[prog_isa_raw 0x833] theorem wpOps_isaRaw_zip1_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 2#2 0b011#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x833 argVars :: rest) env k := wpOps_isaRaw_permute true 2#2 0b011#3 rfl hIns hCont
@[prog_isa_raw 0x835] theorem wpOps_isaRaw_uzp2_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 2#2 0b101#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x835 argVars :: rest) env k := wpOps_isaRaw_permute true 2#2 0b101#3 rfl hIns hCont
@[prog_isa_raw 0x837] theorem wpOps_isaRaw_zip2_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 2#2 0b111#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x837 argVars :: rest) env k := wpOps_isaRaw_permute true 2#2 0b111#3 rfl hIns hCont

@[prog_isa_raw 0x839] theorem wpOps_isaRaw_uzp1_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b001#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x839 argVars :: rest) env k := wpOps_isaRaw_permute true 3#2 0b001#3 rfl hIns hCont
@[prog_isa_raw 0x83b] theorem wpOps_isaRaw_zip1_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b011#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x83b argVars :: rest) env k := wpOps_isaRaw_permute true 3#2 0b011#3 rfl hIns hCont
@[prog_isa_raw 0x83d] theorem wpOps_isaRaw_uzp2_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b101#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x83d argVars :: rest) env k := wpOps_isaRaw_permute true 3#2 0b101#3 rfl hIns hCont
@[prog_isa_raw 0x83f] theorem wpOps_isaRaw_zip2_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (AtomSep.evalSimdPermuteVal true 3#2 0b111#3 vn vm) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x83f argVars :: rest) env k := wpOps_isaRaw_permute true 3#2 0b111#3 rfl hIns hCont

/-- Parameterized `SHL Vd.16B, Vn.16B, #shift` (`shift = immb.toNat < 8`) stepper. -/
theorem wpOps_isaRaw_shl16b (immb : BitVec 3) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< immb.toNat)) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.immShift true false 0b0001#4 immb 0b01010#5).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_immShift true false 0b0001#4 immb 0b01010#5 rfl rfl hIns
    (evalSimdImmShiftVal_shl16b immb vn) hCont

@[prog_isa_raw 0x610a] theorem wpOps_isaRaw_shl16b_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 0)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x610a argVars :: rest) env k := wpOps_isaRaw_shl16b 0#3 hIns hCont
@[prog_isa_raw 0x612a] theorem wpOps_isaRaw_shl16b_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 1)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x612a argVars :: rest) env k := wpOps_isaRaw_shl16b 1#3 hIns hCont
@[prog_isa_raw 0x614a] theorem wpOps_isaRaw_shl16b_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 2)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x614a argVars :: rest) env k := wpOps_isaRaw_shl16b 2#3 hIns hCont
@[prog_isa_raw 0x616a] theorem wpOps_isaRaw_shl16b_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 3)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x616a argVars :: rest) env k := wpOps_isaRaw_shl16b 3#3 hIns hCont
@[prog_isa_raw 0x618a] theorem wpOps_isaRaw_shl16b_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 4)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x618a argVars :: rest) env k := wpOps_isaRaw_shl16b 4#3 hIns hCont
@[prog_isa_raw 0x61aa] theorem wpOps_isaRaw_shl16b_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 5)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x61aa argVars :: rest) env k := wpOps_isaRaw_shl16b 5#3 hIns hCont
@[prog_isa_raw 0x61ca] theorem wpOps_isaRaw_shl16b_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 6)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x61ca argVars :: rest) env k := wpOps_isaRaw_shl16b 6#3 hIns hCont
@[prog_isa_raw 0x61ea] theorem wpOps_isaRaw_shl16b_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 7)) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x61ea argVars :: rest) env k := wpOps_isaRaw_shl16b 7#3 hIns hCont

/-- Parameterized `USHLL Vd.8H, Vn.8B, #shift` (`q = false`) and `USHLL2 Vd.8H, Vn.16B, #shift`
    (`q = true`) stepper. -/
theorem wpOps_isaRaw_ushll8h (q : Bool) (immb : BitVec 3) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (ushll8hVal q immb.toNat vn) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit
      (.isaRaw (SimdRawKey.immShift q true 0b0001#4 immb 0b10100#5).toRawId argVars :: rest) env k :=
  wpOps_isaRaw_immShift q true 0b0001#4 immb 0b10100#5 (by cases q <;> rfl) (by cases q <;> rfl)
    hIns (evalSimdImmShiftVal_ushll8h q immb vn) hCont

@[prog_isa_raw 0x5114] theorem wpOps_isaRaw_ushll8h_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 0 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5114 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 0#3 hIns hCont
@[prog_isa_raw 0x5134] theorem wpOps_isaRaw_ushll8h_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 1 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5134 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 1#3 hIns hCont
@[prog_isa_raw 0x5154] theorem wpOps_isaRaw_ushll8h_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 2 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5154 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 2#3 hIns hCont
@[prog_isa_raw 0x5174] theorem wpOps_isaRaw_ushll8h_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 3 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5174 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 3#3 hIns hCont
@[prog_isa_raw 0x5194] theorem wpOps_isaRaw_ushll8h_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 4 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x5194 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 4#3 hIns hCont
@[prog_isa_raw 0x51b4] theorem wpOps_isaRaw_ushll8h_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 5 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x51b4 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 5#3 hIns hCont
@[prog_isa_raw 0x51d4] theorem wpOps_isaRaw_ushll8h_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 6 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x51d4 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 6#3 hIns hCont
@[prog_isa_raw 0x51f4] theorem wpOps_isaRaw_ushll8h_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal false 7 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x51f4 argVars :: rest) env k := wpOps_isaRaw_ushll8h false 7#3 hIns hCont

@[prog_isa_raw 0x7114] theorem wpOps_isaRaw_ushll2_8h_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 0 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7114 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 0#3 hIns hCont
@[prog_isa_raw 0x7134] theorem wpOps_isaRaw_ushll2_8h_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 1 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7134 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 1#3 hIns hCont
@[prog_isa_raw 0x7154] theorem wpOps_isaRaw_ushll2_8h_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 2 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7154 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 2#3 hIns hCont
@[prog_isa_raw 0x7174] theorem wpOps_isaRaw_ushll2_8h_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 3 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7174 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 3#3 hIns hCont
@[prog_isa_raw 0x7194] theorem wpOps_isaRaw_ushll2_8h_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 4 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x7194 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 4#3 hIns hCont
@[prog_isa_raw 0x71b4] theorem wpOps_isaRaw_ushll2_8h_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 5 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x71b4 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 5#3 hIns hCont
@[prog_isa_raw 0x71d4] theorem wpOps_isaRaw_ushll2_8h_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 6 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x71d4 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 6#3 hIns hCont
@[prog_isa_raw 0x71f4] theorem wpOps_isaRaw_ushll2_8h_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (ushll8hVal true 7 vn) :: env) k) : P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x71f4 argVars :: rest) env k := wpOps_isaRaw_ushll8h true 7#3 hIns hCont

end Neon16BSteppers

/-! ## 7. Memory Barriers (`DMB` / `DSB` / `ISB` / `CLREX`) -/

/-- AArch64 data/non-CLREX barriers (`DMB`, decoded as `Arm64.Instr.barrier crm op2` with
    `op2 ≠ 2#3`, `op2 ≠ 4#3`, and `op2 ≠ 6#3`) are sequential no-ops advancing PC by 4 without
    modifying registers, exclusive monitor, memory, or I-cache state. -/
theorem execInstPure_dmb_barrier (crm : BitVec 4) (op2 : BitVec 3) (s : _root_.Arm64.State)
    (hnotClrex : op2 ≠ 2#3) (hnotDsb : op2 ≠ 4#3) (hnotIsb : op2 ≠ 6#3) :
    _root_.Arm64.execInstPure (.barrier crm op2) s = s.advancePC := by
  change (if op2 == 2#3 then s.clearExclMon.advancePC
    else if op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4) then
    s.dsbIcache.advancePC else if op2 == 6#3 then s.isbIcache.advancePC else s.advancePC) = s.advancePC
  simp [hnotClrex, hnotDsb, hnotIsb]

/-- Specialization of `execInstPure_dmb_barrier` for `DMB <option>` (`dmb ish`, `dmb ishst`,
    `dmb sy`, etc., encoded as `Arm64.Instr.barrier crm 5#3`). -/
theorem execInstPure_dmb (crm : BitVec 4) (s : _root_.Arm64.State) :
    _root_.Arm64.execInstPure (.barrier crm 5#3) s = s.advancePC :=
  rfl

/-! ## 8. Tier-1 `BufFuncMReaches` AArch64 `FuncM.isaRaw` Steppers (`@[buf_isa_raw]`) -/

section Tier1BufIsaRaw

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

private theorem buf_step_isaRaw_arm64_det
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = outs)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (outs.reverse ++ env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_det (raw := arm64BufRawSem) hTab hIns (fun outs' ⟨c, hc⟩ => hDet c outs' hc) hCont

private theorem buf_step_isaRaw_arm64_det1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ c outs', arm64RawRel c id ins outs' → outs' = [out])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det hTab hIns hDet hCont

private theorem buf_step_isaRaw_arm64_rel
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hCont : ∀ (c : Arm64CallCfg) (outs' : List Val), arm64RawRel c id ins outs' →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (outs'.reverse ++ env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_rel (raw := arm64BufRawSem) hTab hIns fun outs' ⟨c, hc⟩ _ => hCont c outs' hc

@[buf_isa_raw 0x118]
theorem buf_step_isaRaw_preserveLow64 {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : ∀ v' : BitVec 128, v'.truncate 64 = v.truncate 64 →
      BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 v' :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x118 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_rel rfl hIns fun c outs' h => by
    rcases (arm64RawRel_preserveLow64 c [.v128 v] outs').mp h with ⟨vIn, vOut, hv, hOut, hLo⟩
    cases hv; rw [hOut]; exact hCont vOut hLo

@[buf_isa_raw 0]
theorem buf_step_isaRaw_aese {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalAesOp .AESE vd vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aese c [.v128 vd, .v128 vn] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 1]
theorem buf_step_isaRaw_aesd {vd vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalAesOp .AESD vd vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 1 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesd c [.v128 vd, .v128 vn] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 2]
theorem buf_step_isaRaw_aesmc {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalAesOp .AESMC 0#128 vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 2 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesmc c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 3]
theorem buf_step_isaRaw_aesimc {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalAesOp .AESIMC 0#128 vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 3 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_aesimc c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 4]
theorem buf_step_isaRaw_pmull64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (evalPmull false true vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 4 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_pmull64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 5]
theorem buf_step_isaRaw_sha256h {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (sha256Hash vd vn vm true) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 5 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_sha256h c [.v128 vd, .v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, v3, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 6]
theorem buf_step_isaRaw_simdCnt16B {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (mapSimdLanes true 8 vn (fun a => BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 6 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_simdCnt16B c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 7]
theorem buf_step_isaRaw_fdivF64 {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 7 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fdivF64 c [.v128 vn, .v128 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 8]
theorem buf_step_isaRaw_fsqrtF64 {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 8 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_fsqrtF64 c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 9]
theorem buf_step_isaRaw_smulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 9 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_smulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 10]
theorem buf_step_isaRaw_umulh {vn vm : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 vn, .int .w64 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 10 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umulh c [.int .w64 vn, .int .w64 vm] outs').mp h with ⟨v1, v2, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 11]
theorem buf_step_isaRaw_simdSqadd16B {vn vm vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm, .v128 vd])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => aslSat 8 (simdLaneSInt 8 a + simdLaneSInt 8 b) false)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 11 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_simdSqadd16B c [.v128 vn, .v128 vm, .v128 vd] outs').mp h with ⟨v1, v2, v3, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 0x310]
theorem buf_step_isaRaw_add16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (zipSimdLanes true 8 vn vm (fun a b => a + b)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x310 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b10000#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x390]
theorem buf_step_isaRaw_sub16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (zipSimdLanes true 8 vn vm (fun a b => a - b)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x390 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b10000#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x386]
theorem buf_step_isaRaw_cmhi16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if BitVec.ult b a then 0xff#128 else 0#128)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x386 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00110#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x387]
theorem buf_step_isaRaw_cmhs16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if BitVec.ule b a then 0xff#128 else 0#128)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x387 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00111#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x391]
theorem buf_step_isaRaw_cmeq16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (zipSimdLanes true 8 vn vm (fun a b => if a == b then 0xff#128 else 0#128)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x391 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b10001#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; simpa [beq_iff_eq] using hOut) hCont

@[buf_isa_raw 0x303]
theorem buf_step_isaRaw_and16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vn &&& vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x303 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x323]
theorem buf_step_isaRaw_bic16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vn &&& ~~~vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x323 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0b01#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x343]
theorem buf_step_isaRaw_orr16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vn ||| vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x343 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true false 0b10#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x383]
theorem buf_step_isaRaw_eor16b {vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vn ^^^ vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x383 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0#2 0b00011#5).toRawId [.v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_iff (by decide) (by decide) (by decide) vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x3a3]
theorem buf_step_isaRaw_bsl16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (((vn ^^^ vm) &&& vd) ^^^ vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x3a3 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b01#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x3c3]
theorem buf_step_isaRaw_bit16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd ^^^ ((vd ^^^ vn) &&& vm)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x3c3 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b10#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal, evalSimdThreeSameExt, Except.toOption] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x3e3]
theorem buf_step_isaRaw_bif16b {vd vn vm : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd ^^^ ((vd ^^^ vn) &&& ~~~vm)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x3e3 argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vd, .v128 vn, .v128 vm] outs').mp h
    change arm64RawSimdRel (SimdRawKey.threeSame true true 0b11#2 0b00011#5).toRawId [.v128 vd, .v128 vn, .v128 vm] outs' at h0
    rw [arm64RawSimdRel_threeSame_readsRd_iff (by decide) (by decide) vd vn vm outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩; simp [evalSimdThreeSameVal, evalSimdThreeSameExt, Except.toOption] at hv; subst hv; exact hOut) hCont

@[buf_isa_raw 0x68a]
theorem buf_step_isaRaw_umaxv8b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 ((List.range 8).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x68a argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    rcases (arm64RawRel_umaxv8b c [.v128 vn] outs').mp h with ⟨v, hv, hOut⟩; cases hv; exact hOut) hCont

@[buf_isa_raw 0x78a]
theorem buf_step_isaRaw_umaxv16b {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 ((List.range 16).foldl (fun cur i =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then lane else cur) 0#128) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x78a argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 rfl hIns (fun c outs' h => by
    have h0 := (arm64RawRel_of_ge_0x100 c (by decide) [.v128 vn] outs').mp h
    change arm64RawSimdRel (SimdRawKey.acrossLanes true true 0#2 0b01010#5).toRawId [.v128 vn] outs' at h0
    rw [arm64RawSimdRel_acrossLanes_iff (by decide) vn outs'] at h0
    rcases h0 with ⟨v, hv, hOut⟩
    have hForIn : ∀ (f : Nat → BitVec 128) (xs : List Nat) (init : BitVec 128),
        Id.run (forIn xs init fun i s =>
          if BitVec.ult s (f i) then pure (ForInStep.yield (f i)) else pure (ForInStep.yield s)) =
        xs.foldl (fun cur i => if BitVec.ult cur (f i) then f i else cur) init := by
      intro f xs; induction xs with
      | nil => intro init; rfl
      | cons x xs ih => intro init; cases hC : BitVec.ult init (f x) <;> simp [hC, ih]
    have hMask : (1#128 <<< 8) - 1#128 = 0xff#128 := by decide
    have hCond : (true && 10#5 == 10#5 && !(0#2 == 2#2 && !true) && 0#2 != 3#2) = true := by decide
    simp only [evalSimdAcrossLanesVal, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.shiftLeft_zero, Nat.reduceDiv, Nat.reducePow, hCond, ↓reduceIte,
      hMask, Option.some.injEq, bind_pure] at hv
    have h1 :
        Id.run (do
          let __s ← forIn (m := Id) [:16] 0#128 fun i __s =>
            if __s.ult (vn >>> (i * 8) &&& 255#128) = true then
              Pure.pure (ForInStep.yield (vn >>> (i * 8) &&& 255#128))
            else Pure.pure (ForInStep.yield __s)
          Pure.pure __s) =
        Id.run (forIn (m := Id) (List.range' 0 16) 0#128 fun i s =>
          if BitVec.ult s ((vn >>> (i * 8)) &&& 0xff#128) then
            pure (ForInStep.yield ((vn >>> (i * 8)) &&& 0xff#128))
          else pure (ForInStep.yield s)) := by simp [Id.run]
    have hR : List.range' 0 16 = List.range 16 := rfl
    rw [h1, hR, hForIn (fun i => (vn >>> (i * 8)) &&& 0xff#128) (List.range 16) 0#128] at hv
    subst hv; exact hOut) hCont

theorem buf_step_isaRaw_permute (q : Bool) (size : BitVec 2) (opc : BitVec 3)
    {vn vm : BitVec 128} (hValid : simdPermuteValid q size opc = true)
    (hIns : envGetList env argVars = [.v128 vn, .v128 vm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (AtomSep.evalSimdPermuteVal q size opc vn vm) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls
      (.orig (.isaRaw (SimdRawKey.permute q size opc).toRawId argVars) :: rest) env regs k) Q arm64BufRawSem := by
  have hTab : arm64RawTable (SimdRawKey.permute q size opc).toRawId = some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine buf_step_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn, .v128 vm] outs').mp h
  exact (arm64RawSimdRel_permute_iff hValid vn vm outs').mp h0

@[buf_isa_raw 0x821] theorem buf_step_isaRaw_uzp1_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b001#3 vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x821 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_permute true 0#2 0b001#3 rfl hIns hCont
@[buf_isa_raw 0x823] theorem buf_step_isaRaw_zip1_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b011#3 vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x823 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_permute true 0#2 0b011#3 rfl hIns hCont
@[buf_isa_raw 0x825] theorem buf_step_isaRaw_uzp2_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b101#3 vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x825 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_permute true 0#2 0b101#3 rfl hIns hCont
@[buf_isa_raw 0x827] theorem buf_step_isaRaw_zip2_16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (AtomSep.evalSimdPermuteVal true 0#2 0b111#3 vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x827 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_permute true 0#2 0b111#3 rfl hIns hCont

theorem buf_step_isaRaw_shl16b (immb : BitVec 3) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< immb.toNat)) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls
      (.orig (.isaRaw (SimdRawKey.immShift true false 0b0001#4 immb 0b01010#5).toRawId argVars) :: rest) env regs k) Q arm64BufRawSem := by
  have hTab : arm64RawTable (SimdRawKey.immShift true false 0b0001#4 immb 0b01010#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [simdImmShiftValid]
  refine buf_step_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  rcases (arm64RawSimdRel_immShift_iff rfl rfl vn outs').mp h0 with ⟨v, hv, hOut⟩
  rw [evalSimdImmShiftVal_shl16b] at hv; cases hv; exact hOut

@[buf_isa_raw 0x610a] theorem buf_step_isaRaw_shl16b_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 0)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x610a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 0#3 hIns hCont
@[buf_isa_raw 0x612a] theorem buf_step_isaRaw_shl16b_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 1)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x612a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 1#3 hIns hCont
@[buf_isa_raw 0x614a] theorem buf_step_isaRaw_shl16b_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 2)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x614a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 2#3 hIns hCont
@[buf_isa_raw 0x616a] theorem buf_step_isaRaw_shl16b_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 3)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x616a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 3#3 hIns hCont
@[buf_isa_raw 0x618a] theorem buf_step_isaRaw_shl16b_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 4)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x618a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 4#3 hIns hCont
@[buf_isa_raw 0x61aa] theorem buf_step_isaRaw_shl16b_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 5)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x61aa argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 5#3 hIns hCont
@[buf_isa_raw 0x61ca] theorem buf_step_isaRaw_shl16b_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 6)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x61ca argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 6#3 hIns hCont
@[buf_isa_raw 0x61ea] theorem buf_step_isaRaw_shl16b_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (mapSimdLanes true 8 vn (fun lane => lane <<< 7)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x61ea argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_shl16b 7#3 hIns hCont

theorem buf_step_isaRaw_ushll8h (q : Bool) (immb : BitVec 3) {vn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vn])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (ushll8hVal q immb.toNat vn) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls
      (.orig (.isaRaw (SimdRawKey.immShift q true 0b0001#4 immb 0b10100#5).toRawId argVars) :: rest) env regs k) Q arm64BufRawSem := by
  have hValid : simdImmShiftValid q true 0b0001#4 0b10100#5 = true := by cases q <;> rfl
  have hNoRd : simdImmShiftReadsRd q true 0b10100#5 = false := by cases q <;> rfl
  have hTab : arm64RawTable (SimdRawKey.immShift q true 0b0001#4 immb 0b10100#5).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [hValid]
  refine buf_step_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  have h0 := (arm64RawRel_of_ge_0x100 c (SimdRawKey.toRawId_ge_0x100 _) [.v128 vn] outs').mp h
  rcases (arm64RawSimdRel_immShift_iff hValid hNoRd vn outs').mp h0 with ⟨v, hv, hOut⟩
  rw [evalSimdImmShiftVal_ushll8h] at hv; cases hv; exact hOut

@[buf_isa_raw 0x5114] theorem buf_step_isaRaw_ushll8h_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 0 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5114 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 0#3 hIns hCont
@[buf_isa_raw 0x5134] theorem buf_step_isaRaw_ushll8h_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 1 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5134 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 1#3 hIns hCont
@[buf_isa_raw 0x5154] theorem buf_step_isaRaw_ushll8h_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 2 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5154 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 2#3 hIns hCont
@[buf_isa_raw 0x5174] theorem buf_step_isaRaw_ushll8h_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 3 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5174 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 3#3 hIns hCont
@[buf_isa_raw 0x5194] theorem buf_step_isaRaw_ushll8h_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 4 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x5194 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 4#3 hIns hCont
@[buf_isa_raw 0x51b4] theorem buf_step_isaRaw_ushll8h_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 5 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x51b4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 5#3 hIns hCont
@[buf_isa_raw 0x51d4] theorem buf_step_isaRaw_ushll8h_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 6 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x51d4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 6#3 hIns hCont
@[buf_isa_raw 0x51f4] theorem buf_step_isaRaw_ushll8h_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal false 7 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x51f4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h false 7#3 hIns hCont

@[buf_isa_raw 0x7114] theorem buf_step_isaRaw_ushll2_8h_0 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 0 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7114 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 0#3 hIns hCont
@[buf_isa_raw 0x7134] theorem buf_step_isaRaw_ushll2_8h_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 1 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7134 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 1#3 hIns hCont
@[buf_isa_raw 0x7154] theorem buf_step_isaRaw_ushll2_8h_2 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 2 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7154 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 2#3 hIns hCont
@[buf_isa_raw 0x7174] theorem buf_step_isaRaw_ushll2_8h_3 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 3 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7174 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 3#3 hIns hCont
@[buf_isa_raw 0x7194] theorem buf_step_isaRaw_ushll2_8h_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 4 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7194 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 4#3 hIns hCont
@[buf_isa_raw 0x71b4] theorem buf_step_isaRaw_ushll2_8h_5 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 5 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x71b4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 5#3 hIns hCont
@[buf_isa_raw 0x71d4] theorem buf_step_isaRaw_ushll2_8h_6 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 6 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x71d4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 6#3 hIns hCont
@[buf_isa_raw 0x71f4] theorem buf_step_isaRaw_ushll2_8h_7 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (ushll8hVal true 7 vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x71f4 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_isaRaw_ushll8h true 7#3 hIns hCont

theorem buf_step_isaRaw_bic8h (shift8 : Bool) (imm8 : BitVec 8) {vd : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& bic8hMask shift8 imm8) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls
      (.orig (.isaRaw (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId argVars) :: rest) env regs k) Q arm64BufRawSem := by
  have hTab : arm64RawTable (SimdRawKey.modImmRmw true true (if shift8 then 0b1011#4 else 0b1001#4) imm8).toRawId =
      some (.pureDet, .ditSafe, [.v128]) := by
    rw [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _)]
    cases shift8 <;> (unfold arm64RawSimdTable; rw [SimdRawKey.ofRawId?_toRawId]; simp [simdModImmRmwValid])
  refine buf_step_isaRaw_arm64_det1 hTab hIns (fun c outs' h => ?_) hCont
  rcases (arm64RawRel_modImmRmw c true true (if shift8 then 0b1011#4 else 0b1001#4) imm8 [.v128 vd] outs').mp h with ⟨_, v, hv, hOut⟩
  cases hv; simpa [evalSimdModImmRmwVal, bic8hMask] using hOut

@[buf_isa_raw]
theorem buf_step_isaRaw_bic8h_lsl0 {id : RawId} {imm8 : BitVec 8} {vd : BitVec 128}
    (hRange : 0xb900 ≤ id ∧ id < 0xba00)
    (hImm : BitVec.ofNat 8 (id - 0xb900) = imm8)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& bic8hMask false imm8) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem := by
  rw [← modImmRmw_bic8h_id_eq false hRange hImm]
  exact buf_step_isaRaw_bic8h false imm8 hIns hCont

@[buf_isa_raw]
theorem buf_step_isaRaw_bic8h_lsl8 {id : RawId} {imm8 : BitVec 8} {vd : BitVec 128}
    (hRange : 0xbb00 ≤ id ∧ id < 0xbc00)
    (hImm : BitVec.ofNat 8 (id - 0xbb00) = imm8)
    (hIns : envGetList env argVars = [.v128 vd])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& bic8hMask true imm8) :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem := by
  rw [← modImmRmw_bic8h_id_eq true hRange hImm]
  exact buf_step_isaRaw_bic8h true imm8 hIns hCont

/-- Single-output universal deterministic Tier-1 `BufFuncMReaches` stepper for AArch64 SIMD /
    scalar-FP `Op.isaRaw` (`r ≥ 0x100`, `r ≠ 0x118`) evaluated by `arm64RawSimdEval`, pushing
    `out :: env` directly without leaving `[out].reverse ++ env`. -/
@[buf_isa_raw]
theorem buf_step_isaRaw_arm64_simd_eval1
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins : List Val} {out : Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hEv : arm64RawSimdEval id ins = some [out])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det1 hTab hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv)
    (by have _ := hNe; exact hCont)

/-- Universal deterministic Tier-1 `BufFuncMReaches` stepper for ANY AArch64 SIMD / scalar-FP
    `Op.isaRaw` (`r ≥ 0x100`, `r ≠ 0x118`) evaluated by `arm64RawSimdEval`. Registered as the
    `@[buf_isa_raw]` fallback so `buf_isa_raw` / `buf_steps` / `v5_vcgen` handle all remaining
    deterministic `SimdRawKey` ops cleanly with ground raw-ID decode normalization. -/
@[buf_isa_raw]
theorem buf_step_isaRaw_arm64_simd_eval
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {ins outs : List Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hEv : arm64RawSimdEval id ins = some outs)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (outs.reverse ++ env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_det hTab hIns
    (fun c _ hRel => arm64RawRel_simd_eq_of_eval c hGe hRel hEv)
    (by have _ := hNe; exact hCont)

end Tier1BufIsaRaw

end

end ProofLib.Arm64.V5
