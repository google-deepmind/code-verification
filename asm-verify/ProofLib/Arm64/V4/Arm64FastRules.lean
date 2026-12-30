/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64FastRulesDefs
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64RulesAlu
public import ProofLib.Arm64.V4.Arm64RulesFlags
public import ProofLib.Arm64.V4.Arm64RulesCtrl
public import ProofLib.Arm64.V4.Arm64Rules

/-!
# Fast-State Cert 1 ALU, Island, Flag/CSEL, & Control-Flow Checkers (`ProofLib.Arm64.V4.Arm64FastRules`)

Drop-in `FastStepState` + `stripPrefixOps?` + `IdxTree` checkers for AArch64 pure ALU, pure
`Arm64Raw` islands, exploded-flag / branchless `CSEL`/`CCMP`/`FCSEL` instructions, 0-insn
fallthrough, and block terminators (`B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET`,
`.unreachable`), eliminating `LocMap` list traversals, `PreservedMap.hasInReg` linear scans,
`Decidable.decide` / `dite`, and linear `hints.blocks[b]?` lookups in kernel `decide +kernel`.

- **Layer / Role**: AArch64 V4 L0 → L1 fast checker rules (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-! ## 1. Fast ALU & Pure `Arm64Raw` Island Checker -/

theorem aluReadRegFast_eq (w : W) (allowSp : Bool) (r : Reg) {fm : FastLocMap}
    {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) (ops : List Op) :
    aluReadRegFast w allowSp r fm ops = aluReadReg w allowSp r lm ops := by
  unfold aluReadRegFast aluReadReg
  split
  · rfl
  · rw [FastLocMap.lookupReg_eq]
    cases (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
    | none => rfl
    | some l =>
        dsimp only
        rw [hRel.2 l]
        cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
        | none => rfl
        | some v => cases w <;> rfl

theorem aluExtendRegFast_eq (dstW : W) (r : Reg) (ext : ExtendType) {fm : FastLocMap}
    {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) (ops : List Op) :
    aluExtendRegFast dstW r ext fm ops = aluExtendReg dstW r ext lm ops := by
  cases ext <;> simp only [aluExtendRegFast, aluExtendReg, aluReadRegFast_eq _ false r hRel ops] <;> rfl

theorem aluBitfieldOpsFast_eq (w : RegWidth) (op : BitfieldOp) (rn : Reg) (immr imms : Nat)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluBitfieldOpsFast w op rn immr imms fm = aluBitfieldOps w op rn immr imms lm := by
  unfold aluBitfieldOpsFast aluBitfieldOps
  cases op <;> dsimp only <;> try rfl
  · rw [aluReadRegFast_eq _ false rn hRel []]
    cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl
  · rw [aluReadRegFast_eq _ false rn hRel []]
    cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl

theorem aluBfmOpsFast_eq (w : RegWidth) (rd rn : Reg) (immr imms : Nat)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluBfmOpsFast w rd rn immr imms fm = aluBfmOps w rd rn immr imms lm := by
  unfold aluBfmOpsFast aluBfmOps
  dsimp only
  rw [aluReadRegFast_eq _ false rd hRel []]
  cases aluReadReg (arm64RegWidthToW w) false rd lm [] with
  | none => rfl
  | some p =>
      rcases p with ⟨ops1, dst⟩
      dsimp only
      rw [aluReadRegFast_eq _ false rn hRel ops1]
      cases aluReadReg (arm64RegWidthToW w) false rn lm ops1 <;> rfl

theorem aluExtrOpsFast_eq (w : RegWidth) (rn rm : Reg) (lsb : Nat)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluExtrOpsFast w rn rm lsb fm = aluExtrOps w rn rm lsb lm := by
  unfold aluExtrOpsFast aluExtrOps
  dsimp only
  rw [aluReadRegFast_eq _ false rm hRel [], aluReadRegFast_eq _ false rn hRel []]
  split
  · rfl
  · split
    · rfl
    · cases aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rfl
      | some p =>
          rcases p with ⟨ops1, n1⟩
          dsimp only
          rw [aluReadRegFast_eq _ false rm hRel ops1]
          cases aluReadReg (arm64RegWidthToW w) false rm lm ops1 <;> rfl

theorem aluDataProc1OpsFast_eq (w : RegWidth) (op : DataProc1Op) (rn : Reg)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluDataProc1OpsFast w op rn fm = aluDataProc1Ops w op rn lm := by
  unfold aluDataProc1OpsFast aluDataProc1Ops
  dsimp only
  rw [aluReadRegFast_eq _ false rn hRel []]
  cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl

theorem arm64AluGprCheckFast_sound (cc : CallConv Arm64Loc) (rd : Reg)
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    {expOps? : Option (List Op)}
    (hRel : FastStepState.Rel fst st)
    (hChk : arm64AluGprCheckFast cc rd fst remOps expOps? = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      arm64AluGprCheck cc rd st ops1 expOps? = some st' ∧
      (arm64IsZr rd = true → ops1 = []) ∧
      (arm64IsZr rd = false → ∃ expOps, expOps? = some expOps ∧ ops1 = expOps) := by
  cases rd with
  | xzr =>
      simp only [arm64AluGprCheckFast, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact ⟨[], st, rfl, hRel, by simp [arm64AluGprCheck, arm64IsZr, arm64OpsEq],
        fun _ => rfl, fun h => by simp [arm64IsZr] at h⟩
  | sp => simp [arm64AluGprCheckFast] at hChk
  | gpr idx =>
      have hlt32 : idx.toNat < 32 := idx.isLt
      simp only [arm64AluGprCheckFast] at hChk
      cases hEq : Nat.beq idx.toNat 31 with
      | true =>
          rw [hEq] at hChk
          simp only [Option.some.injEq, Prod.mk.injEq] at hChk
          rcases hChk with ⟨rfl, rfl⟩
          have h31 : idx = 31#5 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hEq)
          subst h31
          exact ⟨[], st, rfl, hRel, by simp [arm64AluGprCheck, arm64IsZr, arm64OpsEq],
            fun _ => rfl, fun h => by simp [arm64IsZr] at h⟩
      | false =>
          rw [hEq] at hChk
          have hne31 : idx.toNat ≠ 31 := fun h => by
            have : Nat.beq idx.toNat 31 = true := by rw [h]; rfl
            rw [this] at hEq; cases hEq
          have hlt31 : idx.toNat < 31 := by omega
          have hNotZr : arm64IsZr (.gpr idx) = false := by
            simp only [arm64IsZr, beq_eq_false_iff_ne]
            intro h; apply hne31; rw [h]; rfl
          let nFin : Fin 31 := ⟨idx.toNat, hlt31⟩
          have hCan : canWriteGprIdxFast cc fst nFin.val =
              (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x nFin) &&
               @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x nFin]) :=
            canWriteGprIdxFast_eq_x cc hRel nFin
          cases hW : canWriteGprIdxFast cc fst idx.toNat with
          | false => simp [hW] at hChk
          | true =>
              simp only [hW, ↓reduceIte] at hChk
              cases expOps? with
              | none => simp at hChk
              | some expOps =>
                  cases hStrip : stripPrefixOps? remOps expOps with
                  | none => simp [hStrip] at hChk
                  | some tail =>
                      simp only [hStrip, Option.some.injEq, Prod.mk.injEq] at hChk
                      rcases hChk with ⟨rfl, rfl⟩
                      have hApp := (stripPrefixOps?_some_iff remOps expOps tail).mp hStrip
                      have hWRef : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x nFin) &&
                          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x nFin]) = true := by
                        rw [← hCan]; exact hW
                      have hSetEq : (fst.flm.shift expOps.length).setGprIdx nFin.val 0 =
                          (fst.flm.shift expOps.length).set (.x nFin) 0 :=
                        FastLocMap.setGprIdx_eq_x _ nFin 0
                      rcases hRel with ⟨hLocRel, hSp, hSaved, hMask, hRet, hSpills⟩
                      refine ⟨expOps, { st with
                          locMap := @LocMap.set Arm64Loc arm64LocDecEq
                            (LocMap.shift st.locMap expOps.length) (.x nFin) 0 },
                        hApp, ?_, ?_, ?_, ?_⟩
                      · refine ⟨?_, hSp, hSaved, hMask, hRet, hSpills⟩
                        change FastLocMap.Rel ((fst.flm.shift expOps.length).setGprIdx nFin.val 0) _
                        rw [hSetEq]
                        exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel expOps.length) (.x nFin) 0
                      · unfold arm64AluGprCheck
                        simp only [hNotZr, Bool.false_eq_true, ↓reduceIte, arm64GprLoc?, hlt31,
                          ↓reduceDIte, (arm64OpsEq_iff _ _).mpr rfl]
                        rw [show (⟨idx.toNat, hlt31⟩ : Fin 31) = nFin from rfl]
                        simp [hWRef]
                      · intro h; rw [hNotZr] at h; cases h
                      · intro _; exact ⟨expOps, rfl, rfl⟩

private theorem arm64NatListEq_eq_beq : ∀ (xs ys : List Nat),
    arm64NatListEq xs ys = (xs == ys)
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => by
      have hx : Nat.beq x y = (x == y) := by
        cases h : Nat.beq x y with
        | true => have := Nat.eq_of_beq_eq_true h; subst this; simp
        | false =>
            have hne : x ≠ y := fun heq => by subst heq; simp at h
            simp [hne]
      change (Nat.beq x y && arm64NatListEq xs ys) = ((x == y) && (xs == ys))
      rw [hx, arm64NatListEq_eq_beq xs ys]

theorem arm64CheckIslandFastState_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState} {op : Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : arm64CheckIslandFastState lm cc insn fst op = some fst') :
    ∃ st', FastStepState.Rel fst' st' ∧
      arm64CheckIslandFast lm cc insn st op = some st' := by
  rcases hRel with ⟨hLocRel, hSp, hSaved, hMask, hRet, hSpills⟩
  unfold arm64CheckIslandFastState at hChk
  unfold arm64CheckIslandFast
  cases op with
  | isaRaw r' argVars =>
      cases hCl : arm64RawClassify insn with
      | none => simp [hCl] at hChk
      | some triple =>
          rcases triple with ⟨r, inLocs, outLocs⟩
          simp only [hCl] at hChk ⊢
          have hMaskEq : maskDisjointInReg fst.inRegMask outLocs =
              @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs := by
            rw [hMask, maskDisjointInReg_savedInRegMask]
          have hRetEq : retAddrDisjointFast cc fst.retState outLocs =
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs := by
            rw [hRet, retAddrDisjointFast_eq]
          rw [hMaskEq, hRetEq] at hChk
          split at hChk
          · rename_i hCond
            have hCond' : ((r == r') &&
                @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs &&
                Arm64Loc.eligibleIslandLocs inLocs &&
                Arm64Loc.eligibleIslandLocs outLocs) = true := hCond
            simp only [hCond', ↓reduceIte]
            rw [FastLocMap.resolveLocsFast_eq hLocRel inLocs] at hChk
            cases hTab : arm64RawTable r with
            | none => simp [hTab] at hChk
            | some td =>
                rcases td with ⟨eff, timing, retTys⟩
                cases hRes : @resolveLocs Arm64Loc arm64LocDecEq st.locMap inLocs with
                | none => simp [hTab, hRes] at hChk
                | some expectedArgs =>
                    simp only [hTab, hRes] at hChk ⊢
                    rw [arm64NatListEq_eq_beq] at hChk
                    split at hChk
                    · rename_i hArgs
                      have hArgs' : ((argVars == expectedArgs) && (outLocs.length == retTys.length)) = true := hArgs
                      simp only [hArgs', ↓reduceIte]
                      cases lm <;> cases timing <;> simp only [Option.some.injEq, reduceCtorEq] at hChk ⊢
                      all_goals first
                        | exact False.elim hChk
                        | (subst hChk; exact ⟨{ st with locMap := @LocMap.pushLocs Arm64Loc arm64LocDecEq st.locMap outLocs },
                            ⟨FastLocMap.rel_pushLocs hLocRel outLocs, hSp, hSaved, hMask, hRet, hSpills⟩, rfl⟩)
                    · cases hChk
          · cases hChk
  | _ => cases hChk

theorem emitReadRegFast_eq (e : FlagEmit) {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (r : Reg) (w : W) :
    emitReadRegFast e fm r w = emitReadReg e lm r w := by
  unfold emitReadRegFast emitReadReg
  cases r with
  | xzr => rfl
  | sp =>
      dsimp only [arm64RegOrSpLoc?]
      rw [FastLocMap.lookupGprIdx_eq_sp, hRel.2 .sp]
      cases @LocMap.lookup Arm64Loc arm64LocDecEq lm .sp <;> rfl
  | gpr idx =>
      have hlt32 : idx.toNat < 32 := idx.isLt
      cases hEq : Nat.beq idx.toNat 31 with
      | true =>
          have h31 : idx.toNat = 31 := Nat.eq_of_beq_eq_true hEq
          simp [arm64RegOrSpLoc?, h31]
      | false =>
          have hne31 : idx.toNat ≠ 31 := fun h => by
            have : Nat.beq idx.toNat 31 = true := by rw [h]; rfl
            rw [this] at hEq; cases hEq
          have hlt31 : idx.toNat < 31 := by omega
          have hLu : fm.lookupGprIdx idx.toNat =
              @LocMap.lookup Arm64Loc arm64LocDecEq lm (.x ⟨idx.toNat, hlt31⟩) :=
            (FastLocMap.lookupGprIdx_eq_x fm ⟨idx.toNat, hlt31⟩).trans (hRel.2 _)
          dsimp only [arm64RegOrSpLoc?]
          simp only [hEq, hlt31, ↓reduceDIte]
          rw [hLu]
          cases @LocMap.lookup Arm64Loc arm64LocDecEq lm (.x ⟨idx.toNat, hlt31⟩) <;> rfl

theorem emitExtendFast_eq (e : FlagEmit) {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (rm : Reg) (ext : ExtendType) (dstW : W) :
    emitExtendFast e fm rm ext dstW = emitExtend e lm rm ext dstW := by
  unfold emitExtendFast emitExtend
  dsimp only
  rw [emitReadRegFast_eq e hRel rm]
  cases emitReadReg e lm rm (extendSrcW ext dstW) <;> rfl

theorem applyFlagLocUpdatesFast_rel {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (depth : Nat) (updates : List (Arm64Loc × FlagHandle)) :
    FastLocMap.Rel (applyFlagLocUpdatesFast fm depth updates)
      (applyFlagLocUpdates lm depth updates) := by
  unfold applyFlagLocUpdatesFast applyFlagLocUpdates
  have hFold : ∀ (xs : List (Arm64Loc × FlagHandle)) (fm0 : FastLocMap) (lm0 : LocMap Arm64Loc),
      FastLocMap.Rel fm0 lm0 →
      FastLocMap.Rel (xs.foldl (fun acc p => acc.set p.1 (p.2.toVar depth)) fm0)
        (xs.foldl (fun acc p => @LocMap.set Arm64Loc arm64LocDecEq acc p.1 (p.2.toVar depth)) lm0) := by
    intro xs
    induction xs with
    | nil => intro _ _ h0; exact h0
    | cons p rest ih => intro _ _ h0; exact ih _ _ (FastLocMap.rel_set h0 p.1 (p.2.toVar depth))
  exact hFold updates (fm.shift depth) (LocMap.shift lm depth) (FastLocMap.rel_shift hRel depth)

theorem finishFlagRuleFast_sound (cc : CallConv Arm64Loc)
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest prefixOps : List Op}
    {fmBase : FastLocMap} {mBase : LocMap Arm64Loc} {e : FlagEmit}
    {updates : List (Arm64Loc × FlagHandle)}
    (hRel : FastStepState.Rel fst st) (hBase : FastLocMap.Rel fmBase mBase)
    (hChk : finishFlagRuleFast cc fst remOps prefixOps fmBase e updates = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      ops1 = prefixOps ++ e.opsRev.reverse ∧
      finishFlagRule cc st ops1 prefixOps mBase e updates = some st' := by
  rcases hRel with ⟨_, hSp, hSaved, hMask, hRet, hSpills⟩
  unfold finishFlagRuleFast at hChk
  dsimp only at hChk
  split at hChk
  · rename_i hCond
    cases hStrip : stripPrefixOps? remOps (prefixOps ++ e.opsRev.reverse) with
    | none => rw [hStrip] at hChk; cases hChk
    | some tail =>
        rw [hStrip] at hChk
        simp only [Option.some.injEq, Prod.mk.injEq] at hChk
        rcases hChk with ⟨rfl, rfl⟩
        have hApp := (stripPrefixOps?_some_iff remOps (prefixOps ++ e.opsRev.reverse) tail).mp hStrip
        rw [hMask, maskDisjointInReg_savedInRegMask, hRet, retAddrDisjointFast_eq] at hCond
        simp only [Bool.and_eq_true] at hCond
        refine ⟨prefixOps ++ e.opsRev.reverse,
          { st with locMap := applyFlagLocUpdates mBase e.depth updates },
          hApp, ⟨applyFlagLocUpdatesFast_rel hBase e.depth updates, hSp, hSaved, hMask, hRet, hSpills⟩,
          rfl, ?_⟩
        unfold finishFlagRule
        simp only [(arm64OpsEq_iff _ _).mpr rfl, hCond.1, hCond.2, Bool.and_self, ↓reduceIte]
  · cases hChk

private theorem arm64SplitAtNat_append (pref tail : List Op) :
    arm64SplitAtNat pref.length (pref ++ tail) = some (pref, tail) := by
  induction pref with
  | nil => rfl
  | cons op rest ih => simp [arm64SplitAtNat, ih]

private theorem blt_eq_decide_lt (a b : Nat) :
    Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · have hT : Nat.blt a b = true := by
      unfold Nat.blt; exact Nat.ble_eq.mpr h
    simp [hT, h]
  · have hF : Nat.blt a b = false := by
      cases hb : Nat.blt a b with
      | false => rfl
      | true => exact (h (Nat.ble_eq.mp hb)).elim
    simp [hF, h]

private theorem ble_eq_decide_le (a b : Nat) :
    Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, h]
  · have hF : Nat.ble a b = false := by
      cases hb : Nat.ble a b with
      | false => rfl
      | true => exact (h (Nat.ble_eq.mp hb)).elim
    simp [hF, h]

private theorem aluEmit_len (ops : List Op) (pop : CorePureOp) (args : List AluRef) :
    (aluEmit ops pop args).1.length = ops.length + 1 := by
  simp [aluEmit]

private theorem aluFinishGpr_len (w : RegWidth) (ops : List Op) (res : AluRef) :
    (aluFinishGpr w ops res).length = ops.length + arm64SplitAluFinishLen w := by
  cases w <;> simp [aluFinishGpr, arm64SplitAluFinishLen, aluEmit]

private theorem aluReadReg_len {w : W} {allowSp : Bool} {r : Reg} {lm : LocMap Arm64Loc}
    {ops ops' : List Op} {ref : AluRef}
    (h : aluReadReg w allowSp r lm ops = some (ops', ref)) :
    ops'.length = ops.length + arm64SplitAluReadLen w r := by
  unfold aluReadReg at h
  cases hZr : arm64IsZr r with
  | true =>
      simp only [hZr, ↓reduceIte, Option.some.injEq] at h
      rcases h with ⟨rfl, _⟩; simp [arm64SplitAluReadLen, hZr]
  | false =>
      simp only [hZr, Bool.false_eq_true, ↓reduceIte] at h
      cases hLoc : (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
      | none => rw [hLoc] at h; cases h
      | some loc =>
          rw [hLoc] at h; dsimp only at h
          cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq lm loc with
          | none => rw [hLu] at h; cases h
          | some v =>
              rw [hLu] at h; dsimp only at h
              cases w <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                rcases h with ⟨rfl, _⟩ <;> simp [arm64SplitAluReadLen, hZr]
              all_goals simp [aluEmit]

private theorem aluApplyShift_len (w : W) (ops : List Op) (val : AluRef) (sh : ShiftType) (amt : Nat) :
    (aluApplyShift w ops val sh amt).1.length = ops.length + arm64SplitShiftLen amt := by
  unfold aluApplyShift arm64SplitShiftLen
  split <;> simp [aluEmit] <;> omega

private theorem aluExtendReg_len {dstW : W} {r : Reg} {ext : ExtendType} {lm : LocMap Arm64Loc}
    {ops ops' : List Op} {ref : AluRef}
    (h : aluExtendReg dstW r ext lm ops = some (ops', ref)) :
    ops'.length = ops.length + arm64SplitAluExtendLen dstW r ext := by
  cases ext <;> unfold aluExtendReg at h <;> unfold arm64SplitAluExtendLen <;> dsimp only [extendSrcW] at h ⊢
  all_goals
    cases hR : aluReadReg _ false r lm ops with
    | none => rw [hR] at h; cases h
    | some p =>
        rw [hR] at h; dsimp only at h
        have hRl := aluReadReg_len hR
        split at h
        · rename_i hEq; cases h; simp [hEq, hRl]
        · rename_i hNe
          split at h <;> cases h <;> simp [hNe, hRl] <;> omega

private theorem aluLogicalCombine_len {w : RegWidth} {op : LogicalOp} {ops expOps : List Op}
    {lhs rhs : AluRef} (h : aluLogicalCombine w op ops lhs rhs = some expOps) :
    expOps.length = ops.length + arm64SplitAluLogicalLen w op := by
  cases op <;> unfold aluLogicalCombine at h <;> unfold arm64SplitAluLogicalLen <;> dsimp only at h ⊢
  all_goals cases h
  all_goals simp only [aluFinishGpr_len, aluEmit_len]; omega

private theorem aluBitfieldOps_len {w : RegWidth} {op : BitfieldOp} {rn : Reg}
    {immr imms : Nat} {lm : LocMap Arm64Loc} {expOps : List Op}
    (h : aluBitfieldOps w op rn immr imms lm = some expOps) :
    expOps.length = arm64SplitBitfieldLen w op rn immr imms := by
  unfold aluBitfieldOps at h
  unfold arm64SplitBitfieldLen
  cases op with
  | BFM => cases h
  | UBFM =>
      dsimp only at h ⊢
      cases hR : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [hR] at h; cases h
      | some p =>
          rcases p with ⟨ops1, src⟩
          rw [hR] at h; dsimp only at h
          have hRl := aluReadReg_len hR
          simp only [List.length_nil, Nat.zero_add] at hRl
          split at h
          · rename_i h1; simp only [h1, ↓reduceIte]; injection h with hEq; subst hEq
            simp [aluFinishGpr_len, aluEmit, hRl]; try omega
          · rename_i h1; simp only [h1]
            split at h
            · rename_i h2; simp only [h2, ↓reduceIte]; injection h with hEq; subst hEq
              simp [aluFinishGpr_len, aluEmit, hRl]; try omega
            · rename_i h2; simp only [h2]
              split at h
              · rename_i h3; simp only [h3, ↓reduceIte]
                split at h
                · rename_i h4; simp only [h4, ↓reduceIte]; injection h with hEq; subst hEq
                  simp [aluFinishGpr_len, aluEmit, hRl]; try omega
                · rename_i h4; simp only [h4]; injection h with hEq; subst hEq
                  simp [aluFinishGpr_len, aluEmit, hRl]; try omega
              · rename_i h3; simp only [h3, ↓reduceIte]; injection h with hEq; subst hEq
                simp [aluFinishGpr_len, aluEmit, hRl]; try omega
  | SBFM =>
      dsimp only at h ⊢
      cases hR : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [hR] at h; cases h
      | some p =>
          rcases p with ⟨ops1, src⟩
          rw [hR] at h; dsimp only at h
          have hRl := aluReadReg_len hR
          simp only [List.length_nil, Nat.zero_add] at hRl
          split at h
          · rename_i h1; simp only [h1, ↓reduceIte]; injection h with hEq; subst hEq
            simp [aluFinishGpr_len, aluEmit, hRl]; try omega
          · rename_i h1; simp only [h1]; injection h with hEq; subst hEq
            simp [aluFinishGpr_len, aluEmit, hRl]; try omega

private theorem aluBfmOps_len {w : RegWidth} {rd rn : Reg} {immr imms : Nat}
    {lm : LocMap Arm64Loc} {expOps : List Op}
    (h : aluBfmOps w rd rn immr imms lm = some expOps) :
    expOps.length = arm64SplitBfmLen w rd rn immr imms := by
  unfold aluBfmOps at h; unfold arm64SplitBfmLen
  dsimp only at h ⊢
  cases h1 : aluReadReg (arm64RegWidthToW w) false rd lm [] with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨ops1, dst⟩
      rw [h1] at h; dsimp only at h
      cases h2 : aluReadReg (arm64RegWidthToW w) false rn lm ops1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rcases p2 with ⟨ops2, src⟩
          rw [h2] at h; dsimp only at h
          have hl1 := aluReadReg_len h1
          have hl2 := aluReadReg_len h2
          simp only [List.length_nil, Nat.zero_add] at hl1
          split at h
          · rename_i h3; simp only [h3, ↓reduceIte]
            split at h
            · rename_i h4; simp only [h4, ↓reduceIte]; injection h with hEq; subst hEq
              simp [aluFinishGpr_len, aluEmit, hl1, hl2]; try omega
            · rename_i h4; simp only [h4]; injection h with hEq; subst hEq
              simp [aluFinishGpr_len, aluEmit, hl1, hl2]; try omega
          · rename_i h3; simp only [h3, ↓reduceIte]; injection h with hEq; subst hEq
            simp [aluFinishGpr_len, aluEmit, hl1, hl2]; try omega

private theorem aluExtrOps_len {w : RegWidth} {rn rm : Reg} {lsb : Nat}
    {lm : LocMap Arm64Loc} {expOps : List Op}
    (h : aluExtrOps w rn rm lsb lm = some expOps) :
    expOps.length = arm64SplitExtrLen w rn rm lsb := by
  unfold aluExtrOps at h; unfold arm64SplitExtrLen
  dsimp only at h ⊢
  split at h
  · rename_i hk
    simp only [hk, ↓reduceIte]
    cases h1 : aluReadReg (arm64RegWidthToW w) false rm lm [] with
    | none => rw [h1] at h; cases h
    | some p1 =>
        rcases p1 with ⟨ops1, m1⟩
        rw [h1] at h; dsimp only at h; injection h with hEq; subst hEq
        have hl1 := aluReadReg_len h1
        simp [aluFinishGpr_len, aluEmit] at hl1 ⊢; omega
  · rename_i hk
    simp only [hk]
    split at h
    · rename_i hEq
      simp only [hEq, ↓reduceIte]
      cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [h1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨ops1, n1⟩
          rw [h1] at h; dsimp only at h; injection h with hEq2; subst hEq2
          have hl1 := aluReadReg_len h1
          simp [aluFinishGpr_len, aluEmit] at hl1 ⊢; omega
    · rename_i hNe
      simp only [hNe]
      cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [h1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨ops1, n1⟩
          rw [h1] at h; dsimp only at h
          cases h2 : aluReadReg (arm64RegWidthToW w) false rm lm ops1 with
          | none => rw [h2] at h; cases h
          | some p2 =>
              rcases p2 with ⟨ops2, m2⟩
              rw [h2] at h; dsimp only at h; injection h with hEq2; subst hEq2
              have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
              simp [aluFinishGpr_len, aluEmit] at hl1 hl2 ⊢; omega

private theorem aluDataProc1Ops_len {w : RegWidth} {op : DataProc1Op} {rn : Reg}
    {lm : LocMap Arm64Loc} {expOps : List Op}
    (h : aluDataProc1Ops w op rn lm = some expOps) :
    expOps.length = arm64SplitDataProc1Len w op rn := by
  unfold aluDataProc1Ops at h; unfold arm64SplitDataProc1Len
  dsimp only at h ⊢
  cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨ops1, v1⟩
      rw [h1] at h; dsimp only at h
      have hl1 := aluReadReg_len h1
      simp only [List.length_nil, Nat.zero_add] at hl1
      cases op with
      | RBIT | CLZ | REV | REV16 =>
          injection h with hEq; subst hEq; simp [aluFinishGpr_len, aluEmit, hl1]; try omega
      | REV32 =>
          cases w <;> (injection h with hEq; subst hEq; simp [aluFinishGpr_len, aluEmit, hl1]; try omega)
      | CLS => cases h

/-- Helper linking `arm64AluGprCheckFast` to `arm64SplitAluGprExact` when the expected op length is `n`. -/
private theorem arm64SplitAluGprExact_of_fast {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {rd : Reg} {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op} {expOps? : Option (List Op)} {n : Nat}
    (hRel : FastStepState.Rel fst st)
    (hChk : arm64AluGprCheckFast cc rd fst remOps expOps? = some (fst', opsRest))
    (hLen : ∀ expOps, expOps? = some expOps → expOps.length = n)
    (hRef : ∀ ops1 st', arm64AluGprCheck cc rd st ops1 expOps? = some st' →
      checkArm64AluInsn lm cc insn st ops1 = some st') :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      arm64SplitAluGprExact lm cc insn rd st n remOps = some (st', ops1, opsRest) := by
  rcases arm64AluGprCheckFast_sound cc rd hRel hChk with ⟨ops1, st', hApp, hRel', hGpr, hZr, hNzr⟩
  refine ⟨ops1, st', hApp, hRel', ?_⟩
  unfold arm64SplitAluGprExact
  cases hIsZr : arm64IsZr rd with
  | true =>
      have hOpsNil := hZr hIsZr
      subst hOpsNil
      simp only [List.nil_append] at hApp; subst hApp
      have hStEq : st' = st := by
        unfold arm64AluGprCheck at hGpr
        simp [hIsZr, arm64OpsEq] at hGpr
        exact hGpr.symm
      subst hStEq
      simp
  | false =>
      cases rd with
      | xzr => simp [arm64IsZr] at hIsZr
      | sp => simp [arm64AluGprCheckFast] at hChk
      | gpr idx =>
          rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
          rw [hEqOps] at hApp hGpr ⊢
          have hN : expOps.length = n := hLen expOps hExp
          simp only [Bool.false_eq_true, ↓reduceIte, arm64SplitAtExact]
          rw [hApp, ← hN, arm64SplitAtNat_append]
          dsimp only
          rw [hRef expOps st' hGpr]

private theorem arm64SplitAddSubImm_noAlloca (lm : LeakModel) (cc : CallConv Arm64Loc)
    (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (st : Arm64StepState) (remOps : List Op)
    (hOp : op = .ADD ∨ op = .SUB) (hNotSp : rd ≠ .sp)
    (hAll : isAllocaOpHead remOps = false) (hNzr : arm64IsZr rd = false) :
    arm64SplitAddSubImm lm cc w op rd rn imm12 shift12 st remOps =
      arm64SplitAtExact (checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st)
        (arm64SplitAluReadLen (arm64RegWidthToW w) rn + 2 + arm64SplitAluFinishLen w) remOps := by
  rcases hOp with rfl | rfl <;> cases rd with
  | sp => exact (hNotSp rfl).elim
  | xzr => simp [arm64IsZr] at hNzr
  | gpr idx =>
      unfold arm64SplitAddSubImm
      cases remOps with
      | nil => simp [hNzr]
      | cons o os =>
          cases o with
          | pure pop args =>
              cases pop with
              | allocaAddr _ _ =>
                  cases args with
                  | nil => simp [isAllocaOpHead] at hAll
                  | cons _ _ => simp [hNzr]
              | _ => simp [hNzr]
          | _ => simp [hNzr]

/-- Soundness of `checkArm64AluInsnFast`: every accepted instruction produces the exact same
    split `(st', ops1, opsRest)` as `findArm64InsnSplitFast` up to `FastStepState.Rel`. -/
theorem checkArm64AluInsnFast_findSplit (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64AluInsnFast lm cc insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplitFast lm cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  have hLocRel := hRel.1
  cases insn with
  | nop =>
      simp only [checkArm64AluInsnFast, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact ⟨[], st, rfl, hRel, rfl⟩
  | hint imm =>
      simp only [checkArm64AluInsnFast] at hChk
      split at hChk
      · rename_i hNop
        simp only [Option.some.injEq, Prod.mk.injEq] at hChk
        rcases hChk with ⟨rfl, rfl⟩
        exact ⟨[], st, rfl, hRel, by simp [findArm64InsnSplitFast, hNop]⟩
      · cases hChk
  | prfm _ _ | prfmLit _ _ =>
      cases lm with
      | traced => simp [checkArm64AluInsnFast] at hChk
      | erased =>
          simp only [checkArm64AluInsnFast, Option.some.injEq, Prod.mk.injEq] at hChk
          rcases hChk with ⟨rfl, rfl⟩
          exact ⟨[], st, rfl, hRel, rfl⟩
  | barrier crm op2 =>
      simp only [checkArm64AluInsnFast] at hChk
      split at hChk
      · cases hChk
      · rename_i hCond
        simp only [Option.some.injEq, Prod.mk.injEq] at hChk
        rcases hChk with ⟨rfl, rfl⟩
        exact ⟨[], st, rfl, hRel, by simp [findArm64InsnSplitFast, hCond]⟩
  | addSubImm w op rd rn imm12 shift12 =>
      cases op with
      | ADDS | SUBS => simp [checkArm64AluInsnFast] at hChk
      | ADD | SUB =>
          cases hAll : isAllocaOpHead remOps with
          | true =>
              cases rd <;> simp [checkArm64AluInsnFast, hAll] at hChk
          | false =>
              cases rd with
              | sp => simp [checkArm64AluInsnFast] at hChk
              | xzr | gpr idx =>
                  simp only [checkArm64AluInsnFast, hAll, Bool.false_eq_true, ↓reduceIte,
                    aluReadRegFast_eq _ true rn hLocRel []] at hChk
                  rcases arm64AluGprCheckFast_sound cc _ hRel hChk with
                    ⟨ops1, st', hApp, hRel', hGpr, hZr, hNzr⟩
                  refine ⟨ops1, st', hApp, hRel', ?_⟩
                  simp only [findArm64InsnSplitFast]
                  cases hIsZr : arm64IsZr _ with
                  | true =>
                      have hNil := hZr hIsZr; subst hNil
                      simp only [List.nil_append] at hApp; subst hApp
                      have hStEq : st' = st := by
                        unfold arm64AluGprCheck at hGpr; simp [hIsZr, arm64OpsEq] at hGpr; exact hGpr.symm
                      subst hStEq
                      simp [arm64SplitAddSubImm, hIsZr]
                  | false =>
                      rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
                      subst hEqOps
                      cases hR : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
                      | none => simp [hR] at hExp
                      | some p =>
                          rcases p with ⟨ops1', lhs'⟩
                          simp only [hR, Option.some.injEq] at hExp
                          have hl := aluReadReg_len hR
                          simp only [List.length_nil, Nat.zero_add] at hl
                          have hLen : ops1.length =
                              arm64SplitAluReadLen (arm64RegWidthToW w) rn + 2 + arm64SplitAluFinishLen w := by
                            rw [← hExp]; simp only [aluFinishGpr_len, aluEmit_len]; omega
                          rw [arm64SplitAddSubImm_noAlloca (hOp := by simp) (hNotSp := by simp) (hAll := hAll) (hNzr := hIsZr)]
                          simp only [arm64SplitAtExact]
                          rw [hApp, ← hLen, arm64SplitAtNat_append]
                          dsimp only [checkArm64AluInsn]
                          simp only [hR] at hGpr ⊢
                          rw [hGpr]
  | addSubShift w op rd rn rm sh amt =>
      cases op with
      | ADDS | SUBS => simp [checkArm64AluInsnFast] at hChk
      | ADD | SUB =>
          simp only [checkArm64AluInsnFast, aluReadRegFast_eq _ false rn hLocRel [],
            show ∀ b, aluReadRegFast (arm64RegWidthToW w) false rm fst.flm b =
              aluReadReg (arm64RegWidthToW w) false rm st.locMap b from
              fun b => aluReadRegFast_eq _ false rm hLocRel b] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => by
              cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
              | none => simp [h1] at hExp
              | some p1 =>
                  simp only [h1] at hExp
                  cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap p1.1 with
                  | none => simp [h2] at hExp
                  | some p2 =>
                      simp only [h2, Option.some.injEq] at hExp; subst hExp
                      have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                      simp [aluFinishGpr_len, aluEmit, aluApplyShift_len] at hl1 hl2 ⊢; omega)
            (fun ops1 st' hG => hG)
  | addSubExt w op rd rn rm ext amt =>
      cases op with
      | ADDS | SUBS => simp [checkArm64AluInsnFast] at hChk
      | ADD | SUB =>
          simp only [checkArm64AluInsnFast, blt_eq_decide_lt] at hChk
          split at hChk
          · rename_i hAmt
            simp only [aluReadRegFast_eq _ true rn hLocRel [],
              show ∀ b, aluExtendRegFast (arm64RegWidthToW w) rm ext fst.flm b =
                aluExtendReg (arm64RegWidthToW w) rm ext st.locMap b from
                fun b => aluExtendRegFast_eq _ rm ext hLocRel b] at hChk
            simp only [findArm64InsnSplitFast, hAmt]
            exact arm64SplitAluGprExact_of_fast hRel hChk
              (fun expOps hExp => by
                cases h1 : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
                | none => simp [h1] at hExp
                | some p1 =>
                    simp only [h1] at hExp
                    cases h2 : aluExtendReg (arm64RegWidthToW w) rm ext st.locMap p1.1 with
                    | none => simp [h2] at hExp
                    | some p2 =>
                        simp only [h2, Option.some.injEq] at hExp; subst hExp
                        have hl1 := aluReadReg_len h1; have hl2 := aluExtendReg_len h2
                        simp [aluFinishGpr_len, aluEmit, aluApplyShift_len] at hl1 hl2 ⊢; omega)
              (fun ops1 st' hG => by simp [checkArm64AluInsn, hAmt]; exact hG)
          · cases hChk
  | logicalImm w op rd rn mask =>
      cases op with
      | ANDS | BICS => simp [checkArm64AluInsnFast] at hChk
      | AND | ORR | EOR | BIC | ORN | EON =>
          simp only [checkArm64AluInsnFast, aluReadRegFast_eq _ false rn hLocRel []] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => by
              cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
              | none => simp [h1] at hExp
              | some p1 =>
                  simp only [h1] at hExp
                  have hl1 := aluReadReg_len h1
                  have hl2 := aluLogicalCombine_len hExp
                  simp [aluEmit] at hl1 hl2; omega)
            (fun ops1 st' hG => hG)
  | logicalShift w op rd rn rm sh amt =>
      cases op with
      | ANDS | BICS => simp [checkArm64AluInsnFast] at hChk
      | AND | ORR | EOR | BIC | ORN | EON =>
          simp only [checkArm64AluInsnFast, aluReadRegFast_eq _ false rn hLocRel [],
            show ∀ b, aluReadRegFast (arm64RegWidthToW w) false rm fst.flm b =
              aluReadReg (arm64RegWidthToW w) false rm st.locMap b from
              fun b => aluReadRegFast_eq _ false rm hLocRel b] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => by
              cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
              | none => simp [h1] at hExp
              | some p1 =>
                  simp only [h1] at hExp
                  cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap p1.1 with
                  | none => simp [h2] at hExp
                  | some p2 =>
                      simp only [h2] at hExp
                      have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                      have hl3 := aluLogicalCombine_len hExp
                      simp [aluApplyShift_len] at hl1 hl2 hl3; omega)
            (fun ops1 st' hG => hG)
  | dataProc2 w op rd rn rm =>
      simp only [checkArm64AluInsnFast, aluReadRegFast_eq _ false rn hLocRel [],
        show ∀ b, aluReadRegFast (arm64RegWidthToW w) false rm fst.flm b =
          aluReadReg (arm64RegWidthToW w) false rm st.locMap b from
          fun b => aluReadRegFast_eq _ false rm hLocRel b] at hChk
      exact arm64SplitAluGprExact_of_fast hRel hChk
        (fun expOps hExp => by
          cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
          | none => simp [h1] at hExp
          | some p1 =>
              simp only [h1] at hExp
              cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap p1.1 with
              | none => simp [h2] at hExp
              | some p2 =>
                  simp only [h2, Option.some.injEq] at hExp; subst hExp
                  have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                  simp [aluFinishGpr_len, aluEmit] at hl1 hl2 ⊢; omega)
        (fun ops1 st' hG => hG)
  | dataProc3 w op rd rn rm ra =>
      cases op with
      | MADD | MSUB =>
          simp only [checkArm64AluInsnFast, aluReadRegFast_eq _ false rn hLocRel [],
            show ∀ b, aluReadRegFast (arm64RegWidthToW w) false rm fst.flm b =
              aluReadReg (arm64RegWidthToW w) false rm st.locMap b from
              fun b => aluReadRegFast_eq _ false rm hLocRel b,
            show ∀ b, aluReadRegFast (arm64RegWidthToW w) false ra fst.flm b =
              aluReadReg (arm64RegWidthToW w) false ra st.locMap b from
              fun b => aluReadRegFast_eq _ false ra hLocRel b] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => by
              cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
              | none => simp [h1] at hExp
              | some p1 =>
                  simp only [h1] at hExp
                  cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap p1.1 with
                  | none => simp [h2] at hExp
                  | some p2 =>
                      simp only [h2] at hExp
                      cases h3 : aluReadReg (arm64RegWidthToW w) false ra st.locMap p2.1 with
                      | none => simp [h3] at hExp
                      | some p3 =>
                          simp only [h3, Option.some.injEq] at hExp; subst hExp
                          have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2; have hl3 := aluReadReg_len h3
                          simp [aluFinishGpr_len, aluEmit] at hl1 hl2 hl3 ⊢; omega)
            (fun ops1 st' hG => hG)
      | SMADDL | SMSUBL | UMADDL | UMSUBL =>
          cases w with
          | W32 => simp [checkArm64AluInsnFast] at hChk
          | W64 =>
              simp only [checkArm64AluInsnFast, aluReadRegFast_eq .w32 false rn hLocRel [],
                show ∀ b, aluReadRegFast .w32 false rm fst.flm b =
                  aluReadReg .w32 false rm st.locMap b from
                  fun b => aluReadRegFast_eq .w32 false rm hLocRel b,
                show ∀ b, aluReadRegFast .w64 false ra fst.flm b =
                  aluReadReg .w64 false ra st.locMap b from
                  fun b => aluReadRegFast_eq .w64 false ra hLocRel b] at hChk
              exact arm64SplitAluGprExact_of_fast hRel hChk
                (fun expOps hExp => by
                  cases h1 : aluReadReg .w32 false rn st.locMap [] with
                  | none => simp [h1] at hExp
                  | some p1 =>
                      simp only [h1] at hExp
                      cases h2 : aluReadReg .w32 false rm st.locMap p1.1 with
                      | none => simp [h2] at hExp
                      | some p2 =>
                          simp only [h2] at hExp
                          split at hExp
                          · cases hExp
                          · rename_i p3 h3
                            simp only [Option.some.injEq] at hExp; subst hExp
                            have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2; have hl3 := aluReadReg_len h3
                            simp only [List.length_nil, Nat.zero_add, aluFinishGpr_len, aluEmit_len,
                              arm64SplitAluFinishLen] at hl1 hl2 hl3 ⊢
                            omega)
                (fun ops1 st' hG => hG)
      | SMULH | UMULH =>
          cases w with
          | W32 => simp [checkArm64AluInsnFast] at hChk
          | W64 =>
              simp only [checkArm64AluInsnFast] at hChk
              cases hIsZr : arm64IsZr rd with
              | true =>
                  simp only [hIsZr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  exact ⟨[], st, rfl, hRel, by simp [findArm64InsnSplitFast, arm64SplitDataProc3, hIsZr]⟩
              | false =>
                  cases rd with
                  | xzr => simp [arm64IsZr] at hIsZr
                  | sp => simp [hIsZr] at hChk
                  | gpr idx =>
                      simp only [hIsZr, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases remOps with
                      | cons op0 rest =>
                          cases op0 with
                          | isaRaw r' args =>
                              dsimp only at hChk
                              split at hChk
                              · rename_i fst1 hIsl
                                simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                rcases hChk with ⟨rfl, rfl⟩
                                rcases arm64CheckIslandFastState_sound lm cc _ hRel hIsl with ⟨st', hRel', hRef⟩
                                exact ⟨[.isaRaw r' args], st', rfl, hRel', by
                                  simp [findArm64InsnSplitFast, arm64SplitDataProc3, hIsZr, hRef]⟩
                              · cases hChk
                          | _ =>
                              rw [aluReadRegFast_eq .w64 false rn hLocRel []] at hChk
                              have hR2 : ∀ b, aluReadRegFast .w64 false rm fst.flm b = aluReadReg .w64 false rm st.locMap b :=
                                fun b => aluReadRegFast_eq .w64 false rm hLocRel b
                              simp only [hR2] at hChk
                              rcases arm64AluGprCheckFast_sound cc (.gpr idx) hRel hChk with
                                ⟨ops1, st', hApp, hRel', hGpr, _, hNzr⟩
                              rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
                              rw [hEqOps] at hApp hGpr
                              cases h1 : aluReadReg .w64 false rn st.locMap [] with
                              | none => simp [h1] at hExp
                              | some p1 =>
                                  rcases p1 with ⟨b1, n1⟩
                                  simp only [h1] at hExp
                                  cases h2 : aluReadReg .w64 false rm st.locMap b1 with
                                  | none => simp [h2] at hExp
                                  | some p2 =>
                                      rcases p2 with ⟨b2, m2⟩
                                      simp only [h2, Option.some.injEq] at hExp
                                      have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                                      simp only [List.length_nil, Nat.zero_add] at hl1
                                      have hLen : expOps.length = arm64SplitAluReadLen .w64 rn + arm64SplitAluReadLen .w64 rm + 1 := by
                                        rw [← hExp]; simp only [aluFinishGpr_len, aluEmit_len, arm64SplitAluFinishLen]; omega
                                      have hNotSingleIsa : ∀ r' a', expOps ≠ [.isaRaw r' a'] := by
                                        intro r' a' hEq
                                        rw [hEq] at hApp; cases hApp
                                      refine ⟨expOps, st', hApp, hRel', ?_⟩
                                      simp only [findArm64InsnSplitFast, arm64SplitDataProc3, hIsZr,
                                        Bool.false_eq_true, ↓reduceIte, arm64SplitAtExact]
                                      rw [hApp, ← hLen, arm64SplitAtNat_append]
                                      dsimp only
                                      cases expOps with
                                      | nil => exact (by simp [arm64SplitAluReadLen] at hLen)
                                      | cons e0 es =>
                                          cases e0 with
                                          | isaRaw r' a' =>
                                              cases es with
                                              | nil => exact (hNotSingleIsa r' a' rfl).elim
                                              | cons _ _ =>
                                                  dsimp only [checkArm64AluInsn]
                                                  simp only [h1, h2] at hGpr ⊢
                                                  rw [hGpr]
                                          | _ =>
                                              dsimp only [checkArm64AluInsn]
                                              simp only [h1, h2] at hGpr ⊢
                                              rw [hGpr]
                      | nil =>
                          rcases arm64AluGprCheckFast_sound cc (.gpr idx) hRel hChk with
                            ⟨ops1, _, hApp, _, _, _, hNzr⟩
                          rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
                          rw [hEqOps] at hApp
                          cases h1 : aluReadRegFast .w64 false rn fst.flm [] with
                          | none => simp [h1] at hExp
                          | some p1 =>
                              rcases p1 with ⟨b1, n1⟩; simp only [h1] at hExp
                              cases h2 : aluReadRegFast .w64 false rm fst.flm b1 with
                              | none => simp [h2] at hExp
                              | some p2 =>
                                  rcases p2 with ⟨b2, m2⟩; simp only [h2, Option.some.injEq] at hExp
                                  subst hExp
                                  have hPos := congrArg List.length hApp
                                  simp only [List.length_nil, List.length_append, aluFinishGpr_len, aluEmit_len] at hPos
                                  omega
  | moveWide w op rd imm16 hw =>
      simp only [checkArm64AluInsnFast] at hChk
      cases op with
      | MOVZ | MOVN =>
          rcases arm64AluGprCheckFast_sound cc rd hRel hChk with ⟨ops1, st', hApp, hRel', hGpr, hZr, hNzr⟩
          refine ⟨ops1, st', hApp, hRel', ?_⟩
          simp only [findArm64InsnSplitFast, arm64SplitMoveWide]
          cases hIsZr : arm64IsZr rd with
          | true =>
              have hNil := hZr hIsZr; subst hNil
              simp only [List.nil_append] at hApp; subst hApp
              have hStEq : st' = st := by
                unfold arm64AluGprCheck at hGpr; simp [hIsZr, arm64OpsEq] at hGpr; exact hGpr.symm
              subst hStEq; simp []
          | false =>
              cases rd with
              | xzr => simp [arm64IsZr] at hIsZr
              | sp => simp [arm64AluGprCheckFast] at hChk
              | gpr idx =>
                  rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
                  rw [hEqOps] at hApp hGpr ⊢
                  simp only [Option.some.injEq] at hExp
                  have hLen : expOps.length = 1 + arm64SplitAluFinishLen w := by
                    rw [← hExp]; simp only [aluFinishGpr_len, aluEmit_len, List.length_nil, Nat.zero_add]
                  simp only [Bool.false_eq_true, ↓reduceIte, arm64SplitAtExact]
                  rw [hApp, ← hLen, arm64SplitAtNat_append]
                  dsimp only [checkArm64AluInsn]
                  rw [hGpr]
      | MOVK =>
          simp only [ble_eq_decide_le] at hChk
          have hAddEq : Nat.add hw 16 = hw + 16 := rfl
          rw [hAddEq] at hChk
          rw [aluReadRegFast_eq _ false rd hLocRel []] at hChk
          rcases arm64AluGprCheckFast_sound cc rd hRel hChk with ⟨ops1, st', hApp, hRel', hGpr, hZr, hNzr⟩
          refine ⟨ops1, st', hApp, hRel', ?_⟩
          simp only [findArm64InsnSplitFast, arm64SplitMoveWide]
          cases hIsZr : arm64IsZr rd with
          | true =>
              have hNil := hZr hIsZr; subst hNil
              simp only [List.nil_append] at hApp; subst hApp
              have hStEq : st' = st := by
                unfold arm64AluGprCheck at hGpr; simp [hIsZr, arm64OpsEq] at hGpr; exact hGpr.symm
              subst hStEq; simp []
          | false =>
              cases rd with
              | xzr => simp [arm64IsZr] at hIsZr
              | sp => simp [arm64AluGprCheckFast] at hChk
              | gpr idx =>
                  rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
                  rw [hEqOps] at hApp hGpr ⊢
                  split at hExp
                  · rename_i hHw
                    cases h1 : aluReadReg (arm64RegWidthToW w) false (.gpr idx) st.locMap [] with
                    | none => simp [h1] at hExp
                    | some p1 =>
                        rcases p1 with ⟨b1, base1⟩
                        simp only [h1, Option.some.injEq] at hExp
                        have hl1 := aluReadReg_len h1
                        have hLen : expOps.length =
                            arm64SplitAluReadLen (arm64RegWidthToW w) (.gpr idx) + 2 + arm64SplitAluFinishLen w := by
                          rw [← hExp]
                          simp only [List.length_nil, Nat.zero_add] at hl1
                          simp only [aluFinishGpr_len, aluEmit_len]; omega
                        simp only [Bool.false_eq_true, ↓reduceIte, hHw, arm64SplitAtExact]
                        rw [hApp, ← hLen, arm64SplitAtNat_append]
                        dsimp only [checkArm64AluInsn]
                        simp only [hHw, h1] at hGpr ⊢
                        rw [hGpr]
                  · cases hExp
  | bitfield w op rd rn immr imms =>
      simp only [checkArm64AluInsnFast] at hChk
      cases op with
      | BFM =>
          rw [aluBfmOpsFast_eq w rd rn immr imms hLocRel] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => aluBfmOps_len hExp)
            (fun ops1 st' hG => hG)
      | UBFM | SBFM =>
          rw [aluBitfieldOpsFast_eq w _ rn immr imms hLocRel] at hChk
          exact arm64SplitAluGprExact_of_fast hRel hChk
            (fun expOps hExp => aluBitfieldOps_len hExp)
            (fun ops1 st' hG => hG)
  | extr w rd rn rm lsb =>
      simp only [checkArm64AluInsnFast, aluExtrOpsFast_eq w rn rm lsb hLocRel] at hChk
      exact arm64SplitAluGprExact_of_fast hRel hChk
        (fun expOps hExp => aluExtrOps_len hExp)
        (fun ops1 st' hG => hG)
  | dataProc1 w op rd rn =>
      simp only [checkArm64AluInsnFast, aluDataProc1OpsFast_eq w op rn hLocRel] at hChk
      rcases arm64AluGprCheckFast_sound cc rd hRel hChk with ⟨ops1, st', hApp, hRel', hGpr, hZr, hNzr⟩
      refine ⟨ops1, st', hApp, hRel', ?_⟩
      simp only [findArm64InsnSplitFast]
      cases hIsZr : arm64IsZr rd with
      | true =>
          have hNil := hZr hIsZr; subst hNil
          simp only [List.nil_append] at hApp; subst hApp
          have hStEq : st' = st := by
            unfold arm64AluGprCheck at hGpr; simp [hIsZr, arm64OpsEq] at hGpr; exact hGpr.symm
          subst hStEq; simp []
      | false =>
          cases rd with
          | xzr => simp [arm64IsZr] at hIsZr
          | sp => simp [arm64AluGprCheckFast] at hChk
          | gpr idx =>
              rcases hNzr hIsZr with ⟨expOps, hExp, hEqOps⟩
              rw [hEqOps] at hApp hGpr ⊢
              cases op with
              | CLS =>
                  unfold aluDataProc1Ops at hExp
                  cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] <;> simp [h1] at hExp
              | RBIT | CLZ | REV | REV32 | REV16 =>
                  have hLen := aluDataProc1Ops_len hExp
                  simp only [Bool.false_eq_true, ↓reduceIte, arm64SplitAtExact]
                  rw [hApp, ← hLen, arm64SplitAtNat_append]
                  dsimp only [checkArm64AluInsn]
                  rw [hGpr]
  | simdImmShift q op immh immb opc rn rd =>
      simp only [checkArm64AluInsnFast] at hChk
      cases hMod : (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
      | some val =>
          rw [hMod] at hChk
          cases remOps with
          | nil => cases hChk
          | cons op0 rest =>
              dsimp only at hChk
              let nFin : Fin 32 := ⟨rd.toNat, rd.isLt⟩
              have hDstEq : Arm64Loc.ofVReg rd = .v nFin := rfl
              have hCan := canWriteVRegIdxFast_eq cc hRel nFin
              rw [hCan] at hChk
              split at hChk
              · rename_i hCond
                simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl⟩
                rcases hRel with ⟨hLocRel, hSp, hSaved, hMask, hRet, hSpills⟩
                have hSetEq : (fst.flm.shift 1).setVRegIdx nFin.val 0 =
                    (fst.flm.shift 1).set (.v nFin) 0 := FastLocMap.setVRegIdx_eq _ nFin 0
                simp only [Bool.and_eq_true] at hCond
                refine ⟨[op0], { st with
                    locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg rd) 0 },
                  rfl, ?_, ?_⟩
                · refine ⟨?_, hSp, hSaved, hMask, hRet, hSpills⟩
                  change FastLocMap.Rel ((fst.flm.shift 1).setVRegIdx nFin.val 0) _
                  rw [hSetEq, hDstEq]
                  exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel 1) (.v nFin) 0
                · simp only [findArm64InsnSplitFast, arm64SplitSimdImmShift, hMod, hDstEq,
                    hCond.1, hCond.2, Bool.and_self, ↓reduceIte]
              · cases hChk
      | none =>
          rw [hMod] at hChk
          cases remOps with
          | nil => cases hChk
          | cons op0 rest =>
              cases op0 with
              | isaRaw r' a' =>
                  cases hIsl : arm64CheckIslandFastState lm cc (.simdImmShift q op immh immb opc rn rd) fst (.isaRaw r' a') with
                  | none => simp [hIsl] at hChk
                  | some fst1 =>
                      simp only [hIsl, Option.some.injEq, Prod.mk.injEq] at hChk
                      rcases hChk with ⟨rfl, rfl⟩
                      rcases arm64CheckIslandFastState_sound lm cc _ hRel hIsl with ⟨st', hRel', hRef⟩
                      refine ⟨[.isaRaw r' a'], st', rfl, hRel', ?_⟩
                      unfold findArm64InsnSplitFast arm64SplitSimdImmShift
                      rw [hMod]
                      dsimp only [arm64SplitIslandFast]
                      rw [hRef]
              | _ => simp [arm64CheckIslandFastState] at hChk
  | _ =>
      first
      | (simp [checkArm64AluInsnFast] at hChk; done)
      | (cases remOps with
         | nil => simp [checkArm64AluInsnFast] at hChk
         | cons op0 rest =>
             simp only [checkArm64AluInsnFast] at hChk
             split at hChk
             · rename_i fst1 hIsl
               simp only [Option.some.injEq, Prod.mk.injEq] at hChk
               rcases hChk with ⟨rfl, rfl⟩
               rcases arm64CheckIslandFastState_sound lm cc _ hRel hIsl with ⟨st', hRel', hRef⟩
               exact ⟨[op0], st', rfl, hRel', by
                 simp [findArm64InsnSplitFast, arm64SplitIslandFast, hRef]⟩
             · cases hChk)

/-! ### Flag-Rule Exact-Length Soundness -/

private theorem flagEmit_push_len (e : FlagEmit) (pop : CorePureOp) (args : List FlagHandle) :
    (e.push pop args).1.opsRev.length = e.opsRev.length + 1 := rfl

private theorem emitReadReg_len {e e' : FlagEmit} {lm : LocMap Arm64Loc} {r : Reg} {w : W}
    {h : FlagHandle} (heq : emitReadReg e lm r w = some (e', h)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagReadLen w r := by
  unfold emitReadReg at heq; unfold arm64SplitFlagReadLen
  cases hLoc : arm64RegOrSpLoc? r with
  | none =>
      rw [hLoc] at heq; simp only [Option.some.injEq] at heq
      rcases heq with ⟨rfl, _⟩; simp []
  | some loc =>
      rw [hLoc] at heq; dsimp only at heq ⊢
      cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq lm loc with
      | none => rw [hLu] at heq; cases heq
      | some v =>
          rw [hLu] at heq; dsimp only at heq
          cases hW : arm64WEq w .w64 with
          | true => simp only [hW, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq ⊢; rcases heq with ⟨rfl, _⟩; omega
          | false => simp only [hW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heq ⊢; rcases heq with ⟨rfl, _⟩; simp []

private theorem emitShift_len (e : FlagEmit) (w : W) (v : FlagHandle) (sh : ShiftType) (amt : Nat) :
    (emitShift e w v sh amt).1.opsRev.length = e.opsRev.length + arm64SplitShiftLen amt := by
  unfold emitShift arm64SplitShiftLen
  split <;> simp [FlagEmit.push]

private theorem emitExtend_len {e e' : FlagEmit} {lm : LocMap Arm64Loc} {rm : Reg}
    {ext : ExtendType} {dstW : W} {h : FlagHandle}
    (heq : emitExtend e lm rm ext dstW = some (e', h)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagExtendLen dstW rm ext := by
  unfold emitExtend at heq; unfold arm64SplitFlagExtendLen
  dsimp only at heq ⊢
  cases hR : emitReadReg e lm rm (extendSrcW ext dstW) with
  | none => rw [hR] at heq; cases heq
  | some p =>
      rcases p with ⟨e1, raw⟩
      rw [hR] at heq; dsimp only at heq
      have hRl := emitReadReg_len hR
      cases hEq : arm64WEq (extendSrcW ext dstW) dstW with
      | true =>
          simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq ⊢
          rcases heq with ⟨rfl, _⟩; omega
      | false =>
          simp only [hEq, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          cases hSg : extendSigned ext with
          | true =>
              simp only [hSg, ↓reduceIte, Option.some.injEq] at heq
              rcases heq with ⟨rfl, _⟩; simp [hRl]; omega
          | false =>
              simp only [hSg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heq
              rcases heq with ⟨rfl, _⟩; simp [hRl]; omega

private theorem emitWriteGpr_len {e e' : FlagEmit} {rd : Reg} {w : W} {v : FlagHandle}
    {us : List (Arm64Loc × FlagHandle)} (h : emitWriteGpr e rd w v = some (e', us)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagWriteLen w rd ∧ rd ≠ .sp := by
  unfold emitWriteGpr at h; unfold arm64SplitFlagWriteLen
  cases hG : arm64GprLoc? rd with
  | some dst =>
      rw [hG] at h; dsimp only at h ⊢
      have hNotSp : rd ≠ .sp := by intro hSp; subst hSp; simp [arm64GprLoc?] at hG
      cases hW : arm64WEq w .w64 with
      | true =>
          simp only [hW, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, _⟩; exact ⟨by omega, hNotSp⟩
      | false =>
          simp only [hW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          rcases h with ⟨rfl, _⟩; exact ⟨by simp [FlagEmit.push], hNotSp⟩
  | none =>
      rw [hG] at h; dsimp only at h ⊢
      cases hZr : isArm64ZeroReg rd with
      | true =>
          simp only [hZr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hNotSp : rd ≠ .sp := by intro hSp; subst hSp; simp [isArm64ZeroReg] at hZr
          exact ⟨by omega, hNotSp⟩
      | false => simp [hZr] at h

private theorem emitAddSubFlags_len {e e' : FlagEmit} {w : W} {isSub : Bool} {rd : Reg}
    {lhs rhs : FlagHandle} {us : List (Arm64Loc × FlagHandle)}
    (h : emitAddSubFlags e w isSub rd lhs rhs = some (e', us)) :
    e'.opsRev.length = e.opsRev.length + 6 + arm64SplitFlagWriteLen w rd ∧ rd ≠ .sp := by
  cases isSub <;> unfold emitAddSubFlags at h
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i e2 us2 hW
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
      refine ⟨?_, hSp⟩
      simp only [emitNZFlags, FlagEmit.push, List.length_cons] at hl ⊢; omega

private theorem emitLogicalFlags_len {e e' : FlagEmit} {w : W} {inv : Bool} {rd : Reg}
    {lhs rhs : FlagHandle} {us : List (Arm64Loc × FlagHandle)}
    (h : emitLogicalFlags e w inv rd lhs rhs = some (e', us)) :
    e'.opsRev.length = e.opsRev.length + 5 + (if inv then 1 else 0) + arm64SplitFlagWriteLen w rd ∧ rd ≠ .sp := by
  cases inv <;> unfold emitLogicalFlags at h
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · cases h
    · rename_i e2 us2 hW
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
      refine ⟨?_, hSp⟩
      simp only [emitNZFlags, FlagEmit.push, List.length_cons] at hl ⊢; omega

private theorem emitAddSubCarry_len {e e' : FlagEmit} {w : W} {op : AddSubOp} {rd : Reg}
    {lhs rhs cIn : FlagHandle} {us : List (Arm64Loc × FlagHandle)}
    (h : emitAddSubCarry e w op rd lhs rhs cIn = some (e', us)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitAddSubCarryLen w op rd ∧ rd ≠ .sp := by
  cases op <;> unfold emitAddSubCarry at h <;> unfold arm64SplitAddSubCarryLen <;>
    dsimp only [AddSubOp.setsFlags, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · cases hW : emitWriteGpr (e.push (.adc w) [lhs, rhs, cIn]).1 rd w (e.push (.adc w) [lhs, rhs, cIn]).2 with
    | none => rw [hW] at h; cases h
    | some p =>
        rcases p with ⟨e2, us2⟩; rw [hW] at h; simp only [] at h; rcases h with ⟨rfl, _⟩
        rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
        exact ⟨by simp only [FlagEmit.push, List.length_cons] at hl ⊢; omega, hSp⟩
  · cases hW : emitWriteGpr (e.push (.adc w) [lhs, rhs, cIn]).1 rd w (e.push (.adc w) [lhs, rhs, cIn]).2 with
    | none => rw [hW] at h; cases h
    | some p =>
        rcases p with ⟨e2, us2⟩; rw [hW] at h; simp only [] at h; rcases h with ⟨rfl, _⟩
        rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
        exact ⟨by simp only [emitNZFlags, FlagEmit.push, List.length_cons] at hl ⊢; omega, hSp⟩
  · cases hW : emitWriteGpr ((e.push .boolNot [cIn]).1.push (.sbb w) [lhs, rhs, (e.push .boolNot [cIn]).2]).1 rd w
        ((e.push .boolNot [cIn]).1.push (.sbb w) [lhs, rhs, (e.push .boolNot [cIn]).2]).2 with
    | none => rw [hW] at h; cases h
    | some p =>
        rcases p with ⟨e2, us2⟩; rw [hW] at h; simp only [] at h; rcases h with ⟨rfl, _⟩
        rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
        exact ⟨by simp only [FlagEmit.push, List.length_cons] at hl ⊢; omega, hSp⟩
  · cases hW : emitWriteGpr ((e.push .boolNot [cIn]).1.push (.sbb w) [lhs, rhs, (e.push .boolNot [cIn]).2]).1 rd w
        ((e.push .boolNot [cIn]).1.push (.sbb w) [lhs, rhs, (e.push .boolNot [cIn]).2]).2 with
    | none => rw [hW] at h; cases h
    | some p =>
        rcases p with ⟨e2, us2⟩; rw [hW] at h; simp only [] at h; rcases h with ⟨rfl, _⟩
        rcases emitWriteGpr_len hW with ⟨hl, hSp⟩
        exact ⟨by simp only [emitNZFlags, FlagEmit.push, List.length_cons] at hl ⊢; omega, hSp⟩

private theorem emitCondCompareFlags_len (e : FlagEmit) (w : W) (isSub : Bool)
    (condH lhs rhs : FlagHandle) (nzcv : BitVec 4) :
    (emitCondCompareFlags e w isSub condH lhs rhs nzcv).1.opsRev.length = e.opsRev.length + 14 := by
  cases isSub <;> unfold emitCondCompareFlags emitNZFlags <;> simp [FlagEmit.push]

private theorem emitCondSelect_len {e e' : FlagEmit} {w : W} {op : CondSelectOp} {rd : Reg}
    {condH tVal mVal : FlagHandle} {us : List (Arm64Loc × FlagHandle)}
    (h : emitCondSelect e w op rd condH tVal mVal = some (e', us)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitCondSelectLen w op rd ∧ rd ≠ .sp := by
  cases op <;> unfold emitCondSelect at h <;> unfold arm64SplitCondSelectLen <;> dsimp only at h ⊢
  all_goals
    rcases emitWriteGpr_len h with ⟨hl, hSp⟩
    exact ⟨by simp only [FlagEmit.push, List.length_cons] at hl ⊢; omega, hSp⟩

private theorem arm64CondOps_len {cond : AsmCore.CondCode} {lm : LocMap Arm64Loc}
    {cOps : List Op} {v : VarId} (h : arm64CondOps cond lm = some (cOps, v)) :
    cOps.length = arm64SplitCondOpsLen cond := by
  cases cond <;> unfold arm64CondOps at h <;> unfold arm64SplitCondOpsLen <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨rfl, _⟩; rfl)
    | (rcases h with ⟨_, _, rfl, _⟩; rfl)
    | (rcases h with ⟨_, _, _, _, rfl, _⟩; rfl)
    | (rcases h with ⟨_, _, _, _, _, _, rfl, _⟩; rfl)

private theorem arm64SplitFlagGprExact_of_finish {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : _root_.Arm64.Instr} {rd : Reg} {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest prefixOps : List Op} {fmBase : FastLocMap} {mBase : LocMap Arm64Loc}
    {e : FlagEmit} {updates : List (Arm64Loc × FlagHandle)} {n : Nat}
    (hRel : FastStepState.Rel fst st) (hBase : FastLocMap.Rel fmBase mBase)
    (hChk : finishFlagRuleFast cc fst remOps prefixOps fmBase e updates = some (fst', opsRest))
    (hNotSp : rd ≠ .sp)
    (hLen : prefixOps.length + e.opsRev.length = n)
    (hRef : ∀ ops1 st', finishFlagRule cc st ops1 prefixOps mBase e updates = some st' →
      checkArm64FlagsInsn lm cc insn st ops1 = some st') :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      arm64SplitFlagGprExact lm cc insn rd st n remOps = some (st', ops1, opsRest) := by
  rcases finishFlagRuleFast_sound cc hRel hBase hChk with ⟨ops1, st', hApp, hRel', hOps1, hFin⟩
  refine ⟨ops1, st', hApp, hRel', ?_⟩
  unfold arm64SplitFlagGprExact
  cases rd with
  | sp => exact (hNotSp rfl).elim
  | xzr | gpr _ =>
      have hOpsLen : ops1.length = n := by rw [hOps1, List.length_append, List.length_reverse]; exact hLen
      simp only [arm64SplitAtExact]
      rw [hApp, ← hOpsLen, arm64SplitAtNat_append]
      dsimp only
      rw [hRef ops1 st' hFin]

/-- Soundness of `checkArm64FlagsInsnFast`: every accepted instruction produces the exact same
    split `(st', ops1, opsRest)` as `findArm64InsnSplitFast` up to `FastStepState.Rel`. -/
theorem checkArm64FlagsInsnFast_findSplit (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64FlagsInsnFast lm cc insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplitFast lm cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  have hLocRel := hRel.1
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      cases op with
      | ADD | SUB => simp [checkArm64FlagsInsnFast, AddSubOp.setsFlags] at hChk
      | ADDS | SUBS =>
          simp only [checkArm64FlagsInsnFast, AddSubOp.setsFlags, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, emitReadRegFast_eq _ hLocRel] at hChk
          cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              split at hChk
              · cases hChk
              · rename_i e3 us3 h3
                rcases emitAddSubFlags_len h3 with ⟨hl3, hNotSp⟩
                have hl1 := emitReadReg_len h1
                exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                  (by simp only [List.length_nil, Nat.zero_add, FlagEmit.push, List.length_cons] at hl1 hl3 ⊢; omega)
                  (fun ops1 st' hFin => by
                    dsimp only [checkArm64FlagsInsn]
                    simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h3, hFin])
  | addSubShift w op rd rn rm shift amount =>
      cases op with
      | ADD | SUB => simp [checkArm64FlagsInsnFast, AddSubOp.setsFlags] at hChk
      | ADDS | SUBS =>
          simp only [checkArm64FlagsInsnFast, AddSubOp.setsFlags, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, emitReadRegFast_eq _ hLocRel] at hChk
          cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
              | none => rw [h2] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhsRaw⟩
                  rw [h2] at hChk; dsimp only at hChk
                  split at hChk
                  · cases hChk
                  · rename_i e4 us4 h4
                    rcases emitAddSubFlags_len h4 with ⟨hl4, hNotSp⟩
                    have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                    exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                      (by simp only [List.length_nil, Nat.zero_add, emitShift_len] at hl1 hl2 hl4 ⊢; omega)
                      (fun ops1 st' hFin => by
                        dsimp only [checkArm64FlagsInsn]
                        simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, h4, hFin])
  | addSubExt w op rd rn rm ext amount =>
      cases op with
      | ADD | SUB => simp [checkArm64FlagsInsnFast, AddSubOp.setsFlags] at hChk
      | ADDS | SUBS =>
          simp only [checkArm64FlagsInsnFast, AddSubOp.setsFlags, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, blt_eq_decide_lt] at hChk
          split at hChk
          · cases hChk
          · rename_i hAmt
            have hAmtLt : amount < (arm64RegWidthToW w).bits := of_decide_eq_true (by
              cases hb : decide (amount < (arm64RegWidthToW w).bits) with
              | true => rfl
              | false => simp [hb] at hAmt)
            have hNotGe : ¬ amount ≥ (arm64RegWidthToW w).bits := by omega
            rw [emitReadRegFast_eq _ hLocRel] at hChk
            cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
            | none => rw [h1] at hChk; cases hChk
            | some p1 =>
                rcases p1 with ⟨e1, lhs⟩
                rw [h1] at hChk; dsimp only at hChk
                rw [emitExtendFast_eq _ hLocRel] at hChk
                cases h2 : emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
                | none => rw [h2] at hChk; cases hChk
                | some p2 =>
                    rcases p2 with ⟨e2, rhsExt⟩
                    rw [h2] at hChk; dsimp only at hChk
                    split at hChk
                    · cases hChk
                    · rename_i e4 us4 h4
                      rcases emitAddSubFlags_len h4 with ⟨hl4, hNotSp⟩
                      have hl1 := emitReadReg_len h1; have hl2 := emitExtend_len h2
                      simp only [findArm64InsnSplitFast, hAmtLt]
                      exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                        (by simp only [List.length_nil, Nat.zero_add, emitShift_len] at hl1 hl2 hl4 ⊢; omega)
                        (fun ops1 st' hFin => by
                          dsimp only [checkArm64FlagsInsn]
                          simp only [AddSubOp.setsFlags, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            hAmtLt, decide_true, Bool.not_true, h1, h2, h4, hFin])
  | logicalImm w op rd rn mask =>
      cases op with
      | ANDS | BICS =>
          simp only [checkArm64FlagsInsnFast, emitReadRegFast_eq _ hLocRel] at hChk
          cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              split at hChk
              · cases hChk
              · rename_i e3 us3 h3
                rcases emitLogicalFlags_len h3 with ⟨hl3, hNotSp⟩
                have hl1 := emitReadReg_len h1
                exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                  (by simp only [List.length_nil, Nat.zero_add, FlagEmit.push, List.length_cons] at hl1 hl3 ⊢; omega)
                  (fun ops1 st' hFin => by
                    dsimp only [checkArm64FlagsInsn]
                    simp only [h1, h3, hFin])
      | _ => simp [checkArm64FlagsInsnFast] at hChk
  | logicalShift w op rd rn rm shift amount =>
      cases op with
      | ANDS | BICS =>
          simp only [checkArm64FlagsInsnFast, emitReadRegFast_eq _ hLocRel] at hChk
          cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
              | none => rw [h2] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhsRaw⟩
                  rw [h2] at hChk; dsimp only at hChk
                  split at hChk
                  · cases hChk
                  · rename_i e4 us4 h4
                    rcases emitLogicalFlags_len h4 with ⟨hl4, hNotSp⟩
                    have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                    exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                      (by simp only [List.length_nil, Nat.zero_add, emitShift_len] at hl1 hl2 hl4 ⊢; omega)
                      (fun ops1 st' hFin => by
                        dsimp only [checkArm64FlagsInsn]
                        simp only [h1, h2, h4, hFin])
      | _ => simp [checkArm64FlagsInsnFast] at hChk
  | addSubCarry w op rd rn rm =>
      simp only [checkArm64FlagsInsnFast, emitReadRegFast_eq _ hLocRel, hLocRel.2 .flagC] at hChk
      cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => rw [h1] at hChk; cases hChk
      | some p1 =>
          rcases p1 with ⟨e1, lhs⟩
          rw [h1] at hChk; dsimp only at hChk
          cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
          | none => rw [h2] at hChk; cases hChk
          | some p2 =>
              rcases p2 with ⟨e2, rhs⟩
              rw [h2] at hChk; dsimp only at hChk
              cases hC : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
              | none => rw [hC] at hChk; cases hChk
              | some cVar =>
                  rw [hC] at hChk; dsimp only at hChk
                  cases h3 : emitAddSubCarry e2 (arm64RegWidthToW w) op rd lhs rhs (.base cVar) with
                  | none => rw [h3] at hChk; cases hChk
                  | some p3 =>
                      rcases p3 with ⟨e3, us3⟩
                      rw [h3] at hChk; dsimp only at hChk
                      rcases emitAddSubCarry_len h3 with ⟨hl3, hNotSp⟩
                      have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                      exact arm64SplitFlagGprExact_of_finish hRel hLocRel hChk hNotSp
                        (by simp at hl1 hl2 hl3 ⊢; omega)
                        (fun ops1 st' hFin => by simp [checkArm64FlagsInsn, h1, h2, hC, h3, hFin])
  | condCompareReg w isSub rn rm nzcv cond =>
      simp only [checkArm64FlagsInsnFast, arm64CondOpsFast_eq hLocRel] at hChk
      cases hC : arm64CondOps cond st.locMap with
      | none => rw [hC] at hChk; cases hChk
      | some pc =>
          rcases pc with ⟨cOps, condVar⟩
          rw [hC] at hChk; dsimp only at hChk
          have hShRel := FastLocMap.rel_shift hLocRel cOps.length
          simp only [emitReadRegFast_eq _ hShRel] at hChk
          cases h1 : emitReadReg {} (LocMap.shift st.locMap cOps.length) rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              cases h2 : emitReadReg e1 (LocMap.shift st.locMap cOps.length) rm (arm64RegWidthToW w) with
              | none => rw [h2] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhs⟩
                  rw [h2] at hChk; dsimp only at hChk
                  rcases finishFlagRuleFast_sound cc hRel hShRel hChk with
                    ⟨ops1, st', hApp, hRel', hOps1, hFin⟩
                  have hlC := arm64CondOps_len hC; have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                  have hLen : ops1.length = arm64SplitCondOpsLen cond +
                      arm64SplitFlagReadLen (arm64RegWidthToW w) rn +
                      arm64SplitFlagReadLen (arm64RegWidthToW w) rm + 14 := by
                    rw [hOps1, List.length_append, List.length_reverse, emitCondCompareFlags_len]
                    simp at hl1 hl2; omega
                  refine ⟨ops1, st', hApp, hRel', ?_⟩
                  simp only [findArm64InsnSplitFast, arm64SplitAtExact]
                  rw [hApp, ← hLen, arm64SplitAtNat_append]
                  dsimp only
                  have hRef : checkArm64FlagsInsn lm cc (.condCompareReg w isSub rn rm nzcv cond) st ops1 = some st' := by
                    simp [checkArm64FlagsInsn, hC, h1, h2, hFin]
                  rw [hRef]
  | condCompareImm w isSub rn imm5 nzcv cond =>
      simp only [checkArm64FlagsInsnFast, arm64CondOpsFast_eq hLocRel] at hChk
      cases hC : arm64CondOps cond st.locMap with
      | none => rw [hC] at hChk; cases hChk
      | some pc =>
          rcases pc with ⟨cOps, condVar⟩
          rw [hC] at hChk; dsimp only at hChk
          have hShRel := FastLocMap.rel_shift hLocRel cOps.length
          simp only [emitReadRegFast_eq _ hShRel] at hChk
          cases h1 : emitReadReg {} (LocMap.shift st.locMap cOps.length) rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              rcases finishFlagRuleFast_sound cc hRel hShRel hChk with
                ⟨ops1, st', hApp, hRel', hOps1, hFin⟩
              have hlC := arm64CondOps_len hC; have hl1 := emitReadReg_len h1
              have hLen : ops1.length = arm64SplitCondOpsLen cond +
                  arm64SplitFlagReadLen (arm64RegWidthToW w) rn + 15 := by
                rw [hOps1, List.length_append, List.length_reverse, emitCondCompareFlags_len]
                simp [FlagEmit.push] at hl1 ⊢; omega
              refine ⟨ops1, st', hApp, hRel', ?_⟩
              simp only [findArm64InsnSplitFast, arm64SplitAtExact]
              rw [hApp, ← hLen, arm64SplitAtNat_append]
              dsimp only
              have hRef : checkArm64FlagsInsn lm cc (.condCompareImm w isSub rn imm5 nzcv cond) st ops1 = some st' := by
                simp [checkArm64FlagsInsn, hC, h1, hFin]
              rw [hRef]
  | condSelect w op rd rn rm cond =>
      simp only [checkArm64FlagsInsnFast, arm64CondOpsFast_eq hLocRel] at hChk
      cases hC : arm64CondOps cond st.locMap with
      | none => rw [hC] at hChk; cases hChk
      | some pc =>
          rcases pc with ⟨cOps, condVar⟩
          rw [hC] at hChk; dsimp only at hChk
          have hShRel := FastLocMap.rel_shift hLocRel cOps.length
          simp only [emitReadRegFast_eq _ hShRel] at hChk
          cases h1 : emitReadReg {} (LocMap.shift st.locMap cOps.length) rn (arm64RegWidthToW w) with
          | none => rw [h1] at hChk; cases hChk
          | some p1 =>
              rcases p1 with ⟨e1, lhs⟩
              rw [h1] at hChk; dsimp only at hChk
              cases h2 : emitReadReg e1 (LocMap.shift st.locMap cOps.length) rm (arm64RegWidthToW w) with
              | none => rw [h2] at hChk; cases hChk
              | some p2 =>
                  rcases p2 with ⟨e2, rhs⟩
                  rw [h2] at hChk; dsimp only at hChk
                  cases h3 : emitCondSelect e2 (arm64RegWidthToW w) op rd (.base condVar) lhs rhs with
                  | none => rw [h3] at hChk; cases hChk
                  | some p3 =>
                      rcases p3 with ⟨e3, us3⟩
                      rw [h3] at hChk; dsimp only at hChk
                      rcases emitCondSelect_len h3 with ⟨hl3, hNotSp⟩
                      have hlC := arm64CondOps_len hC; have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                      exact arm64SplitFlagGprExact_of_finish hRel hShRel hChk hNotSp
                        (by simp at hl1 hl2 hl3; omega)
                        (fun ops1 st' hFin => by simp [checkArm64FlagsInsn, hC, h1, h2, h3, hFin])
  | fpCondSelect ftype rm cond rn rd =>
      cases lm with
      | traced => simp [checkArm64FlagsInsnFast] at hChk
      | erased =>
          simp only [checkArm64FlagsInsnFast] at hChk
          cases hFt : fcselBitcastIds? ftype with
          | none => rw [hFt] at hChk; cases hChk
          | some ids =>
              rcases ids with ⟨toScalarId, fromScalarId⟩
              rw [hFt, arm64CondOpsFast_eq hLocRel] at hChk
              have hFtOk : (ftype == 0b00#2 || ftype == 0b01#2) = true := by
                unfold fcselBitcastIds? at hFt
                split at hFt
                · rename_i h0; simp [h0]
                · split at hFt
                  · rename_i h1; simp [h1]
                  · cases hFt
              cases hC : arm64CondOps (CondCode.ofBits cond) st.locMap with
              | none => rw [hC] at hChk; cases hChk
              | some pc =>
                  rcases pc with ⟨cOps, condVar⟩
                  rw [hC] at hChk
                  have hShRel := FastLocMap.rel_shift hLocRel cOps.length
                  let rnF : Fin 32 := ⟨rn.toNat, rn.isLt⟩
                  let rmF : Fin 32 := ⟨rm.toNat, rm.isLt⟩
                  let rdF : Fin 32 := ⟨rd.toNat, rd.isLt⟩
                  have hRn : (fst.flm.shift cOps.length).lookupVRegIdx rnF.val =
                      @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap cOps.length) (Arm64Loc.ofVReg rn) :=
                    (FastLocMap.lookupVRegIdx_eq _ rnF).trans (hShRel.2 (.v rnF))
                  have hRm : (fst.flm.shift cOps.length).lookupVRegIdx rmF.val =
                      @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap cOps.length) (Arm64Loc.ofVReg rm) :=
                    (FastLocMap.lookupVRegIdx_eq _ rmF).trans (hShRel.2 (.v rmF))
                  dsimp only at hChk
                  rw [hRn, hRm] at hChk
                  cases hLuN : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap cOps.length) (Arm64Loc.ofVReg rn) with
                  | none => rw [hLuN] at hChk; cases hChk
                  | some rnVar =>
                      cases hLuM : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap cOps.length) (Arm64Loc.ofVReg rm) with
                      | none => rw [hLuN, hLuM] at hChk; cases hChk
                      | some rmVar =>
                          rw [hLuN, hLuM] at hChk
                          have hCan := canWriteVRegIdxFast_eq cc hRel rdF
                          cases hW : canWriteVRegIdxFast fst rd.toNat with
                          | false => simp [hW] at hChk
                          | true =>
                              simp only [hW, ↓reduceIte] at hChk
                              have hWRef : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.v rdF) &&
                                  @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.v rdF]) = true := by
                                rw [← hCan]; exact hW
                              cases hStrip : stripPrefixOps? remOps (cOps ++
                                  [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                                   Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]) with
                              | some tail =>
                                  rw [hStrip] at hChk
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  have hApp := (stripPrefixOps?_some_iff remOps _ tail).mp hStrip
                                  have hlC := arm64CondOps_len hC
                                  have hLen : (cOps ++ [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                                      Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]).length =
                                      arm64SplitCondOpsLen (CondCode.ofBits cond) + 3 := by
                                    simp [hlC]
                                  rcases hRel with ⟨_, hSp, hSaved, hMask, hRet, hSpills⟩
                                  have hSetEq : ((fst.flm.shift cOps.length).shift 3).setVRegIdx rdF.val 0 =
                                      ((fst.flm.shift cOps.length).shift 3).set (.v rdF) 0 :=
                                    FastLocMap.setVRegIdx_eq _ rdF 0
                                  refine ⟨_, { st with locMap := (@LocMap.set Arm64Loc arm64LocDecEq
                                      (LocMap.shift (LocMap.shift st.locMap cOps.length) 3) (Arm64Loc.ofVReg rd) 0) },
                                    hApp, ?_, ?_⟩
                                  · refine ⟨?_, hSp, hSaved, hMask, hRet, hSpills⟩
                                    change FastLocMap.Rel (((fst.flm.shift cOps.length).shift 3).setVRegIdx rdF.val 0) _
                                    rw [hSetEq]
                                    exact FastLocMap.rel_set (FastLocMap.rel_shift hShRel 3) (.v rdF) 0
                                  · simp only [findArm64InsnSplitFast, hFtOk, ↓reduceIte, arm64SplitAtExact]
                                    rw [hApp, ← hLen, arm64SplitAtNat_append]
                                    dsimp only
                                    have hRef : checkArm64FlagsInsn .erased cc (.fpCondSelect ftype rm cond rn rd) st
                                        (cOps ++ [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                                         Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]) =
                                        some { st with locMap := (@LocMap.set Arm64Loc arm64LocDecEq
                                          (LocMap.shift (LocMap.shift st.locMap cOps.length) 3) (Arm64Loc.ofVReg rd) 0) } := by
                                      unfold checkArm64FlagsInsn
                                      simp only [hFt, hC, hLuN, hLuM, (arm64OpsEq_iff _ _).mpr rfl, Bool.true_and]
                                      change (if (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.v rdF) &&
                                          @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.v rdF]) = true then _ else _) = _
                                      simp [hWRef]
                                    rw [hRef]
                              | none =>
                                  rw [hStrip] at hChk
                                  cases hF01 : (ftype == 0b01#2) with
                                  | false => simp [hF01] at hChk
                                  | true =>
                                      simp only [hF01, ↓reduceIte] at hChk
                                      rcases finishFlagRuleFast_sound cc hRel hShRel hChk with
                                        ⟨ops1, st', hApp, hRel', hOps1, hFin⟩
                                      have hlC := arm64CondOps_len hC
                                      have hLen : ops1.length = arm64SplitCondOpsLen (CondCode.ofBits cond) + 3 := by
                                        rw [hOps1]; simp [emitFpCondSelect64, FlagEmit.push, hlC]
                                      have hNotRaw : arm64OpsEq ops1 (cOps ++
                                          [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                                           Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]) = false := by
                                        cases hEq : arm64OpsEq ops1 (cOps ++
                                            [Op.pure (.select .v128) [condVar, rnVar, rmVar],
                                             Op.isaRaw toScalarId [0], Op.isaRaw fromScalarId [0]]) with
                                        | false => rfl
                                        | true =>
                                            rw [arm64OpsEq_iff] at hEq
                                            rw [hEq] at hApp
                                            have hSome := (stripPrefixOps?_some_iff remOps _ opsRest).mpr hApp
                                            rw [hSome] at hStrip; cases hStrip
                                      refine ⟨ops1, st', hApp, hRel', ?_⟩
                                      simp only [findArm64InsnSplitFast, hFtOk, ↓reduceIte, arm64SplitAtExact]
                                      rw [hApp, ← hLen, arm64SplitAtNat_append]
                                      dsimp only
                                      have hRef : checkArm64FlagsInsn .erased cc (.fpCondSelect ftype rm cond rn rd) st ops1 = some st' := by
                                        unfold checkArm64FlagsInsn
                                        simp only [hFt, hC, hLuN, hLuM, hNotRaw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hF01, hFin]
                                      rw [hRef]
  | _ => simp [checkArm64FlagsInsnFast] at hChk

/-! ## 4. Fast Control-Flow Checkers (`IdxTree` + `FastLocMap`, Zero `decide`) -/

theorem checkLocsVarsFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (ls : List Arm64Loc) (vs : List VarId) :
    checkLocsVarsFast fm ls vs = checkLocsVars lm ls vs := by
  induction ls generalizing vs with
  | nil => cases vs <;> rfl
  | cons l ls ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [checkLocsVarsFast, checkLocsVars, arm64Lookup, hRel.2 l, ih vs]
          cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
          | none => rfl
          | some v' => rfl

theorem checkTargetArgsFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (tgtLocs : LocMap Arm64Loc) (argVars : List VarId) :
    checkTargetArgsFast fm tgtLocs argVars = checkTargetArgs lm tgtLocs argVars := by
  unfold checkTargetArgsFast checkTargetArgs
  dsimp only
  induction tgtLocs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨loc, idx⟩
      simp only [List.all_cons]
      rw [ih]
      simp only [IdxTree.get?_ofList, arm64Lookup, hRel.2 loc]
      cases argVars.reverse[idx]? with
      | none => rfl
      | some v =>
          cases @LocMap.lookup Arm64Loc arm64LocDecEq lm loc <;> rfl

theorem checkFallthroughUndefFast_rel (tgtLocs : LocMap Arm64Loc) (revArgs : List VarId) :
    ∀ (ops : List Op) {fm fm' : FastLocMap} {lm : LocMap Arm64Loc},
      FastLocMap.Rel fm lm →
      checkFallthroughUndefFast tgtLocs revArgs fm ops = some fm' →
      ∃ lm', FastLocMap.Rel fm' lm' ∧
        checkFallthroughUndefLocMap tgtLocs revArgs lm ops = some lm'
  | [], _, _, lm, hRel, hChk => by
      simp only [checkFallthroughUndefFast, Option.some.injEq] at hChk
      subst hChk; exact ⟨lm, hRel, rfl⟩
  | .undef ty :: rest, fm, fm', lm, hRel, hChk => by
      simp only [checkFallthroughUndefFast] at hChk
      cases hF : findFallthroughUndefLoc revArgs rest.length ty tgtLocs with
      | none => rw [hF] at hChk; cases hChk
      | some loc =>
          rw [hF] at hChk
          have hRel1 := FastLocMap.rel_set (FastLocMap.rel_shift hRel 1) loc 0
          rcases checkFallthroughUndefFast_rel tgtLocs revArgs rest hRel1 hChk with ⟨lm', hRel', hRef⟩
          exact ⟨lm', hRel', by simp [checkFallthroughUndefLocMap, hF, hRef]⟩
  | .pure _ _ :: _, _, _, _, _, hChk | .assert _ :: _, _, _, _, _, hChk
  | .load _ _ :: _, _, _, _, _, hChk | .store _ _ _ :: _, _, _, _, _, hChk
  | .loadAtm _ _ _ :: _, _, _, _, _, hChk | .loadExcl _ _ _ :: _, _, _, _, _, hChk | .storeAtm _ _ _ _ :: _, _, _, _, _, hChk
  | .rmwAtm _ _ _ _ _ :: _, _, _, _, _, hChk | .casAtm _ _ _ _ _ _ :: _, _, _, _, _, hChk
  | .storeExcl _ _ _ _ :: _, _, _, _, _, hChk | .call _ _ _ :: _, _, _, _, _, hChk
  | .callInd _ _ _ :: _, _, _, _, _, hChk | .syscall _ _ :: _, _, _, _, _, hChk
  | .isaRaw _ _ :: _, _, _, _, _, hChk => by
      simp [checkFallthroughUndefFast] at hChk

theorem checkBranchTargetFast_eq (mcfg : MachCFG Instr) (blocks : List Arm64AtomBlockHint)
    (hMcfg : ∀ b : Nat, mcfg.blocks[b]?.map MachBlock.addr = blocks[b]?.map fun (h : Arm64AtomBlockHint) => BitVec.ofNat 64 h.off)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} {fst : FastStepState} {st : Arm64StepState}
    (hLm : FastLocMap.Rel fm lm) (hSt : FastStepState.Rel fst st)
    (expectedPc : BitVec 64) (tgt : BlockId) (argVars : List VarId) :
    checkBranchTargetFast (IdxTree.ofList blocks) fm fst expectedPc tgt argVars =
      checkBranchTarget mcfg
        (fun b => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        lm st expectedPc tgt argVars := by
  rcases hSt with ⟨_, hSp, hSaved, _, hRet, _⟩
  unfold checkBranchTargetFast checkBranchTarget
  rw [IdxTree.get?_ofList]
  have hAt := hMcfg tgt
  cases hMb : mcfg.blocks[tgt]? with
  | none =>
      rw [hMb] at hAt
      cases hB : blocks[tgt]? with
      | none => rfl
      | some _ => rw [hB] at hAt; cases hAt
  | some tgtMb =>
      rw [hMb] at hAt
      cases hB : blocks[tgt]? with
      | none => rw [hB] at hAt; cases hAt
      | some h =>
          rw [hB] at hAt
          simp only [Option.map_some, Option.some.injEq] at hAt
          dsimp only
          simp only [hB, Option.map_some, Option.getD_some, hAt, hSp, hSaved, hRet,
            checkTargetArgsFast_eq hLm]
          have hInt : (st.spOffset == h.spOff) = decide (st.spOffset = h.spOff) := by
            by_cases he : st.spOffset = h.spOff <;> simp [he]
          rw [hInt]

theorem checkArm64FallthroughFast_sound (mcfg : MachCFG Instr) (blocks : List Arm64AtomBlockHint)
    (hMcfg : ∀ b : Nat, mcfg.blocks[b]?.map MachBlock.addr = blocks[b]?.map fun (h : Arm64AtomBlockHint) => BitVec.ofNat 64 h.off)
    (nextPc : BitVec 64) {fst : FastStepState} {st : Arm64StepState}
    (ops : List Op) (term : Term)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64FallthroughFast (IdxTree.ofList blocks) nextPc fst ops term = true) :
    checkArm64Fallthrough mcfg
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      nextPc st ops term = true := by
  cases term with
  | unreachable => exact hChk
  | br tgt argVars =>
      simp only [checkArm64FallthroughFast, IdxTree.get?_ofList] at hChk
      cases hB : blocks[tgt]? with
      | none => rw [hB] at hChk; cases hChk
      | some h =>
          rw [hB] at hChk; dsimp only at hChk
          cases hU : checkFallthroughUndefFast h.entryLocs argVars.reverse fst.flm ops with
          | none => rw [hU] at hChk; cases hChk
          | some fm' =>
              rw [hU] at hChk; dsimp only at hChk
              rcases checkFallthroughUndefFast_rel h.entryLocs argVars.reverse ops hRel.1 hU with
                ⟨lm', hLm', hURef⟩
              have hBr := checkBranchTargetFast_eq mcfg blocks hMcfg hLm' hRel nextPc tgt argVars
              have hBrFast : checkBranchTargetFast (IdxTree.ofList blocks) fm' fst nextPc tgt argVars = true := by
                simp only [checkBranchTargetFast, IdxTree.get?_ofList, hB]
                exact hChk
              rw [hBrFast] at hBr
              unfold checkArm64Fallthrough
              simp only [hB, Option.map_some, Option.getD_some, hURef]
              exact hBr.symm
  | condBr _ _ _ _ _ | switch _ _ _ | ret _ | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [checkArm64FallthroughFast] at hChk

theorem arm64CbzOpsFast_eq (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    arm64CbzOpsFast w isNonZero rt fm = arm64CbzOps w isNonZero rt lm := by
  unfold arm64CbzOpsFast arm64CbzOps
  cases rt with
  | xzr | sp => rfl
  | gpr idx =>
      rw [FastLocMap.lookupReg_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases arm64GprLoc? (.gpr idx) with
      | none => rfl
      | some l => dsimp only; rw [arm64Lookup, hRel.2 l]; cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l <;> rfl

theorem arm64TbzOpsFast_eq (isNonZero : Bool) (rt : Reg) (bitPos : Nat)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    arm64TbzOpsFast isNonZero rt bitPos fm = arm64TbzOps isNonZero rt bitPos lm := by
  unfold arm64TbzOpsFast arm64TbzOps
  rw [blt_eq_decide_lt]
  split
  · cases rt with
    | xzr | sp => rfl
    | gpr idx =>
        rw [FastLocMap.lookupReg_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases arm64GprLoc? (.gpr idx) with
        | none => rfl
        | some l => dsimp only; rw [arm64Lookup, hRel.2 l]; cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l <;> rfl
  · rfl

private theorem arm64CtrlOpsEq_of_arm64OpsEq : ∀ {ops exp : List Op},
    (∀ o ∈ exp, ∃ p a, o = .pure p a) →
    arm64OpsEq ops exp = true → arm64CtrlOpsEq ops exp = true
  | [], [], _, _ => rfl
  | o :: ops, e :: exp, hPure, hEq => by
      simp only [arm64OpsEq, Bool.and_eq_true, arm64OpEq_iff] at hEq
      rcases hPure e (List.mem_cons_self ..) with ⟨p, a, rfl⟩
      rcases hEq with ⟨rfl, hRest⟩
      simp only [arm64CtrlOpsEq, arm64CtrlPureOpEq, decide_true, Bool.true_and, Bool.and_eq_true]
      refine ⟨?_, arm64CtrlOpsEq_of_arm64OpsEq (fun x hx => hPure x (List.mem_cons_of_mem _ hx)) hRest⟩
      clear hRest hPure ops exp p
      induction a with
      | nil => rfl
      | cons x xs ih => simp [arm64VarListEq, ih]
  | [], _ :: _, _, hEq => by simp [arm64OpsEq] at hEq
  | _ :: _, [], _, hEq => by simp [arm64OpsEq] at hEq

private theorem arm64CondOps_pure {cond : AsmCore.CondCode} {lm : LocMap Arm64Loc}
    {ops : List Op} {v : VarId} (h : arm64CondOps cond lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  cases cond <;> unfold arm64CondOps at h <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨rfl, _⟩)
    | (rcases h with ⟨_, _, rfl, _⟩)
    | (rcases h with ⟨_, _, _, _, rfl, _⟩)
    | (rcases h with ⟨_, _, _, _, _, _, rfl, _⟩)
    intro o ho; simp at ho
    try (rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)

private theorem arm64CbzOps_pure {w : RegWidth} {isNonZero : Bool} {rt : Reg}
    {lm : LocMap Arm64Loc} {ops : List Op} {v : VarId}
    (h : arm64CbzOps w isNonZero rt lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  unfold arm64CbzOps at h
  cases rt with
  | xzr => cases h; intro o ho; simp at ho; subst ho; exact ⟨_, _, rfl⟩
  | sp => cases h
  | gpr idx =>
      cases hG : arm64GprLoc? (.gpr idx) with
      | none => rw [hG] at h; cases h
      | some l =>
          rw [hG] at h; dsimp only at h
          cases hLu : arm64Lookup lm l with
          | none => rw [hLu] at h; cases h
          | some rv =>
              rw [hLu] at h; dsimp only at h
              cases w <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                rcases h with ⟨rfl, _⟩ <;>
                (intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)

private theorem arm64TbzOps_pure {isNonZero : Bool} {rt : Reg} {bitPos : Nat}
    {lm : LocMap Arm64Loc} {ops : List Op} {v : VarId}
    (h : arm64TbzOps isNonZero rt bitPos lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  unfold arm64TbzOps at h
  split at h
  · cases rt with
    | xzr => cases h; intro o ho; simp at ho; subst ho; exact ⟨_, _, rfl⟩
    | sp => cases h
    | gpr idx =>
        cases hG : arm64GprLoc? (.gpr idx) with
        | none => rw [hG] at h; cases h
        | some l =>
            rw [hG] at h; dsimp only at h
            cases hLu : arm64Lookup lm l with
            | none => rw [hLu] at h; cases h
            | some rv =>
                rw [hLu] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · cases h

theorem checkArm64TermFast_sound (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (blocks : List Arm64AtomBlockHint)
    (hMcfg : ∀ b : Nat, mcfg.blocks[b]?.map MachBlock.addr = blocks[b]?.map fun (h : Arm64AtomBlockHint) => BitVec.ofNat 64 h.off)
    (pc : BitVec 64) (insn : Instr)
    {fst : FastStepState} {st : Arm64StepState} (ops : List Op) (term : Term)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64TermFast cc (IdxTree.ofList blocks)
      (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) pc insn fst ops term = true) :
    checkArm64Term cc mcfg
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      pc insn st ops term = true := by
  have hLocRel := hRel.1
  cases term with
  | unreachable =>
      cases ops with
      | nil => simp [checkArm64Term]
      | cons _ _ => cases insn <;> simp [checkArm64TermFast] at hChk
  | br tgt argVars =>
      cases insn with
      | b offset =>
          cases ops with
          | nil =>
              simp only [checkArm64TermFast] at hChk
              rw [checkBranchTargetFast_eq mcfg blocks hMcfg hLocRel hRel] at hChk
              exact hChk
          | cons _ _ => simp [checkArm64TermFast] at hChk
      | _ => simp [checkArm64TermFast] at hChk
  | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      cases insn with
      | bCond cond offset =>
          simp only [checkArm64TermFast, arm64CondOpsFast_eq hLocRel] at hChk
          cases hC : arm64CondOps cond st.locMap with
          | none => rw [hC] at hChk; cases hChk
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              rw [hC] at hChk
              simp only [Bool.and_eq_true] at hChk
              rcases hChk with ⟨⟨⟨hOps, hVar⟩, hThen⟩, hElse⟩
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [checkBranchTargetFast_eq mcfg blocks hMcfg hSh hRel] at hThen hElse
              simp only [checkArm64Term, hC, Bool.and_eq_true]
              exact ⟨⟨⟨arm64CtrlOpsEq_of_arm64OpsEq (arm64CondOps_pure hC) hOps, hVar⟩, hThen⟩, hElse⟩
      | cbz w isNonZero rt offset =>
          simp only [checkArm64TermFast, arm64CbzOpsFast_eq w isNonZero rt hLocRel] at hChk
          cases hC : arm64CbzOps w isNonZero rt st.locMap with
          | none => rw [hC] at hChk; cases hChk
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              rw [hC] at hChk
              simp only [Bool.and_eq_true] at hChk
              rcases hChk with ⟨⟨⟨hOps, hVar⟩, hThen⟩, hElse⟩
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [checkBranchTargetFast_eq mcfg blocks hMcfg hSh hRel] at hThen hElse
              simp only [checkArm64Term, hC, Bool.and_eq_true]
              exact ⟨⟨⟨arm64CtrlOpsEq_of_arm64OpsEq (arm64CbzOps_pure hC) hOps, hVar⟩, hThen⟩, hElse⟩
      | tbz w isNonZero rt bitPos offset =>
          simp only [checkArm64TermFast, arm64TbzOpsFast_eq isNonZero rt bitPos hLocRel] at hChk
          cases hC : arm64TbzOps isNonZero rt bitPos st.locMap with
          | none => rw [hC] at hChk; cases hChk
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              rw [hC] at hChk
              simp only [Bool.and_eq_true] at hChk
              rcases hChk with ⟨⟨⟨hOps, hVar⟩, hThen⟩, hElse⟩
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [checkBranchTargetFast_eq mcfg blocks hMcfg hSh hRel] at hThen hElse
              simp only [checkArm64Term, hC, Bool.and_eq_true]
              exact ⟨⟨⟨arm64CtrlOpsEq_of_arm64OpsEq (arm64TbzOps_pure hC) hOps, hVar⟩, hThen⟩, hElse⟩
      | _ => simp [checkArm64TermFast] at hChk
  | ret retVars =>
      cases insn with
      | ret r =>
          cases r with
          | gpr idx =>
              cases ops with
              | nil =>
                  rcases hRel with ⟨_, hSp, hSaved, _, hRet, _⟩
                  simp only [checkArm64TermFast, Bool.and_eq_true] at hChk
                  rcases hChk with ⟨⟨⟨⟨⟨hSlot, h30⟩, hSp0⟩, hRetSt⟩, hSav⟩, hVars⟩
                  have h30' : idx == 30#5 := by
                    have hEq : idx = 30#5 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h30)
                    simp [hEq]
                  have hSp0' : decide (st.spOffset = 0) = true := by
                    rw [← hSp]; exact decide_eq_true (beq_iff_eq.mp hSp0)
                  simp only [checkArm64Term, hSlot, h30', hSp0', ← hRet, hRetSt, ← hSaved, hSav,
                    ← checkLocsVarsFast_eq hLocRel, hVars, Bool.and_self]
              | cons _ _ => simp [checkArm64TermFast] at hChk
          | sp | xzr => simp [checkArm64TermFast] at hChk
      | _ => simp [checkArm64TermFast] at hChk
  | switch _ _ _ | tailCall _ _ _ | tailCallInd _ _ _ =>
      cases insn <;> simp [checkArm64TermFast] at hChk

end -- public section

end ProofLib.Arm64.V4
