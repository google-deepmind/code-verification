/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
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

/-- Fast `aluReadReg` over `FastLocMap`, avoiding `arm64GprLoc?` / `arm64RegOrSpLoc?` `dite`. -/
@[expose] def aluReadRegFast (w : W) (allowSp : Bool) (r : Reg) (fm : FastLocMap)
    (ops : List Op) : Option (List Op × AluRef) :=
  if arm64IsZr r then
    some (aluEmit ops (.const w (BitVec.ofNat w.bits 0)) [])
  else
    match fm.lookupReg allowSp r with
    | none => none
    | some v =>
        match w with
        | .w64 => some (ops, .orig v)
        | .w8 | .w16 | .w32 => some (aluEmit ops (.trunc .w64 w) [.orig v])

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

@[expose] def aluExtendRegFast (dstW : W) (r : Reg) (ext : ExtendType)
    (fm : FastLocMap) (ops : List Op) : Option (List Op × AluRef) :=
  let (srcW, signed) : W × Bool := match ext with
    | .UXTB => (.w8, false) | .UXTH => (.w16, false)
    | .UXTW => (.w32, false) | .UXTX => (dstW, false)
    | .SXTB => (.w8, true) | .SXTH => (.w16, true)
    | .SXTW => (.w32, true) | .SXTX => (dstW, true)
  match aluReadRegFast srcW false r fm ops with
  | none => none
  | some (ops, raw) =>
      if arm64WEq srcW dstW then some (ops, raw)
      else if signed then some (aluEmit ops (.sext srcW dstW) [raw])
      else some (aluEmit ops (.zext srcW dstW) [raw])

theorem aluExtendRegFast_eq (dstW : W) (r : Reg) (ext : ExtendType) {fm : FastLocMap}
    {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) (ops : List Op) :
    aluExtendRegFast dstW r ext fm ops = aluExtendReg dstW r ext lm ops := by
  cases ext <;> simp only [aluExtendRegFast, aluExtendReg, aluReadRegFast_eq _ false r hRel ops] <;> rfl

@[expose] def aluBitfieldOpsFast (w : RegWidth) (op : BitfieldOp) (rn : Reg)
    (immr imms : Nat) (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match op with
  | .BFM => none
  | .UBFM =>
      match aluReadRegFast iw false rn fm [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .lshr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if r > s && s + 1 == r then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - r))) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if s ≥ r then
            let len := s - r + 1
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, base) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, res) := aluEmit ops (.bin .and iw) [base, mV]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, masked) := aluEmit ops (.bin .and iw) [src, mV]
            let (ops, pV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits pos)) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [masked, pV]
            some (aluFinishGpr w ops res)
  | .SBFM =>
      match aluReadRegFast iw false rn fm [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else
            let shlAmt := N - 1 - s
            let ashrAmt := if s ≥ r then N - (s - r + 1) else r - s - 1
            let (ops, lV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits shlAmt)) []
            let (ops, shifted) := aluEmit ops (.bin .shl iw) [src, lV]
            let (ops, rV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits ashrAmt)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [shifted, rV]
            some (aluFinishGpr w ops res)

theorem aluBitfieldOpsFast_eq (w : RegWidth) (op : BitfieldOp) (rn : Reg) (immr imms : Nat)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluBitfieldOpsFast w op rn immr imms fm = aluBitfieldOps w op rn immr imms lm := by
  unfold aluBitfieldOpsFast aluBitfieldOps
  cases op <;> dsimp only <;> try rfl
  · rw [aluReadRegFast_eq _ false rn hRel []]
    cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl
  · rw [aluReadRegFast_eq _ false rn hRel []]
    cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl

@[expose] def aluBfmOpsFast (w : RegWidth) (rd rn : Reg) (immr imms : Nat)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match aluReadRegFast iw false rd fm [] with
  | none => none
  | some (ops, dst) =>
      match aluReadRegFast iw false rn fm ops with
      | none => none
      | some (ops, src) =>
          if s ≥ r then
            let len := s - r + 1
            let (ops, shifted) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, res) := aluEmit ops (.insertBits iw 0 len) [dst, shifted]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let (ops, res) := aluEmit ops (.insertBits iw pos len) [dst, src]
            some (aluFinishGpr w ops res)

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

@[expose] def aluExtrOpsFast (w : RegWidth) (rn rm : Reg) (lsb : Nat)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let k := lsb % N
  if k == 0 then
    match aluReadRegFast iw false rm fm [] with
    | none => none
    | some (ops, m) =>
        let (ops, c0) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 0)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [m, c0]
        some (aluFinishGpr w ops res)
  else if rn == rm then
    match aluReadRegFast iw false rn fm [] with
    | none => none
    | some (ops, n) =>
        let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [n, cK]
        some (aluFinishGpr w ops res)
  else
    match aluReadRegFast iw false rn fm [] with
    | none => none
    | some (ops, n) =>
        match aluReadRegFast iw false rm fm ops with
        | none => none
        | some (ops, m) =>
            let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
            let (ops, lo) := aluEmit ops (.bin .lshr iw) [m, cK]
            let (ops, cNK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - k))) []
            let (ops, hi) := aluEmit ops (.bin .shl iw) [n, cNK]
            let (ops, res) := aluEmit ops (.bin .or iw) [lo, hi]
            some (aluFinishGpr w ops res)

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

@[expose] def aluDataProc1OpsFast (w : RegWidth) (op : DataProc1Op) (rn : Reg)
    (fm : FastLocMap) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  match aluReadRegFast iw false rn fm [] with
  | none => none
  | some (ops, v) =>
      match op with
      | .RBIT =>
          let (ops, res) := aluEmit ops (.un .rbit iw) [v]
          some (aluFinishGpr w ops res)
      | .CLZ =>
          let (ops, res) := aluEmit ops (.un .clz iw) [v]
          some (aluFinishGpr w ops res)
      | .REV =>
          let (ops, res) := aluEmit ops (.un .bswap iw) [v]
          some (aluFinishGpr w ops res)
      | .REV32 =>
          match w with
          | .W32 =>
              let (ops, res) := aluEmit ops (.un .bswap .w32) [v]
              some (aluFinishGpr .W32 ops res)
          | .W64 =>
              let (ops, lo32) := aluEmit ops (.trunc .w64 .w32) [v]
              let (ops, loSw) := aluEmit ops (.un .bswap .w32) [lo32]
              let (ops, c32) := aluEmit ops (.const .w64 32#64) []
              let (ops, hi64) := aluEmit ops (.bin .lshr .w64) [v, c32]
              let (ops, hi32) := aluEmit ops (.trunc .w64 .w32) [hi64]
              let (ops, hiSw) := aluEmit ops (.un .bswap .w32) [hi32]
              let (ops, loExt) := aluEmit ops (.zext .w32 .w64) [loSw]
              let (ops, hiExt) := aluEmit ops (.zext .w32 .w64) [hiSw]
              let (ops, res) := aluEmit ops (.insertBits .w64 32 32) [loExt, hiExt]
              some (aluFinishGpr .W64 ops res)
      | .REV16 =>
          let maskVal : BitVec iw.bits := BitVec.ofNat iw.bits 0x00ff00ff00ff00ff
          let (ops, mask) := aluEmit ops (.const iw maskVal) []
          let (ops, eight) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 8)) []
          let (ops, loB) := aluEmit ops (.bin .and iw) [v, mask]
          let (ops, loShl) := aluEmit ops (.bin .shl iw) [loB, eight]
          let (ops, hiShr) := aluEmit ops (.bin .lshr iw) [v, eight]
          let (ops, hiB) := aluEmit ops (.bin .and iw) [hiShr, mask]
          let (ops, res) := aluEmit ops (.bin .or iw) [loShl, hiB]
          some (aluFinishGpr w ops res)
      | .CLS => none

theorem aluDataProc1OpsFast_eq (w : RegWidth) (op : DataProc1Op) (rn : Reg)
    {fm : FastLocMap} {lm : LocMap Arm64Loc} (hRel : FastLocMap.Rel fm lm) :
    aluDataProc1OpsFast w op rn fm = aluDataProc1Ops w op rn lm := by
  unfold aluDataProc1OpsFast aluDataProc1Ops
  dsimp only
  rw [aluReadRegFast_eq _ false rn hRel []]
  cases aluReadReg (arm64RegWidthToW w) false rn lm [] <;> rfl

/-- Direct-prefix GPR-destination ALU check on `FastStepState` with zero `dite` / `List.take`. -/
@[expose] def arm64AluGprCheckFast (cc : CallConv Arm64Loc) (rd : Reg) (fst : FastStepState)
    (remOps : List Op) (expOps? : Option (List Op)) : Option (FastStepState × List Op) :=
  match rd with
  | .xzr => some (fst, remOps)
  | .sp => none
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some (fst, remOps)
      | false =>
          if canWriteGprIdxFast cc fst n then
            match expOps? with
            | none => none
            | some expOps =>
                match stripPrefixOps? remOps expOps with
                | none => none
                | some opsRest =>
                    some ({ fst with flm := (fst.flm.shift expOps.length).setGprIdx n 0 }, opsRest)
          else none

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

/-- Fast pure `Arm64Raw` island check on `FastStepState` (zero `PreservedMap`/`LocMap` scans). -/
@[expose] def arm64CheckIslandFastState (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (op : Op) : Option FastStepState :=
  match op with
  | .isaRaw r' argVars =>
      match arm64RawClassify insn with
      | some (r, inLocs, outLocs) =>
          if Nat.beq r r' &&
              maskDisjointInReg fst.inRegMask outLocs &&
              retAddrDisjointFast cc fst.retState outLocs &&
              Arm64Loc.eligibleIslandLocs inLocs &&
              Arm64Loc.eligibleIslandLocs outLocs then
            match arm64RawTable r, fst.flm.resolveLocsFast inLocs with
            | some (_eff, timing, retTys), some expectedArgs =>
                if arm64NatListEq argVars expectedArgs &&
                    Nat.beq outLocs.length retTys.length then
                  match lm, timing with
                  | .traced, .varTime => none
                  | _, _ => some { fst with flm := fst.flm.pushLocs outLocs }
                else none
            | _, _ => none
          else none
      | none => none
  | _ => none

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

/-- Whether `remOps` starts with a zero-arg `allocaAddr` pure op (SP-alloca path). -/
@[expose] def isAllocaOpHead : List Op → Bool
  | .pure (.allocaAddr _ _) [] :: _ => true
  | _ => false

/-- Whether `remOps` starts with a zero-arg `allocaAddr` pure op NOT followed by a spill-demote
    `[const .w64 imm, bin .add .w64 ...]` pair, guaranteeing `checkSpillDemotePrefix` returns `none`
    even when `st.spills` is non-empty. -/
@[expose] def isDirectAllocaMemHead : List Op → Bool
  | .pure (.allocaAddr _ _) [] :: .pure (.const .w64 _) [] :: .pure (.bin .add .w64) _ :: _ => false
  | .pure (.allocaAddr _ _) [] :: _ => true
  | _ => false

/-- Fast single-instruction ALU & pure `Arm64Raw` island checker on `FastStepState`.
    Returns `some (fst', opsRest)` directly from `remOps` without `arm64SplitAtNat` or `LocMap` walks.
    Leaves `.sysReg`, `.addSubImm` with `rd = .sp` or leading `.allocaAddr`, and memory/flag/ctrl
    instructions to their dedicated checkers (`none`). -/
@[expose] def checkArm64AluInsnFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .nop | .hint _ => some (fst, remOps)
  | .prfm _ _ | .prfmLit _ _ =>
      match lm with
      | .erased => some (fst, remOps)
      | .traced => none
  | .barrier crm op2 =>
      if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none
      else some (fst, remOps)
  | .addSubImm w op rd rn imm12 shift12 =>
      match op with
      | .ADD | .SUB =>
          match rd with
          | .sp => none
          | _ =>
              if isAllocaOpHead remOps then none
              else
                let bop : BinOp := match op with | .ADD => .add | _ => .sub
                let iw := arm64RegWidthToW w
                let exp? :=
                  match aluReadRegFast iw true rn fst.flm [] with
                  | none => none
                  | some (b, lhs) =>
                      let imm64 : BitVec 64 :=
                        if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
                      let (b, rhs) := aluEmit b (.const iw (imm64.truncate iw.bits)) []
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
                arm64AluGprCheckFast cc rd fst remOps exp?
      | .ADDS | .SUBS => none
  | .addSubShift w op rd rn rm sh amt =>
      match op with
      | .ADD | .SUB =>
          let bop : BinOp := match op with | .ADD => .add | _ => .sub
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                    some (aluFinishGpr w b res)
          arm64AluGprCheckFast cc rd fst remOps exp?
      | .ADDS | .SUBS => none
  | .addSubExt w op rd rn rm ext amt =>
      match op with
      | .ADD | .SUB =>
          let bop : BinOp := match op with | .ADD => .add | _ => .sub
          let iw := arm64RegWidthToW w
          if Nat.blt amt iw.bits then
            let exp? :=
              match aluReadRegFast iw true rn fst.flm [] with
              | none => none
              | some (b, lhs) =>
                  match aluExtendRegFast iw rm ext fst.flm b with
                  | none => none
                  | some (b, extV) =>
                      let (b, rhs) := aluApplyShift iw b extV .LSL amt
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
            arm64AluGprCheckFast cc rd fst remOps exp?
          else none
      | .ADDS | .SUBS => none
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                let (b, rhs) := aluEmit b (.const iw (mask.truncate iw.bits)) []
                aluLogicalCombine w op b lhs rhs
          arm64AluGprCheckFast cc rd fst remOps exp?
  | .logicalShift w op rd rn rm sh amt =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, lhs) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    aluLogicalCombine w op b lhs rhs
          arm64AluGprCheckFast cc rd fst remOps exp?
  | .dataProc2 w op rd rn rm =>
      let iw := arm64RegWidthToW w
      let bop : BinOp := match op with
        | .UDIV => .udiv | .SDIV => .sdiv
        | .LSLV => .shl | .LSRV => .lshr | .ASRV => .ashr | .RORV => .ror
      let exp? :=
        match aluReadRegFast iw false rn fst.flm [] with
        | none => none
        | some (b, lhs) =>
            match aluReadRegFast iw false rm fst.flm b with
            | none => none
            | some (b, rhs) =>
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .dataProc3 w op rd rn rm ra =>
      match op with
      | .MADD | .MSUB =>
          let iw := arm64RegWidthToW w
          let bop : BinOp := match op with | .MSUB => .sub | _ => .add
          let exp? :=
            match aluReadRegFast iw false rn fst.flm [] with
            | none => none
            | some (b, n) =>
                match aluReadRegFast iw false rm fst.flm b with
                | none => none
                | some (b, m) =>
                    match aluReadRegFast iw false ra fst.flm b with
                    | none => none
                    | some (b, a) =>
                        let (b, prod) := aluEmit b (.bin .mul iw) [n, m]
                        let (b, res) := aluEmit b (.bin bop iw) [a, prod]
                        some (aluFinishGpr w b res)
          arm64AluGprCheckFast cc rd fst remOps exp?
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
          match w with
          | .W64 =>
              let signed : Bool := match op with | .SMADDL | .SMSUBL => true | _ => false
              let bop : BinOp := match op with | .SMSUBL | .UMSUBL => .sub | _ => .add
              let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
              let exp? :=
                match aluReadRegFast .w32 false rn fst.flm [] with
                | none => none
                | some (b, n32) =>
                    match aluReadRegFast .w32 false rm fst.flm b with
                    | none => none
                    | some (b, m32) =>
                        let (b, n64) := aluEmit b extOp [n32]
                        let (b, m64) := aluEmit b extOp [m32]
                        match aluReadRegFast .w64 false ra fst.flm b with
                        | none => none
                        | some (b, a64) =>
                            let (b, prod) := aluEmit b (.bin .mul .w64) [n64, m64]
                            let (b, res) := aluEmit b (.bin bop .w64) [a64, prod]
                            some (aluFinishGpr .W64 b res)
              arm64AluGprCheckFast cc rd fst remOps exp?
          | .W32 => none
      | .SMULH | .UMULH =>
          match w with
          | .W32 => none
          | .W64 =>
              if arm64IsZr rd then some (fst, remOps)
              else match rd with
              | .sp => none
              | _ =>
                  match remOps with
                  | op0@(.isaRaw _ _) :: rest =>
                      match arm64CheckIslandFastState lm cc insn fst op0 with
                      | some fst' => some (fst', rest)
                      | none => none
                  | _ =>
                      let bop : BinOp := match op with | .SMULH => .mulhS | _ => .mulhU
                      let exp? :=
                        match aluReadRegFast .w64 false rn fst.flm [] with
                        | none => none
                        | some (b, n) =>
                            match aluReadRegFast .w64 false rm fst.flm b with
                            | none => none
                            | some (b, m) =>
                                let (b, res) := aluEmit b (.bin bop .w64) [n, m]
                                some (aluFinishGpr .W64 b res)
                      arm64AluGprCheckFast cc rd fst remOps exp?
  | .moveWide w op rd imm16 hw =>
      let iw := arm64RegWidthToW w
      let shifted64 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let exp? :=
        match op with
        | .MOVZ =>
            let (b, res) := aluEmit [] (.const iw (shifted64.truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVN =>
            let (b, res) := aluEmit [] (.const iw ((~~~shifted64).truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVK =>
            if Nat.ble (Nat.add hw 16) iw.bits then
              match aluReadRegFast iw false rd fst.flm [] with
              | none => none
              | some (b, base) =>
                  let (b, piece) := aluEmit b (.const iw (imm16.zeroExtend iw.bits)) []
                  let (b, res) := aluEmit b (.insertBits iw hw 16) [base, piece]
                  some (aluFinishGpr w b res)
            else none
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .bitfield w op rd rn immr imms =>
      let exp? := match op with
        | .BFM => aluBfmOpsFast w rd rn immr imms fst.flm
        | _ => aluBitfieldOpsFast w op rn immr imms fst.flm
      arm64AluGprCheckFast cc rd fst remOps exp?
  | .extr w rd rn rm lsb =>
      arm64AluGprCheckFast cc rd fst remOps (aluExtrOpsFast w rn rm lsb fst.flm)
  | .dataProc1 w op rd rn =>
      arm64AluGprCheckFast cc rd fst remOps (aluDataProc1OpsFast w op rn fst.flm)
  | .simdImmShift q op immh immb opc rn rd =>
      match (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
      | some val =>
          match remOps with
          | op0 :: rest =>
              if arm64OpEq op0 (.pure (.const128 val) []) &&
                  canWriteVRegIdxFast fst rd.toNat then
                some ({ fst with flm := (fst.flm.shift 1).setVRegIdx rd.toNat 0 }, rest)
              else none
          | [] => none
      | none =>
          match remOps with
          | op0 :: rest =>
              match arm64CheckIslandFastState lm cc insn fst op0 with
              | some fst' => some (fst', rest)
              | none => none
          | [] => none
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .simdAddpScalar .. | .simdTbl .. | .simdDupScalar ..
  | .simdPmull .. | .simdThreeDiff ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. =>
      match remOps with
      | op0 :: rest =>
          match arm64CheckIslandFastState lm cc insn fst op0 with
          | some fst' => some (fst', rest)
          | none => none
      | [] => none
  | _ => none

/-! ## 2. Fast Flag-Setting & Branchless Conditional-Select Checker -/

/-- Fast `emitReadReg` over `FastLocMap`, avoiding `arm64RegOrSpLoc?` `dite`. -/
@[expose] def emitReadRegFast (e : FlagEmit) (fm : FastLocMap) (r : Reg) (w : W) :
    Option (FlagEmit × FlagHandle) :=
  match r with
  | .xzr => some (e.push (.const w (BitVec.ofNat w.bits 0)) [])
  | .sp =>
      match fm.lookupGprIdx 31 with
      | none => none
      | some v =>
          if arm64WEq w .w64 then some (e, .base v)
          else some (e.push (.trunc .w64 w) [.base v])
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some (e.push (.const w (BitVec.ofNat w.bits 0)) [])
      | false =>
          match fm.lookupGprIdx n with
          | none => none
          | some v =>
              if arm64WEq w .w64 then some (e, .base v)
              else some (e.push (.trunc .w64 w) [.base v])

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

@[expose] def emitExtendFast (e : FlagEmit) (fm : FastLocMap) (rm : Reg)
    (ext : ExtendType) (dstW : W) : Option (FlagEmit × FlagHandle) :=
  let srcW := extendSrcW ext dstW
  match emitReadRegFast e fm rm srcW with
  | none => none
  | some (e1, raw) =>
      if arm64WEq srcW dstW then some (e1, raw)
      else if extendSigned ext then some (e1.push (.sext srcW dstW) [raw])
      else some (e1.push (.zext srcW dstW) [raw])

theorem emitExtendFast_eq (e : FlagEmit) {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (rm : Reg) (ext : ExtendType) (dstW : W) :
    emitExtendFast e fm rm ext dstW = emitExtend e lm rm ext dstW := by
  unfold emitExtendFast emitExtend
  dsimp only
  rw [emitReadRegFast_eq e hRel rm]
  cases emitReadReg e lm rm (extendSrcW ext dstW) <;> rfl

@[expose] def applyFlagLocUpdatesFast (fm : FastLocMap) (depth : Nat)
    (updates : List (Arm64Loc × FlagHandle)) : FastLocMap :=
  updates.foldl (fun acc p => acc.set p.1 (p.2.toVar depth)) (fm.shift depth)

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

@[expose] def finishFlagRuleFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (remOps : List Op) (prefixOps : List Op) (fmBase : FastLocMap) (e : FlagEmit)
    (updates : List (Arm64Loc × FlagHandle)) : Option (FastStepState × List Op) :=
  let writtenLocs := updates.map Prod.fst
  if maskDisjointInReg fst.inRegMask writtenLocs &&
      retAddrDisjointFast cc fst.retState writtenLocs then
    match stripPrefixOps? remOps (prefixOps ++ e.opsRev.reverse) with
    | none => none
    | some opsRest =>
        some ({ fst with flm := applyFlagLocUpdatesFast fmBase e.depth updates }, opsRest)
  else none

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

/-- Fast flag-setting & branchless select checker on `FastStepState`. -/
@[expose] def checkArm64FlagsInsnFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .addSubImm w op rd rn imm12 shift12 =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadRegFast {} fst.flm rn w' with
        | none => none
        | some (e1, lhs) =>
            let imm64 : BitVec 64 :=
              if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let p2 := e1.push (.const w' (imm64.truncate w'.bits)) []
            match emitAddSubFlags p2.1 w' (op == .SUBS) rd lhs p2.2 with
            | none => none
            | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
  | .addSubShift w op rd rn rm shift amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        match emitReadRegFast {} fst.flm rn w' with
        | none => none
        | some (e1, lhs) =>
            match emitReadRegFast e1 fst.flm rm w' with
            | none => none
            | some (e2, rhsRaw) =>
                let p3 := emitShift e2 w' rhsRaw shift amount
                match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                | none => none
                | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
  | .addSubExt w op rd rn rm ext amount =>
      if !op.setsFlags then none
      else
        let w' := arm64RegWidthToW w
        if !(Nat.blt amount w'.bits) then none
        else
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitExtendFast e1 fst.flm rm ext w' with
              | none => none
              | some (e2, rhsExt) =>
                  let p3 := emitShift e2 w' rhsExt .LSL amount
                  match emitAddSubFlags p3.1 w' (op == .SUBS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (mask.truncate w'.bits)) []
              match emitLogicalFlags p2.1 w' (op == .BICS) rd lhs p2.2 with
              | none => none
              | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
      | _ => none
  | .logicalShift w op rd rn rm shift amount =>
      match op with
      | .ANDS | .BICS =>
          let w' := arm64RegWidthToW w
          match emitReadRegFast {} fst.flm rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadRegFast e1 fst.flm rm w' with
              | none => none
              | some (e2, rhsRaw) =>
                  let p3 := emitShift e2 w' rhsRaw shift amount
                  match emitLogicalFlags p3.1 w' (op == .BICS) rd lhs p3.2 with
                  | none => none
                  | some (e4, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e4 updates
      | _ => none
  | .addSubCarry w op rd rn rm =>
      let w' := arm64RegWidthToW w
      match emitReadRegFast {} fst.flm rn w' with
      | none => none
      | some (e1, lhs) =>
          match emitReadRegFast e1 fst.flm rm w' with
          | none => none
          | some (e2, rhs) =>
              match fst.flm.lookup .flagC with
              | none => none
              | some cVar =>
                  match emitAddSubCarry e2 w' op rd lhs rhs (.base cVar) with
                  | none => none
                  | some (e3, updates) => finishFlagRuleFast cc fst remOps [] fst.flm e3 updates
  | .condCompareReg w isSub rn rm nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, lhs) =>
              match emitReadRegFast e1 fm1 rm w' with
              | none => none
              | some (e2, rhs) =>
                  let p3 := emitCondCompareFlags e2 w' isSub (.base condVar) lhs rhs nzcv
                  finishFlagRuleFast cc fst remOps cOps fm1 p3.1 p3.2
  | .condCompareImm w isSub rn imm5 nzcv cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, lhs) =>
              let p2 := e1.push (.const w' (imm5.zeroExtend w'.bits)) []
              let p3 := emitCondCompareFlags p2.1 w' isSub (.base condVar) lhs p2.2 nzcv
              finishFlagRuleFast cc fst remOps cOps fm1 p3.1 p3.2
  | .condSelect w op rd rn rm cond =>
      let w' := arm64RegWidthToW w
      match arm64CondOpsFast cond fst.flm with
      | none => none
      | some (cOps, condVar) =>
          let fm1 := fst.flm.shift cOps.length
          match emitReadRegFast {} fm1 rn w' with
          | none => none
          | some (e1, tVal) =>
              match emitReadRegFast e1 fm1 rm w' with
              | none => none
              | some (e2, mVal) =>
                  match emitCondSelect e2 w' op rd (.base condVar) tVal mVal with
                  | none => none
                  | some (e3, updates) => finishFlagRuleFast cc fst remOps cOps fm1 e3 updates
  | .fpCondSelect ftype rm cond rn rd =>
      match lm with
      | .traced => none
      | .erased =>
          match fcselBitcastIds? ftype with
          | none => none
          | some (toScalarId, fromScalarId) =>
              match arm64CondOpsFast (CondCode.ofBits cond) fst.flm with
              | none => none
              | some (cOps, condVar) =>
                  let fm1 := fst.flm.shift cOps.length
                  match fm1.lookupVRegIdx rn.toNat, fm1.lookupVRegIdx rm.toNat with
                  | some rnVar, some rmVar =>
                      let expOps : List Op :=
                        cOps ++
                          [ Op.pure (.select .v128) [condVar, rnVar, rmVar]
                          , Op.isaRaw toScalarId [0]
                          , Op.isaRaw fromScalarId [0] ]
                      if canWriteVRegIdxFast fst rd.toNat then
                        match stripPrefixOps? remOps expOps with
                        | some opsRest =>
                            some ({ fst with flm := (fm1.shift 3).setVRegIdx rd.toNat 0 }, opsRest)
                        | none =>
                            if ftype == 0b01#2 then
                              let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                              finishFlagRuleFast cc fst remOps cOps fm1 p1.1 p1.2
                            else none
                      else none
                  | _, _ => none
  | _ => none

/-! ## 3. Exact-Length Connection to `findArm64InsnSplitFast` -/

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
  | nop | hint _ =>
      simp only [checkArm64AluInsnFast, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact ⟨[], st, rfl, hRel, rfl⟩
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

/-- Fast `checkLocsVars` over `FastLocMap`. -/
@[expose] def checkLocsVarsFast (fm : FastLocMap) : List Arm64Loc → List VarId → Bool
  | [], [] => true
  | l :: ls, v :: vs =>
      (match fm.lookup l with | some v' => Nat.beq v' v | none => false) &&
        checkLocsVarsFast fm ls vs
  | _, _ => false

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

/-- Fast `checkTargetArgs` using `IdxTree` for `argVars.reverse` (O(P log P) instead of O(P^2)). -/
@[expose] def checkTargetArgsFast (fm : FastLocMap) (tgtLocs : LocMap Arm64Loc)
    (argVars : List VarId) : Bool :=
  let revTree := IdxTree.ofList argVars.reverse
  tgtLocs.all fun (loc, paramIdx) =>
    match revTree.get? paramIdx, fm.lookup loc with
    | some v, some v' => Nat.beq v' v
    | _, _ => false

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

/-- Fast `checkFallthroughUndefLocMap` over `FastLocMap`. -/
@[expose] def checkFallthroughUndefFast (tgtLocs : LocMap Arm64Loc) (revArgs : List VarId) :
    FastLocMap → List Op → Option FastLocMap
  | fm, [] => some fm
  | fm, .undef ty :: rest =>
      match findFallthroughUndefLoc revArgs rest.length ty tgtLocs with
      | some loc => checkFallthroughUndefFast tgtLocs revArgs ((fm.shift 1).set loc 0) rest
      | none => none
  | _, _ :: _ => none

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
  | .loadAtm _ _ _ :: _, _, _, _, _, hChk | .storeAtm _ _ _ _ :: _, _, _, _, _, hChk
  | .rmwAtm _ _ _ _ _ :: _, _, _, _, _, hChk | .casAtm _ _ _ _ _ _ :: _, _, _, _, _, hChk
  | .storeExcl _ _ _ _ :: _, _, _, _, _, hChk | .call _ _ _ :: _, _, _, _, _, hChk
  | .callInd _ _ _ :: _, _, _, _, _, hChk | .syscall _ _ :: _, _, _, _, _, hChk
  | .isaRaw _ _ :: _, _, _, _, _, hChk => by
      simp [checkFallthroughUndefFast] at hChk

/-- Single O(log B) `IdxTree` lookup replacing 5 linear `hints.blocks[tgt]?`/`mcfg.blocks[tgt]?` walks. -/
@[expose] def checkBranchTargetFast (blkTree : IdxTree Arm64AtomBlockHint)
    (fm : FastLocMap) (fst : FastStepState)
    (expectedPc : BitVec 64) (tgt : BlockId) (argVars : List VarId) : Bool :=
  match blkTree.get? tgt with
  | none => false
  | some h =>
      (BitVec.ofNat 64 h.off == expectedPc) &&
      (fst.spOffset == h.spOff) &&
      arm64SavedMapEq fst.savedMap h.saved &&
      SavedLocState.beq fst.retState h.retState &&
      checkTargetArgsFast fm h.entryLocs argVars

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

/-- Fast 0-instruction fallthrough checker using `IdxTree` and `FastLocMap`. -/
@[expose] def checkArm64FallthroughFast (blkTree : IdxTree Arm64AtomBlockHint)
    (nextPc : BitVec 64) (fst : FastStepState) (ops : List Op) (term : Term) : Bool :=
  match term with
  | .br tgt argVars =>
      match blkTree.get? tgt with
      | none => false
      | some h =>
          match checkFallthroughUndefFast h.entryLocs argVars.reverse fst.flm ops with
          | none => false
          | some fm' =>
              (BitVec.ofNat 64 h.off == nextPc) &&
              (fst.spOffset == h.spOff) &&
              arm64SavedMapEq fst.savedMap h.saved &&
              SavedLocState.beq fst.retState h.retState &&
              checkTargetArgsFast fm' h.entryLocs argVars
  | .unreachable => ops.isEmpty
  | _ => false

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

/-- Fast `arm64CbzOps` over `FastLocMap`. -/
@[expose] def arm64CbzOpsFast (w : RegWidth) (isNonZero : Bool) (rt : Reg)
    (fm : FastLocMap) : Option (List Op × VarId) :=
  let pred : CmpPred := if isNonZero then .ne else .eq
  match rt with
  | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
  | .sp => none
  | .gpr _ =>
      match fm.lookupReg false rt with
      | none => none
      | some rtVar =>
          match w with
          | .W64 => some ([.pure (.const .w64 0#64) [], .pure (.cmp pred .w64) [rtVar + 1, 0]], 0)
          | .W32 => some ([.pure (.trunc .w64 .w32) [rtVar],
                           .pure (.const .w32 0#32) [],
                           .pure (.cmp pred .w32) [1, 0]], 0)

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

/-- Fast `arm64TbzOps` over `FastLocMap`. -/
@[expose] def arm64TbzOpsFast (isNonZero : Bool) (rt : Reg) (bitPos : Nat)
    (fm : FastLocMap) : Option (List Op × VarId) :=
  if Nat.blt bitPos 64 then
    let pred : CmpPred := if isNonZero then .ne else .eq
    match rt with
    | .xzr => some ([.pure (.constBool (!isNonZero)) []], 0)
    | .sp => none
    | .gpr _ =>
        match fm.lookupReg false rt with
        | none => none
        | some rtVar =>
            let mask : BitVec 64 := 1#64 <<< bitPos
            some ([.pure (.const .w64 mask) [],
                   .pure (.bin .and .w64) [rtVar + 1, 0],
                   .pure (.const .w64 0#64) [],
                   .pure (.cmp pred .w64) [1, 0]], 0)
  else none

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

/-- Fast block-terminator checker over `FastStepState` + `IdxTree` (uses `arm64OpsEq` instead of
    `decide`-based `arm64CtrlOpsEq`; leaves exiting `SVC #0` to fallback `false`). -/
@[expose] def checkArm64TermFast (cc : CallConv Arm64Loc)
    (blkTree : IdxTree Arm64AtomBlockHint) (allInRegSaved : PreservedMap Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (fst : FastStepState)
    (ops : List Op) (term : Term) : Bool :=
  match insn, ops, term with
  | _, [], .unreachable => true
  | .b offset, [], .br tgt argVars =>
      checkBranchTargetFast blkTree fst.flm fst (pc + offset) tgt argVars
  | .bCond cond offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CondOpsFast cond fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .cbz w isNonZero rt offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64CbzOpsFast w isNonZero rt fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .tbz _ isNonZero rt bitPos offset, ops, .condBr condVar thenBlk thenArgs elseBlk elseArgs =>
      match arm64TbzOpsFast isNonZero rt bitPos fst.flm with
      | none => false
      | some (expOps, expCondVar) =>
          let shifted := fst.flm.shift ops.length
          arm64OpsEq ops expOps && Nat.beq condVar expCondVar &&
          checkBranchTargetFast blkTree shifted fst (pc + offset) thenBlk thenArgs &&
          checkBranchTargetFast blkTree shifted fst (pc + 4#64) elseBlk elseArgs
  | .ret (.gpr idx), [], .ret retVars =>
      !cc.callerReturnSlot &&
      Nat.beq idx.toNat 30 &&
      (fst.spOffset == 0) &&
      SavedLocState.beq fst.retState .inReg &&
      arm64SavedMapEq fst.savedMap allInRegSaved &&
      checkLocsVarsFast fst.flm cc.retLocs retVars
  | _, _, _ => false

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
