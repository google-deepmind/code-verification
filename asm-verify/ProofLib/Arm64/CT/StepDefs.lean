/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.Taint

/-!
# Single-Instruction Constant-Time Abstract Transformer (`ProofLib.Arm64.CT.StepDefs`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Defines the decidable single-instruction abstract transformer `checkInstr` over
  decoded `Arm64.Instr` values and `Specs.Dsl.LeakageModel`, the return-address non-read predicate
  `readsLr`, the post-step soundness bundle `StepCtOk`, and helper lemmas on `ctTrace?` and
  `LeakageModel.stepEffects`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. Instruction Effect Outcomes & Static Classification Helpers -/

/-- Static control-flow outcome of a single checked instruction. -/
inductive InstrEffect where
  /-- Sequential fallthrough to `pc + 4` with post-state `abs'`. -/
  | fallthrough (abs' : AbsState)
  /-- Unconditional PC-relative jump to `pc + off` with post-state `abs'`. -/
  | jump (off : BitVec 64) (abs' : AbsState)
  /-- Conditional PC-relative branch (`pc + off` or `pc + 4`) with public branch condition. -/
  | condBranch (off : BitVec 64) (abs' : AbsState)
  /-- Subroutine return (`RET .lr`) with entry return address intact (`lrOrig = true`). -/
  | ret (abs' : AbsState)
  deriving DecidableEq, Repr, BEq

/-- True iff `inst` is one of the six bitwise GPR↔SIMD `FMOV (general)` encodings. -/
@[inline, expose] def isBitwiseFmovInstr : Instr → Bool
  | .fmovGprVec sf ftype rmode opcode _ _ => fmovGprVecIsBitwise sf ftype rmode opcode
  | _ => false

/-- True iff `inst` is a store-exclusive instruction (`STXR*`/`STLXR*`/`STXP`/`STLXP`). -/
@[inline, expose] def isStxrInstr : Instr → Bool
  | .stxr .. | .stxp .. => true
  | _ => false

/-- True iff `model` suppresses `.nonDit` data observations for `inst` in abstract state `abs`. -/
@[inline, expose] def ditCovers (model : LeakageModel) (abs : AbsState) (inst : Instr) : Bool :=
  match model with
  | .classicCt => true
  | .armFeatDit _ => (abs.ditKnown == some true) && isDitCovered inst
  | .armFeatDitPlusFmov _ =>
      (abs.ditKnown == some true) && (isDitCovered inst || isBitwiseFmovInstr inst)

/-- True iff `inst` is known to never read `Reg.lr` (`X30`) as a data or address operand
    (only `RET .lr` reads `Reg.lr`, which is handled separately by return-address parametricity). -/
@[expose] def noLrRead : Instr → Bool
  | .adr .. | .b .. | .bCond .. | .nop | .hint .. | .barrier .. | .msrDitImm .. => true
  | .moveWide _ op rd _ _ => op != .MOVK || rd != .lr
  | .addSubImm _ _ _ rn _ _ | .logicalImm _ _ _ rn _ | .dataProc1 _ _ _ rn => rn != .lr
  | .bitfield _ op rd rn _ _ => rn != .lr && (op != .BFM || rd != .lr)
  | .extr _ _ rn rm _ | .logicalShift _ _ _ rn rm _ _ | .addSubShift _ _ _ rn rm _ _
  | .addSubExt _ _ _ rn rm _ _ | .addSubCarry _ _ _ rn rm | .condCompareReg _ _ rn rm _ _
  | .condSelect _ _ _ rn rm _ | .dataProc2 _ _ _ rn rm | .crc32 _ _ _ rn rm =>
      rn != .lr && rm != .lr
  | .condCompareImm _ _ rn _ _ _ => rn != .lr
  | .dataProc3 _ op _ rn rm ra =>
      rn != .lr && rm != .lr &&
      (match op with | .SMULH | .UMULH => true | _ => ra != .lr)
  | .cbz _ _ rt _ | .tbz _ _ rt _ _ | .dcZva rt => rt != .lr
  | .ret rn => rn == .lr
  | .sysReg isRead _ rt => isRead || rt != .lr
  | .ldr _ _ _ _ addr | .ldrSimd _ _ addr | .ldp _ _ _ _ addr | .ldpSimd _ _ _ addr
  | .prfm _ addr =>
      match addr with
      | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => b != .lr
      | .RegOffset b i _ _ => b != .lr && i != .lr
  | .str _ rt addr =>
      rt != .lr &&
      match addr with
      | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => b != .lr
      | .RegOffset b i _ _ => b != .lr && i != .lr
  | .stp _ rt1 rt2 addr =>
      rt1 != .lr && rt2 != .lr &&
      match addr with
      | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => b != .lr
      | .RegOffset b i _ _ => b != .lr && i != .lr
  | .strSimd _ _ addr | .stpSimd _ _ _ addr =>
      match addr with
      | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => b != .lr
      | .RegOffset b i _ _ => b != .lr && i != .lr
  | .ldnp _ rn _ _ _ | .ldnpSimd _ _ _ rn _ | .stnpSimd _ _ _ rn _ => rn != .lr
  | .stnp _ rn rt1 rt2 _ => rn != .lr && rt1 != .lr && rt2 != .lr
  | .fmovGprVec _ _ _ opcode rn _ =>
      if opcode == 0b111#3 then Reg.fromZRBits rn != .lr else true
  | .simdInsDup _ op _ _ rn _ =>
      if !op then Reg.fromZRBits rn != .lr else true
  | .simdImmShift .. | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes ..
  | .simdPermute .. | .simdExt .. | .simdTbl .. | .simdAddpScalar .. | .simdDupScalar ..
  | .simdShlScalar .. | .simdPmull .. | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg ..
  | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg ..
  | .cryptoXar .. => true
  | _ => false

/-- Check whether a `LogicalOp` updates `PSTATE.NZCV`. -/
@[inline, expose] def logicalSetsFlags : LogicalOp → Bool
  | .ANDS | .BICS => true
  | _ => false

/-- Check whether `simdImmShift` with `immh = 0` is one of the direct `MOVI` forms
    that does not read `rd`. -/
@[inline, expose] def simdImmShiftDirectMovi (op : Bool) (opc : BitVec 5) : Bool :=
  !opc.getLsbD 0 &&
    let cmode := opc.extractLsb' 1 4
    ((!op && cmode == 0b1110#4) ||
     (op && cmode == 0b1110#4) ||
     (!op && (cmode &&& 0b1001#4) == 0b0000#4) ||
     (!op && (cmode &&& 0b1101#4) == 0b1000#4))

/-- True iff a non-zero `immh` `simdImmShift` encoding updates `FPSR.QC`
    (`evalSimdImmShiftNonZeroExtSatFlags`). -/
@[inline, expose] def simdImmShiftTouchesFpsr (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : Bool :=
  (op && opc == 0b01100#5 && !(immh.getLsbD 3 && !q)) ||
  (opc == 0b01110#5 && !(immh.getLsbD 3 && !q)) ||
  (op && (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3) ||
  ((opc == 0b10010#5 || opc == 0b10011#5) && !immh.getLsbD 3)

/-- True iff a `simdThreeSame` encoding updates `FPSR.QC` (`evalSimdThreeSameExtSatFlags`). -/
@[inline, expose] def simdThreeSameTouchesFpsr (q : Bool) (size : BitVec 2) (opc : BitVec 5) : Bool :=
  ((opc == 0b00001#5 || opc == 0b00101#5) && !(size == 0b11#2 && !q)) ||
  (!(size == 0b11#2 && !q) && (opc == 0b01001#5 || opc == 0b01011#5)) ||
  (opc == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))

/-- True iff a `simdTwoRegMisc` encoding updates `FPSR.QC` (`evalSimdTwoRegMiscExtSatFlags`). -/
@[inline, expose] def simdTwoRegMiscTouchesFpsr (q u : Bool) (size : BitVec 2) (opc : BitVec 5) : Bool :=
  (opc == 0b00011#5 && !(size == 0b11#2 && !q)) ||
  (opc == 0b00111#5 && !(size == 0b11#2 && !q)) ||
  (opc == 0b10010#5 && size != 0b11#2 && u) ||
  (opc == 0b10100#5 && size != 0b11#2)

/-! ## 2. Decidable Single-Instruction Constant-Time Abstract Transformer (`checkInstr`) -/

/-- Decidable single-instruction constant-time checker and abstract taint transformer.
    Returns `some eff` only if `inst` is:
    - non-`SVC`, non-`STXR`, non-`.varTime`,
    - free of secret-dependent control flow, memory addresses, division operands, and `.nonDit`
      data observations under `model`,
    - and `eff` over-approximates all post-step register/flag/vector/DIT taints.
    Fails closed (`none`) on any unmodeled, variable-time, or potentially leaky instruction. -/
@[expose] def checkInstr (model : LeakageModel) (abs : AbsState) (inst : Instr) :
    Option InstrEffect :=
  let covered := ditCovers model abs inst
  match inst with
  -- Immediate ALU
  | .adr _ rd _ =>
    some (.fallthrough (abs.setReg rd true))
  | .addSubImm _ op rd rn _ _ =>
    let p := abs.isRegPub rn
    if !covered && !p then none
    else
      let abs1 := abs.setReg rd p
      let abs2 := if op.setsFlags then abs1.setNzcv p else abs1
      some (.fallthrough abs2)
  | .logicalImm _ op rd rn _ =>
    let p := abs.isRegPub rn
    if !covered && !p then none
    else
      let abs1 := abs.setReg rd p
      let abs2 := if logicalSetsFlags op then abs1.setNzcv p else abs1
      some (.fallthrough abs2)
  | .moveWide _ op rd _ _ =>
    let p := if op == .MOVK then abs.isRegPub rd else true
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))
  | .bitfield _ op rd rn _ _ =>
    let p := abs.isRegPub rn && (if op == .BFM then abs.isRegPub rd else true)
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))
  | .extr _ rd rn rm _ =>
    let p := abs.isRegPub rn && abs.isRegPub rm
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))

  -- Register ALU
  | .logicalShift _ op rd rn rm _ _ =>
    let p := abs.isRegPub rn && abs.isRegPub rm
    if !covered && !p then none
    else
      let abs1 := abs.setReg rd p
      let abs2 := if logicalSetsFlags op then abs1.setNzcv p else abs1
      some (.fallthrough abs2)
  | .addSubShift _ op rd rn rm _ _ | .addSubExt _ op rd rn rm _ _ =>
    let p := abs.isRegPub rn && abs.isRegPub rm
    if !covered && !p then none
    else
      let abs1 := abs.setReg rd p
      let abs2 := if op.setsFlags then abs1.setNzcv p else abs1
      some (.fallthrough abs2)
  | .addSubCarry _ op rd rn rm =>
    let p := abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub
    if !covered && !p then none
    else
      let abs1 := abs.setReg rd p
      let abs2 := if op.setsFlags then abs1.setNzcv p else abs1
      some (.fallthrough abs2)
  | .condCompareReg _ _ rn rm _ _ =>
    let p := abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub
    if !covered && !p then none
    else some (.fallthrough (abs.setNzcv p))
  | .condCompareImm _ _ rn _ _ _ =>
    let p := abs.isRegPub rn && abs.nzcvPub
    if !covered && !p then none
    else some (.fallthrough (abs.setNzcv p))
  | .condSelect _ _ rd rn rm _ =>
    let p := abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))
  | .dataProc1 _ _ rd rn =>
    let p := abs.isRegPub rn
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))
  | .dataProc2 _ op rd rn rm =>
    let p := abs.isRegPub rn && abs.isRegPub rm
    match op with
    | .UDIV | .SDIV =>
      -- Division always emits `.divOp` with full operands, so both operands MUST be public.
      if p then some (.fallthrough (abs.setReg rd true)) else none
    | .LSLV | .LSRV | .ASRV | .RORV =>
      if !covered && !p then none
      else some (.fallthrough (abs.setReg rd p))
  | .dataProc3 _ op rd rn rm ra =>
    let p := abs.isRegPub rn && abs.isRegPub rm &&
      (match op with | .SMULH | .UMULH => true | _ => abs.isRegPub ra)
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))
  | .crc32 _ _ rd rn rm =>
    let p := abs.isRegPub rn && abs.isRegPub rm
    if !covered && !p then none
    else some (.fallthrough (abs.setReg rd p))

  -- Control Flow
  | .b off => some (.jump off abs)
  | .bCond _ off =>
    if abs.nzcvPub then some (.condBranch off abs) else none
  | .cbz _ _ rt off =>
    if abs.isRegPub rt then some (.condBranch off abs) else none
  | .tbz _ _ rt _ off =>
    if abs.isRegPub rt then some (.condBranch off abs) else none
  | .ret rn =>
    if rn == .lr && abs.lrOrig then some (.ret abs) else none

  -- No-ops, Hints, Barriers, DIT, & Public System Registers
  | .nop | .barrier _ _ => some (.fallthrough abs)
  | .hint imm => if isPureNopHint imm then some (.fallthrough abs) else none
  | .msrDitImm imm4 =>
    some (.fallthrough (abs.setDit (some (imm4.getLsbD 0))))
  | .sysReg isRead sysreg rt =>
    if isRead then
      if sysreg == 0x5807#15 || sysreg == 0x5801#15 || sysreg == 0x5e82#15 || sysreg == 0x5a15#15 then
        -- `DCZID_EL0`, `CTR_EL0`, `TPIDR_EL0`, `DIT`: all public architectural state.
        some (.fallthrough (abs.setReg rt true))
      else if sysreg == 0x5a10#15 then
        -- `MRS Xt, NZCV`
        if !covered && !abs.nzcvPub then none
        else some (.fallthrough (abs.setReg rt abs.nzcvPub))
      else none
    else
      if sysreg == 0x5a10#15 then
        -- `MSR NZCV, Xt`
        let p := abs.isRegPub rt
        if !covered && !p then none
        else some (.fallthrough (abs.setNzcv p))
      else none
  | .dcZva rt =>
    -- `DC ZVA` emits `.memWrite` and `.nonDit [rt]`; public `rt` makes both secret-independent.
    if abs.isRegPub rt then some (.fallthrough abs) else none

  -- General-Purpose Loads & Stores
  -- Note: under strict `.armFeatDit`, `ditKnown = some true` is required because `nonDitDataVals`
  -- includes `memDataWords` (loaded/stored secret memory words).
  | .ldr _ _ _ rt addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough ((abs.applyAddrWb addr).setReg rt false))
    else none
  | .str _ _ addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (abs.applyAddrWb addr))
    else none
  | .ldp _ _ rt1 rt2 addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (((abs.applyAddrWb addr).setReg rt1 false).setReg rt2 false))
    else none
  | .stp _ _ _ addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (abs.applyAddrWb addr))
    else none
  | .ldnp _ rn rt1 rt2 _ =>
    if covered && abs.isRegPub rn then
      some (.fallthrough ((abs.setReg rt1 false).setReg rt2 false))
    else none
  | .stnp _ rn _ _ _ =>
    if covered && abs.isRegPub rn then
      some (.fallthrough abs)
    else none

  -- SIMD Loads & Stores
  | .ldrSimd _ vt addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough ((abs.applyAddrWb addr).setVreg vt false))
    else none
  | .strSimd _ _ addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (abs.applyAddrWb addr))
    else none
  | .ldpSimd _ vt1 vt2 addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (((abs.applyAddrWb addr).setVreg vt1 false).setVreg vt2 false))
    else none
  | .stpSimd _ _ _ addr =>
    if covered && abs.isAddrPub addr then
      some (.fallthrough (abs.applyAddrWb addr))
    else none
  | .ldnpSimd _ vt1 vt2 rn _ =>
    if covered && abs.isRegPub rn then
      some (.fallthrough ((abs.setVreg vt1 false).setVreg vt2 false))
    else none
  | .stnpSimd _ _ _ rn _ =>
    if covered && abs.isRegPub rn then
      some (.fallthrough abs)
    else none

  -- Bitwise GPR↔SIMD `FMOV (general)`
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    if !fmovGprVecIsBitwise sf ftype rmode opcode then none
    else if opcode == 0b110#3 then
      let p := abs.isVregPub rn
      if !covered && !p then none
      else some (.fallthrough (abs.setReg (Reg.fromZRBits rd) p))
    else if opcode == 0b111#3 then
      let srcPub := abs.isRegPub (Reg.fromZRBits rn)
      let p := if sf && ftype == 0b10#2 && rmode == 0b01#2 then srcPub && abs.isVregPub rd else srcPub
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
    else none

  -- AdvSIMD & Crypto ALU
  | .simdInsDup q op imm5 imm4 rn rd =>
    if !simdInsDupIsValid q op imm5 imm4 then none
    else if !op && (imm4 == 0b0111#4 || imm4 == 0b0101#4) then
      -- `UMOV` / `SMOV`: VReg `rn` → GPR `rd`
      let p := abs.isVregPub rn
      if !covered && !(p && abs.isRegPub (Reg.fromZRBits rn) && abs.isVregPub rd) then none
      else some (.fallthrough (abs.setReg (Reg.fromZRBits rd) p))
    else if !op && imm4 == 0b0001#4 then
      -- `DUP Vd, Rn`: GPR `rn` → VReg `rd`
      let p := abs.isRegPub (Reg.fromZRBits rn)
      if !covered && !(p && abs.isVregPub rn && abs.isVregPub rd) then none
      else some (.fallthrough (abs.setVreg rd p))
    else if !op && imm4 == 0b0000#4 then
      -- `DUP Vd, Vn[i]`: VReg `rn` → VReg `rd`
      let p := abs.isVregPub rn
      if !covered && !(p && abs.isRegPub (Reg.fromZRBits rn) && abs.isVregPub rd) then none
      else some (.fallthrough (abs.setVreg rd p))
    else if q && !op && imm4 == 0b0011#4 then
      -- `INS Vd[i], Rn`: GPR `rn` + VReg `rd` → VReg `rd`
      let p := abs.isRegPub (Reg.fromZRBits rn) && abs.isVregPub rd
      if !covered && !(p && abs.isVregPub rn) then none
      else some (.fallthrough (abs.setVreg rd p))
    else if q && op then
      -- `INS Vd[i], Vn[j]`: VReg `rn` + VReg `rd` → VReg `rd`
      let p := abs.isVregPub rn && abs.isVregPub rd
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
    else none
  | .simdImmShift q op immh _ opc rn rd =>
    if simdImmShiftOpTiming q op immh opc == .varTime then none
    else
      let p :=
        if immh == 0#4 then
          if simdImmShiftDirectMovi op opc then true else abs.isVregPub rd
        else abs.isVregPub rn && abs.isVregPub rd
      let touchesFpsr := immh != 0#4 && simdImmShiftTouchesFpsr q op immh opc
      if (!covered || touchesFpsr) && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdThreeSame q u size rm opc rn rd =>
    if simdThreeSameOpTiming q u size opc == .varTime then none
    else
      let p := abs.isVregPub rn && abs.isVregPub rm && abs.isVregPub rd
      if (!covered || simdThreeSameTouchesFpsr q size opc) && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdTwoRegMisc q u size opc rn rd =>
    if simdTwoRegMiscOpTiming q u size opc == .varTime then none
    else
      let p := abs.isVregPub rn && abs.isVregPub rd
      if (!covered || simdTwoRegMiscTouchesFpsr q u size opc) && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdAcrossLanes q u size opc rn rd =>
    if simdAcrossLanesOpTiming q u size opc == .varTime then none
    else
      let p := abs.isVregPub rn
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdPermute q size rm opcode rn rd =>
    if !simdPermuteIsValid q size opcode then none
    else
      let p := abs.isVregPub rn && abs.isVregPub rm
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdExt q rm imm4 rn rd =>
    if !simdExtIsValid q imm4 then none
    else
      let p := abs.isVregPub rn && abs.isVregPub rm
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .simdAddpScalar rn rd | .simdDupScalar _ rn rd | .simdShlScalar _ rn rd =>
    let p := abs.isVregPub rn
    if !covered && !p then none
    else some (.fallthrough (abs.setVreg rd p))
  | .simdPmull _ _ rm rn rd | .cryptoXar rm _ rn rd =>
    let p := abs.isVregPub rn && abs.isVregPub rm
    if !covered && !p then none
    else some (.fallthrough (abs.setVreg rd p))
  | .simdThreeDiff _ _ size rm opc rn rd =>
    if simdThreeDiffOpTiming size opc == .varTime then none
    else
      let p := abs.isVregPub rn && abs.isVregPub rm && abs.isVregPub rd
      if !covered && !p then none
      else some (.fallthrough (abs.setVreg rd p))
  | .aes _ rd rn | .cryptoSha2Reg _ rn rd | .cryptoSha512Reg2 rn rd =>
    let p := abs.isVregPub rn && abs.isVregPub rd
    if !covered && !p then none
    else some (.fallthrough (abs.setVreg rd p))
  | .cryptoSha3Reg _ rm rn rd | .cryptoSha512Reg3 _ rm rn rd =>
    let p := abs.isVregPub rn && abs.isVregPub rm && abs.isVregPub rd
    if !covered && !p then none
    else some (.fallthrough (abs.setVreg rd p))
  | .cryptoSha3FourReg _ rm ra rn rd =>
    let p := abs.isVregPub rn && abs.isVregPub rm && abs.isVregPub ra
    if !covered && !p then none
    else some (.fallthrough (abs.setVreg rd p))

  -- Fail closed on all other instructions (`SVC`, `BRK`, `UDF`, `STXR`, FP, SVE, etc.)
  | _ => none

/-! ## 3. Post-Step Soundness Bundle (`StepCtOk`) & Effect Trace Helpers -/

/-- Single-step constant-time lockstep soundness conclusion for a checked instruction `inst`. -/
structure StepCtOk (model : LeakageModel) (prog : Program)
    (lr₁ lr₂ : BitVec 64) (inst : Instr) (eff : InstrEffect) (s₁ s₂ : State) : Prop where
  not_svc    : inst ≠ .system false 0#16
  not_stxr   : isStxrInstr inst = false
  no_vartime : (ctTrace? (model.stepEffects prog s₁ (execInstPure inst s₁))).isSome = true
  eff_eq     : lr₁ = lr₂ →
    model.stepEffects prog s₁ (execInstPure inst s₁) =
    model.stepEffects prog s₂ (execInstPure inst s₂)
  next_ok    :
    let s₁' := execInstPure inst s₁
    let s₂' := execInstPure inst s₂
    match eff with
    | .fallthrough abs' =>
        s₁'.pc = s₁.pc + 4#64 ∧ LowEqv lr₁ lr₂ abs' s₁' s₂'
    | .jump off abs' =>
        s₁'.pc = s₁.pc + off ∧ LowEqv lr₁ lr₂ abs' s₁' s₂'
    | .condBranch off abs' =>
        (s₁'.pc = s₁.pc + off ∨ s₁'.pc = s₁.pc + 4#64) ∧ LowEqv lr₁ lr₂ abs' s₁' s₂'
    | .ret abs' =>
        s₁'.pc = lr₁ ∧ s₂'.pc = lr₂ ∧
        s₁'.dit = s₂'.dit ∧ (∀ b, abs'.ditKnown = some b → s₁'.dit = b) ∧
        s₁'.tpidrEl0 = s₂'.tpidrEl0 ∧ s₁'.exclFails = s₂'.exclFails ∧
        s₁'.fpcr = s₂'.fpcr ∧ s₁'.fpsr = s₂'.fpsr

/-- Any list of effects containing no `.varTime` has `(ctTrace? es).isSome = true`. -/
theorem ctTrace?_isSome_of_noVarTime {es : List Effect}
    (h : ∀ e ∈ es, e ≠ .varTime) : (ctTrace? es).isSome = true := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have he : e ≠ .varTime := h e (List.mem_cons_self)
    have hrest : (ctTrace? rest).isSome = true :=
      ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    have hce : (ctEffect? e).isSome = true := by
      unfold ctEffect?
      split
      · exact absurd rfl he
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    rcases Option.isSome_iff_exists.mp hce with ⟨e', he'⟩
    rcases Option.isSome_iff_exists.mp hrest with ⟨r', hr'⟩
    simp only [ctTrace?] at hr' ⊢
    simp [he', hr']

/-- Unfold `LeakageModel.stepEffects` when `prog.fetchState s = some inst`. -/
theorem model_stepEffects_eq {model : LeakageModel} {prog : Program} {s s' : State} {inst : Instr}
    (hf : prog.fetchState s = some inst) :
    model.stepEffects prog s s' =
      let effs := .pc s.pc :: instEffects s s' inst
      match model with
      | .armFeatDit _ => effs
      | .armFeatDitPlusFmov _ =>
          if s.dit && isBitwiseFmovInstr inst then effs.filter isNotNonDit else effs
      | .classicCt => effs.filter isNotNonDit := by
  simp only [LeakageModel.stepEffects, Arm64.stepEffects, hf, isBitwiseFmovAt]
  cases inst <;> rfl

/-- When `ditCovers model abs inst = true` and `LowEqv lr₁ lr₂ abs s₁ s₂`, `model.stepEffects`
    reduces cleanly to `.pc s₁.pc :: instEffectsBase s₁ s₁' inst` (provided `instEffectsBase`
    contains no `.nonDit` events, which holds for every non-`SVC` instruction). -/
theorem model_stepEffects_of_ditCovers {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ s₁' : State} {inst : Instr}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf : prog.fetchState s₁ = some inst)
    (hcov : ditCovers model abs inst = true)
    (hnoNonDit : ∀ e ∈ instEffectsBase s₁ s₁' inst, isNotNonDit e = true) :
    model.stepEffects prog s₁ s₁' = .pc s₁.pc :: instEffectsBase s₁ s₁' inst := by
  rw [model_stepEffects_eq hf]
  have hfiltBase : (instEffectsBase s₁ s₁' inst).filter isNotNonDit = instEffectsBase s₁ s₁' inst :=
    List.filter_eq_self.mpr hnoNonDit
  have hfiltAppend : ∀ vals,
      ((.pc s₁.pc :: (instEffectsBase s₁ s₁' inst ++ [.nonDit vals])).filter isNotNonDit) =
        .pc s₁.pc :: instEffectsBase s₁ s₁' inst := by
    intro vals
    simp [List.filter_cons, List.filter_append, isNotNonDit, hfiltBase]
  cases model with
  | classicCt =>
    simp only [instEffects]
    split
    · simp [List.filter_cons, isNotNonDit, hfiltBase]
    · cases hnd : nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) with
      | nil => simp [List.filter_cons, isNotNonDit, hfiltBase]
      | cons v vs => exact hfiltAppend (v :: vs)
  | armFeatDit ditPol =>
    simp only [ditCovers, Bool.and_eq_true, beq_iff_eq] at hcov
    have hdit : s₁.dit = true := h.dit_known true hcov.1
    simp [instEffects, hdit, hcov.2]
  | armFeatDitPlusFmov ditPol =>
    simp only [ditCovers, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
    have hdit : s₁.dit = true := h.dit_known true hcov.1
    rcases hcov.2 with hditCov | hfmov
    · by_cases hfm : isBitwiseFmovInstr inst
      · simp [hdit, hfm, instEffects, hditCov, List.filter_cons, isNotNonDit, hfiltBase]
      · simp [hdit, hfm, instEffects, hditCov]
    · simp only [hdit, hfmov, Bool.and_self, ↓reduceIte, instEffects]
      split
      · simp [List.filter_cons, isNotNonDit, hfiltBase]
      · cases hnd : nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) with
        | nil => simp [List.filter_cons, isNotNonDit, hfiltBase]
        | cons v vs => exact hfiltAppend (v :: vs)

/-- General congruence lemma for `model.stepEffects` when `instEffectsBase` and (if uncovered)
    `nonDitDataVals` agree across `s₁, s₂` and `instEffectsBase` is `.varTime`-free and
    `.nonDit`-free. -/
theorem stepEffects_ct_congr {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ s₁' s₂' : State} {inst : Instr}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hnoVt : ∀ e ∈ instEffectsBase s₁ s₁' inst, e ≠ .varTime)
    (hnoNd₁ : ∀ e ∈ instEffectsBase s₁ s₁' inst, isNotNonDit e = true)
    (hnoNd₂ : ∀ e ∈ instEffectsBase s₂ s₂' inst, isNotNonDit e = true)
    (hbaseEq : lr₁ = lr₂ → instEffectsBase s₁ s₁' inst = instEffectsBase s₂ s₂' inst)
    (hndEq : lr₁ = lr₂ → ditCovers model abs inst = false →
      nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) =
      nonDitDataVals s₂ s₂' inst (instEffectsBase s₂ s₂' inst)) :
    (ctTrace? (model.stepEffects prog s₁ s₁')).isSome = true ∧
    (lr₁ = lr₂ → model.stepEffects prog s₁ s₁' = model.stepEffects prog s₂ s₂') := by
  have hnoVt_inst : ∀ e ∈ instEffects s₁ s₁' inst, e ≠ .varTime := by
    intro e he
    simp only [instEffects] at he
    split at he
    · exact hnoVt e he
    · cases hnd : nonDitDataVals s₁ s₁' inst (instEffectsBase s₁ s₁' inst) with
      | nil => rw [hnd] at he; exact hnoVt e he
      | cons v vs =>
        rw [hnd] at he
        rcases List.mem_append.mp he with h1 | h2
        · exact hnoVt e h1
        · simp only [List.mem_singleton] at h2; subst h2; intro hc; cases hc
  have hnoVt_step : ∀ e ∈ model.stepEffects prog s₁ s₁', e ≠ .varTime := by
    rw [model_stepEffects_eq hf₁]
    have hraw : ∀ e ∈ Effect.pc s₁.pc :: instEffects s₁ s₁' inst, e ≠ .varTime := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · intro hc; cases hc
      · exact hnoVt_inst e he'
    cases model with
    | armFeatDit _ => exact hraw
    | armFeatDitPlusFmov _ =>
      dsimp only
      split
      · intro e he; exact hraw e (List.mem_filter.mp he).1
      · exact hraw
    | classicCt =>
      intro e he; exact hraw e (List.mem_filter.mp he).1
  refine ⟨ctTrace?_isSome_of_noVarTime hnoVt_step, fun hlr => ?_⟩
  cases hcov : ditCovers model abs inst with
  | true =>
    have hs₂ : LowEqv lr₂ lr₁ abs s₂ s₁ :=
      { run₁ := h.run₂, run₂ := h.run₁, pc_eq := h.pc_eq.symm, dit_eq := h.dit_eq.symm,
        dit_known := fun b hb => by rw [← h.dit_eq]; exact h.dit_known b hb,
        tpidr_eq := h.tpidr_eq.symm, excl_eq := h.excl_eq.symm,
        fpcr_eq := h.fpcr_eq.symm, fpsr_eq := h.fpsr_eq.symm,
        cpu_eq := h.cpu_eq.symm,
        va₁ := h.va₂, va₂ := h.va₁,
        sp_eq := fun hp => (h.sp_eq hp).symm, nzcv_eq := fun hp => (h.nzcv_eq hp).symm,
        lr_orig := fun hp => ⟨(h.lr_orig hp).2, (h.lr_orig hp).1⟩,
        gpr_eq := fun idx hi hb => (h.gpr_eq idx hi hb).symm,
        vreg_eq := fun idx hb => (h.vreg_eq idx hb).symm }
    rw [model_stepEffects_of_ditCovers h hf₁ hcov hnoNd₁,
        model_stepEffects_of_ditCovers hs₂ hf₂ hcov hnoNd₂, h.pc_eq, hbaseEq hlr]
  | false =>
    rw [model_stepEffects_eq hf₁, model_stepEffects_eq hf₂, h.pc_eq, h.dit_eq]
    have hie : instEffects s₁ s₁' inst = instEffects s₂ s₂' inst := by
      simp only [instEffects, h.dit_eq, hbaseEq hlr]
      split
      · rfl
      · rw [← hbaseEq hlr, hndEq hlr hcov, hbaseEq hlr]
    rw [hie]

/-! ## 5. Decidable `noLrTouch` Predicate -/

/-- Check that an addressing mode neither reads nor writes `Reg.lr`. -/
@[inline, expose] def addrNoLr : AddrMode → Bool
  | .Offset b _ | .UnscaledOffset b _ | .PreIndex b _ | .PostIndex b _ => b != .lr
  | .RegOffset b i _ _ => b != .lr && i != .lr

/-- True iff `inst` is a non-`RET` instruction in the supported CT subset that neither reads nor
    writes `Reg.lr` (`X30`). -/
@[expose] def noLrTouch : Instr → Bool
  | .adr _ rd _ => rd != .lr
  | .addSubImm _ _ rd rn _ _ | .logicalImm _ _ rd rn _ | .bitfield _ _ rd rn _ _
  | .dataProc1 _ _ rd rn => rd != .lr && rn != .lr
  | .moveWide _ _ rd _ _ => rd != .lr
  | .extr _ rd rn rm _ | .logicalShift _ _ rd rn rm _ _ | .addSubShift _ _ rd rn rm _ _
  | .addSubExt _ _ rd rn rm _ _ | .addSubCarry _ _ rd rn rm | .condSelect _ _ rd rn rm _
  | .dataProc2 _ _ rd rn rm | .crc32 _ _ rd rn rm => rd != .lr && rn != .lr && rm != .lr
  | .dataProc3 _ _ rd rn rm ra => rd != .lr && rn != .lr && rm != .lr && ra != .lr
  | .condCompareReg _ _ rn rm _ _ => rn != .lr && rm != .lr
  | .condCompareImm _ _ rn _ _ _ => rn != .lr
  | .b _ | .bCond _ _ | .nop | .hint _ | .barrier _ _ | .msrDitImm _ => true
  | .cbz _ _ rt _ | .tbz _ _ rt _ _ | .sysReg _ _ rt | .dcZva rt => rt != .lr
  | .prfm _ addr => addrNoLr addr
  | .ldr _ _ _ rt addr | .str _ rt addr => rt != .lr && addrNoLr addr
  | .ldp _ _ rt1 rt2 addr | .stp _ rt1 rt2 addr => rt1 != .lr && rt2 != .lr && addrNoLr addr
  | .ldnp _ rn rt1 rt2 _ | .stnp _ rn rt1 rt2 _ => rn != .lr && rt1 != .lr && rt2 != .lr
  | .ldrSimd _ _ addr | .strSimd _ _ addr | .ldpSimd _ _ _ addr | .stpSimd _ _ _ addr =>
      addrNoLr addr
  | .ldnpSimd _ _ _ rn _ | .stnpSimd _ _ _ rn _ => rn != .lr
  | .fmovGprVec _ _ _ _ rn rd => Reg.fromZRBits rn != .lr && Reg.fromZRBits rd != .lr
  | .simdInsDup _ _ _ _ rn rd => Reg.fromZRBits rn != .lr && Reg.fromZRBits rd != .lr
  | .simdImmShift .. | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes ..
  | .simdPermute .. | .simdExt .. | .simdAddpScalar .. | .simdDupScalar ..
  | .simdShlScalar .. | .simdPmull .. | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg ..
  | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg ..
  | .cryptoXar .. => true
  | _ => false

end ProofLib.Arm64.CT

end
