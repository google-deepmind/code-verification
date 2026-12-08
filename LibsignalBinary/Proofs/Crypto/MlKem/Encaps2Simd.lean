/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd

/-!
# Extended AdvSIMD Evaluator Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd`)

Thin forwarding bridges to `Ntt768SimdShifts`, `Ntt768SimdPerm`, `Ntt768SimdMoves`, and
`Ntt1024Simd` preserving all `evalPure_*` signatures for `mlkem768::incremental::encapsulate2`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd

open Arm64 (Reg VReg)
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshr8h simdSshl8h simdUshl8h
  simdCmeqZero8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d dup4x32 simdIns16
)

theorem evalPure_simdUshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdShifts.evalPure_simdUshl8h pc rm rn rd rb

theorem evalPure_simdSshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdShifts.evalPure_simdSshl8h pc rm rn rd rb

theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  Ntt768SimdShifts.evalPure_simdSshr8h pc 3#4 7#3 rn rd rb 1 rfl rfl

theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  Ntt768SimdShifts.evalPure_simdSshr8h pc 2#4 5#3 rn rd rb 11 rfl rfl

theorem evalPure_simdShl4s_4 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 4#4 4#3 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl4s (rb.readVReg128 rn) 4)) :=
  Ntt768SimdShifts.evalPure_simdShl4s pc 4#4 4#3 rn rd rb 4 rfl rfl

theorem evalPure_simdUshr4s_4 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 7#4 4#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) 4)) :=
  Ntt768SimdShifts.evalPure_simdUshr4s pc 7#4 4#3 rn rd rb 4 rfl rfl

theorem evalPure_simdUshr4s_12 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 6#4 4#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) 12)) :=
  Ntt768SimdShifts.evalPure_simdUshr4s pc 6#4 4#3 rn rd rb 12 rfl rfl

theorem evalPure_movi2d_zero (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 28#5 0#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd 0#128) :=
  Ntt768SimdPerm.evalPure_simdModImm_const pc true 0#3 28#5 0#5 rd rb 0#128 rfl (by decide)

theorem evalPure_movi8h_16 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~((immb ++ rn : BitVec 8).zeroExtend 16)
           else (immb ++ rn : BitVec 8).zeroExtend 16) = c16) :
    AtomSep.evalPureInstr? pc (.simdImmShift true op 0#4 immb 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) :=
  Ntt1024Simd.evalPure_movi8h_16 pc op immb rn rd rb c16 hc

theorem evalPure_movi8h_20 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~(((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8)
           else ((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8) = c16) :
    AtomSep.evalPureInstr? pc (.simdImmShift true op 0#4 immb 20#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) :=
  Ntt1024Simd.evalPure_movi8h_20 pc op immb rn rd rb c16 hc

theorem evalPure_mvni4s_msl16_3 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 26#5 3#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 0xfffc0000#32)) :=
  Ntt768SimdPerm.evalPure_simdModImm_const pc true 0#3 26#5 3#5 rd rb (dup4x32 0xfffc0000#32) rfl (by decide)

theorem evalPure_bic8h_0xf0_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 22#5 16#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0x0fff#16)) :=
  Ntt768SimdPerm.evalPure_simdModImm_bic128 pc 7#3 22#5 16#5 rd rb (dup8x16 0x0fff#16) rfl (by decide)

theorem evalPure_bic4s_0xf (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 2#5 15#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup4x32 0xfffffff0#32)) :=
  Ntt768SimdPerm.evalPure_simdModImm_bic128 pc 0#3 2#5 15#5 rd rb (dup4x32 0xfffffff0#32) rfl (by decide)

theorem evalPure_simdCmeqZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 9#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmeqZero8h (rb.readVReg128 rn))) :=
  Ntt768SimdShifts.evalPure_simdCmeqZero8h pc rn rd rb

theorem evalPure_simdCmltZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmltZero8h (rb.readVReg128 rn))) :=
  Ntt768SimdShifts.evalPure_simdCmltZero8h pc rn rd rb

theorem evalPure_simdRev64_4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 2#2 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdRev64_4s (rb.readVReg128 rn))) :=
  Ntt768SimdShifts.evalPure_simdRev64_4s pc rn rd rb

theorem evalPure_simdAddv4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes false false 1#2 27#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((simdAddv4h (rb.readVReg128 rn)).zeroExtend 128)) :=
  Ntt768SimdPerm.evalPure_simdAddv4h pc rn rd rb

theorem evalPure_simdExt16b_8 (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdExt true rm 8#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdExt16b (rb.readVReg128 rn) (rb.readVReg128 rm) 8)) :=
  Ntt768SimdPerm.evalPure_simdExt16b_8 pc rm rn rd rb

theorem evalPure_simdTbl16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTbl true rm 0#2 false rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTbl16b (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdTbl16b pc rm rn rd rb

theorem evalPure_simdTrn1_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdTrn1_8h pc rm rn rd rb

theorem evalPure_simdTrn2_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 1#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdTrn2_8h pc rm rn rd rb

theorem evalPure_simdTrn1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 2#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdTrn1_4s pc rm rn rd rb

theorem evalPure_simdTrn2_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdTrn2_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdTrn2_4s pc rm rn rd rb

theorem evalPure_simdUzp1_4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 2#2 rm 1#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUzp1_4s (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdUzp1_4s pc rm rn rd rb

theorem evalPure_simdZip1_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdZip1_2d pc rm rn rd rb

theorem evalPure_simdZip2_2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdZip2_2d pc rm rn rd rb

theorem evalPure_simdSmull4s (pc : BitVec 64) (q : Bool) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 12#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSmull4s q (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdSmull4s pc q rm rn rd rb

theorem evalPure_simdSmlal4s (pc : BitVec 64) (q : Bool) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeDiff q false 1#2 rm 8#4 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdSmlal4s q (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  Ntt768SimdPerm.evalPure_simdSmlal4s pc q rm rn rd rb

theorem evalPure_dup8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 2#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) :=
  Ntt768SimdMoves.evalPure_dup8h pc rn rd rb

theorem evalPure_dup4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 4#5 1#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 32))) :=
  Ntt768SimdMoves.evalPure_dup4s pc rn rd rb

theorem evalPure_ins_h1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 6#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 1 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) :=
  Ntt768SimdMoves.evalPure_ins_h1 pc rn rd rb

theorem evalPure_ins_h2 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 10#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 2 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) :=
  Ntt768SimdMoves.evalPure_ins_h2 pc rn rd rb

theorem evalPure_ins_h3 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 14#5 3#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdIns16 (rb.readVReg128 rd) 3 ((rb.readReg64 (Reg.fromZRBits rn)).truncate 16))) :=
  Ntt768SimdMoves.evalPure_ins_h3 pc rn rd rb

theorem evalPure_ins_d1_d0 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true true 24#5 0#4 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdZip1_2d (rb.readVReg128 rd) (rb.readVReg128 rn))) :=
  Ntt768SimdMoves.evalPure_ins_d1_d0 pc rn rd rb

theorem evalPure_fmov_s_w (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (((rb.readReg64 (Reg.fromZRBits rn)).truncate 32).zeroExtend 128)) :=
  Ntt768SimdMoves.evalPure_fmov_s_w pc rn rd rb

theorem evalPure_fmov_w_s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec false 0#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Reg.fromZRBits rd) (((rb.readVReg128 rn).truncate 32).zeroExtend 64)) :=
  Ntt768SimdMoves.evalPure_fmov_w_s pc rn rd rb

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
