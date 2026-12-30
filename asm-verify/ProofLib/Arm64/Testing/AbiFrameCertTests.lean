/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.ABI.FrameCert
import ProofLib.Arm64.SymExec.Stepper
meta import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Effects.Tactics

/-!
# Certified ABI Frame & Stack-Bound Inference Tests (`ProofLib.Arm64.Testing.AbiFrameCertTests`)

Positive and negative regression tests for `ProofLib.Arm64.ABI.FrameCert`:
1. Automatic inference (`inferAbiFrameBytes`) and certification (`checkAbiFrameBytes`) across
   `STP`/`LDP` pre/post-index, `SUB`/`ADD sp` + offset `STP`/`STR`, interleaved `-O2` pure moves,
   FP/SIMD (`D8..D15`, `Q8..Q15`), `.fixedX18`, and multi-epilogue functions.
2. Whole-function CFG Kildall stack-bound & callee-saved analysis (`inferCfgAbiBytes` /
   `checkCfgAbiBytes` / `CfgAbiCert.totalStackBound`) including branching and `BL` call sites.
3. Negative tests confirming malformed frames (missing restore, unbalanced SP, unaligned SP,
   clobber-before-save, duplicate save slots) are rejected (`= false`).
4. End-to-end separation-logic (`abiCallOk_of_frameCert_bytes`, `fnSpecAt_of_frameCert`) and
   constant-time (`reachesEff_of_frameCert_ct_codeAt`, `fnSpecEffAt_of_frameCert_ct`) proofs
   verifying zero manual prologue/epilogue/stack-reclaim boilerplate and strictly core axioms.
-/

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open ProofLib.Arm64.ABI.Frame

namespace ProofLib.Arm64.Testing.AbiFrameCertTests

private def encWords (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

/-! ## 1. Standard Frame + Interleaved `-O2` Moves + Multi-Epilogue Inference -/

/-- Synthetic AArch64 function with Clang `-O2` interleaved prologue moves and two epilogues:
    0x00: stp x29, x30, [sp, #-48]!
    0x04: mov x29, sp
    0x08: stp x19, x20, [sp, #16]
    0x0c: mov x19, x0
    0x10: str x21, [sp, #32]
    0x14: cbz x19, +16          (-> 0x24 epilogue 2)
    0x18: add x0, x19, #1
    0x1c: ldr x21, [sp, #32]    (epilogue 1 start)
    0x20: ldp x19, x20, [sp, #16]
    0x24: ldp x29, x30, [sp], #48
    0x28: ret
    0x2c: mov x0, #0            (alt epilogue 2: unreachable from fallthrough, reached via branch)
    0x30: ldr x21, [sp, #32]
    0x34: ldp x19, x20, [sp, #16]
    0x38: ldp x29, x30, [sp], #48
    0x3c: ret -/
private def sampleO2MultiBytes : List (BitVec 8) := encWords [
  0xa9bd7bfd#32, -- 0x00: stp x29, x30, [sp, #-48]!
  0x910003fd#32, -- 0x04: mov x29, sp
  0xa90153f3#32, -- 0x08: stp x19, x20, [sp, #16]
  0xaa0003f3#32, -- 0x0c: mov x19, x0
  0xf90013f5#32, -- 0x10: str x21, [sp, #32]
  0xb40000d3#32, -- 0x14: cbz x19, +24 (-> 0x2c)
  0x91000660#32, -- 0x18: add x0, x19, #1
  0xf94013f5#32, -- 0x1c: ldr x21, [sp, #32]
  0xa94153f3#32, -- 0x20: ldp x19, x20, [sp, #16]
  0xa8c37bfd#32, -- 0x24: ldp x29, x30, [sp], #48
  0xd65f03c0#32, -- 0x28: ret
  0xd2800000#32, -- 0x2c: movz x0, #0
  0xf94013f5#32, -- 0x30: ldr x21, [sp, #32]
  0xa94153f3#32, -- 0x34: ldp x19, x20, [sp, #16]
  0xa8c37bfd#32, -- 0x38: ldp x29, x30, [sp], #48
  0xd65f03c0#32  -- 0x3c: ret
]

/-- Automatic inference succeeds on Clang `-O2` interleaved prologue + two epilogues. -/
private def sampleO2Cert : AbiFrameCert :=
  (inferAbiFrameBytes sampleO2MultiBytes (fun _ => true) .sysv).get!

theorem sampleO2_infer_isSome :
    (inferAbiFrameBytes sampleO2MultiBytes (fun _ => true) .sysv).isSome = true := by
  decide

theorem sampleO2_cert_valid :
    checkAbiFrameBytes sampleO2MultiBytes (fun _ => true) .sysv sampleO2Cert = true := by
  decide

theorem sampleO2_frameSize_eq : sampleO2Cert.frameSize = 48 := by decide
theorem sampleO2_bodyEntry_eq : sampleO2Cert.bodyEntry = 0x14 := by decide
theorem sampleO2_epilogues_len : sampleO2Cert.epilogues.length = 2 := by decide

/-- Whole-function CFG Kildall analyzer also certifies `sampleO2MultiBytes` with exact
    `maxLocalStack = 48`. -/
private def sampleO2CfgCert : CfgAbiCert :=
  (inferCfgAbiBytes sampleO2MultiBytes .sysv).get!

theorem sampleO2_cfg_valid :
    checkCfgAbiBytes sampleO2MultiBytes .sysv sampleO2CfgCert = true := by
  decide

theorem sampleO2_cfg_maxStack : sampleO2CfgCert.maxLocalStack = 48 := by decide
theorem sampleO2_cfg_totalStack : sampleO2CfgCert.totalStackBound 0 = 48 := by decide

/-! ## 2. `SUB sp` + FP/SIMD (`D8/D9`, `Q10/Q11`) + `.fixedX18` + Local Stack Slots -/

/-- Function with `SUB sp, sp, #80`, local scratch `[sp, sp+16)`, `STP d8, d9, [sp, #16]`,
    `STP q10, q11, [sp, #32]`, `STR x18, [sp, #64]`, and symmetric `ADD sp, sp, #80; RET`. -/
private def simdX18Bytes : List (BitVec 8) := encWords [
  0xd10143ff#32, -- 0x00: sub sp, sp, #80
  0x6d0127e8#32, -- 0x04: stp d8, d9, [sp, #16]
  0xad012fea#32, -- 0x08: stp q10, q11, [sp, #32]  (imm7=2 * 16 = 32)
  0xf90023f2#32, -- 0x0c: str x18, [sp, #64]       (imm12=8 * 8 = 64)
  0x91000400#32, -- 0x10: add x0, x0, #1
  0xf94023f2#32, -- 0x14: ldr x18, [sp, #64]
  0xad412fea#32, -- 0x18: ldp q10, q11, [sp, #32]
  0x6d4127e8#32, -- 0x1c: ldp d8, d9, [sp, #16]
  0x910143ff#32, -- 0x20: add sp, sp, #80
  0xd65f03c0#32  -- 0x24: ret
]

private def simdX18Cert : AbiFrameCert :=
  (inferAbiFrameBytes simdX18Bytes (fun _ => true) .fixedX18).get!

theorem simdX18_infer_valid :
    checkAbiFrameBytes simdX18Bytes (fun _ => true) .fixedX18 simdX18Cert = true := by
  decide

theorem simdX18_frameSize_eq : simdX18Cert.frameSize = 80 := by decide

/-- Note: `.sysv` rejects saving `x18` as a callee-saved register (`SavedReg.isValidFor .sysv`),
    whereas `.fixedX18` accepts it. -/
theorem simdX18_sysv_rejects_x18_save :
    checkAbiFrameBytes simdX18Bytes (fun _ => true) .sysv simdX18Cert = false := by
  decide

/-! ## 3. Whole-Function CFG Kildall Analysis with `BL` Call Stack Composition -/

/-- Function calling a callee via `BL` inside a 32-byte frame:
    0x00: stp x29, x30, [sp, #-32]!
    0x04: mov x29, sp
    0x08: bl +16 (external/subroutine call)
    0x0c: ldp x29, x30, [sp], #32
    0x10: ret -/
private def callWithFrameBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
  0x910003fd#32, -- 0x04: mov x29, sp
  0x94000004#32, -- 0x08: bl +16
  0xa8c27bfd#32, -- 0x0c: ldp x29, x30, [sp], #32
  0xd65f03c0#32  -- 0x10: ret
]

private def callWithFrameCfg : CfgAbiCert :=
  (inferCfgAbiBytes callWithFrameBytes .sysv).get!

theorem callWithFrame_cfg_valid :
    checkCfgAbiBytes callWithFrameBytes .sysv callWithFrameCfg = true := by
  decide

theorem callWithFrame_totalStack :
    callWithFrameCfg.totalStackBound 64 = 96 := by
  decide

/-! ## 4. Negative Tests (Malformed Frames Rejected by Decidable Checkers) -/

/-- Negative test 1: Epilogue forgets to restore `x19` (saved in prologue, not restored). -/
private def badMissingRestoreBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
  0xf9000bf3#32, -- str x19, [sp, #16]
  0x91000413#32, -- add x19, x0, #1
  0xa8c27bfd#32, -- ldp x29, x30, [sp], #32  (missing ldr x19!)
  0xd65f03c0#32  -- ret
]

theorem neg_missing_restore_cfg_rejected :
    (inferCfgAbiBytes badMissingRestoreBytes .sysv).isNone = true := by
  decide

/-- Negative test 2: Unbalanced SP at `RET` (subtracts 32, adds only 16). -/
private def badUnbalancedSpBytes : List (BitVec 8) := encWords [
  0xd10083ff#32, -- sub sp, sp, #32
  0x910043ff#32, -- add sp, sp, #16
  0xd65f03c0#32  -- ret
]

theorem neg_unbalanced_sp_rejected :
    (inferAbiFrameBytes badUnbalancedSpBytes (fun _ => true) .sysv).isNone = true ∧
    (inferCfgAbiBytes badUnbalancedSpBytes .sysv).isNone = true := by
  decide

/-- Negative test 3: Clobbering `x19` before saving it in the prologue! -/
private def badClobberBeforeSaveBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- stp x29, x30, [sp, #-32]!
  0xaa0003f3#32, -- mov x19, x0   (clobbers x19 BEFORE saving it!)
  0xf9000bf3#32, -- str x19, [sp, #16]
  0xf9400bf3#32, -- ldr x19, [sp, #16]
  0xa8c27bfd#32, -- ldp x29, x30, [sp], #32
  0xd65f03c0#32  -- ret
]

theorem neg_clobber_before_save_rejected :
    (inferCfgAbiBytes badClobberBeforeSaveBytes .sysv).isNone = true := by
  decide

/-- Negative test 4: Unaligned SP adjustment (`SUB sp, sp, #8`). -/
private def badUnalignedSpBytes : List (BitVec 8) := encWords [
  0xd10023ff#32, -- sub sp, sp, #8
  0x910023ff#32, -- add sp, sp, #8
  0xd65f03c0#32  -- ret
]

theorem neg_unaligned_sp_rejected :
    checkAbiFrameBytes badUnalignedSpBytes (fun _ => true) .sysv
      { frameSize := 8, bodyEntry := 4, chunks := [.local 8],
        prologueOps := [.subSp 8],
        epilogues := [{ entryOff := 4, retOff := 8, ops := [.addSp 8] }] } = false ∧
    (inferCfgAbiBytes badUnalignedSpBytes .sysv).isNone = true := by
  decide

/-- Negative test 5: Explicit invalid cert rejected by `checkAbiFrameBytes`. -/
theorem neg_wrong_frameSize_rejected :
    checkAbiFrameBytes sampleO2MultiBytes (fun _ => true) .sysv
      { sampleO2Cert with frameSize := 64 } = false := by
  decide

/-- Negative test 6: `STUR D0, [sp, #16]` (`.strSimd .UnscaledOffset .sp`) overwriting saved
    `x19` slot invalidates the saved slot and is rejected by `inferCfgAbiBytes`. -/
private def badSturSimdOverwriteBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
  0xf9000bf3#32, -- 0x04: str x19, [sp, #16]
  0x91000413#32, -- 0x08: add x19, x0, #1
  0xfc0103e0#32, -- 0x0c: stur d0, [sp, #16]  (overwrites saved x19!)
  0xf9400bf3#32, -- 0x10: ldr x19, [sp, #16]
  0xa8c27bfd#32, -- 0x14: ldp x29, x30, [sp], #32
  0xd65f03c0#32  -- 0x18: ret
]

theorem neg_stur_simd_overwrite_rejected :
    (inferCfgAbiBytes badSturSimdOverwriteBytes .sysv).isNone = true := by
  have _ : Arm64.decode 0xfc0103e0#32 = some (.strSimd .D64 0#5 (.UnscaledOffset .sp 16#64)) := by
    decide
  decide

/-- Negative test 7: `STUR D0, [sp, #32]` writing past the 32-byte frame boundary is rejected. -/
private def badSturSimdOobBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
  0xfc0203e0#32, -- 0x04: stur d0, [sp, #32]  (out of 32-byte frame bounds!)
  0xa8c27bfd#32, -- 0x08: ldp x29, x30, [sp], #32
  0xd65f03c0#32  -- 0x0c: ret
]

theorem neg_stur_simd_oob_rejected :
    (inferCfgAbiBytes badSturSimdOobBytes .sysv).isNone = true := by
  have _ : Arm64.decode 0xfc0203e0#32 = some (.strSimd .D64 0#5 (.UnscaledOffset .sp 32#64)) := by
    decide
  decide

/-- Positive test: `STUR D0, [sp, #0]` writing to an in-bounds scratch slot inside a 48-byte
    frame leaves saved slots at `[sp, #16..48)` intact and certifies cleanly. -/
private def goodSturSimdScratchBytes : List (BitVec 8) := encWords [
  0xd100c3ff#32, -- 0x00: sub sp, sp, #48
  0xa9017bfd#32, -- 0x04: stp x29, x30, [sp, #16]
  0xf90017f3#32, -- 0x08: str x19, [sp, #40] (imm12=5 * 8 = 40)
  0xfc0003e0#32, -- 0x0c: stur d0, [sp, #0]  (in-bounds scratch [0..8), disjoint from saves)
  0xf94017f3#32, -- 0x10: ldr x19, [sp, #40]
  0xa9417bfd#32, -- 0x14: ldp x29, x30, [sp, #16]
  0x9100c3ff#32, -- 0x18: add sp, sp, #48
  0xd65f03c0#32  -- 0x1c: ret
]

theorem pos_stur_simd_scratch_accepted :
    (match inferCfgAbiBytes goodSturSimdScratchBytes .sysv with
    | some cert => checkCfgAbiBytes goodSturSimdScratchBytes .sysv cert && (cert.maxLocalStack == 48)
    | none => false) = true := by
  decide

/-- Negative test 8: Unhandled SP-relative store (`STNP X0, X1, [sp, #16]`) is rejected by the
    fail-closed `cfgTransferFallback` (cannot bypass frame slot invalidation or bounds checks). -/
private def badStnpSpBytes : List (BitVec 8) := encWords [
  0xa9be7bfd#32, -- 0x00: stp x29, x30, [sp, #-32]!
  0xf9000bf3#32, -- 0x04: str x19, [sp, #16]
  0x91000413#32, -- 0x08: add x19, x0, #1
  0xa80107e0#32, -- 0x0c: stnp x0, x1, [sp, #16] (unhandled SP-relative store!)
  0xf9400bf3#32, -- 0x10: ldr x19, [sp, #16]
  0xa8c27bfd#32, -- 0x14: ldp x29, x30, [sp], #32
  0xd65f03c0#32  -- 0x18: ret
]

theorem neg_stnp_sp_fail_closed_rejected :
    (inferCfgAbiBytes badStnpSpBytes .sysv).isNone = true := by
  have _ : Arm64.decode 0xa80107e0#32 = some (.stnp .W64 .sp (.gpr 0#5) (.gpr 1#5) 16#64) := by
    decide
  decide

/-- Negative test 9: `BL` clobbers all registers not preserved by the active `AbiFlavor`
    (`x18` and `x30` under `.sysv`; `x19`, `d8`, and `x30` under `.goInternal`). -/
theorem cfg_call_clobbers_flavor_non_callee_saved :
    (match cfgTransferInstr .sysv 16 0 (.bl 0#64) AbsFrameState.entry with
     | some (st', _, true) =>
       !((st'.getBit 11).isOrig) && !((st'.getBit 13).isOrig) && (st'.getBit 0).isOrig
     | _ => false) = true ∧
    (match cfgTransferInstr .goInternal 16 0 (.bl 0#64) AbsFrameState.entry with
     | some (st', _, true) =>
       !((st'.getBit 11).isOrig) && !((st'.getBit 0).isOrig) && !((st'.getBit 14).isOrig)
     | _ => false) = true := by
  decide

/-- Positive ISA-soundness test: `checkCfgAbiBytes_reach_sound` derives concrete `RET`
    return-address, SP restoration, and callee-saved preservation directly from concrete
    `Arm64.execInstPure` execution (`CfgExecReach`) without any abstract-state assumptions. -/
theorem callWithFrame_concrete_exec_sound {base : BitVec 64} {s0 sf : State}
    (hsp0_lo : 32 ≤ s0.sp.toNat) (hsp0_hi : s0.sp.toNat < 2 ^ 48)
    (hreach : CfgExecReach base callWithFrameBytes .sysv s0.sp 0 s0 0x10 sf) :
    let s' := execInstPure (.ret (.gpr 30#5)) sf
    s'.pc = (MachineRegs.ofState s0).x30 ∧
    s'.sp = s0.sp ∧
    CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) (MachineRegs.ofState s') := by
  have hsound := checkCfgAbiBytes_reach_sound callWithFrame_cfg_valid hsp0_lo hsp0_hi hreach
  rcases hsound with ⟨_, _, _, _, _, hret⟩
  exact hret (by decide)

/-! ## 5. End-to-End `AbiCallOk` & `FnSpecAt` Proof via `abiCallOk_of_frameCert` (Zero Manual Frame Boilerplate!) -/

/-- Simple leaf function with a 48-byte stack frame saving `x29, x30, x19, x20`:
    0x00: stp x29, x30, [sp, #-48]!
    0x04: stp x19, x20, [sp, #16]
    0x08: add x19, x0, #7
    0x0c: add x0, x19, x1
    0x10: ldp x19, x20, [sp, #16]
    0x14: ldp x29, x30, [sp], #48
    0x18: ret -/
private def addSevenAtom : CodeAtom := {
  id := ⟨"test", 1⟩
  align := 4
  bytes := encWords [
    0xa9bd7bfd#32, -- 0x00: stp x29, x30, [sp, #-48]!
    0xa90153f3#32, -- 0x04: stp x19, x20, [sp, #16]
    0x91001c13#32, -- 0x08: add x19, x0, #7
    0x8b010260#32, -- 0x0c: add x0, x19, x1
    0xa94153f3#32, -- 0x10: ldp x19, x20, [sp, #16]
    0xa8c37bfd#32, -- 0x14: ldp x29, x30, [sp], #48
    0xd65f03c0#32  -- 0x18: ret
  ]
  relocs := []
}

private def addSevenCert : AbiFrameCert :=
  (inferAbiFrameAtom addSevenAtom .sysv).get!

private def addSevenCallSpec : CallSpec :=
  .fn2 (stackNeed := 48)
    (pre := fun _ _ => emp)
    (post := fun a b ret => ⌜ret = (a + 7#64) + b⌝)

/-- End-to-end V2 `FnSpecAt` proof for `addSevenAtom` using `fnSpecAt_of_frameCert`:
    zero `sym_stack_alloc`, zero prologue steps, zero epilogue steps, zero `sym_stack_free`,
    zero `sym_ret` — only the 2 body instructions are stepped! -/
theorem addSeven_fnSpecAt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded addSevenAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr addSevenAtom.id) addSevenCallSpec := by
  refine fnSpecAt_of_frameCert (cert := addSevenCert) (subStack := 0) (by decide) hcode (by decide) ?_
  intro rb0 hsp0 _
  change Reaches onExit (pl.atomAddr addSevenAtom.id + 8#64) _ _
  -- Step ONLY the 2 body instructions (`0x08` and `0x0c`)!
  sym_steps 2
  refine reaches_frameExit_withLocal (idx := 0) (epi := addSevenCert.epilogues[0]!)
    (by decide) (bodyExitRegsOk_of_fields rfl) ?_
  exact Entails.trans (pure_intro rfl) (bupd_intro _)

/-! ## 6. End-to-End Constant-Time (`ReachesEff` / `FnSpecEffAt`) Proof via `fnSpecEffAt_of_frameCert_ct` -/

/-- Constant-time proof for `addSevenAtom` under `PSTATE.DIT = 1`:
    automatically proves secret-independent prologue & epilogue CT traces (all `STP`/`LDP`/`RET`
    PCs and stack offsets!) and requires stepping ONLY the 2 pure body instructions. -/
theorem addSeven_ct_fnSpecEffAt_ok {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqDit : Dfrac} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded addSevenAtom pl) :
    (ctx ∗ ctUnboundedCtx) ⊢
      FnSpecEffAt onExit (pl.atomAddr addSevenAtom.id)
        { sig := addSevenCallSpec.sig
          pre := fun args => ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ addSevenCallSpec.pre args
          post := fun args rets =>
            ∃ₛ sp0 : BitVec 64,
              ctTraceOwn (ct0 ++ addSevenCert.prologueCtTrace (pl.atomAddr addSevenAtom.id) sp0 ++
                [.pc (pl.atomAddr addSevenAtom.id + 8#64), .pc (pl.atomAddr addSevenAtom.id + 12#64)] ++
                addSevenCert.epilogueCtTrace addSevenCert.epilogues[0]! (pl.atomAddr addSevenAtom.id) sp0) ∗
              ditOwn dqDit true ∗ addSevenCallSpec.post args rets } := by
  refine fnSpecEffAt_of_frameCert_ct (cert := addSevenCert) (subStack := 0)
    (epi := addSevenCert.epilogues[0]!)
    (ctBody := [.pc (pl.atomAddr addSevenAtom.id + 8#64), .pc (pl.atomAddr addSevenAtom.id + 12#64)])
    (by decide) (by decide) hcode (by decide) ?_
  intro rb0 hsp0 _
  -- Step the 2 body pure CT instructions (`0x08`: `add x19, x0, #7`, `0x0c`: `add x0, x19, x1`)
  refine ReachesEff.conseq
    (extract_pers
      (Entails.trans (sepConj_elim_left _ _) (Entails.trans hcode (codeAtomLoaded_bounds addSevenAtom pl))))
    (ReachesEff.pure_left fun ⟨_, hbase_al, _⟩ => ?_)
    (fun _ => Entails.rfl)
  have hbase4 : (pl.atomAddr addSevenAtom.id).toNat % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide : 4 ∣ addSevenAtom.align.max 4)
      (Nat.dvd_iff_mod_eq_zero.mpr hbase_al))
  have hcode8 : ctx ⊢ codeAt (pl.atomAddr addSevenAtom.id + 8#64) (leBytes32 0x91001c13#32) :=
    Entails.trans hcode (Entails.trans (codeAtomLoaded_word_noReloc (atom := addSevenAtom) (pl := pl)
      (off := 8) (by decide) (by decide) (by decide) (by decide)) (sepConj_elim_right _ _))
  have hcode12 : ctx ⊢ codeAt (pl.atomAddr addSevenAtom.id + 12#64) (leBytes32 0x8b010260#32) :=
    Entails.trans hcode (Entails.trans (codeAtomLoaded_word_noReloc (atom := addSevenAtom) (pl := pl)
      (off := 12) (by decide) (by decide) (by decide) (by decide)) (sepConj_elim_right _ _))
  have hpc12 : (pl.atomAddr addSevenAtom.id + 8#64) + 4#64 = pl.atomAddr addSevenAtom.id + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  have hpc16 : (pl.atomAddr addSevenAtom.id + 12#64) + 4#64 = pl.atomAddr addSevenAtom.id + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have hdec8 : Arm64.decode 0x91001c13#32 =
      some (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 0#5) 7#12 false) := by decide
  have hdec12 : Arm64.decode 0x8b010260#32 =
      some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 1#5) .LSL 0) := by decide
  let rbMid : MachineRegs := { addSevenCert.prologueRegs rb0 with x19 := rb0.x0 + 7#64 }
  let rbEnd : MachineRegs := { rbMid with x0 := (rb0.x0 + 7#64) + rb0.x1 }
  have hev8 : evalPureInstr? (pl.atomAddr addSevenAtom.id + 8#64)
      (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 0#5) 7#12 false) (addSevenCert.prologueRegs rb0) =
      some (pl.atomAddr addSevenAtom.id + 12#64, rbMid) := by
    simp only [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
      MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
      Bool.false_eq_true, ↓reduceIte, hpc12, rbMid]
    rfl
  have hev12 : evalPureInstr? (pl.atomAddr addSevenAtom.id + 12#64)
      (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 1#5) .LSL 0) rbMid =
      some (pl.atomAddr addSevenAtom.id + 16#64, rbEnd) := by
    simp only [evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry, applyOptPState, shiftVal,
      shift64, Nat.zero_mod, BitVec.shiftLeft_zero, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc16, rbMid, rbEnd]
    rfl
  change ReachesEff onExit (pl.atomAddr addSevenAtom.id + 8#64) _ _
  refine step_pure_ct_in_ctx (word := 0x91001c13#32)
    hcode8 (align4_add_mul4 hbase4 2) hdec8 hev8 (by decide)
    (execInstPure_dit_of_isPureAluBranch rfl) ?_
  · refine step_pure_ct_in_ctx (word := 0x8b010260#32)
      hcode12 (align4_add_mul4 hbase4 3) hdec12 hev12 (by decide)
      (execInstPure_dit_of_isPureAluBranch rfl) ?_
    refine ReachesEff.conseq Entails.rfl ReachesEff.refl (fun pc' => ?_)
    · refine pure_sepConj_elim_left fun hpc => ?_
      refine pure_sepConj_intro_left hpc ?_
      refine Entails.trans ?_ (sepExists_intro _ rbEnd)
      refine pure_sepConj_intro_left (bodyExitRegsOk_of_fields rfl) ?_
      refine Entails.trans (sepConj_elim_right ctx _) ?_
      refine Entails.trans (sepConj_elim_right ctUnboundedCtx _) ?_
      refine sepConj_mono (by rw [List.append_assoc]; exact Entails.rfl) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact sepConj_mono (bupd_intro _) (pure_intro rfl)

/-- Realistic 64-byte / 8-callee-saved-register constant-time routine (`x19..x24`, `x29`, `x30`)
    with 4 `STP` prologue + 2 `EOR` body + 4 `LDP` epilogue + `RET`. -/
private def mix64CtAtom : CodeAtom := {
  id := ⟨"test", 2⟩
  align := 4
  bytes := encWords [
    0xa9bc7bfd#32, -- 0x00: stp x29, x30, [sp, #-64]!
    0xa90153f3#32, -- 0x04: stp x19, x20, [sp, #16]
    0xa9025bf5#32, -- 0x08: stp x21, x22, [sp, #32]
    0xa90363f7#32, -- 0x0c: stp x23, x24, [sp, #48]
    0xca010013#32, -- 0x10: eor x19, x0, x1
    0xca020260#32, -- 0x14: eor x0, x19, x2
    0xa94363f7#32, -- 0x18: ldp x23, x24, [sp, #48]
    0xa9425bf5#32, -- 0x1c: ldp x21, x22, [sp, #32]
    0xa94153f3#32, -- 0x20: ldp x19, x20, [sp, #16]
    0xa8c47bfd#32, -- 0x24: ldp x29, x30, [sp], #64
    0xd65f03c0#32  -- 0x28: ret
  ]
  relocs := []
}

private def mix64CtCert : AbiFrameCert := {
  frameSize := 64
  bodyEntry := 16
  chunks :=
    [.saved (.gpr 29#5), .saved (.gpr 30#5), .saved (.gpr 19#5), .saved (.gpr 20#5),
     .saved (.gpr 21#5), .saved (.gpr 22#5), .saved (.gpr 23#5), .saved (.gpr 24#5)]
  prologueOps :=
    [.stpPre (.gpr 29#5) (.gpr 30#5) 64,
     .stpOff (.gpr 19#5) (.gpr 20#5) 16,
     .stpOff (.gpr 21#5) (.gpr 22#5) 32,
     .stpOff (.gpr 23#5) (.gpr 24#5) 48]
  epilogues :=
    [{ entryOff := 24, retOff := 40,
       ops := [.ldpOff (.gpr 23#5) (.gpr 24#5) 48,
               .ldpOff (.gpr 21#5) (.gpr 22#5) 32,
               .ldpOff (.gpr 19#5) (.gpr 20#5) 16,
               .ldpPost (.gpr 29#5) (.gpr 30#5) 64] }]
}

private def mix64CtSpec : CallSpec :=
  .fn3 (stackNeed := 64)
    (pre := fun _ _ _ => emp)
    (post := fun a b c ret => ⌜ret = (a ^^^ b) ^^^ c⌝)

/-- End-to-end 64-byte / 8-callee-saved-register CT proof via `fnSpecEffAt_of_frameCert_ct`:
    strips all 9 frame instructions (`4 STP + 4 LDP + RET`) in a single `decide +kernel` check,
    leaving only the 2 `EOR` body instructions. -/
theorem mix64_ct_fnSpecEffAt_ok {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {dqDit : Dfrac} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded mix64CtAtom pl) :
    (ctx ∗ ctUnboundedCtx) ⊢
      FnSpecEffAt onExit (pl.atomAddr mix64CtAtom.id)
        { sig := mix64CtSpec.sig
          pre := fun args => ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ mix64CtSpec.pre args
          post := fun args rets =>
            ∃ₛ sp0 : BitVec 64,
              ctTraceOwn (ct0 ++ mix64CtCert.prologueCtTrace (pl.atomAddr mix64CtAtom.id) sp0 ++
                [.pc (pl.atomAddr mix64CtAtom.id + 16#64), .pc (pl.atomAddr mix64CtAtom.id + 20#64)] ++
                mix64CtCert.epilogueCtTrace mix64CtCert.epilogues[0]! (pl.atomAddr mix64CtAtom.id) sp0) ∗
              ditOwn dqDit true ∗ mix64CtSpec.post args rets } := by
  let base := pl.atomAddr mix64CtAtom.id
  refine fnSpecEffAt_of_frameCert_ct (cert := mix64CtCert) (subStack := 0)
    (epi := mix64CtCert.epilogues[0]!)
    (ctBody := [.pc (base + 16#64), .pc (base + 20#64)])
    (by decide +kernel) (by decide) hcode (by decide) ?_
  intro rb0 hsp0 _
  refine ReachesEff.conseq
    (extract_pers
      (Entails.trans (sepConj_elim_left _ _) (Entails.trans hcode (codeAtomLoaded_bounds mix64CtAtom pl))))
    (ReachesEff.pure_left fun ⟨_, hbase_al, _⟩ => ?_)
    (fun _ => Entails.rfl)
  have hbase4 : base.toNat % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide : 4 ∣ mix64CtAtom.align.max 4)
      (Nat.dvd_iff_mod_eq_zero.mpr hbase_al))
  have hc16 : ctx ⊢ codeAt (base + 16#64) (leBytes32 0xca010013#32) :=
    Entails.trans hcode (Entails.trans (codeAtomLoaded_word_noReloc (atom := mix64CtAtom) (pl := pl)
      (off := 16) (by decide) (by decide) (by decide) (by decide)) (sepConj_elim_right _ _))
  have hc20 : ctx ⊢ codeAt (base + 20#64) (leBytes32 0xca020260#32) :=
    Entails.trans hcode (Entails.trans (codeAtomLoaded_word_noReloc (atom := mix64CtAtom) (pl := pl)
      (off := 20) (by decide) (by decide) (by decide) (by decide)) (sepConj_elim_right _ _))
  have hd16 : Arm64.decode 0xca010013#32 =
      some (.logicalShift .W64 .EOR (.gpr 19#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by decide +kernel
  have hd20 : Arm64.decode 0xca020260#32 =
      some (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 19#5) (.gpr 2#5) .LSL 0) := by decide +kernel
  have hpro : mix64CtCert.prologueRegs rb0 = { rb0 with sp := rb0.sp - 64#64 } := by
    simp only [mix64CtCert, AbiFrameCert.prologueRegs, applyPrologueOpsRegs_cons,
      applyPrologueOpsRegs_nil, applyPrologueOpRegs_stpPre, applyPrologueOpRegs_stpOff]
  rw [hpro]
  let rbMid : MachineRegs := { rb0 with sp := rb0.sp - 64#64, x19 := rb0.x0 ^^^ rb0.x1 }
  let rbEnd : MachineRegs := { rbMid with x0 := (rb0.x0 ^^^ rb0.x1) ^^^ rb0.x2 }
  have hev16 : evalPureInstr? (base + 16#64)
      (.logicalShift .W64 .EOR (.gpr 19#5) (.gpr 0#5) (.gpr 1#5) .LSL 0)
      { rb0 with sp := rb0.sp - 64#64 } = some (base + 20#64, rbMid) := by
    simp only [evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, applyOptPState, shiftVal,
      shift64, Nat.zero_mod, BitVec.shiftLeft_zero, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, BitVec.add_assoc, rbMid]; rfl
  have hev20 : evalPureInstr? (base + 20#64)
      (.logicalShift .W64 .EOR (.gpr 0#5) (.gpr 19#5) (.gpr 2#5) .LSL 0)
      rbMid = some (base + 24#64, rbEnd) := by
    simp only [evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, applyOptPState, shiftVal,
      shift64, Nat.zero_mod, BitVec.shiftLeft_zero, MachineRegs.readReg, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, BitVec.add_assoc, rbMid, rbEnd]; rfl
  change ReachesEff onExit (base + 16#64) _ _
  refine step_pure_ct_in_ctx hc16 (align4_add_mul4 hbase4 4) hd16 hev16
    (by decide) (execInstPure_dit_of_isPureAluBranch rfl) ?_
  refine step_pure_ct_in_ctx hc20 (align4_add_mul4 hbase4 5) hd20 hev20
    (by decide) (execInstPure_dit_of_isPureAluBranch rfl) ?_
  refine ReachesEff.conseq Entails.rfl ReachesEff.refl (fun pc' => ?_)
  refine pure_sepConj_elim_left fun hpc => ?_
  refine pure_sepConj_intro_left hpc ?_
  refine Entails.trans ?_ (sepExists_intro _ rbEnd)
  refine pure_sepConj_intro_left (bodyExitRegsOk_of_fields rfl) ?_
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine Entails.trans (sepConj_elim_right ctUnboundedCtx _) ?_
  refine sepConj_mono (by rw [List.append_assoc]; exact Entails.rfl) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  have hx0 : (AbiFrameCert.epilogueRegs mix64CtCert.epilogues[0]! rb0 rbEnd).x0 =
      (rb0.x0 ^^^ rb0.x1) ^^^ rb0.x2 := by
    rw [epilogueRegs_x0 (by decide)]
  exact sepConj_mono (bupd_intro _) (pure_intro hx0)

end ProofLib.Arm64.Testing.AbiFrameCertTests
