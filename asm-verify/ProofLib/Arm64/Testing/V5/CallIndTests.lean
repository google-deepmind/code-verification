/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V5 Indirect Call (`Op.callInd` / `Term.tailCallInd`) Regression Tests

Covers:
1. `checkArm64Atom` acceptance of `BLR` with AAPCS64 `sret` (`Arm64Loc.x8`) in `CallConv.argLocs`
   and `Op.callInd` arguments.
2. Structural `ElimBupd` instances (`ipm update`) on `wpOps (.callInd ...)` and
   `wpTerm (.tailCallInd ...)` under `progArch`, `progArchN`, and raw `arm64V4Arch`.
3. `prog_ind_call!` / `prog_ind_call` ergonomics:
   - auto-resolving `Arm64EnvCtx.withCallInd` chains (peeling `withCall` layers & wrapper `def`s),
   - explicit `hInd` hypotheses (`=> _`, `=> r0`, `=> (r0, r1)`, `prog_ind_call hInd with F`),
   - `sret` (`x8`) indirect calls with automatic `ptsTo → |==> ptsToUninit` (`bupd`) handling,
   - persistent `.rodata` framing across consecutive indirect calls,
   - indirect tail calls (`Term.tailCallInd`).
4. `#guard_msgs` negative tests for `prog_ind_call!`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.CallIndTests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

private abbrev effOnExit (onExit : ProcessOutcome → Prop) :
    ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop :=
  fun o _ => onExit o

private def baseEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => 0x2000#64)
    (arm64CallConvTableOf
      [(0, aapcs64CallConv 2 1 0 0 false),
       (1, aapcs64Sret 1),
       (2, aapcs64CallConv 1 2 0 0 false),
       (3, aapcs64CallConv 0 0 0 0 false)])

/-! ## 1. `checkArm64Atom` Accepts `BLR` with `Arm64Loc.x8` (`sret`) -/

private def leBytes32 (w : UInt32) : List (BitVec 8) :=
  [ BitVec.ofNat 8 (w &&& 0xff).toNat,
    BitVec.ofNat 8 ((w >>> 8) &&& 0xff).toNat,
    BitVec.ofNat 8 ((w >>> 16) &&& 0xff).toNat,
    BitVec.ofNat 8 ((w >>> 24) &&& 0xff).toNat ]

-- Machine code:
--   0x00: sub sp, sp, #32          (0xd100_83ff)
--   0x04: stp x29, x30, [sp, #16]  (0xa901_7bfd)
--   0x08: add x8, sp, #0           (0x9100_03e8)
--   0x0c: blr x1                   (0xd63f_0020)  -- args: [x0, x8], rets: []
--   0x10: ldr x0, [sp, #0]         (0xf940_03e0)
--   0x14: ldp x29, x30, [sp, #16]  (0xa941_7bfd)
--   0x18: add sp, sp, #32          (0x9100_83ff)
--   0x1c: ret                      (0xd65f_03c0)
private def blrSretAtom : AtomSep.ObjLink.CodeAtom :=
  { id := ⟨".text.blr_sret_test", 0⟩
    debugName := ".text.blr_sret_test"
    align := 4
    bytes :=
      ([ 0xd100_83ff, 0xa901_7bfd, 0x9100_03e8, 0xd63f_0020,
         0xf940_03e0, 0xa941_7bfd, 0x9100_83ff, 0xd65f_03c0 ] : List UInt32).flatMap leBytes32
    relocs := [] }

private def blrSretEntryCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0, Arm64Loc.x1]
    retLocs := [Arm64Loc.x0]
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64, .int .w64]
    retTys := [.int .w64]
    stackAlign := 16
    callerReturnSlot := false }

private def blrSretCalleeCc : CallConv Arm64Loc :=
  { argLocs := [Arm64Loc.x0, Arm64Loc.x8]
    retLocs := []
    preservedLocs := Arm64Loc.aapcs64Preserved
    argTys := [.int .w64, .int .w64]
    retTys := []
    stackAlign := 16
    callerReturnSlot := false }

private def blrSretCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, blrSretEntryCc), (1, blrSretCalleeCc)]

private def blrSretHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.localAlloca 0 16, .saved, .saved]
    spills := []
    callees := []
    indCalls :=
      [ { offset := 0x0c, ccId := 1, flavor := .sysv, isTail := false } ]
    blocks :=
      [ { off := 0x00
          insnsLen := 8
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq blrSretEntryCc.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp blrSretEntryCc
          retState := .inReg
          freeSlots := [-16, -8] } ] }

private def blrSretFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [ { size := 16, align := 8 } ]
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.allocaAddr 0 0) [],
              .callInd 1 1 [2, 0],
              .pure (.allocaAddr 0 0) [],
              .load .w64 0 ]
          term := .ret [0] } ] }

/-- Kernel-checked Cert 1 acceptance of `BLR` with `Arm64Loc.x8` (`sret`) in `ccTable` and `Op.callInd`. -/
private theorem test1_checkArm64Atom_blr_sret_ok :
    checkArm64Atom blrSretAtom blrSretCcTable blrSretHints blrSretFn = true := by
  decide +kernel

/-! ## 2. `ElimBupd` on `wpOps (.callInd ...)` and `wpTerm (.tailCallInd ...)` -/

/-- `ipm update` eliminates `|==>` directly against `wpOps (.callInd ...)` under `progArch`. -/
private theorem test2_elimBupd_wpOps_callInd_progArch
    (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (tgt : BitVec 64) (arg : BitVec 64) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hLen : bs.length = 8) (spec : V4CallSpec SepProp)
    (hInd : ext.callsInd tgt 1 spec)
    (hSpec : spec = mkV4SretSpec 1 1
      (fun sret xs => match xs with | [a] => ⌜a = arg⌝ ∗ ptsToUninit sret 8 | _ => ⌜False⌝)
      (fun sret _ => ptsTo sret .full bs)) :
    (ptsTo addr .full bs) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.callInd 2 1 [1, 0]]
        [.int .w64 addr, .int .w64 arg, .int .w64 tgt]
        (fun _ => ptsTo addr .full bs) := by
  subst hSpec
  ipm enter as [hMem]
  ipm update [hUninit] consuming hMem by (hLen ▸ AtomSep.ptsTo_uninit_of_full addr bs)
  ipm exit
  prog_ind_call! hInd => _
  dsimp only [wpOps]
  ipm enter as [hOut, _]
  ipm frame!

/-- `ipm update` eliminates `|==>` directly against `wpOps (.callInd ...)` under raw `arm64V4Arch`. -/
private theorem test2b_elimBupd_wpOps_callInd_rawArch
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (tgt a : BitVec 64) (Q : SepProp) (spec : V4CallSpec SepProp)
    (hInd : ext.callsInd tgt 1 spec)
    (hSpec : spec = mkV4GprSpec 1 1 1 (fun _ => Q) (fun _ _ => Q)) :
    (|==> Q) ⊢
      wpOps arm64V4Arch .erased ext cfg ab (effOnExit onExit)
        [Op.callInd 1 1 [0]]
        [.int .w64 a, .int .w64 tgt]
        (fun _ => Q) := by
  subst hSpec
  ipm enter as [hQ]
  ipm update [hQ'] from hyp hQ
  ipm exit
  prog_ind_call! hInd => _r0
  dsimp only [wpOps]
  ipm enter as [hOut, _]
  ipm frame!

/-- `ipm update` eliminates `|==>` directly against `wpTerm (.tailCallInd ...)` under `progArch`. -/
private theorem test2c_elimBupd_wpTerm_tailCallInd_progArch
    (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp)
    (tgt a : BitVec 64) (Q : SepProp) (spec : V4CallSpec SepProp)
    (hInd : ext.callsInd tgt 1 spec)
    (hSpec : spec = mkV4GprSpec 1 1 1
      (fun _ => Q)
      (fun _ rs => match rs with | [r0] => ⌜r0 = a⌝ ∗ Q | _ => ⌜False⌝)) :
    (|==> Q) ⊢
      wpTerm (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext blkId
        jump post (fun rets => match rets with | [.int .w64 r0] => ⌜r0 = a⌝ ∗ Q | _ => ⌜False⌝)
        (.tailCallInd 1 1 [0])
        [.int .w64 a, .int .w64 tgt] := by
  subst hSpec
  ipm enter as [hQ]
  ipm update [hQ'] from hyp hQ
  ipm exit
  prog_ind_call! hInd => r0
  ipm enter as [[pure hEq, hOut], _]
  ipm goal split
  · ipm goal pure; exact hEq
  · ipm frame!

/-! ## 3. `prog_ind_call!` Auto-Resolution (`withCallInd` + `withCall`), Persistent Framing, `sret`, & `bupd` -/

private def specIndSret (roAddr : BitVec 64) (roBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4SretSpec 1 1
    (fun sret xs => match xs with
      | [a] => ⌜a ≠ 0#64⌝ ∗ ptsTo roAddr .discarded roBytes ∗ ptsToUninit sret 8
      | _ => ⌜False⌝)
    (fun sret xs => match xs with
      | [a] => ptsTo sret .full (AsmCore.leBytes64 a)
      | _ => ⌜False⌝)

private def specIndRet2 (roAddr : BitVec 64) (roBytes : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 2
    (fun xs => match xs with
      | [a] => ptsTo roAddr .discarded roBytes ∗ ⌜a ≠ 0#64⌝
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [a], [r0, r1] => ⌜r0 = a ∧ r1 = a + 1#64⌝
      | _, _ => ⌜False⌝)

private def specDummyDirect : V4CallSpec SepProp :=
  mkV4GprSpec 3 0 0 (fun _ => emp) (fun _ _ => emp)

private def mixedIndEnv (fnSret fnRet2 roAddr : BitVec 64) (roBytes : List (BitVec 8)) :
    Arm64EnvCtx :=
  (((baseEnv
    |>.withCallInd fnSret 1 (specIndSret roAddr roBytes))
    |>.withCall 99 3 specDummyDirect)
    |>.withCallInd fnRet2 2 (specIndRet2 roAddr roBytes))

/-- `prog_ind_call!` auto-resolves `withCallInd` chains through user wrapper `def`s and interleaved
    `withCall` layers, preserves persistent `.rodata` across consecutive calls, splits pure guards,
    and unpacks `=> _` and `=> (r0, r1)`. -/
private theorem test3_prog_ind_call_auto_withCallInd_sret_pers_ret2
    (onExit : ProcessOutcome → Prop) (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (fnSret fnRet2 roAddr sretBuf x : BitVec 64)
    (roBytes initBytes : List (BitVec 8)) (hx : x ≠ 0#64) (hInitLen : initBytes.length = 8) :
    let ext := mixedIndEnv fnSret fnRet2 roAddr roBytes
    (ptsTo roAddr .discarded roBytes ∗ ptsTo sretBuf .full initBytes) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [ Op.callInd 3 1 [1, 0],
          Op.callInd 2 2 [1] ]
        [.int .w64 sretBuf, .int .w64 x, .int .w64 fnRet2, .int .w64 fnSret]
        (fun env' =>
          ⌜envGet env' 1 = .int .w64 x ∧ envGet env' 0 = .int .w64 (x + 1#64)⌝ ∗
          ptsTo sretBuf .full (AsmCore.leBytes64 x) ∗
          ptsTo roAddr .discarded roBytes) := by
  intro ext
  ipm enter as [hRo, hBuf]
  ipm update [hBufU] consuming hBuf by (hInitLen ▸ AtomSep.ptsTo_uninit_of_full sretBuf initBytes)
  ipm exit
  prog_ind_call! => _
  prog_ind_call! => (r0, r1)
  ipm enter as [pure hEq, [hSret, hRo]]
  rcases hEq with ⟨rfl, rfl⟩
  ipm goal split
  · ipm goal pure; exact ⟨rfl, rfl⟩
  · ipm frame!

/-- Direct `bupd` auto-framing inside `prog_ind_call!`: `ptsTo sretBuf .full (AsmCore.leBytes64 old)`
    automatically reclaims to `ptsToUninit sretBuf 8` with zero manual `ipm update`! -/
private theorem test3b_prog_ind_call_auto_bupd_sret_no_ipm
    (onExit : ProcessOutcome → Prop) (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (fnSret fnRet2 roAddr sretBuf x old : BitVec 64)
    (roBytes : List (BitVec 8)) (hx : x ≠ 0#64) :
    let ext := mixedIndEnv fnSret fnRet2 roAddr roBytes
    (ptsTo roAddr .discarded roBytes ∗ ptsTo sretBuf .full (AsmCore.leBytes64 old)) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.callInd 2 1 [1, 0]]
        [.int .w64 sretBuf, .int .w64 x, .int .w64 fnSret]
        (fun _ => ptsTo sretBuf .full (AsmCore.leBytes64 x) ∗ ptsTo roAddr .discarded roBytes) := by
  intro ext
  prog_ind_call! => _
  dsimp only [wpOps]
  ipm enter as [hSret, hRo]
  ipm frame!

/-- Explicit frame form `prog_ind_call hInd with F` works cleanly. -/
private theorem test3c_prog_ind_call_explicit_frame
    (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (tgt a : BitVec 64) (A B : SepProp) (spec : V4CallSpec SepProp)
    (hInd : ext.callsInd tgt 1 spec)
    (hSpec : spec = mkV4GprSpec 1 1 1 (fun _ => A) (fun _ _ => A)) :
    (B ∗ A) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.callInd 1 1 [0]]
        [.int .w64 a, .int .w64 tgt]
        (fun _ => A ∗ B) := by
  subst hSpec
  prog_ind_call hInd with B
  · dsimp only [mkV4GprSpec, matchGprList]; exact Entails.of_eq (by sep_perm)
  · intro rets
    cases rets with
    | nil => exact AtomSep.pure_sepConj_elim_left False.elim
    | cons v tl =>
        cases v with
        | int w _ =>
            cases w <;> cases tl
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact AtomSep.pure_sepConj_elim_left False.elim
            · exact Entails.refl _
            · exact AtomSep.pure_sepConj_elim_left False.elim
        | v128 _ => exact AtomSep.pure_sepConj_elim_left False.elim
        | bool _ => exact AtomSep.pure_sepConj_elim_left False.elim

/-! ## 4. `#guard_msgs` Negative Tests -/

/-- error: prog_ind_call!: goal must be an entailment `P ⊢ Q` -/
#guard_msgs in
private theorem test4a_guard_non_entails : True := by
  prog_ind_call!

/-- error: prog_ind_call!: head op is not `Op.callInd` -/
#guard_msgs in
private theorem test4b_guard_wrong_op
    (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.call 0 0 []] [] (fun _ => emp) := by
  prog_ind_call!

/-- error: prog_ind_call!: could not auto-resolve indirect callee `(tgt=4096#64, cc=1)` from `withCallInd` chain in `baseEnv`; pass `hInd` explicitly -/
#guard_msgs in
private theorem test4c_guard_missing_withCallInd
    (onExit : ProcessOutcome → Prop) (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P baseEnv cfg (effOnExit onExit)) .erased
        baseEnv cfg ab (effOnExit onExit)
        [Op.callInd 0 1 []] [.int .w64 0x1000#64] (fun _ => emp) := by
  prog_ind_call!

/-- Verify `prog_ind_call!` rejects a non-`hasCallInd` witness. -/
private theorem test4d_guard_bad_witness
    (onExit : ProcessOutcome → Prop) (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) :
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.callInd 0 1 []] [.int .w64 0x1000#64] (fun _ => emp) →
    emp ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg ab
        (effOnExit onExit)
        [Op.callInd 0 1 []] [.int .w64 0x1000#64] (fun _ => emp) := by
  intro h
  fail_if_success prog_ind_call! True.intro
  exact h

/-! ## 5. `prog_enter` on `L2.raiseFn` (`MidFn.fn` + `remapV4Fn id id` + `List.map`) & `prog_steps_block` + `Term.tailCallInd` -/

private def l1AddTailIndFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [2, 0] ]
          term := .tailCallInd 2 1 [0] } ] }

private def l2AddTailIndFn : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased l1AddTailIndFn ProofLib.V4.L2.L2Hints.default

private def mfAddTailInd : MidFn :=
  { fn := remapV4Fn id id l2AddTailIndFn, cc := 0 }

/-- `prog_enter` reduces `MidFn.fn` projections, `remapV4Fn id id`, and `List.map (Val.int .w64) [...]`
    so `matchRaiseFn?` fires linearly without `dsimp only [List.map]`, and `prog_steps_block` +
    `prog_ind_call!` step through straight-line ops and discharge `Term.tailCallInd` cleanly. -/
private theorem test5_prog_enter_l2_remap_listMap_and_steps_block_tailCallInd
    (onExit : ProcessOutcome → Prop) (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (a fnPtr : BitVec 64) (Q : SepProp) :
    let spec : V4CallSpec SepProp :=
      mkV4GprSpec 1 1 1 (fun _ => Q) (fun xs rs => match xs, rs with | [x], [r0] => ⌜r0 = x⌝ ∗ Q | _, _ => ⌜False⌝)
    let ext := baseEnv.withCallInd fnPtr 1 spec
    Q ⊢
      wpFnTerm (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg
        mfAddTailInd.fn ab
        (fun _ => ⌜False⌝)
        (fun rets => match rets with | [.int .w64 r0] => ⌜r0 = a + 1#64⌝ ∗ Q | _ => ⌜False⌝)
        (effOnExit onExit)
        ([a, fnPtr].map (Val.int .w64)) := by
  intro spec ext
  prog_enter
  prog_steps_block
  prog_ind_call! => r0
  ipm enter as [[pure hEq, hQ], _]
  ipm goal split
  · ipm goal pure; exact hEq
  · ipm frame!

/-- `prog_steps_block` directly from `wpFnTerm` also peels `MidFn.fn` + `remapV4Fn id id` +
    `List.map` and stops cleanly at `Term.tailCallInd` for `prog_ind_call!`. -/
private theorem test6_prog_steps_block_direct_tailCallInd
    (onExit : ProcessOutcome → Prop) (P : MidProg) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (a fnPtr : BitVec 64) (Q : SepProp) :
    let spec : V4CallSpec SepProp :=
      mkV4GprSpec 1 1 1 (fun _ => Q) (fun xs rs => match xs, rs with | [x], [r0] => ⌜r0 = x⌝ ∗ Q | _, _ => ⌜False⌝)
    let ext := baseEnv.withCallInd fnPtr 1 spec
    Q ⊢
      wpFnTerm (progArch arm64V4Arch .erased P ext cfg (effOnExit onExit)) .erased ext cfg
        (remapV4Fn id id l2AddTailIndFn) ab
        (fun _ => ⌜False⌝)
        (fun rets => match rets with | [.int .w64 r0] => ⌜r0 = a + 1#64⌝ ∗ Q | _ => ⌜False⌝)
        (effOnExit onExit)
        ([a, fnPtr].map (Val.int .w64)) := by
  intro spec ext
  prog_steps_block
  prog_ind_call! => r0
  ipm enter as [[pure hEq, hQ], _]
  ipm goal split
  · ipm goal pure; exact hEq
  · ipm frame!

end ProofLib.Arm64.Testing.V5.CallIndTests
