/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunInit1
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stage 5 — Last-Resort Kyber Seed Assembly (`Cli.MainRunKeygenPreludeSeed`)

Proves Stage 5 of the `Call::Keygen` prelude (`cliRunAtom + 0x14c8..+0x197c`, `C12b`):
`64 × Coins::next_u32` (advancing `CoinsState` from byte offset `132` to `388`) and stride-4 byte
scatter into `[spF + 0x1750 .. spF + 0x1790)` = `(stride4Bytes64 tape 132).toList`, setting
`x0 = spF + 0x1750` and `x8 = spF + 0x4d0` ready for `mlkem1024::kyber::generate_key_pair`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  Reaches ReachesAt CodeAtomLoaded regsOwn StackBelow
  ptsTo ptsToU8 ptsToU32 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro sepConj_assoc pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open CryptoVerification.SignalSession (stride4Bytes64)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  ptsToU32_pair_eq readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 uninitRepeat ptsToUninit_eq_repeat
  uninitBytes ptsToUninit_eq_uninitBytes ptsToU8List ptsToU8List_eq_ptsTo reaches_forget_u32_pair
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDrawU32 coinsDw coinsDw_truncate8 coinsTb reaches_coins_merge
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliRunAtom
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  liftRunSymOk reaches_enter_cliRunSub reaches_exit_cliRunSub
)

attribute [local simp]
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 coinsDw_truncate8

private abbrev dw := coinsDw
private abbrev tb := coinsTb

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

/-! ## 1. Carved Sub-Atoms for `cliRunAtom + 0x14c8..+0x197c` -/

private def cliRunSub14c8Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x14c8 0xc0
private def cliRunSub1588Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1588 0xc0
private def cliRunSub1648Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1648 0xc0
private def cliRunSub1708Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1708 0xbc
private def cliRunSub17c4Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x17c4 0xdc
private def cliRunSub18a0Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x18a0 0x6c
private def cliRunSub190cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x190c 0x70

private theorem cliRunSub14c8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub14c8Atom 0x14c8 = true := by rfl_kernel
private theorem cliRunSub1588Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1588Atom 0x1588 = true := by rfl_kernel
private theorem cliRunSub1648Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1648Atom 0x1648 = true := by rfl_kernel
private theorem cliRunSub1708Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1708Atom 0x1708 = true := by rfl_kernel
private theorem cliRunSub17c4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub17c4Atom 0x17c4 = true := by rfl_kernel
private theorem cliRunSub18a0Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub18a0Atom 0x18a0 = true := by rfl_kernel
private theorem cliRunSub190cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub190cAtom 0x190c = true := by rfl_kernel

/-! ## 2. Spill-Slot Predicates & 4×16 `Coins::next_u32` Draw Windows (`+0x14c8..+0x17c4`) -/

private def SeedSlots14c8 (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToU32 (spF + 0x128#64) .full (dw tape bOff 15) ∗ ptsToUninit (spF + 0x12c#64) 4 ∗
  ptsToU32 (spF + 0x130#64) .full (dw tape bOff 14) ∗ ptsToUninit (spF + 0x134#64) 4 ∗
  ptsToU32 (spF + 0x138#64) .full (dw tape bOff 13) ∗ ptsToUninit (spF + 0x13c#64) 4 ∗
  ptsToU32 (spF + 0x140#64) .full (dw tape bOff 12) ∗ ptsToUninit (spF + 0x144#64) 4 ∗
  ptsToU32 (spF + 0x148#64) .full (dw tape bOff 11) ∗ ptsToUninit (spF + 0x14c#64) 4 ∗
  ptsToU32 (spF + 0x150#64) .full (dw tape bOff 10) ∗ ptsToUninit (spF + 0x154#64) 4 ∗
  ptsToU32 (spF + 0x158#64) .full (dw tape bOff 9) ∗ ptsToUninit (spF + 0x15c#64) 8 ∗
  ptsToU32 (spF + 0x164#64) .full (dw tape bOff 8) ∗
  ptsToU32 (spF + 0x168#64) .full (dw tape bOff 7) ∗ ptsToUninit (spF + 0x16c#64) 4 ∗
  ptsToU32 (spF + 0x170#64) .full (dw tape bOff 6) ∗ ptsToUninit (spF + 0x174#64) 4 ∗
  ptsToU32 (spF + 0x178#64) .full (dw tape bOff 5) ∗ ptsToUninit (spF + 0x17c#64) 4 ∗
  ptsToU32 (spF + 0x180#64) .full (dw tape bOff 4) ∗ ptsToUninit (spF + 0x184#64) 4 ∗
  ptsToU32 (spF + 0x188#64) .full (dw tape bOff 3) ∗ ptsToUninit (spF + 0x18c#64) 4 ∗
  ptsToU32 (spF + 0x190#64) .full (dw tape bOff 2) ∗ ptsToUninit (spF + 0x194#64) 4 ∗
  ptsToU32 (spF + 0x198#64) .full (dw tape bOff 1) ∗
  ptsToU32 (spF + 0x1a8#64) .full (dw tape bOff 0)

private def SeedSlots1588Hi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToUninit (spF + 0xec#64) 4 ∗
  ptsToU32 (spF + 0xf0#64) .full (dw tape bOff 22) ∗ ptsToUninit (spF + 0xf4#64) 4 ∗
  ptsToU32 (spF + 0xf8#64) .full (dw tape bOff 21) ∗ ptsToUninit (spF + 0xfc#64) 4 ∗
  ptsToU32 (spF + 0x100#64) .full (dw tape bOff 20) ∗ ptsToUninit (spF + 0x104#64) 4 ∗
  ptsToU32 (spF + 0x108#64) .full (dw tape bOff 19) ∗ ptsToUninit (spF + 0x10c#64) 4 ∗
  ptsToU32 (spF + 0x110#64) .full (dw tape bOff 18) ∗ ptsToUninit (spF + 0x114#64) 8 ∗
  ptsToU32 (spF + 0x11c#64) .full (dw tape bOff 17) ∗
  ptsToU32 (spF + 0x120#64) .full (dw tape bOff 16) ∗ ptsToUninit (spF + 0x124#64) 4

private def SeedSlots1588Lo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xcc#64) .full (leBytes32 (dw tape bOff 30) ++ leBytes32 (dw tape bOff 29)) ∗
  ptsTo (spF + 0xd4#64) .full (leBytes32 (dw tape bOff 28) ++ leBytes32 (dw tape bOff 27)) ∗
  ptsTo (spF + 0xdc#64) .full (leBytes32 (dw tape bOff 26) ++ leBytes32 (dw tape bOff 25)) ∗
  ptsTo (spF + 0xe4#64) .full (leBytes32 (dw tape bOff 24) ++ leBytes32 (dw tape bOff 23))

private def SeedSlots1648Hi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xa4#64) .full (leBytes32 (dw tape bOff 40) ++ leBytes32 (dw tape bOff 39)) ∗
  ptsTo (spF + 0xac#64) .full (leBytes32 (dw tape bOff 38) ++ leBytes32 (dw tape bOff 37)) ∗
  ptsTo (spF + 0xb4#64) .full (leBytes32 (dw tape bOff 36) ++ leBytes32 (dw tape bOff 35)) ∗
  ptsTo (spF + 0xbc#64) .full (leBytes32 (dw tape bOff 34) ++ leBytes32 (dw tape bOff 33))

private def SeedSlots1648Lo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x8c#64) .full (leBytes32 (dw tape bOff 46) ++ leBytes32 (dw tape bOff 45)) ∗
  ptsTo (spF + 0x94#64) .full (leBytes32 (dw tape bOff 44) ++ leBytes32 (dw tape bOff 43)) ∗
  ptsTo (spF + 0x9c#64) .full (leBytes32 (dw tape bOff 42) ++ leBytes32 (dw tape bOff 41))

private def SeedSlots1708 (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x5c#64) .full (leBytes32 (dw tape bOff 58) ++ leBytes32 (dw tape bOff 57)) ∗
  ptsTo (spF + 0x64#64) .full (leBytes32 (dw tape bOff 56) ++ leBytes32 (dw tape bOff 55)) ∗
  ptsTo (spF + 0x6c#64) .full (leBytes32 (dw tape bOff 54) ++ leBytes32 (dw tape bOff 53)) ∗
  ptsTo (spF + 0x74#64) .full (leBytes32 (dw tape bOff 52) ++ leBytes32 (dw tape bOff 51)) ∗
  ptsTo (spF + 0x7c#64) .full (leBytes32 (dw tape bOff 50) ++ leBytes32 (dw tape bOff 49))

private def SeedSlots18a0 (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  SeedSlots1648Hi spF tape bOff ∗
  ptsTo (spF + 0xc4#64) .full (leBytes32 (dw tape bOff 32) ++ leBytes32 (dw tape bOff 31)) ∗
  SeedSlots1588Lo spF tape bOff

private def SeedSlots190c (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  SeedSlots1708 spF tape bOff ∗
  ptsTo (spF + 0x84#64) .full (leBytes32 (dw tape bOff 48) ++ leBytes32 (dw tape bOff 47)) ∗
  SeedSlots1648Lo spF tape bOff

private abbrev SeedRegsPreserved (rb0 rb rb1 : MachineRegs) (spF : BitVec 64) : Prop :=
  rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
  rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
  rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1

set_option hygiene false in
local macro "step_draw_coins" m:term "," m':term "," nextOff:num : tactic => `(tactic| (
  sym_call (hcall $m)
  have hcs_step := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs_step hsimd
  sym_bind_regs rCur
  refine AtomSep.Reaches.assert_pure (φ := rCur.x0 = (coinsDrawU32 (List.drop $m tape)).1.zeroExtend 64)
    (by dsimp only [rCur]; sep_cancel) fun hx0_ret => ?_
  dsimp only [rCur] at hx0_ret
  refine reaches_coins_merge pl nextPtr dqTape tape $m 4 $m' (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to $nextOff
  try simp only [hx0_ret, zeroExtend64_truncate32]
))

set_option hygiene false in
local macro "run_draw15_from_04" atom:ident "," ok:ident "," startOff:num "," base:term : tactic => `(tactic| (
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := ($atom).id) (startOff := $startOff) hpl.hrm.no_veneers
  have v04 := hnv ($atom).id 0x04; have v10 := hnv ($atom).id 0x10
  have v1c := hnv ($atom).id 0x1c; have v28 := hnv ($atom).id 0x28
  have v34 := hnv ($atom).id 0x34; have v40 := hnv ($atom).id 0x40
  have v4c := hnv ($atom).id 0x4c; have v58 := hnv ($atom).id 0x58
  have v64 := hnv ($atom).id 0x64; have v70 := hnv ($atom).id 0x70
  have v7c := hnv ($atom).id 0x7c; have v88 := hnv ($atom).id 0x88
  have v94 := hnv ($atom).id 0x94; have va0 := hnv ($atom).id 0xa0
  have vac := hnv ($atom).id 0xac; have vb8 := hnv ($atom).id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk $atom $startOff
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins $base, $base + 4, 0x10
  step_draw_coins $base + 4, $base + 8, 0x1c
  step_draw_coins $base + 8, $base + 12, 0x28
  step_draw_coins $base + 12, $base + 16, 0x34
  step_draw_coins $base + 16, $base + 20, 0x40
  step_draw_coins $base + 20, $base + 24, 0x4c
  step_draw_coins $base + 24, $base + 28, 0x58
  step_draw_coins $base + 28, $base + 32, 0x64
  step_draw_coins $base + 32, $base + 36, 0x70
  step_draw_coins $base + 36, $base + 40, 0x7c
  step_draw_coins $base + 40, $base + 44, 0x88
  step_draw_coins $base + 44, $base + 48, 0x94
  step_draw_coins $base + 48, $base + 52, 0xa0
  step_draw_coins $base + 52, $base + 56, 0xac
  step_draw_coins $base + 56, $base + 60, 0xb8
))

private theorem run_draw_14c8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x14c8#64) (pl.atomAddr cliRunAtom.id + 0x1588#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x128#64) 0x68 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs, ⌜SeedRegsPreserved rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlots14c8 spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64))) := by
  unfold ReachesAt
  rw [show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl,
      ptsToUninit_eq_segments _ _ (by decide),
      show (0xc : Nat) = 3 * 4 from rfl, ptsToUninit_eq_repeat 4 (spF + 0x190#64) 3 (by decide)]
  dsimp only [UninitSegments, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub14c8Atom, cliRunSub14c8Atom_ok, 0x14c8, bOff
  step_draw_coins bOff + 60, bOff + 64, 0xc0
  refine reaches_exit_cliRunSub cliRunSub14c8Atom 0x14c8 0xc0 0x1588#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots14c8, dw, coinsDw, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]; sep_frame

private theorem run_draw_1588
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1588#64) (pl.atomAddr cliRunAtom.id + 0x1648#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0xc8#64) 0x60 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64)))
      (∃ₛ rb1 : MachineRegs, ⌜SeedRegsPreserved rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0xc8#64) .full (dw tape bOff 31) ∗
        SeedSlots1588Lo spF tape bOff ∗ SeedSlots1588Hi spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128))) := by
  unfold ReachesAt
  rw [show (0x60 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4] from rfl,
      ptsToUninit_eq_segments _ _ (by decide)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1588Atom, cliRunSub1588Atom_ok, 0x1588, (bOff + 64)
  step_draw_coins (bOff + 64) + 60, bOff + 128, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1588Atom 0x1588 0xc0 0x1648#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots1588Lo, SeedSlots1588Hi, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0xcc#64), ← ptsToU32_pair_eq (spF + 0xd4#64),
      ← ptsToU32_pair_eq (spF + 0xdc#64), ← ptsToU32_pair_eq (spF + 0xe4#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1648
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1648#64) (pl.atomAddr cliRunAtom.id + 0x1708#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x88#64) 0x40 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128)))
      (∃ₛ rb1 : MachineRegs, ⌜SeedRegsPreserved rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x88#64) .full (dw tape bOff 47) ∗
        SeedSlots1648Lo spF tape bOff ∗ SeedSlots1648Hi spF tape bOff ∗
        ptsToU32 (spF + 0xc4#64) .full (dw tape bOff 32) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0x88#64) 0x40 = uninitRepeat 4 (spF + 0x88#64) 16 from
        ptsToUninit_eq_repeat 4 (spF + 0x88#64) 16 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1648Atom, cliRunSub1648Atom_ok, 0x1648, (bOff + 128)
  step_draw_coins (bOff + 128) + 60, bOff + 192, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1648Atom 0x1648 0xc0 0x1708#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots1648Lo, SeedSlots1648Hi, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0x8c#64), ← ptsToU32_pair_eq (spF + 0x94#64),
      ← ptsToU32_pair_eq (spF + 0x9c#64), ← ptsToU32_pair_eq (spF + 0xa4#64),
      ← ptsToU32_pair_eq (spF + 0xac#64), ← ptsToU32_pair_eq (spF + 0xb4#64),
      ← ptsToU32_pair_eq (spF + 0xbc#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1708
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1708#64) (pl.atomAddr cliRunAtom.id + 0x17c4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x5c#64) 0x2c ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192)))
      (∃ₛ rb1 : MachineRegs,
        ⌜SeedRegsPreserved rb0 rb rb1 spF ∧
          rb1.x26 = (dw tape bOff 59).zeroExtend 64 ∧ rb1.x22 = (dw tape bOff 60).zeroExtend 64 ∧
          rb1.x25 = (dw tape bOff 61).zeroExtend 64 ∧ rb1.x27 = (dw tape bOff 62).zeroExtend 64 ∧
          rb1.x0 = (dw tape bOff 63).zeroExtend 64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlots1708 spF tape bOff ∗ ptsToU32 (spF + 0x84#64) .full (dw tape bOff 48) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length)) (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  rw [show (0x2c : Nat) = 11 * 4 from rfl, ptsToUninit_eq_repeat 4 (spF + 0x5c#64) 11 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1708Atom, cliRunSub1708Atom_ok, 0x1708, (bOff + 192)
  sym_call (hcall ((bOff + 192) + 60))
  have hcs_last := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs_last hsimd
  sym_bind_regs rLast
  refine AtomSep.Reaches.assert_pure (φ := rLast.x0 = (coinsDrawU32 (List.drop ((bOff + 192) + 60) tape)).1.zeroExtend 64)
    (by dsimp only [rLast]; sep_cancel) fun hx0_last => ?_
  dsimp only [rLast] at hx0_last
  refine reaches_coins_merge pl nextPtr dqTape tape ((bOff + 192) + 60) 4 (bOff + 256) (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1708Atom 0x1708 0xbc 0x17c4#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ?_ ?_
  · simp only [SeedRegsPreserved, rb1, dw, coinsDw, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
      BitVec.zero_or, zeroExtend64_truncate32, true_and]
    exact ⟨hsimd, hx0_last⟩
  · dsimp only [SeedSlots1708, dw, coinsDw, Nat.reduceMul]
    rw [← ptsToU32_pair_eq (spF + 0x5c#64), ← ptsToU32_pair_eq (spF + 0x64#64),
        ← ptsToU32_pair_eq (spF + 0x6c#64), ← ptsToU32_pair_eq (spF + 0x74#64),
        ← ptsToU32_pair_eq (spF + 0x7c#64)]
    simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

/-! ## 3. 3 Stride-4 Scatter Windows (`+0x17c4..+0x197c`) & Stage 5 Assembly -/

private theorem uninit_of_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  have h := AtomSep.ptsTo_uninit_of_full p (leBytes32 v)
  rwa [show (leBytes32 v).length = 4 by simp] at h

private theorem uninit_of_u32_pair (p : BitVec 64) (v0 v1 : BitVec 32) :
    ptsTo p .full (leBytes32 v0 ++ leBytes32 v1) ⊢ |==> ptsToUninit p 8 := by
  have h := AtomSep.ptsTo_uninit_of_full p (leBytes32 v0 ++ leBytes32 v1)
  rwa [show (leBytes32 v0 ++ leBytes32 v1).length = 8 by simp] at h

private theorem reaches_forget_SeedSlots1588Hi_14c8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hperm : P ⊢ (SeedSlots1588Hi spF tape bOff ∗ SeedSlots14c8 spF tape bOff) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit (spF + 0xec#64) 0xa4 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x1a8#64) 4 ∗ R) post) :
    Reaches onExit pc P post := by
  have hub : (SeedSlots1588Hi spF tape bOff ∗ SeedSlots14c8 spF tape bOff) ⊢ |==>
      (ptsToUninit (spF + 0xec#64) 0xa4 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x1a8#64) 4) := by
    have hsplit : ptsToUninit (spF + 0xec#64) 0xa4 =
        (UninitSegments (spF + 0xec#64) [4,4,4,4,4,4,4,4,4,4,8,4,4,4] ∗
         UninitSegments (spF + 0x128#64) [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4]) := by
      rw [show (0xa4 : Nat) = 0x3c + 0x68 from rfl, ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [show (0x3c : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,8,4,4,4] from rfl,
          ptsToUninit_eq_segments _ _ (by decide),
          show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl,
          ptsToUninit_eq_segments _ _ (by decide)]
    rw [hsplit, show ptsToUninit (spF + 0x190#64) 0xc = uninitRepeat 4 (spF + 0x190#64) 3 from
          ptsToUninit_eq_repeat 4 (spF + 0x190#64) 3 (by decide)]
    dsimp only [SeedSlots1588Hi, SeedSlots14c8, UninitSegments, uninitRepeat]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    apply Entails.trans
    · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                    | exact uninit_of_u32 _ _ | exact AtomSep.bupd_intro _)
    · exact AtomSep.bupd_mono (by sep_perm)
  exact Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono_left R hub) (AtomSep.bupd_frame_r _ R)))
    (Reaches.mono_pre (by sep_perm) hk)

private theorem run_pack_17c4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF)
    (hx26 : rb.x26 = (dw tape bOff 59).zeroExtend 64) (hx22 : rb.x22 = (dw tape bOff 60).zeroExtend 64)
    (hx25 : rb.x25 = (dw tape bOff 61).zeroExtend 64) (hx27 : rb.x27 = (dw tape bOff 62).zeroExtend 64)
    (hx0 : rb.x0 = (dw tape bOff 63).zeroExtend 64) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x17c4#64) (pl.atomAddr cliRunAtom.id + 0x18a0#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlots1588Hi spF tape bOff ∗ SeedSlots14c8 spF tape bOff ∗
        ptsToUninit (spF + 0x1750#64) 23 ∗ ptsToUninit (spF + 0x178b#64) 5)
      (∃ₛ rb1 : MachineRegs,
        ⌜SeedRegsPreserved rb0 rb rb1 spF ∧ rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x1750#64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0xec#64) 0xa4 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsTo (spF + 0x1750#64) .full ((List.range 23).map (tb tape bOff)) ∗
        ptsTo (spF + 0x178b#64) .full [tb tape bOff 59, tb tape bOff 60, tb tape bOff 61, tb tape bOff 62, tb tape bOff 63]) := by
  unfold ReachesAt
  have hrb : rb = { rb with
      sp := spF, x26 := (dw tape bOff 59).zeroExtend 64,
      x22 := (dw tape bOff 60).zeroExtend 64, x25 := (dw tape bOff 61).zeroExtend 64,
      x27 := (dw tape bOff 62).zeroExtend 64, x0 := (dw tape bOff 63).zeroExtend 64 } := by
    cases rb; dsimp only at hsp hx26 hx22 hx25 hx27 hx0; rw [hsp, hx26, hx22, hx25, hx27, hx0]
  rw [hrb]; dsimp only [SeedSlots1588Hi, SeedSlots14c8]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1750#64) 23 (by decide),
      ptsToUninit_eq_uninitBytes (spF + 0x178b#64) 5 (by decide)]
  dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub17c4Atom 0x17c4 0x00 cliRunSub17c4Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xdc
  refine reaches_forget_SeedSlots1588Hi_14c8 spF tape bOff (by dsimp only [SeedSlots1588Hi, SeedSlots14c8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub17c4Atom 0x17c4 0xdc 0x18a0#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
  conv_rhs =>
    rw [← ptsToU8List_eq_ptsTo (spF + 0x1750#64) _ (by simp),
        ← ptsToU8List_eq_ptsTo (spF + 0x178b#64) _ (by simp)]
  dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel

set_option hygiene false in
local macro "mk_pack_ldp9" name:ident "," atom:ident "," ok:ident "," startOff:num "," lenOff:num "," endOff:num ","
    slotPred:ident "," slotBase:num "," outOff:num "," idx0:num "," x8Out:term : command => `(
  private theorem $name
      {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
      (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
      (hsimd : RunSimdSaved rb0 rb) :
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $startOff)
        (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $endOff)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
          $slotPred spF tape bOff ∗ ptsToUninit (spF + BitVec.ofNat 64 $outOff) 18)
        (∃ₛ rb1 : MachineRegs,
          ⌜SeedRegsPreserved rb0 rb rb1 spF ∧ rb1.x0 = rb.x0 ∧ rb1.x8 = $x8Out⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
          ptsToUninit (spF + BitVec.ofNat 64 $slotBase) 0x48 ∗
          ptsTo (spF + BitVec.ofNat 64 $outOff) .full ((List.range 18).map fun j => tb tape bOff ($idx0 + j))) := by
    unfold ReachesAt
    have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
      cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
    rw [hrb]; dsimp only [SeedSlots18a0, SeedSlots190c, SeedSlots1648Hi, SeedSlots1588Lo, SeedSlots1708, SeedSlots1648Lo]
    rw [ptsToUninit_eq_uninitBytes (spF + BitVec.ofNat 64 $outOff) 18 (by decide)]
    dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps to $lenOff
    refine reaches_exit_cliRunSub $atom $startOff $lenOff (BitVec.ofNat 64 $endOff) rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
    apply Entails.trans
    · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                    | exact uninit_of_u32_pair _ _ _ | exact AtomSep.bupd_intro _)
    · apply AtomSep.bupd_mono
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
      refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
      rw [show ptsToUninit (spF + BitVec.ofNat 64 $slotBase) 0x48 =
            uninitRepeat 8 (spF + BitVec.ofNat 64 $slotBase) 9 from
            ptsToUninit_eq_repeat 8 (spF + BitVec.ofNat 64 $slotBase) 9 (by decide)]
      dsimp only [uninitRepeat]
      conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + BitVec.ofNat 64 $outOff) _ (by simp)]
      dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
      simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]
      sep_cancel
)

mk_pack_ldp9 run_pack_18a0, cliRunSub18a0Atom, cliRunSub18a0Atom_ok, 0x18a0, 0x6c, 0x190c,
  SeedSlots18a0, 0xa4, 0x1767, 23, (spF + 0x1750#64)

mk_pack_ldp9 run_pack_190c, cliRunSub190cAtom, cliRunSub190cAtom_ok, 0x190c, 0x70, 0x197c,
  SeedSlots190c, 0x5c, 0x1779, 41, (spF + 0x4d0#64)

private theorem stride4Bytes64_toList_eq (tape : List (BitVec 8)) (bOff : Nat) :
    (stride4Bytes64 tape bOff).toList =
      (List.range 23).map (tb tape bOff) ++
      ((List.range 18).map fun j => tb tape bOff (23 + j)) ++
      ((List.range 18).map fun j => tb tape bOff (41 + j)) ++
      [tb tape bOff 59, tb tape bOff 60, tb tape bOff 61, tb tape bOff 62, tb tape bOff 63] := rfl

/-- Stage 5 of the `Call::Keygen` prelude (`cliRunAtom + 0x14c8..+0x197c`, `C12b`). -/
theorem run_keygen_prelude_seed_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (remCap : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (pl.atomAddr cliRunAtom.id + 0x197c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x5c#64) 0x134 ∗
        ptsToUninit (spF + 0x190#64) 0xc ∗
        ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsToUninit (spF + 0x1750#64) 64 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length))
          (tape.drop 132))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x4d0#64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x5c#64) 0x134 ∗
        ptsToUninit (spF + 0x190#64) 0xc ∗
        ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape 132).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length))
          (tape.drop 388)) := by
  let _ := hsp_bnd; unfold ReachesAt
  have hpre_split :
      (ptsToUninit (spF + 0x5c#64) 0x134 ∗ ptsToUninit (spF + 0x1750#64) 64) ⊢
      (ptsToUninit (spF + 0x5c#64) 0x2c ∗ ptsToUninit (spF + 0x88#64) 0x40 ∗
        ptsToUninit (spF + 0xc8#64) 0x60 ∗ ptsToUninit (spF + 0x128#64) 0x68) ∗
      (ptsToUninit (spF + 0x1750#64) 23 ∗ ptsToUninit (spF + 0x1767#64) 18 ∗
        ptsToUninit (spF + 0x1779#64) 18 ∗ ptsToUninit (spF + 0x178b#64) 5) := by
    rw [show ptsToUninit (spF + 0x5c#64) 0x134 = UninitSegments (spF + 0x5c#64) [0x2c, 0x40, 0x60, 0x68] from
          ptsToUninit_eq_segments [0x2c, 0x40, 0x60, 0x68] _ (by decide),
        show ptsToUninit (spF + 0x1750#64) 64 = UninitSegments (spF + 0x1750#64) [23, 18, 18, 5] from
          ptsToUninit_eq_segments [23, 18, 18, 5] _ (by decide)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpre_split]; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_draw_14c8 hpl hctx rb0 rb spF nextPtr dqTape tape 132 remCap (by decide) hsp_al hstack hsp hsimd) ?_
  sym_open_inv as ⟨rb1, h1⟩
  rcases h1 with ⟨h1_sp, h1_fp, h1_x19, h1_x20, h1_x21, h1_x23, h1_x24, h1_x28, h1_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_draw_1588 hpl hctx rb0 rb1 spF nextPtr dqTape tape 132 remCap (by decide) hsp_al hstack h1_sp h1_simd) ?_
  sym_open_inv as ⟨rb2, h2⟩
  rcases h2 with ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x24, h2_x28, h2_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_draw_1648 hpl hctx rb0 rb2 spF nextPtr dqTape tape 132 remCap (by decide) hsp_al hstack h2_sp h2_simd) ?_
  sym_open_inv as ⟨rb3, h3⟩
  rcases h3 with ⟨h3_sp, h3_fp, h3_x19, h3_x20, h3_x21, h3_x23, h3_x24, h3_x28, h3_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_draw_1708 hpl hctx rb0 rb3 spF nextPtr dqTape tape 132 remCap (by decide) hsp_al hstack h3_sp h3_simd) ?_
  sym_open_inv as ⟨rb4, h4, h4_x26, h4_x22, h4_x25, h4_x27, h4_x0⟩
  rcases h4 with ⟨h4_sp, h4_fp, h4_x19, h4_x20, h4_x21, h4_x23, h4_x24, h4_x28, h4_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_pack_17c4 (ctx := ctx) rb0 rb4 spF tape 132 hsp_al h4_sp h4_x26 h4_x22 h4_x25 h4_x27 h4_x0 h4_simd) ?_
  sym_open_inv as ⟨rb5, h5, h5_x0, h5_x8⟩
  rcases h5 with ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, h5_x24, h5_x28, h5_simd⟩
  refine reaches_bind_framed
    (by unfold SeedSlots18a0; rw [← ptsToU32_pair_eq (spF + 0xc4#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (run_pack_18a0 (ctx := ctx) rb0 rb5 spF tape 132 hsp_al h5_sp h5_x8 h5_simd) ?_
  sym_open_inv as ⟨rb6, h6, h6_x0, h6_x8⟩
  rcases h6 with ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x23, h6_x24, h6_x28, h6_simd⟩
  refine reaches_bind_framed
    (by unfold SeedSlots190c; rw [← ptsToU32_pair_eq (spF + 0x84#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
    (run_pack_190c (ctx := ctx) rb0 rb6 spF tape 132 hsp_al h6_sp h6_x8 h6_simd) ?_
  sym_open_inv as ⟨rb7, h7, h7_x0, h7_x8⟩
  rcases h7 with ⟨h7_sp, h7_fp, h7_x19, h7_x20, h7_x21, h7_x23, h7_x24, h7_x28, h7_simd⟩
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb7))
  refine pure_sepConj_intro_left ?_ ?_
  · exact ⟨h7_sp, by rw [h7_fp, h6_fp, h5_fp, h4_fp, h3_fp, h2_fp, h1_fp],
      by rw [h7_x19, h6_x19, h5_x19, h4_x19, h3_x19, h2_x19, h1_x19],
      by rw [h7_x20, h6_x20, h5_x20, h4_x20, h3_x20, h2_x20, h1_x20],
      by rw [h7_x21, h6_x21, h5_x21, h4_x21, h3_x21, h2_x21, h1_x21],
      by rw [h7_x23, h6_x23, h5_x23, h4_x23, h3_x23, h2_x23, h1_x23],
      by rw [h7_x24, h6_x24, h5_x24, h4_x24, h3_x24, h2_x24, h1_x24],
      by rw [h7_x28, h6_x28, h5_x28, h4_x28, h3_x28, h2_x28, h1_x28],
      by rw [h7_x0, h6_x0, h5_x0], h7_x8, h7_simd⟩
  · rw [stride4Bytes64_toList_eq, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        show (0x134 : Nat) = listNatSum [0x48, 0x48, 0xa4] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
    dsimp only [UninitSegments]
    simp only [List.length_append, List.length_map, List.length_range,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
