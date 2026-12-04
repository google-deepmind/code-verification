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
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude Stage 5 — Last-Resort Kyber Seed Assembly (`Cli.MainRunKeygenPreludeSeed`)

Proves Stage 5 of the `Call::Keygen` prelude (`cliRunAtom + 0x14c8..+0x197c`, `C12b`):
`64 × Coins::next_u32` (advancing `CoinsState` from byte offset `132` to `388`) and stride-4 byte
scatter into `[spF + 0x1750 .. spF + 0x1790)` = `(stride4Bytes64 tape 132).toList`, setting
`x0 = spF + 0x1750` and `x8 = spF + 0x4d0` ready for `mlkem1024::kyber::generate_key_pair` with
zero heap allocations and full reclamation of temporary spill regions `[spF + 0x5c..0x190)`,
`[spF + 0x190..0x19c)`, and `[spF + 0x1a8..0x1ac)`.

Proof strategy: mirrors `MainRunKeygenLoopKyber` (`+0x1cd8..+0x2194`) over 7 contiguous sub-atoms
(`4 × 16` `Coins::next_u32` draws at `+0x14c8`, `+0x1588`, `+0x1648`, `+0x1708`, and 3 stride-4
scatter windows at `+0x17c4`, `+0x18a0`, `+0x190c`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  AbiSpec AbiCallOk
  Reaches ReachesAt CodeAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToUninit
  ptsTo_append ptsToUninit_add pers_dup
  sepExists_intro sepConj_assoc sepConj_mono_left sepConj_elim_right pure_sepConj_intro_left
)
open Carbon.ObjLink (CodeAtom LinkPlacement)
open CryptoVerification.SignalSession (stride4Bytes64)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_hrm cliRunAtom
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)

attribute [local simp]
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30

/-! ## 1. Pure Coins, Word-Pair, & Byte-List Helpers -/

@[local simp] private theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    Carbon.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by
  unfold Carbon.Pure.readSlice leBytes32; rfl

@[local simp] private theorem word32_leBytes32_pair_0 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

@[local simp] private theorem word32_leBytes32_pair_4 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

private theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) =
      ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp)).symm

private theorem drawWord_truncate8 (tape : List (BitVec 8)) (off : Nat) :
    (coinsDrawU32 (tape.drop off)).1.truncate 8 = tape.getD off 0#8 := by
  unfold coinsDrawU32 coinsDraw word32OfBytesLE
  dsimp only
  set ts := tape.drop off with hts_def
  have hget0 : (ts.take (min ts.length 4) ++ List.replicate (4 - min ts.length 4) 0#8).getD 0 0#8 =
      tape.getD off 0#8 := by
    cases hts : ts with
    | nil =>
      have hle : tape.length ≤ off := List.drop_eq_nil_iff.mp (hts_def ▸ hts)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    | cons b rest =>
      have hmin : min (b :: rest).length 4 = min rest.length 3 + 1 := by simp; omega
      have hget : tape.getD off 0#8 = b := by
        have h1 : (tape.drop off).getD 0 0#8 = tape.getD off 0#8 := by
          simp [List.getD_eq_getElem?_getD]
        rw [← h1, ← hts_def, hts]; rfl
      rw [hmin, hget]; rfl
  rw [hget0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]
  simp [hi]

private theorem tape_take_min_append (tape : List (BitVec 8)) (m step : Nat) :
    tape.take (Nat.min m tape.length) ++
      (tape.drop m).take (Nat.min (tape.drop m).length step) =
      tape.take (Nat.min (m + step) tape.length) := by
  have h1 : tape.take (Nat.min m tape.length) = tape.take m := by
    rw [List.take_eq_take_iff]; simp
  have h2 : (tape.drop m).take (Nat.min (tape.drop m).length step) = (tape.drop m).take step := by
    rw [List.take_eq_take_iff]; simp [Nat.min_comm]
  have h3 : tape.take (Nat.min (m + step) tape.length) = tape.take (m + step) := by
    rw [List.take_eq_take_iff]; simp
  rw [h1, h2, h3]
  have hsplit : tape.take (m + step) = (tape.take (m + step)).take m ++ (tape.take (m + step)).drop m :=
    (List.take_append_drop m (tape.take (m + step))).symm
  rw [hsplit, List.take_take, Nat.min_eq_left (by omega), List.drop_take,
    show m + step - m = step by omega]

private theorem coins_advance_merge (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step : Nat) (hstep : m + step ≤ 2 ^ 64) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
     ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
       ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
     CoinsState pl dqTape
       ((nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
         BitVec.ofNat 64 (Nat.min (tape.drop m).length step))
       ((tape.drop m).drop (Nat.min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) ∗
     CoinsState pl dqTape
       (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length))
       (tape.drop (m + step))) := by
  have hlen1 : (tape.take (Nat.min m tape.length)).length = Nat.min m tape.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
  have hlen2 : ((tape.drop m).take (Nat.min (tape.drop m).length step)).length =
      Nat.min (tape.drop m).length step := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_left _ _)]
  have hsum : Nat.min m tape.length + Nat.min (tape.drop m).length step =
      Nat.min (m + step) tape.length := by
    rw [List.length_drop]; simp only [Nat.min_def]; split <;> split <;> split <;> omega
  have hdrop : (tape.drop m).drop (Nat.min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]
    simp only [Nat.min_def]
    split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
    · rfl
  have hptr : (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
      BitVec.ofNat 64 (Nat.min (tape.drop m).length step) =
      nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hsum]
  have hpts : (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step))) =
      ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) := by
    have hsum_le : (tape.take (Nat.min m tape.length)).length +
        ((tape.drop m).take (Nat.min (tape.drop m).length step)).length ≤ 2 ^ 64 := by
      rw [hlen1, hlen2, hsum]; exact Nat.le_trans (Nat.min_le_left _ _) hstep
    have h := ptsTo_append (addr := nextPtr) (dq := dqTape)
      (bs1 := tape.take (Nat.min m tape.length))
      (bs2 := (tape.drop m).take (Nat.min (tape.drop m).length step)) hsum_le
    rw [hlen1, tape_take_min_append] at h; exact h.symm
  rw [← sepConj_assoc, hpts, hptr, hdrop]

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_hrm h) (by unfold CliHrmLoadedCtx; sep_cancel)

private def dw (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 32 :=
  (coinsDrawU32 (tape.drop (bOff + 4 * j))).1

@[local simp] private theorem dw_truncate8 (tape : List (BitVec 8)) (bOff j : Nat) :
    (dw tape bOff j).truncate 8 = tape.getD (bOff + 4 * j) 0#8 :=
  drawWord_truncate8 tape (bOff + 4 * j)

@[local simp] private theorem zeroExtend64_truncate8 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

@[local simp] private theorem zeroExtend64_truncate32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private def tb (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 8 :=
  tape.getD (bOff + 4 * j) 0#8

private theorem ptsTo_cons (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : 1 + bs.length ≤ 2 ^ 64) :
    (ptsToU8 addr dq b ∗ ptsTo (addr + 1#64) dq bs) = ptsTo addr dq (b :: bs) := by
  dsimp only [ptsToU8]
  exact (ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := bs) h).symm

private def uninitBytes (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit base 1
  | n + 2 => ptsToUninit base 1 ∗ uninitBytes (base + 1#64) (n + 1)

private theorem ptsToUninit_eq_uninitBytes (base : BitVec 64) :
    ∀ n : Nat, n ≤ 2 ^ 64 → ptsToUninit base n = uninitBytes base n
  | 0, _ => Carbon.ptsToUninit_zero base
  | 1, _ => rfl
  | n + 2, h => by
    dsimp only [uninitBytes]
    rw [show n + 2 = 1 + (n + 1) by omega, ptsToUninit_add (by omega),
      ptsToUninit_eq_uninitBytes (base + 1#64) (n + 1) (by omega)]

private def ptsToU8List (base : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp
  | [b] => ptsToU8 base .full b
  | b :: c :: rest => ptsToU8 base .full b ∗ ptsToU8List (base + 1#64) (c :: rest)

private theorem ptsToU8List_eq_ptsTo (base : BitVec 64) :
    ∀ (bs : List (BitVec 8)), bs.length ≤ 2 ^ 64 →
      ptsToU8List base bs = ptsTo base .full bs
  | [], _ => by unfold ptsToU8List; exact (Carbon.ptsTo_nil base .full).symm
  | [b], _ => by unfold ptsToU8List ptsToU8; rfl
  | b :: c :: rest, h => by
    dsimp only [ptsToU8List]
    rw [ptsToU8List_eq_ptsTo (base + 1#64) (c :: rest) (by simp at h ⊢; omega)]
    exact ptsTo_cons base .full b (c :: rest) (by simp at h ⊢; omega)

private theorem reaches_coins_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step m' : Nat) (hm' : m + step = m') (hstep : m' ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
         ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + Nat.min (tape.drop m).length step))
         ((tape.drop m).drop (Nat.min (tape.drop m).length step))) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo nextPtr dqTape (tape.take (Nat.min m' tape.length)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'
  refine Reaches.mono_pre hperm ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, coins_advance_merge pl nextPtr dqTape tape m step hstep,
    sepConj_assoc]
  exact hk

private theorem reaches_forget_u32_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (v0 v1 : BitVec 32)
    (hperm : P ⊢ ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo addr 8 hperm (by simp) hk

private theorem liftRunSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).symAddr sym) ctx spec := h

private theorem reaches_enter_cliRunSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hok : checkSubCodeAtom cliRunAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ CodeAtomLoaded cliRunAtom pl ∗ rest)
    (hk : Reaches onExit
      ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localOff)
      (CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗
        CodeAtomLoaded cliRunAtom pl ∗ rest) post) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + offBv) P post := by
  subst hoff
  let plSub := shiftAtomPl pl cliRunAtom.id subAtom.id startOff
  have hdup : CodeAtomLoaded cliRunAtom pl ⊢
      (CodeAtomLoaded subAtom plSub ∗ CodeAtomLoaded cliRunAtom pl) :=
    Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded cliRunAtom pl)))
      (sepConj_mono_left _ (codeAtomLoaded_subAtom hok))
  have hpc : pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]
  exact Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_mono_left rest hdup)
    (by rw [sepConj_assoc]; exact Entails.rfl))) hk

private theorem reaches_exit_cliRunSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localEnd : Nat) (targetOff : BitVec 64)
    (htgt : BitVec.ofNat 64 (startOff + localEnd) = targetOff := by decide)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit
      ((shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localEnd)
      P post := by
  have hpc : (shiftAtomPl pl cliRunAtom.id subAtom.id startOff).atomAddr subAtom.id + BitVec.ofNat 64 localEnd =
      pl.atomAddr cliRunAtom.id + targetOff := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add, htgt]
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (sepConj_elim_right _ _)) hk

/-! ## 2. Carved Sub-Atoms for `cliRunAtom + 0x14c8..+0x197c` -/

private def cliRunSub14c8Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x14c8 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xab#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x93#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x73#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x67#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x5b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x53#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4b#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x3b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x33#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x2b#8, 0x01#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1588Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1588 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x23#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x1f#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x13#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xfb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xf3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xeb#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xdf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xdb#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xcf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xcb#8, 0x00#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1648Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1648 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xc7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xc3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xbf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbb#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xb7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xb3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xaf#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xab#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xa7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xa3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x9f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9b#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x97#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x93#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x8f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x00#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1708Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1708 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x87#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x7f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7b#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x77#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x73#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x6f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x67#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x63#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x5f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x03#8, 0x00#8, 0x2a#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf6#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xfb#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub17c4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x17c4 }, align := 4,
  bytes := [
    0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0xe9#8, 0xab#8, 0x41#8, 0xb9#8, 0x08#8, 0x41#8, 0x1d#8, 0x91#8, 0x09#8, 0x01#8, 0x00#8, 0x39#8,
    0xe9#8, 0x9b#8, 0x41#8, 0xb9#8, 0x00#8, 0xfd#8, 0x00#8, 0x39#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x09#8, 0x05#8, 0x00#8, 0x39#8,
    0xe9#8, 0x93#8, 0x41#8, 0xb9#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x1a#8, 0xed#8, 0x00#8, 0x39#8, 0x09#8, 0x09#8, 0x00#8, 0x39#8,
    0xe9#8, 0x8b#8, 0x41#8, 0xb9#8, 0x16#8, 0xf1#8, 0x00#8, 0x39#8, 0x09#8, 0x0d#8, 0x00#8, 0x39#8, 0xe9#8, 0x83#8, 0x41#8, 0xb9#8,
    0x19#8, 0xf5#8, 0x00#8, 0x39#8, 0x09#8, 0x11#8, 0x00#8, 0x39#8, 0xe9#8, 0x7b#8, 0x41#8, 0xb9#8, 0x1b#8, 0xf9#8, 0x00#8, 0x39#8,
    0x09#8, 0x15#8, 0x00#8, 0x39#8, 0xe9#8, 0x73#8, 0x41#8, 0xb9#8, 0x09#8, 0x19#8, 0x00#8, 0x39#8, 0xe9#8, 0x6b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x1d#8, 0x00#8, 0x39#8, 0xe9#8, 0x67#8, 0x41#8, 0xb9#8, 0x09#8, 0x21#8, 0x00#8, 0x39#8, 0xe9#8, 0x5b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x25#8, 0x00#8, 0x39#8, 0xe9#8, 0x53#8, 0x41#8, 0xb9#8, 0x09#8, 0x29#8, 0x00#8, 0x39#8, 0xe9#8, 0x4b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x2d#8, 0x00#8, 0x39#8, 0xe9#8, 0x43#8, 0x41#8, 0xb9#8, 0x09#8, 0x31#8, 0x00#8, 0x39#8, 0xe9#8, 0x3b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x35#8, 0x00#8, 0x39#8, 0xe9#8, 0x33#8, 0x41#8, 0xb9#8, 0x09#8, 0x39#8, 0x00#8, 0x39#8, 0xe9#8, 0x2b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x3d#8, 0x00#8, 0x39#8, 0xe9#8, 0x23#8, 0x41#8, 0xb9#8, 0x09#8, 0x41#8, 0x00#8, 0x39#8, 0xe9#8, 0x1f#8, 0x41#8, 0xb9#8,
    0x09#8, 0x45#8, 0x00#8, 0x39#8, 0xe9#8, 0x13#8, 0x41#8, 0xb9#8, 0x09#8, 0x49#8, 0x00#8, 0x39#8, 0xe9#8, 0x0b#8, 0x41#8, 0xb9#8,
    0x09#8, 0x4d#8, 0x00#8, 0x39#8, 0xe9#8, 0x03#8, 0x41#8, 0xb9#8, 0x09#8, 0x51#8, 0x00#8, 0x39#8, 0xe9#8, 0xfb#8, 0x40#8, 0xb9#8,
    0x09#8, 0x55#8, 0x00#8, 0x39#8, 0xe9#8, 0xf3#8, 0x40#8, 0xb9#8, 0x09#8, 0x59#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub18a0Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x18a0 }, align := 4,
  bytes := [
    0xe9#8, 0xab#8, 0x5c#8, 0x29#8, 0x0a#8, 0x5d#8, 0x00#8, 0x39#8, 0x09#8, 0x61#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5b#8, 0x29#8,
    0x0a#8, 0x65#8, 0x00#8, 0x39#8, 0x09#8, 0x69#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5a#8, 0x29#8, 0x0a#8, 0x6d#8, 0x00#8, 0x39#8,
    0x09#8, 0x71#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x59#8, 0x29#8, 0x0a#8, 0x75#8, 0x00#8, 0x39#8, 0x09#8, 0x79#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x58#8, 0x29#8, 0x0a#8, 0x7d#8, 0x00#8, 0x39#8, 0x09#8, 0x81#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x57#8, 0x29#8,
    0x0a#8, 0x85#8, 0x00#8, 0x39#8, 0x09#8, 0x89#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x56#8, 0x29#8, 0x0a#8, 0x8d#8, 0x00#8, 0x39#8,
    0x09#8, 0x91#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x55#8, 0x29#8, 0x0a#8, 0x95#8, 0x00#8, 0x39#8, 0x09#8, 0x99#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x54#8, 0x29#8, 0x0a#8, 0x9d#8, 0x00#8, 0x39#8, 0x09#8, 0xa1#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub190cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x190c }, align := 4,
  bytes := [
    0xe9#8, 0xab#8, 0x53#8, 0x29#8, 0x0a#8, 0xa5#8, 0x00#8, 0x39#8, 0x09#8, 0xa9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x52#8, 0x29#8,
    0x0a#8, 0xad#8, 0x00#8, 0x39#8, 0x09#8, 0xb1#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x51#8, 0x29#8, 0x0a#8, 0xb5#8, 0x00#8, 0x39#8,
    0x09#8, 0xb9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x50#8, 0x29#8, 0x0a#8, 0xbd#8, 0x00#8, 0x39#8, 0x09#8, 0xc1#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x4f#8, 0x29#8, 0x0a#8, 0xc5#8, 0x00#8, 0x39#8, 0x09#8, 0xc9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4e#8, 0x29#8,
    0x0a#8, 0xcd#8, 0x00#8, 0x39#8, 0x09#8, 0xd1#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4d#8, 0x29#8, 0x0a#8, 0xd5#8, 0x00#8, 0x39#8,
    0x09#8, 0xd9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4c#8, 0x29#8, 0x0a#8, 0xdd#8, 0x00#8, 0x39#8, 0x09#8, 0xe1#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x4b#8, 0x29#8, 0x0a#8, 0xe5#8, 0x00#8, 0x39#8, 0x09#8, 0xe9#8, 0x00#8, 0x39#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8
  ],
  relocs := [] }

set_option maxRecDepth 100000 in
private theorem cliRunSub14c8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub14c8Atom 0x14c8 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1588Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1588Atom 0x1588 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1648Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1648Atom 0x1648 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1708Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1708Atom 0x1708 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub17c4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub17c4Atom 0x17c4 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub18a0Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub18a0Atom 0x18a0 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub190cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub190cAtom 0x190c = true := by decide

/-! ## 3. Spill-Slot Predicates & 4×16 `Coins::next_u32` Draw Windows (`+0x14c8..+0x17c4`) -/

/-- Spill slots written by calls `0..15` (`[spF + 0x128..0x190)`, `[spF + 0x190..0x19c)`, `[spF + 0x1a8..0x1ac)`). -/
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

/-- High spill slots of `1588` (`[spF + 0xec..0x128)`, `0x3c` B, `ldr`-accessed in `17c4`). -/
private def SeedSlots1588Hi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToUninit (spF + 0xec#64) 4 ∗
  ptsToU32 (spF + 0xf0#64) .full (dw tape bOff 22) ∗ ptsToUninit (spF + 0xf4#64) 4 ∗
  ptsToU32 (spF + 0xf8#64) .full (dw tape bOff 21) ∗ ptsToUninit (spF + 0xfc#64) 4 ∗
  ptsToU32 (spF + 0x100#64) .full (dw tape bOff 20) ∗ ptsToUninit (spF + 0x104#64) 4 ∗
  ptsToU32 (spF + 0x108#64) .full (dw tape bOff 19) ∗ ptsToUninit (spF + 0x10c#64) 4 ∗
  ptsToU32 (spF + 0x110#64) .full (dw tape bOff 18) ∗ ptsToUninit (spF + 0x114#64) 8 ∗
  ptsToU32 (spF + 0x11c#64) .full (dw tape bOff 17) ∗
  ptsToU32 (spF + 0x120#64) .full (dw tape bOff 16) ∗ ptsToUninit (spF + 0x124#64) 4

/-- Low `ldp` pairs of `1588` (`[spF + 0xcc..0xec)`, `0x20` B). -/
private def SeedSlots1588Lo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xcc#64) .full (leBytes32 (dw tape bOff 30) ++ leBytes32 (dw tape bOff 29)) ∗
  ptsTo (spF + 0xd4#64) .full (leBytes32 (dw tape bOff 28) ++ leBytes32 (dw tape bOff 27)) ∗
  ptsTo (spF + 0xdc#64) .full (leBytes32 (dw tape bOff 26) ++ leBytes32 (dw tape bOff 25)) ∗
  ptsTo (spF + 0xe4#64) .full (leBytes32 (dw tape bOff 24) ++ leBytes32 (dw tape bOff 23))

/-- High `ldp` pairs of `1648` (`[spF + 0xa4..0xc4)`, `0x20` B). -/
private def SeedSlots1648Hi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xa4#64) .full (leBytes32 (dw tape bOff 40) ++ leBytes32 (dw tape bOff 39)) ∗
  ptsTo (spF + 0xac#64) .full (leBytes32 (dw tape bOff 38) ++ leBytes32 (dw tape bOff 37)) ∗
  ptsTo (spF + 0xb4#64) .full (leBytes32 (dw tape bOff 36) ++ leBytes32 (dw tape bOff 35)) ∗
  ptsTo (spF + 0xbc#64) .full (leBytes32 (dw tape bOff 34) ++ leBytes32 (dw tape bOff 33))

/-- Low `ldp` pairs of `1648` (`[spF + 0x8c..0xa4)`, `0x18` B). -/
private def SeedSlots1648Lo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x8c#64) .full (leBytes32 (dw tape bOff 46) ++ leBytes32 (dw tape bOff 45)) ∗
  ptsTo (spF + 0x94#64) .full (leBytes32 (dw tape bOff 44) ++ leBytes32 (dw tape bOff 43)) ∗
  ptsTo (spF + 0x9c#64) .full (leBytes32 (dw tape bOff 42) ++ leBytes32 (dw tape bOff 41))

/-- Low `ldp` pairs of `1708` (`[spF + 0x5c..0x84)`, `0x28` B). -/
private def SeedSlots1708 (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x5c#64) .full (leBytes32 (dw tape bOff 58) ++ leBytes32 (dw tape bOff 57)) ∗
  ptsTo (spF + 0x64#64) .full (leBytes32 (dw tape bOff 56) ++ leBytes32 (dw tape bOff 55)) ∗
  ptsTo (spF + 0x6c#64) .full (leBytes32 (dw tape bOff 54) ++ leBytes32 (dw tape bOff 53)) ∗
  ptsTo (spF + 0x74#64) .full (leBytes32 (dw tape bOff 52) ++ leBytes32 (dw tape bOff 51)) ∗
  ptsTo (spF + 0x7c#64) .full (leBytes32 (dw tape bOff 50) ++ leBytes32 (dw tape bOff 49))

/-- All 9 `ldp` pairs consumed by `18a0` (`[spF + 0xa4..0xec)`, `0x48` B). -/
private def SeedSlots18a0 (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  SeedSlots1648Hi spF tape bOff ∗
  ptsTo (spF + 0xc4#64) .full (leBytes32 (dw tape bOff 32) ++ leBytes32 (dw tape bOff 31)) ∗
  SeedSlots1588Lo spF tape bOff

/-- All 9 `ldp` pairs consumed by `190c` (`[spF + 0x5c..0xa4)`, `0x48` B). -/
private def SeedSlots190c (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  SeedSlots1708 spF tape bOff ∗
  ptsTo (spF + 0x84#64) .full (leBytes32 (dw tape bOff 48) ++ leBytes32 (dw tape bOff 47)) ∗
  SeedSlots1648Lo spF tape bOff

local macro "step_draw_coins" hcall:ident "," hsimd:ident "," pl:ident "," nextPtr:ident "," dqTape:ident ","
    tape:ident "," m:term "," m':term "," nextOff:num : tactic => `(tactic| (
  sym_call ($hcall $m)
  have hcs_step := ‹CalleeSavedPreserved _ _›
  have $hsimd := runSimdSaved_step hcs_step $hsimd
  sym_bind_regs rCur
  refine Carbon.Reaches.assert_pure (φ := rCur.x0 = (coinsDrawU32 (List.drop $m $tape)).1.zeroExtend 64)
    (by dsimp only [rCur]; sep_cancel) fun hx0_ret => ?_
  dsimp only [rCur] at hx0_ret
  refine reaches_coins_merge $pl $nextPtr $dqTape $tape $m 4 $m' (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to $nextOff
  try simp only [hx0_ret, zeroExtend64_truncate32]
))

/-- Window `14c8..1588`: calls `0..15` spilling into `SeedSlots14c8`. -/
private theorem run_draw_14c8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (pl.atomAddr cliRunAtom.id + 0x1588#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x128#64) 0x68 ∗
        ptsToUninit (spF + 0x190#64) 0xc ∗
        ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlots14c8 spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length))
          (tape.drop (bOff + 64))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub14c8Atom.id) (startOff := 0x14c8) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub14c8Atom.id 0x04; have v10 := hnv cliRunSub14c8Atom.id 0x10
  have v1c := hnv cliRunSub14c8Atom.id 0x1c; have v28 := hnv cliRunSub14c8Atom.id 0x28
  have v34 := hnv cliRunSub14c8Atom.id 0x34; have v40 := hnv cliRunSub14c8Atom.id 0x40
  have v4c := hnv cliRunSub14c8Atom.id 0x4c; have v58 := hnv cliRunSub14c8Atom.id 0x58
  have v64 := hnv cliRunSub14c8Atom.id 0x64; have v70 := hnv cliRunSub14c8Atom.id 0x70
  have v7c := hnv cliRunSub14c8Atom.id 0x7c; have v88 := hnv cliRunSub14c8Atom.id 0x88
  have v94 := hnv cliRunSub14c8Atom.id 0x94; have va0 := hnv cliRunSub14c8Atom.id 0xa0
  have vac := hnv cliRunSub14c8Atom.id 0xac; have vb8 := hnv cliRunSub14c8Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub14c8Atom 0x14c8
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x128#64) (m := 4) (n := 0x64) (by decide),
      ptsToUninit_add (addr := (spF + 0x128#64) + 4#64) (m := 4) (n := 0x60) (by decide),
      ptsToUninit_add (addr := ((spF + 0x128#64) + 4#64) + 4#64) (m := 4) (n := 0x5c) (by decide),
      ptsToUninit_add (addr := (((spF + 0x128#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x58) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x54) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x50) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x140#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := (spF + 0x140#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((spF + 0x140#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := (((spF + 0x140#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x38) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x158#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (spF + 0x158#64) + 4#64) (m := 8) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x158#64) + 4#64) + 8#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((spF + 0x158#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x158#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x170#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x170#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x170#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x170#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  rw [ptsToUninit_add (addr := spF + 0x190#64) (m := 4) (n := 8) (by decide),
      ptsToUninit_add (addr := (spF + 0x190#64) + 4#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub14c8Atom 0x14c8 0x00 cliRunSub14c8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff, bOff + 4, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 4, bOff + 8, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 8, bOff + 12, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 12, bOff + 16, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 16, bOff + 20, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 20, bOff + 24, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 24, bOff + 28, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 28, bOff + 32, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 32, bOff + 36, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 36, bOff + 40, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 40, bOff + 44, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 44, bOff + 48, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 48, bOff + 52, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 52, bOff + 56, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 56, bOff + 60, 0xb8
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 60, bOff + 64, 0xc0
  refine reaches_exit_cliRunSub cliRunSub14c8Atom 0x14c8 0xc0 0x1588#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots14c8, dw, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]
  sep_frame

/-- Window `1588..1648`: calls `16..31` spilling into `SeedSlots1588Hi`, `SeedSlots1588Lo`, and `0xc8`. -/
private theorem run_draw_1588
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1588#64)
      (pl.atomAddr cliRunAtom.id + 0x1648#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0xc8#64) 0x60 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length))
          (tape.drop (bOff + 64)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0xc8#64) .full (dw tape bOff 31) ∗
        SeedSlots1588Lo spF tape bOff ∗ SeedSlots1588Hi spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length))
          (tape.drop (bOff + 128))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1588Atom.id) (startOff := 0x1588) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1588Atom.id 0x04; have v10 := hnv cliRunSub1588Atom.id 0x10
  have v1c := hnv cliRunSub1588Atom.id 0x1c; have v28 := hnv cliRunSub1588Atom.id 0x28
  have v34 := hnv cliRunSub1588Atom.id 0x34; have v40 := hnv cliRunSub1588Atom.id 0x40
  have v4c := hnv cliRunSub1588Atom.id 0x4c; have v58 := hnv cliRunSub1588Atom.id 0x58
  have v64 := hnv cliRunSub1588Atom.id 0x64; have v70 := hnv cliRunSub1588Atom.id 0x70
  have v7c := hnv cliRunSub1588Atom.id 0x7c; have v88 := hnv cliRunSub1588Atom.id 0x88
  have v94 := hnv cliRunSub1588Atom.id 0x94; have va0 := hnv cliRunSub1588Atom.id 0xa0
  have vac := hnv cliRunSub1588Atom.id 0xac; have vb8 := hnv cliRunSub1588Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1588Atom 0x1588
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0xc8#64) (m := 4) (n := 0x5c) (by decide),
      ptsToUninit_add (addr := (spF + 0xc8#64) + 4#64) (m := 4) (n := 0x58) (by decide),
      ptsToUninit_add (addr := ((spF + 0xc8#64) + 4#64) + 4#64) (m := 4) (n := 0x54) (by decide),
      ptsToUninit_add (addr := (((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x50) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0xc8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0xec#64) (m := 4) (n := 0x38) (by decide),
      ptsToUninit_add (addr := (spF + 0xec#64) + 4#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := ((spF + 0xec#64) + 4#64) + 4#64) (m := 4) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((spF + 0xec#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x18) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x110#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (spF + 0x110#64) + 4#64) (m := 8) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x110#64) + 4#64) + 8#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := (((spF + 0x110#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1588Atom 0x1588 0x00 cliRunSub1588Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 64, bOff + 68, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 68, bOff + 72, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 72, bOff + 76, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 76, bOff + 80, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 80, bOff + 84, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 84, bOff + 88, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 88, bOff + 92, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 92, bOff + 96, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 96, bOff + 100, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 100, bOff + 104, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 104, bOff + 108, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 108, bOff + 112, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 112, bOff + 116, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 116, bOff + 120, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 120, bOff + 124, 0xb8
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 124, bOff + 128, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1588Atom 0x1588 0xc0 0x1648#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots1588Lo, SeedSlots1588Hi, dw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0xcc#64), ← ptsToU32_pair_eq (spF + 0xd4#64),
      ← ptsToU32_pair_eq (spF + 0xdc#64), ← ptsToU32_pair_eq (spF + 0xe4#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `1648..1708`: calls `32..47` spilling into `0xc4`, `SeedSlots1648Hi`, `SeedSlots1648Lo`, and `0x88`. -/
private theorem run_draw_1648
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1648#64)
      (pl.atomAddr cliRunAtom.id + 0x1708#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x88#64) 0x40 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length))
          (tape.drop (bOff + 128)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x88#64) .full (dw tape bOff 47) ∗
        SeedSlots1648Lo spF tape bOff ∗ SeedSlots1648Hi spF tape bOff ∗
        ptsToU32 (spF + 0xc4#64) .full (dw tape bOff 32) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length))
          (tape.drop (bOff + 192))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1648Atom.id) (startOff := 0x1648) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1648Atom.id 0x04; have v10 := hnv cliRunSub1648Atom.id 0x10
  have v1c := hnv cliRunSub1648Atom.id 0x1c; have v28 := hnv cliRunSub1648Atom.id 0x28
  have v34 := hnv cliRunSub1648Atom.id 0x34; have v40 := hnv cliRunSub1648Atom.id 0x40
  have v4c := hnv cliRunSub1648Atom.id 0x4c; have v58 := hnv cliRunSub1648Atom.id 0x58
  have v64 := hnv cliRunSub1648Atom.id 0x64; have v70 := hnv cliRunSub1648Atom.id 0x70
  have v7c := hnv cliRunSub1648Atom.id 0x7c; have v88 := hnv cliRunSub1648Atom.id 0x88
  have v94 := hnv cliRunSub1648Atom.id 0x94; have va0 := hnv cliRunSub1648Atom.id 0xa0
  have vac := hnv cliRunSub1648Atom.id 0xac; have vb8 := hnv cliRunSub1648Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1648Atom 0x1648
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x88#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (spF + 0x88#64) + 4#64) (m := 4) (n := 0x38) (by decide),
      ptsToUninit_add (addr := ((spF + 0x88#64) + 4#64) + 4#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (((spF + 0x88#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x30) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x88#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x88#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x88#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x88#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0xa8#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0xa8#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0xa8#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0xa8#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xa8#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xa8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xa8#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1648Atom 0x1648 0x00 cliRunSub1648Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 128, bOff + 132, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 132, bOff + 136, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 136, bOff + 140, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 140, bOff + 144, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 144, bOff + 148, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 148, bOff + 152, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 152, bOff + 156, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 156, bOff + 160, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 160, bOff + 164, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 164, bOff + 168, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 168, bOff + 172, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 172, bOff + 176, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 176, bOff + 180, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 180, bOff + 184, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 184, bOff + 188, 0xb8
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 188, bOff + 192, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1648Atom 0x1648 0xc0 0x1708#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlots1648Lo, SeedSlots1648Hi, dw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0x8c#64), ← ptsToU32_pair_eq (spF + 0x94#64),
      ← ptsToU32_pair_eq (spF + 0x9c#64), ← ptsToU32_pair_eq (spF + 0xa4#64),
      ← ptsToU32_pair_eq (spF + 0xac#64), ← ptsToU32_pair_eq (spF + 0xb4#64),
      ← ptsToU32_pair_eq (spF + 0xbc#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `1708..17c4`: calls `48..63` spilling into `0x84`, `SeedSlots1708`, and `w26, w22, w25, w27, w0`. -/
private theorem run_draw_1708
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1708#64)
      (pl.atomAddr cliRunAtom.id + 0x17c4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x5c#64) 0x2c ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length))
          (tape.drop (bOff + 192)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧
          rb1.x26 = (dw tape bOff 59).zeroExtend 64 ∧
          rb1.x22 = (dw tape bOff 60).zeroExtend 64 ∧
          rb1.x25 = (dw tape bOff 61).zeroExtend 64 ∧
          rb1.x27 = (dw tape bOff 62).zeroExtend 64 ∧
          rb1.x0 = (dw tape bOff 63).zeroExtend 64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlots1708 spF tape bOff ∗
        ptsToU32 (spF + 0x84#64) .full (dw tape bOff 48) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
          (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1708Atom.id) (startOff := 0x1708) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1708Atom.id 0x04; have v10 := hnv cliRunSub1708Atom.id 0x10
  have v1c := hnv cliRunSub1708Atom.id 0x1c; have v28 := hnv cliRunSub1708Atom.id 0x28
  have v34 := hnv cliRunSub1708Atom.id 0x34; have v40 := hnv cliRunSub1708Atom.id 0x40
  have v4c := hnv cliRunSub1708Atom.id 0x4c; have v58 := hnv cliRunSub1708Atom.id 0x58
  have v64 := hnv cliRunSub1708Atom.id 0x64; have v70 := hnv cliRunSub1708Atom.id 0x70
  have v7c := hnv cliRunSub1708Atom.id 0x7c; have v88 := hnv cliRunSub1708Atom.id 0x88
  have v94 := hnv cliRunSub1708Atom.id 0x94; have va0 := hnv cliRunSub1708Atom.id 0xa0
  have vac := hnv cliRunSub1708Atom.id 0xac; have vb8 := hnv cliRunSub1708Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1708Atom 0x1708
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x5c#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (spF + 0x5c#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5c#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1708Atom 0x1708 0x00 cliRunSub1708Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 192, bOff + 196, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 196, bOff + 200, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 200, bOff + 204, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 204, bOff + 208, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 208, bOff + 212, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 212, bOff + 216, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 216, bOff + 220, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 220, bOff + 224, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 224, bOff + 228, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 228, bOff + 232, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 232, bOff + 236, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 236, bOff + 240, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 240, bOff + 244, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 244, bOff + 248, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 248, bOff + 252, 0xb8
  sym_call (hcall (bOff + 252))
  have hcs_last := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs_last hsimd
  sym_bind_regs rLast
  refine Carbon.Reaches.assert_pure (φ := rLast.x0 = (coinsDrawU32 (List.drop (bOff + 252) tape)).1.zeroExtend 64)
    (by dsimp only [rLast]; sep_cancel) fun hx0_last => ?_
  dsimp only [rLast] at hx0_last
  refine reaches_coins_merge pl nextPtr dqTape tape (bOff + 252) 4 (bOff + 256) (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1708Atom 0x1708 0xbc 0x17c4#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ?_ ?_
  · simp only [rb1, dw, Nat.reduceMul,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
      BitVec.zero_or, zeroExtend64_truncate32, true_and]
    exact ⟨hx0_last, hsimd⟩
  · dsimp only [SeedSlots1708, dw, Nat.reduceMul]
    rw [← ptsToU32_pair_eq (spF + 0x5c#64), ← ptsToU32_pair_eq (spF + 0x64#64),
        ← ptsToU32_pair_eq (spF + 0x6c#64), ← ptsToU32_pair_eq (spF + 0x74#64),
        ← ptsToU32_pair_eq (spF + 0x7c#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame

/-! ## 4. 3 Stride-4 Scatter Windows (`+0x17c4..+0x197c`) & Stage 5 Assembly -/

private theorem reaches_forget_SeedSlots1588Hi_14c8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hperm : P ⊢ (SeedSlots1588Hi spF tape bOff ∗ SeedSlots14c8 spF tape bOff) ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit (spF + 0xec#64) 0xa4 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗
        ptsToUninit (spF + 0x1a8#64) 4 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [SeedSlots1588Hi, SeedSlots14c8, ptsToU32]
  refine reaches_forget_ptsTo (spF + 0xf0#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0xf8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x100#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x108#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x110#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x11c#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x120#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x128#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x130#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x138#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x140#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x148#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x150#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x158#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x164#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x168#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x170#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x178#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x180#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x188#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x190#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x198#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x1a8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine Reaches.mono_pre
    (P' := ptsToUninit (spF + 0xec#64) 0xa4 ∗ ptsToUninit (spF + 0x190#64) 0xc ∗
      ptsToUninit (spF + 0x1a8#64) 4 ∗ R) ?_ hk
  rw [ptsToUninit_add (addr := spF + 0xec#64) (m := 4) (n := 0xa0) (by decide),
      ptsToUninit_add (addr := (spF + 0xec#64) + 4#64) (m := 4) (n := 0x9c) (by decide),
      ptsToUninit_add (addr := ((spF + 0xec#64) + 4#64) + 4#64) (m := 4) (n := 0x98) (by decide),
      ptsToUninit_add (addr := (((spF + 0xec#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x94) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x90) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x8c) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x88) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x84) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x80) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x110#64) (m := 4) (n := 0x7c) (by decide),
      ptsToUninit_add (addr := (spF + 0x110#64) + 4#64) (m := 8) (n := 0x74) (by decide),
      ptsToUninit_add (addr := ((spF + 0x110#64) + 4#64) + 8#64) (m := 4) (n := 0x70) (by decide),
      ptsToUninit_add (addr := (((spF + 0x110#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x6c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x110#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x68) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x128#64) (m := 4) (n := 0x64) (by decide),
      ptsToUninit_add (addr := (spF + 0x128#64) + 4#64) (m := 4) (n := 0x60) (by decide),
      ptsToUninit_add (addr := ((spF + 0x128#64) + 4#64) + 4#64) (m := 4) (n := 0x5c) (by decide),
      ptsToUninit_add (addr := (((spF + 0x128#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x58) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x54) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x50) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x140#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := (spF + 0x140#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((spF + 0x140#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := (((spF + 0x140#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x38) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x158#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (spF + 0x158#64) + 4#64) (m := 8) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x158#64) + 4#64) + 8#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((spF + 0x158#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x158#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x170#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x170#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x170#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x170#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  rw [ptsToUninit_add (addr := spF + 0x190#64) (m := 4) (n := 8) (by decide),
      ptsToUninit_add (addr := (spF + 0x190#64) + 4#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `17c4..18a0`: packs bytes `0..22` and `59..63` and reclaims `SeedSlots1588Hi ∗ SeedSlots14c8`. -/
private theorem run_pack_17c4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF)
    (hx26 : rb.x26 = (dw tape bOff 59).zeroExtend 64)
    (hx22 : rb.x22 = (dw tape bOff 60).zeroExtend 64)
    (hx25 : rb.x25 = (dw tape bOff 61).zeroExtend 64)
    (hx27 : rb.x27 = (dw tape bOff 62).zeroExtend 64)
    (hx0 : rb.x0 = (dw tape bOff 63).zeroExtend 64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x17c4#64)
      (pl.atomAddr cliRunAtom.id + 0x18a0#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlots1588Hi spF tape bOff ∗ SeedSlots14c8 spF tape bOff ∗
        ptsToUninit (spF + 0x1750#64) 23 ∗
        ptsToUninit (spF + 0x178b#64) 5)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x1750#64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0xec#64) 0xa4 ∗
        ptsToUninit (spF + 0x190#64) 0xc ∗
        ptsToUninit (spF + 0x1a8#64) 4 ∗
        ptsTo (spF + 0x1750#64) .full
          [tb tape bOff 0, tb tape bOff 1, tb tape bOff 2, tb tape bOff 3,
           tb tape bOff 4, tb tape bOff 5, tb tape bOff 6, tb tape bOff 7,
           tb tape bOff 8, tb tape bOff 9, tb tape bOff 10, tb tape bOff 11,
           tb tape bOff 12, tb tape bOff 13, tb tape bOff 14, tb tape bOff 15,
           tb tape bOff 16, tb tape bOff 17, tb tape bOff 18, tb tape bOff 19,
           tb tape bOff 20, tb tape bOff 21, tb tape bOff 22] ∗
        ptsTo (spF + 0x178b#64) .full
          [tb tape bOff 59, tb tape bOff 60, tb tape bOff 61, tb tape bOff 62, tb tape bOff 63]) := by
  unfold ReachesAt
  have hrb : rb = { rb with
      sp := spF,
      x26 := (dw tape bOff 59).zeroExtend 64,
      x22 := (dw tape bOff 60).zeroExtend 64,
      x25 := (dw tape bOff 61).zeroExtend 64,
      x27 := (dw tape bOff 62).zeroExtend 64,
      x0 := (dw tape bOff 63).zeroExtend 64 } := by
    cases rb; dsimp only at hsp hx26 hx22 hx25 hx27 hx0; rw [hsp, hx26, hx22, hx25, hx27, hx0]
  rw [hrb]
  dsimp only [SeedSlots1588Hi, SeedSlots14c8]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1750#64) 23 (by decide),
      ptsToUninit_eq_uninitBytes (spF + 0x178b#64) 5 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub17c4Atom 0x17c4 0x00 cliRunSub17c4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xdc
  refine reaches_forget_SeedSlots1588Hi_14c8 spF tape bOff
    (by dsimp only [SeedSlots1588Hi, SeedSlots14c8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub17c4Atom 0x17c4 0xdc 0x18a0#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  conv_rhs =>
    rw [← ptsToU8List_eq_ptsTo (spF + 0x1750#64) _ (by simp),
        ← ptsToU8List_eq_ptsTo (spF + 0x178b#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

/-- Window `18a0..190c`: packs bytes `23..40` from `SeedSlots18a0` and reclaims `0x48` B. -/
private theorem run_pack_18a0
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x18a0#64)
      (pl.atomAddr cliRunAtom.id + 0x190c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlots18a0 spF tape bOff ∗ ptsToUninit (spF + 0x1767#64) 18)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x1750#64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0xa4#64) 0x48 ∗
        ptsTo (spF + 0x1767#64) .full
          [tb tape bOff 23, tb tape bOff 24, tb tape bOff 25, tb tape bOff 26,
           tb tape bOff 27, tb tape bOff 28, tb tape bOff 29, tb tape bOff 30,
           tb tape bOff 31, tb tape bOff 32, tb tape bOff 33, tb tape bOff 34,
           tb tape bOff 35, tb tape bOff 36, tb tape bOff 37, tb tape bOff 38,
           tb tape bOff 39, tb tape bOff 40]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]
  dsimp only [SeedSlots18a0, SeedSlots1648Hi, SeedSlots1588Lo]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1767#64) 18 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub18a0Atom 0x18a0 0x00 cliRunSub18a0Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x6c
  refine reaches_forget_u32_pair (spF + 0xa4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xac#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xb4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xbc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xc4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xcc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xd4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xdc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xe4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub18a0Atom 0x18a0 0x6c 0x190c#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  rw [ptsToUninit_add (addr := spF + 0xa4#64) (m := 8) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (spF + 0xa4#64) + 8#64) (m := 8) (n := 0x38) (by decide),
      ptsToUninit_add (addr := ((spF + 0xa4#64) + 8#64) + 8#64) (m := 8) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((spF + 0xa4#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xa4#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xa4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xa4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xa4#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x08) (by decide)]
  conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1767#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

/-- Window `190c..197c`: packs bytes `41..58` from `SeedSlots190c`, sets `x8 = spF + 0x4d0`, and reclaims `0x48` B. -/
private theorem run_pack_190c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x190c#64)
      (pl.atomAddr cliRunAtom.id + 0x197c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlots190c spF tape bOff ∗ ptsToUninit (spF + 0x1779#64) 18)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧
          rb1.x28 = rb.x28 ∧ rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x4d0#64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0x5c#64) 0x48 ∗
        ptsTo (spF + 0x1779#64) .full
          [tb tape bOff 41, tb tape bOff 42, tb tape bOff 43, tb tape bOff 44,
           tb tape bOff 45, tb tape bOff 46, tb tape bOff 47, tb tape bOff 48,
           tb tape bOff 49, tb tape bOff 50, tb tape bOff 51, tb tape bOff 52,
           tb tape bOff 53, tb tape bOff 54, tb tape bOff 55, tb tape bOff 56,
           tb tape bOff 57, tb tape bOff 58]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]
  dsimp only [SeedSlots190c, SeedSlots1708, SeedSlots1648Lo]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1779#64) 18 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub190cAtom 0x190c 0x00 cliRunSub190cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x70
  refine reaches_forget_u32_pair (spF + 0x5c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x64#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x6c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x74#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x7c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x84#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x8c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x94#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x9c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub190cAtom 0x190c 0x70 0x197c#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  rw [ptsToUninit_add (addr := spF + 0x5c#64) (m := 8) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (spF + 0x5c#64) + 8#64) (m := 8) (n := 0x38) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5c#64) + 8#64) + 8#64) (m := 8) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((spF + 0x5c#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5c#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x5c#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5c#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x5c#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x08) (by decide)]
  conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1779#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

private theorem stride4Bytes64_toList_eq (tape : List (BitVec 8)) (bOff : Nat) :
    (stride4Bytes64 tape bOff).toList =
      [tb tape bOff 0, tb tape bOff 1, tb tape bOff 2, tb tape bOff 3,
       tb tape bOff 4, tb tape bOff 5, tb tape bOff 6, tb tape bOff 7,
       tb tape bOff 8, tb tape bOff 9, tb tape bOff 10, tb tape bOff 11,
       tb tape bOff 12, tb tape bOff 13, tb tape bOff 14, tb tape bOff 15,
       tb tape bOff 16, tb tape bOff 17, tb tape bOff 18, tb tape bOff 19,
       tb tape bOff 20, tb tape bOff 21, tb tape bOff 22] ++
      [tb tape bOff 23, tb tape bOff 24, tb tape bOff 25, tb tape bOff 26,
       tb tape bOff 27, tb tape bOff 28, tb tape bOff 29, tb tape bOff 30,
       tb tape bOff 31, tb tape bOff 32, tb tape bOff 33, tb tape bOff 34,
       tb tape bOff 35, tb tape bOff 36, tb tape bOff 37, tb tape bOff 38,
       tb tape bOff 39, tb tape bOff 40] ++
      [tb tape bOff 41, tb tape bOff 42, tb tape bOff 43, tb tape bOff 44,
       tb tape bOff 45, tb tape bOff 46, tb tape bOff 47, tb tape bOff 48,
       tb tape bOff 49, tb tape bOff 50, tb tape bOff 51, tb tape bOff 52,
       tb tape bOff 53, tb tape bOff 54, tb tape bOff 55, tb tape bOff 56,
       tb tape bOff 57, tb tape bOff 58] ++
      [tb tape bOff 59, tb tape bOff 60, tb tape bOff 61, tb tape bOff 62, tb tape bOff 63] := by
  rfl

/-- Stage 5 of the `Call::Keygen` prelude (`cliRunAtom + 0x14c8..+0x197c`, `C12b`): executes
`64 × Coins::next_u32` (advancing `CoinsState` from byte offset `132` to `388`) and scatters the
low byte of each draw into `[spF + 0x1750 .. spF + 0x1790)` = `(stride4Bytes64 tape 132).toList`,
setting `x0 = spF + 0x1750` and `x8 = spF + 0x4d0` while preserving `sp, x29, x19, x20, x21, x23,
x24, x28, RunSimdSaved` and reclaiming all temporary spill slots (`[spF + 0x5c..0x190)`,
`[spF + 0x190..0x19c)`, `[spF + 0x1a8..0x1ac)`). -/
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
  let _ := hsp_bnd
  unfold ReachesAt
  refine Reaches.mono_pre
    (P' := ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
      (ptsToUninit (spF + 0x5c#64) 0x2c ∗ ptsToUninit (spF + 0x88#64) 0x40 ∗
        ptsToUninit (spF + 0xc8#64) 0x60 ∗ ptsToUninit (spF + 0x128#64) 0x68) ∗
      ptsToUninit (spF + 0x190#64) 0xc ∗
      ptsToUninit (spF + 0x1a8#64) 4 ∗
      (ptsToUninit (spF + 0x1750#64) 23 ∗ ptsToUninit (spF + 0x1767#64) 18 ∗
        ptsToUninit (spF + 0x1779#64) 18 ∗ ptsToUninit (spF + 0x178b#64) 5) ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132))
    (by
      rw [ptsToUninit_add (addr := spF + 0x5c#64) (m := 0x2c) (n := 0x108) (by decide),
          ptsToUninit_add (addr := (spF + 0x5c#64) + 0x2c#64) (m := 0x40) (n := 0xc8) (by decide),
          ptsToUninit_add (addr := ((spF + 0x5c#64) + 0x2c#64) + 0x40#64) (m := 0x60) (n := 0x68) (by decide)]
      rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 23) (n := 41) (by decide),
          ptsToUninit_add (addr := (spF + 0x1750#64) + 23#64) (m := 18) (n := 23) (by decide),
          ptsToUninit_add (addr := ((spF + 0x1750#64) + 23#64) + 18#64) (m := 18) (n := 5) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) ?_
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_14c8 hpl hctx rb0 rb spF nextPtr dqTape tape 132 remCap
      (by decide) hsp_al hstack hsp hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h1_sp, h1_fp, h1_x19, h1_x20, h1_x21, h1_x23, h1_x24, h1_x28, h1_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1588 hpl hctx rb0 rb1 spF nextPtr dqTape tape 132 remCap
      (by decide) hsp_al hstack h1_sp h1_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x24, h2_x28, h2_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1648 hpl hctx rb0 rb2 spF nextPtr dqTape tape 132 remCap
      (by decide) hsp_al hstack h2_sp h2_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h3_sp, h3_fp, h3_x19, h3_x20, h3_x21, h3_x23, h3_x24, h3_x28, h3_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1708 hpl hctx rb0 rb3 spF nextPtr dqTape tape 132 remCap
      (by decide) hsp_al hstack h3_sp h3_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb4
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h4_sp, h4_fp, h4_x19, h4_x20, h4_x21, h4_x23, h4_x24, h4_x28,
    h4_x26, h4_x22, h4_x25, h4_x27, h4_x0, h4_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_pack_17c4 (ctx := ctx) rb0 rb4 spF tape 132 hsp_al h4_sp
      h4_x26 h4_x22 h4_x25 h4_x27 h4_x0 h4_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb5
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, h5_x24, h5_x28,
    h5_x0, h5_x8, h5_simd⟩
  refine reaches_bind_framed
    (by
      unfold SeedSlots18a0
      rw [← ptsToU32_pair_eq (spF + 0xc4#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame; exact Entails.rfl)
    (run_pack_18a0 (ctx := ctx) rb0 rb5 spF tape 132 hsp_al h5_sp h5_x8 h5_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb6
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x23, h6_x24, h6_x28,
    h6_x0, h6_x8, h6_simd⟩
  refine reaches_bind_framed
    (by
      unfold SeedSlots190c
      rw [← ptsToU32_pair_eq (spF + 0x84#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame; exact Entails.rfl)
    (run_pack_190c (ctx := ctx) rb0 rb6 spF tape 132 hsp_al h6_sp h6_x8 h6_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb7
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h7_sp, h7_fp, h7_x19, h7_x20, h7_x21, h7_x23, h7_x24, h7_x28,
    h7_x0, h7_x8, h7_simd⟩
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb7)
  refine pure_sepConj_intro_left ?_ ?_
  · refine ⟨h7_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7_x8, h7_simd⟩
    · rw [h7_fp, h6_fp, h5_fp, h4_fp, h3_fp, h2_fp, h1_fp]
    · rw [h7_x19, h6_x19, h5_x19, h4_x19, h3_x19, h2_x19, h1_x19]
    · rw [h7_x20, h6_x20, h5_x20, h4_x20, h3_x20, h2_x20, h1_x20]
    · rw [h7_x21, h6_x21, h5_x21, h4_x21, h3_x21, h2_x21, h1_x21]
    · rw [h7_x23, h6_x23, h5_x23, h4_x23, h3_x23, h2_x23, h1_x23]
    · rw [h7_x24, h6_x24, h5_x24, h4_x24, h3_x24, h2_x24, h1_x24]
    · rw [h7_x28, h6_x28, h5_x28, h4_x28, h3_x28, h2_x28, h1_x28]
    · rw [h7_x0, h6_x0, h5_x0]
  · rw [stride4Bytes64_toList_eq]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    rw [ptsToUninit_add (addr := spF + 0x5c#64) (m := 0x48) (n := 0xec) (by decide),
        ptsToUninit_add (addr := (spF + 0x5c#64) + 0x48#64) (m := 0x48) (n := 0xa4) (by decide)]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
