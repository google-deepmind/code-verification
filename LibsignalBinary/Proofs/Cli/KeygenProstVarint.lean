/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.SpqrSendVarint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPlacement -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenVarintDecomp
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# `prost::encoding::varint::encode_varint::<Vec<u8>>` (`C002`) Pre-Reserved Proof (`Cli.KeygenProstVarint`)

ProofLib V5 (Tier-1 `BufReaches`) proof of `cli_encode_varint_cap_atom_ok` and
`cli_encode_varint_cap_sym_ok` (`C07`, `244` insns, zero heap allocations) for
`cliEncodeVarintAtom` against `prostEncodeVarintCapSpec` for all `val.toNat < 2 ^ 63`.

LLVM IPSCCP eliminated the 10th-byte `tbz x0, #0x3f` branch in the crate-local
`libsignal_cli` monomorphization (`244` insns vs `247` in `ratchetEncodeVarintAtom`)
because all 4 call sites in `C001` (`SignedPreKeyRecordStructure::encode_to_vec`) pass
`u32` IDs or `Vec::len() < 2 ^ 63`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.KeygenProstVarint

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit Reaches emp
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open ProofLib.V4 (AllocaId BlockId V4Block V4Fn Val)
open ProofLib.V4.Tactics (val_decodeLE_w64 val_encodeLE_w64)
open ProofLib.Arm64.V4 (
  Arm64AtomHints Arm64AtomBlockHint Arm64EnvCtx
  Arm64AbiLowerSoundTermNoTpidr AtomLiveVeneersLoaded isLiveAtomOffset
  checkArm64Atom fnUsesTlsBase readCallConvArgs
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
  atomLiveVeneersLoaded_of_relocs
)
open ProofLib.Core.V5 (
  BufCell BufMem BufReaches Mem2RegPlan RegEnv
  checkMem2Reg_empty initRegs interpBufMem promoteFn leBytes64_len
)
open ProofLib.Arm64.V5 (bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_conseq)
open GeneratedLean.VDec.CliV5KeygenVarintDecomp (
  cliKeygenVarint_cc cliKeygenVarint_ccTable cliKeygenVarint_hints cliKeygenVarint_l1
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at ptsTo_append_at
  encodeVarint_len_pos bv64_ofNat_add_one
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv_shr_shr shr7_lt_80_iff shr14_lt_80_iff shr_lt_80_iff_next_zero
  encodeVarint_1 encodeVarint_step encodeVarint_term
  hs_4000_iff hs_200000_iff rem_pos
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx cliEncodeVarintAtom cliEncodeVarintSym
)

-- ---------------------------------------------------------------------------
-- 1. Dead-slow-path V5 certificate (0 live calls, CodeAtomLoaded-only)
-- ---------------------------------------------------------------------------

private def evDeadBids : List Nat := [4, 8, 12, 16, 22, 23, 29, 30, 31, 34]

private def evHintsDead : Arm64AtomHints := {
  cliKeygenVarint_hints with
  callees := []
  blocks := cliKeygenVarint_hints.blocks.zipIdx.map fun (p : Arm64AtomBlockHint × Nat) =>
    if evDeadBids.contains p.2 then { p.1 with dead := true } else p.1
}

private def evFnDead : V4Fn := {
  cliKeygenVarint_l1 with
  blocks := cliKeygenVarint_l1.blocks.zipIdx.map fun (p : V4Block × Nat) =>
    if evDeadBids.contains p.2 then { p.1 with ops := [], term := .unreachable } else p.1
}

private theorem ev_atom_dead_ok :
    checkArm64Atom cliEncodeVarintAtom cliKeygenVarint_ccTable evHintsDead evFnDead = true := by
  decide +kernel

private theorem ev_no_tls : fnUsesTlsBase evFnDead = false := by
  decide +kernel

private theorem ev_no_live_call_reloc :
    ∀ r ∈ cliEncodeVarintAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → ¬ isLiveAtomOffset evHintsDead r.offset := by
  unfold isLiveAtomOffset
  decide +kernel

private theorem ev_lowerSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded cliEncodeVarintAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) cliKeygenVarint_ccTable)
      cliKeygenVarint_cc 48 .sysv evFnDead := by
  have hven : ctx ⊢ AtomLiveVeneersLoaded cliEncodeVarintAtom evHintsDead pl :=
    (by sep_cancel : ctx ⊢ emp).trans (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive =>
      False.elim (ev_no_live_call_reloc r hr hk hlive))
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit cliEncodeVarintAtom pl ctx cliKeygenVarint_ccTable cliKeygenVarint_cc
    evHintsDead evFnDead (Arm64EnvCtx.empty (fun _ => 0#64) cliKeygenVarint_ccTable)
    (by decide)
    (by intro l hl; simp [ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, cliKeygenVarint_cc] at hl ⊢; grind)
    ev_no_tls hctx hven ev_atom_dead_ok
    (fun _ _ _ _ hmem => nomatch hmem)

-- ---------------------------------------------------------------------------
-- 2. Pure bitvector, list, and BufCell helpers
-- ---------------------------------------------------------------------------

private def mkB (val : BitVec 64) (k : Nat) : BitVec 8 :=
  (val >>> k).truncate 8 ||| 0x80#8

private def evPrefix (val : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => evPrefix val n ++ [mkB val (7 * n)]

private theorem evPrefix_length (val : BitVec 64) : ∀ n, (evPrefix val n).length = n
  | 0 => rfl
  | n + 1 => by simp only [evPrefix, List.length_append, List.length_singleton, evPrefix_length val n]

private theorem evPrefix_append_cons (val : BitVec 64) (n : Nat) (rest : List (BitVec 8)) :
    evPrefix val n ++ mkB val (7 * n) :: rest = evPrefix val (n + 1) ++ rest := by
  simp only [evPrefix, List.append_assoc, List.singleton_append]

private theorem list_set_take_succ :
    ∀ (xs : List (BitVec 8)) (k : Nat) (b : BitVec 8),
      k < xs.length → (xs.set k b).take (k + 1) = xs.take k ++ [b]
  | [], _, _, hk => by simp at hk
  | _ :: _, 0, _, _ => by simp
  | x :: xs, k + 1, b, hk => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_take_succ xs k b (by simp at hk; omega))

private theorem shr56_lt_80_of_lt_pow63 {v : BitVec 64} (hv : v.toNat < 2 ^ 63) :
    (v >>> 56) < 0x80#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change v.toNat / 2 ^ 56 < 128; omega

private theorem ev_trunc_or80_64 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  ext i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_setWidth, BitVec.toNat_or, Nat.testBit_mod_two_pow, Nat.testBit_or,
    hi, show i < 64 by omega, show i < 32 by omega, decide_true, Bool.true_and]
  have h80 : Nat.testBit (0xffffff80#32).toNat i = Nat.testBit (0x80#8).toNat i := by
    interval_cases i <;> decide
  rw [h80]

private theorem ev_trunc_or80_lsr32 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 ((BitVec.truncate 32 v >>> k) ||| 0xffffff80#32)) =
      mkB v k := by
  unfold mkB
  ext i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ushiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftRight,
    hi, show i < 64 by omega, show k + i < 32 by omega, decide_true, Bool.true_and]
  have h80 : Nat.testBit (0xffffff80#32).toNat i = Nat.testBit (0x80#8).toNat i := by
    interval_cases i <;> decide
  rw [h80]

private theorem ule_iff_not_lt {a b : BitVec 64} : a.ule b = true ↔ ¬ b < a := by
  rw [BitVec.ule, BitVec.lt_def]; simp

private theorem not_ule_iff_lt {a b : BitVec 64} : (!a.ule b) = true ↔ b < a := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ule_iff_not_lt, Classical.not_not]

private theorem bv64_sub_eq_zero_false {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n == 0#64) = true) : False := by
  have heq : BitVec.ofNat 64 cap - BitVec.ofNat 64 n = 0#64 := eq_of_beq h
  have h2 : BitVec.ofNat 64 cap = BitVec.ofNat 64 n := by
    have := congrArg (· + BitVec.ofNat 64 n) heq
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
  have h3 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_ofNat] at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

private theorem bufCell_read_u64 (base v : BitVec 64) :
    (BufCell.init base .full (leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  have hlen : (leBytes64 v).length = 8 := leBytes64_len v
  have h := BufCell.read_init_zero base .full (leBytes64 v) .w64
    (by omega) (by change 8 ≤ _; omega)
  rw [h]; congr 1
  rw [List.take_of_length_le (by change _ ≤ 8; omega)]
  exact val_decodeLE_w64 v

private theorem bufCell_write_u64 (base vOld vNew : BitVec 64) :
    (BufCell.init base .full (leBytes64 vOld)).write base .w64 (.int .w64 vNew) =
      some [.init base .full (leBytes64 vNew)] := by
  have hlen : (leBytes64 vOld).length = 8 := leBytes64_len vOld
  have h := BufCell.write_init_zero base (leBytes64 vOld) .w64 (.int .w64 vNew)
    (by omega) (by change 8 ≤ _; omega)
  rw [h]
  simp only [ProofLib.Core.V5.updateBytes, val_encodeLE_w64, List.take_zero, List.nil_append,
    Nat.zero_add, leBytes64_len]
  rw [List.drop_of_length_le (by omega), List.append_nil]

-- ---------------------------------------------------------------------------
-- 3. Tier-1 BufReaches cutpoint table
-- ---------------------------------------------------------------------------

private abbrev evVecMem (vecPtr bufPtr : BitVec 64) (cap curLen : Nat)
    (curBuf : List (BitVec 8)) : BufMem :=
  [ .init vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)),
    .init (vecPtr + 8#64) .full (leBytes64 bufPtr),
    .init (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 curLen)),
    .init bufPtr .full curBuf ]

private def evCutBlocks : List BlockId := [0, 1, 5, 9, 13, 17, 24, 26, 32, 20]

private abbrev evStageInv (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (k stage : Nat) (expectedVs vs : List Val) (m : BufMem) : Prop :=
  ∃ curBuf : List (BitVec 8),
    k = 9 - stage ∧
    vs = expectedVs ∧
    m = evVecMem vecPtr bufPtr cap (bs.length + stage) curBuf ∧
    curBuf.length = bs.length + (encodeVarint val).length ∧
    curBuf.take (bs.length + stage) = bs ++ evPrefix val stage ∧
    encodeVarint val = evPrefix val stage ++ encodeVarintAux (10 - stage) (val >>> (7 * stage)) ∧
    ¬ (val >>> (7 * stage)) < 0x80#64

private def evInv (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (b : BlockId) (vs : List Val) (_rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  match b with
  | 0 =>
    ∃ curBuf : List (BitVec 8),
      k = 10 ∧
      vs = [.int .w64 val, .int .w64 vecPtr] ∧
      m = evVecMem vecPtr bufPtr cap bs.length curBuf ∧
      curBuf.length = bs.length + (encodeVarint val).length ∧
      curBuf.take bs.length = bs
  | 1 => evStageInv val vecPtr bufPtr cap bs k 0
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 0)), .int .w64 (BitVec.ofNat 64 cap)] vs m
  | 5 => evStageInv val vecPtr bufPtr cap bs k 1
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr] vs m
  | 9 => evStageInv val vecPtr bufPtr cap bs k 2
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 2)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr] vs m
  | 13 => evStageInv val vecPtr bufPtr cap bs k 3
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 3)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 (val >>> 28)] vs m
  | 17 => evStageInv val vecPtr bufPtr cap bs k 4
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 4)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr,
       .int .w64 (val >>> 35), .int .w64 (val >>> 28)] vs m
  | 24 => evStageInv val vecPtr bufPtr cap bs k 5
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 5)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr,
       .int .w64 (val >>> 35), .int .w64 (val >>> 42)] vs m
  | 26 => evStageInv val vecPtr bufPtr cap bs k 6
      [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 6)), .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 (val >>> 49), .int .w64 (val >>> 42)] vs m
  | 32 => evStageInv val vecPtr bufPtr cap bs k 7
      [.int .w64 (val >>> 56), .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 7)), .int .w64 (BitVec.ofNat 64 cap),
       .int .w64 (val >>> 49), .int .w64 bufPtr] vs m
  | 20 =>
    ∃ stage : Nat, ∃ lastVal : BitVec 64, ∃ curBuf : List (BitVec 8),
      k = 1 ∧
      vs = [.int .w64 lastVal, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + stage)), .int .w64 (BitVec.ofNat 64 cap)] ∧
      m = evVecMem vecPtr bufPtr cap (bs.length + stage) curBuf ∧
      curBuf.length = bs.length + (encodeVarint val).length ∧
      curBuf.take (bs.length + stage) = bs ++ evPrefix val stage ∧
      encodeVarint val = evPrefix val stage ++ [lastVal.truncate 8]
  | _ => False

set_option hygiene false in
local macro "ev_stage_preamble" "(" stage:num "," shNext:num "," remFuel:num ")" : tactic =>
  `(tactic| (
    rename_i _ _ _ _ _ hJump hInv
    rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake, henc, hge⟩
    have hencStep : encodeVarint val = evPrefix val ($stage + 1) ++ encodeVarintAux $remFuel (val >>> $shNext) := by
      rw [henc, encodeVarint_step hge, bv_shr_shr]; exact evPrefix_append_cons val $stage _
    have hrem := rem_pos $remFuel (val >>> $shNext)
    have hltCap : bs.length + $stage < cap := by rw [hencStep, List.length_append, evPrefix_length] at hfit; omega
    have hltBuf : bs.length + $stage < curBuf.length := by rw [hlen, hencStep, List.length_append, evPrefix_length]; omega
    buf_enter; buf_pure; buf_branch
    · rename_i hcap; exfalso; exact bv64_sub_eq_zero_false hltCap hcap63 hcap
    buf_enter; buf_pure))

set_option hygiene false in
local macro "ev_set_facts" "(" stage:num "," shCur:num ")" : tactic =>
  `(tactic| (
    have hlen' : (curBuf.set (bs.length + $stage) (mkB val $shCur)).length = bs.length + (encodeVarint val).length := by
      rw [List.length_set, hlen]
    have htake' : (curBuf.set (bs.length + $stage) (mkB val $shCur)).take (bs.length + ($stage + 1)) = bs ++ evPrefix val ($stage + 1) := by
      rw [list_set_take_succ curBuf _ _ hltBuf, htake]; simp only [evPrefix, List.append_assoc]))

set_option hygiene false in
local macro "ev_go_next" "(" nb:num "," nk:num "," stage:num "," shCur:num "," byteRw:term "," hge':term ")" : tactic =>
  `(tactic| (
    exact hJump $nb (by decide) _ _ _ $nk (by omega)
      ⟨curBuf.set (bs.length + $stage) (mkB val $shCur), rfl,
       by simp only [bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64), Nat.add_assoc, Nat.add_zero],
       by simp only [evVecMem, $byteRw:term, mkB, BitVec.ushiftRight_zero,
            bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64), Nat.add_assoc, Nat.add_zero,
            List.cons_append, List.nil_append],
       hlen', htake', hencStep, $hge'⟩))

set_option hygiene false in
local macro "ev_go_done" "(" stage:num "," shCur:num "," shNext:num "," byteRw:term "," hlt':term ")" : tactic =>
  `(tactic| (
    buf_enter; buf_pure
    exact hJump 20 (by decide) _ _ _ 1 (by omega)
      ⟨$stage + 1, val >>> $shNext, curBuf.set (bs.length + $stage) (mkB val $shCur), rfl,
       by simp only [bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64), Nat.add_assoc, Nat.add_zero],
       by simp only [evVecMem, $byteRw:term, mkB, BitVec.ushiftRight_zero,
            bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64), Nat.add_assoc, Nat.add_zero,
            List.cons_append, List.nil_append],
       hlen', htake', by rw [hencStep, encodeVarint_term $hlt']⟩))

private theorem ev_bufReaches
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs initBs : List (BitVec 8))
    (ab : AllocaId → BitVec 64)
    (hval63 : val.toNat < 2 ^ 63)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hcap63 : cap < 2 ^ 63)
    (hinit : initBs.length = (encodeVarint val).length) :
    BufReaches (promoteFn evFnDead Mem2RegPlan.empty) (fun _ => 0#64) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [] nrs) ∧
        m' = evVecMem vecPtr bufPtr cap
               (bs.length + (encodeVarint val).length) (bs ++ encodeVarint val))
      0 [.int .w64 val, .int .w64 vecPtr] (initRegs Mem2RegPlan.empty)
      (evVecMem vecPtr bufPtr cap bs.length (bs ++ initBs)) := by
  refine BufReaches.of_cfgTable_blocks evCutBlocks
    (evInv val vecPtr bufPtr cap bs) ?_ 0 (by decide) _ _ _ 10
    ⟨bs ++ initBs, rfl, rfl, rfl, by simp only [List.length_append, hinit],
      by simp only [List.take_left]⟩
  v5_cfg_cases [0, 1, 5, 9, 13, 17, 24, 26, 32, 20]
  · -- b0: entry
    rename_i _ _ _ _ _ hJump hInv
    rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake⟩
    buf_enter; buf_pure
    buf_load 2; · exact bufCell_read_u64 _ _
    buf_load 0; · exact bufCell_read_u64 _ _
    buf_pure; buf_branch
    · rename_i hbr
      exact hJump 20 (by decide) _ _ _ 1 (by omega)
        ⟨0, val, curBuf, rfl, by simp only [Nat.add_zero], by simp only [Nat.add_zero],
         hlen, by simp only [Nat.add_zero, evPrefix, List.append_nil]; exact htake,
         by simp only [evPrefix, List.nil_append]; exact encodeVarint_1 (not_ule_iff_lt.mp hbr)⟩
    · rename_i hbr
      have hnlt : ¬ val < 0x80#64 := fun h => hbr (not_ule_iff_lt.mpr h)
      exact hJump 1 (by decide) _ _ _ 9 (by omega)
        ⟨curBuf, rfl, by simp only [Nat.add_zero], by simp only [Nat.add_zero],
         hlen, by simp only [Nat.add_zero, evPrefix, List.append_nil]; exact htake,
         by simp only [evPrefix, List.nil_append, Nat.mul_zero, BitVec.ushiftRight_zero]; rfl,
         by simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using hnlt⟩
  · -- b1 (stage 0) -> b2 -> b5 / b3 -> b20
    ev_stage_preamble (0, 7, 9)
    buf_load 1; · exact bufCell_read_u64 _ _
    buf_pure; buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 0) _ (by omega) hltBuf
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (0, 0); buf_branch
    · rename_i hbr
      ev_go_next (5, 8, 0, 0, ev_trunc_or80_64, (hs_4000_iff val).mp (ule_iff_not_lt.mp hbr))
    · rename_i hbr
      ev_go_done (0, 0, 7, ev_trunc_or80_64, (shr7_lt_80_iff val).mpr (by by_contra h; exact hbr (ule_iff_not_lt.mpr h)))
  · -- b5 (stage 1) -> b6 -> b9 / b7 -> b20
    ev_stage_preamble (1, 14, 8)
    buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 1) _ (by omega) hltBuf
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (1, 7); buf_branch
    · rename_i hbr
      ev_go_next (9, 7, 1, 7, ev_trunc_or80_lsr32 val 7 (by decide), (hs_200000_iff val).mp (ule_iff_not_lt.mp hbr))
    · rename_i hbr
      ev_go_done (1, 7, 14, ev_trunc_or80_lsr32 val 7 (by decide), (shr14_lt_80_iff val).mpr (by by_contra h; exact hbr (ule_iff_not_lt.mpr h)))
  · -- b9 (stage 2) -> b10 -> b13 / b11 -> b20
    ev_stage_preamble (2, 21, 7)
    buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 2) _ (by omega) hltBuf
    buf_pure; buf_load 0; · exact bufCell_read_u64 _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (2, 14); buf_branch
    · rename_i hbr
      ev_go_next (13, 6, 2, 14, ev_trunc_or80_lsr32 val 14 (by decide), mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (bne_iff_ne.mp hbr))
    · rename_i hbr
      ev_go_done (2, 14, 21, ev_trunc_or80_lsr32 val 14 (by decide), (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by by_contra h; exact hbr (bne_iff_ne.mpr h)))
  · -- b13 (stage 3) -> b14 -> b17 / b15 -> b20
    ev_stage_preamble (3, 28, 6)
    buf_load 1; · exact bufCell_read_u64 _ _
    buf_pure; buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 3) _ (by omega) hltBuf
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (3, 21); buf_branch
    · rename_i hbr
      ev_go_next (17, 5, 3, 21, ev_trunc_or80_lsr32 val 21 (by decide), mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (bne_iff_ne.mp hbr))
    · rename_i hbr
      ev_go_done (3, 21, 28, ev_trunc_or80_lsr32 val 21 (by decide), (shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by by_contra h; exact hbr (bne_iff_ne.mpr h)))
  · -- b17 (stage 4) -> b18 -> b24 / b19 -> b20
    ev_stage_preamble (4, 35, 5)
    buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 4) _ (by omega) hltBuf
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (4, 28); buf_branch
    · rename_i hbr
      ev_go_next (24, 4, 4, 28, ev_trunc_or80_64, mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (bne_iff_ne.mp hbr))
    · rename_i hbr
      ev_go_done (4, 28, 35, ev_trunc_or80_64, (shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by by_contra h; exact hbr (bne_iff_ne.mpr h)))
  · -- b24 (stage 5) -> b25 -> b15 (eq 0) / b26 (ne 0)
    ev_stage_preamble (5, 42, 4)
    buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 5) _ (by omega) hltBuf
    buf_pure; buf_load 0; · exact bufCell_read_u64 _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (5, 35); buf_branch
    · rename_i hbr
      ev_go_done (5, 35, 42, ev_trunc_or80_64, (shr_lt_80_iff_next_zero val 42 (by decide)).mpr (eq_of_beq hbr))
    · rename_i hbr
      ev_go_next (26, 3, 5, 35, ev_trunc_or80_64, mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (fun h => hbr (beq_iff_eq.mpr h)))
  · -- b26 (stage 6) -> b27 -> b32 / b28 -> b20
    ev_stage_preamble (6, 49, 3)
    buf_load 1; · exact bufCell_read_u64 _ _
    buf_pure; buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 6) _ (by omega) hltBuf
    buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
    buf_pure; ev_set_facts (6, 42); buf_branch
    · rename_i hbr
      ev_go_next (32, 2, 6, 42, ev_trunc_or80_64, mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (bne_iff_ne.mp hbr))
    · rename_i hbr
      ev_go_done (6, 42, 49, ev_trunc_or80_64, (shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by by_contra h; exact hbr (bne_iff_ne.mpr h)))
  · -- b32 (stage 7) -> b33 -> b20 (val < 2^63 implies val >>> 56 < 0x80)
    rename_i _ _ _ _ _ hJump hInv
    rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake, henc, hge⟩
    have henc8 : encodeVarint val = evPrefix val 8 ++ [(val >>> 56).truncate 8] := by
      rw [henc, encodeVarint_step hge, bv_shr_shr, encodeVarint_term (shr56_lt_80_of_lt_pow63 hval63)]
      exact evPrefix_append_cons val 7 _
    have hltCap : bs.length + 7 < cap := by rw [henc8, List.length_append, evPrefix_length, List.length_singleton] at hfit; omega
    have hltBuf : bs.length + 7 < curBuf.length := by rw [hlen, henc8, List.length_append, evPrefix_length, List.length_singleton]; omega
    buf_enter; buf_pure; buf_branch
    · rename_i hcap; exfalso; exact bv64_sub_eq_zero_false hltCap hcap63 hcap
    · buf_enter; buf_pure
      buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + 7) _ (by omega) hltBuf
      buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
      buf_br
      have hlen' : (curBuf.set (bs.length + 7) (mkB val 49)).length = bs.length + (encodeVarint val).length := by rw [List.length_set, hlen]
      have htake' : (curBuf.set (bs.length + 7) (mkB val 49)).take (bs.length + 8) = bs ++ evPrefix val 8 := by
        rw [list_set_take_succ curBuf _ _ hltBuf, htake]; simp only [evPrefix, List.append_assoc]
      exact hJump 20 (by decide) _ _ _ 1 (by omega)
        ⟨8, val >>> 56, curBuf.set (bs.length + 7) (mkB val 49), rfl,
         by simp only [bv64_ofNat_add_one (by omega : bs.length + 7 + 1 < 2 ^ 64), Nat.add_assoc],
         by simp only [evVecMem, ev_trunc_or80_64, mkB,
              bv64_ofNat_add_one (by omega : bs.length + 7 + 1 < 2 ^ 64), Nat.add_assoc,
              List.cons_append, List.nil_append],
         hlen', htake', henc8⟩
  · -- b20 (final byte) -> b21 -> ret []
    rename_i _ _ _ _ _ _ hInv
    rcases hInv with ⟨stage, lastVal, curBuf, rfl, rfl, rfl, hlen, htake, henc⟩
    have hvLen : (encodeVarint val).length = stage + 1 := by
      rw [henc, List.length_append, evPrefix_length, List.length_singleton]
    have hltCap : bs.length + stage < cap := by omega
    have hltBuf : bs.length + stage < curBuf.length := by omega
    buf_enter; buf_pure; buf_branch
    · rename_i hcap; exfalso; exact bv64_sub_eq_zero_false hltCap hcap63 hcap
    · buf_enter; buf_pure
      buf_load 1; · exact bufCell_read_u64 _ _
      buf_pure; buf_store 3; · exact BufCell.write_init_w8 _ _ (bs.length + stage) _ (by omega) hltBuf
      buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
      buf_ret
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hfinalBuf : curBuf.set (bs.length + stage) (lastVal.truncate 8) = bs ++ encodeVarint val := by
        have hlenEq : (curBuf.set (bs.length + stage) (lastVal.truncate 8)).length = bs.length + stage + 1 := by
          rw [List.length_set, hlen, hvLen]; omega
        rw [← List.take_of_length_le (Nat.le_of_eq hlenEq),
          list_set_take_succ curBuf _ _ hltBuf, htake, henc, List.append_assoc]
      simp only [evVecMem, List.cons_append, List.nil_append,
        bv64_ofNat_add_one (by omega : bs.length + stage + 1 < 2 ^ 64),
        show bs.length + stage + 1 = bs.length + (encodeVarint val).length by omega, hfinalBuf]

-- ---------------------------------------------------------------------------
-- 4. ABI wrapper & public theorems
-- ---------------------------------------------------------------------------

private theorem abiCallOk_pre_materialize_uninit
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {spec : AbiSpec} {addr : BitVec 64} {len : Nat} {P : MachineRegs → SepProp}
    (hPre : ∀ rb, spec.pre rb ⊢ ptsToUninit addr len ∗ P rb)
    (hBody : ∀ initBs : List (BitVec 8), initBs.length = len →
      AbiCallOk onExit entry ctx
        { spec with pre := fun rb => ptsTo addr .full initBs ∗ P rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb avail hsp hneed
  refine Reaches.mono_pre
    ((AtomSep.sepConj_mono (Entails.refl _)
      (AtomSep.sepConj_mono (Entails.refl _)
        (AtomSep.sepConj_mono (Entails.refl _) (hPre rb)))).trans (by sep_perm))
    (Reaches.materialize_uninit
      (R := ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp avail ∗ P rb)
      addr len fun initBs hlen =>
        Reaches.mono_pre (by dsimp only; sep_perm) (hBody initBs hlen rb avail hsp hneed))

private theorem cli_encode_varint_cap_code_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hval63 : val.toNat < 2 ^ 63)
    (hctx : ctx ⊢ CodeAtomLoaded cliEncodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
  let tailUninit : SepProp :=
    ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + (encodeVarint val).length))
      (cap - (bs.length + (encodeVarint val).length))
  let vecHdr : SepProp :=
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length)
  let capSide : Prop :=
    bs.length + (encodeVarint val).length ≤ cap ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
    cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
  refine abiCallOk_pre_materialize_uninit
    (addr := bufPtr + BitVec.ofNat 64 bs.length)
    (len := (encodeVarint val).length)
    (P := fun rb => ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ capSide⌝ ∗ vecHdr ∗ ptsTo bufPtr .full bs ∗ tailUninit)
    ?_ ?_
  · intro rb
    dsimp only [prostEncodeVarintCapSpec, vecHdr, tailUninit, capSide]
    apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hfit⟩
    unfold SpqrByteVecCapOwn
    apply pure_sepConj_elim_left; rintro ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩
    have hc0 : cap ≠ 0 := by omega
    simp only [hc0, ↓reduceIte]
    rw [uninit_split_at bufPtr bs.length (encodeVarint val).length cap hfit hbufBd]
    refine (pure_sepConj_intro_left (φ := rb.x0 = val ∧ rb.x1 = vecPtr ∧ capSide)
      ⟨hx0, hx1, hfit, hvec24, hcap63, hbufNe, hbufBd⟩ (Entails.refl _)).trans ?_
    sep_perm
  · intro initBs hinit
    refine abiCallOk_of_funcIR_buf_noTpidr_conseq
      (plan := Mem2RegPlan.empty) (checkMem2Reg_empty evFnDead) rfl
      (by dsimp only [prostEncodeVarintCapSpec]; omega)
      (ev_lowerSound hctx)
      { cc := 0
        pre := fun args =>
          ⌜args = [.int .w64 val, .int .w64 vecPtr] ∧ capSide⌝ ∗
          vecHdr ∗ ptsTo bufPtr .full (bs ++ initBs) ∗ tailUninit
        post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) }
      ?_ (fun _ _ => Entails.refl _) ?_
    · intro rb
      refine (by sep_perm :
        (ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full initBs ∗
          ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ capSide⌝ ∗ vecHdr ∗ ptsTo bufPtr .full bs ∗ tailUninit) ⊢
        ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ capSide⌝ ∗ vecHdr ∗
          (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full initBs) ∗
          tailUninit).trans ?_
      apply pure_sepConj_elim_left
      rintro ⟨hx0, hx1, hfit, hvec24, hcap63, hbufNe, hbufBd⟩
      rw [ptsTo_append_at bufPtr bs initBs (by omega)]
      have hargs : readCallConvArgs cliKeygenVarint_cc rb = [.int .w64 val, .int .w64 vecPtr] := by
        simp only [readCallConvArgs, cliKeygenVarint_cc, List.map,
          ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0, hx1]; rfl
      exact pure_sepConj_intro_left ⟨hargs, hfit, hvec24, hcap63, hbufNe, hbufBd⟩ (Entails.refl _)
    · intro args ab
      apply pure_sepConj_elim_left
      rintro ⟨rfl, hfit, hvec24, hcap63, hbufNe, hbufBd⟩
      have hReach := ev_bufReaches val vecPtr bufPtr cap bs initBs ab hval63 hfit hcap63 hinit
      refine bufWitness_intro hReach (F := tailUninit) ?_ ?_
        (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
      · dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, evVecMem,
          ProofLib.Arm64.V4.arm64V4Arch, vecHdr]
        change _ ⊢ (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo bufPtr .full (bs ++ initBs) ∗ emp) ∗ _
        simp only [ptsToU64, AtomSep.sepConj_emp]; sep_perm
      · dsimp only [interpBufMem, ProofLib.Core.V5.interpBufCell, evVecMem,
          ProofLib.Arm64.V4.arm64V4Arch, tailUninit]
        change (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length + (encodeVarint val).length))) ∗
          ptsTo bufPtr .full (bs ++ encodeVarint val) ∗ emp) ∗ _ ⊢ _
        unfold SpqrByteVecCapOwn
        have hc0 : cap ≠ 0 := by omega
        simp only [hc0, ↓reduceIte, List.length_append, ptsToU64, AtomSep.sepConj_emp]
        exact pure_sepConj_intro_left ⟨hvec24, hfit, hcap63, hbufNe, hbufBd⟩ (by sep_perm)

/-- Pre-reserved `prost::encoding::varint::encode_varint::<Vec<u8>>` (`C002`) atom contract
for `val < 2^63` (`C07`). -/
public theorem cli_encode_varint_cap_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplK : CliKeygenPlacement pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hval63 : val.toNat < 2 ^ 63) :
    AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  let _ := hplK
  exact cli_encode_varint_cap_code_ok val vecPtr bufPtr cap bs hval63
    (hctxK.trans (by unfold CliKeygenLoadedCtx; sep_cancel))

/-- Symbol-addressed `cliEncodeVarintSym` contract for `val < 2^63` (`0-sorry` wrapper). -/
public theorem cli_encode_varint_cap_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplK : CliKeygenPlacement pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hval63 : val.toNat < 2 ^ 63) :
    AbiCallOk onExit (pl.symAddr cliEncodeVarintSym) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  rw [hplK.sym_encode_varint]
  exact cli_encode_varint_cap_atom_ok hplK hctxK val vecPtr bufPtr cap bs hval63

end LibsignalBinary.Proofs.Cli.KeygenProstVarint
