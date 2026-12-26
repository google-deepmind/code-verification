/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrSendVarintDecomp
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# SPQR `prost::encoding::varint::encode_varint` Pre-Reserved (`Cli.SpqrSendVarint`)

Delegates shared LEB128/buffer-splitting helpers to `LibsignalBinary.Proofs.Spqr.ProtoVarint*` and
proves the `0-sorry` pre-reserved `AbiCallOk` contract `ratchet_encode_varint_cap_atom_ok`
(`prostEncodeVarintCapSpec`) for `ratchetEncodeVarintAtom` (`247i`) via ProofLib V5 Tier-1
`BufReaches` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn emp
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx ratchetEncodeVarintAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv_shr_shr shr7_lt_80_iff shr14_lt_80_iff shr_lt_80_iff_next_zero shr56_lt_80_iff_msb_false
  encodeVarint_1 encodeVarint_step encodeVarint_term hs_4000_iff hs_200000_iff rem_pos
  shr63_of_msb_true byte9_msb_true_eq
)
open ProofLib.V4 (V4Fn BlockId Val W MemW CallConv CallConvTable AllocaId V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidr arm64V4Arch
  checkArm64Atom fnUsesTlsBase isLiveAtomOffset
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
)
open ProofLib.Core.V5 (
  Mem2RegPlan checkMem2Reg promoteFn initRegs RegEnv BufMem BufCell BufReaches StepOutcome
  interpBufMem
)
open ProofLib.Arm64.V5 (
  BufWitness bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_conseq
)
open GeneratedLean.VDec.CliV5SpqrSendVarintDecomp (
  cliSpqrSendVarint_cc cliSpqrSendVarint_ccTable cliSpqrSendVarint_hints cliSpqrSendVarint_l1
)

/-! ## 1. `AbiSpec` Contract & Delegated Buffer/LEB128 Helpers -/

/-- Pre-reserved `encode_varint(val @ x0, vecPtr @ x1)` (`0` heap allocations). -/
@[expose] def prostEncodeVarintCapSpec (val vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
    SpqrByteVecCapOwn vecPtr bufPtr cap bs
  post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)

#derive_abi_frames prostEncodeVarintCapSpec

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.reaches_pull_exists_4 hk

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.uninit_split_at bufPtr used k cap hle hbd

theorem ptsTo_append_at (bufPtr : BitVec 64) (bs extra : List (BitVec 8))
    (hbd : bufPtr.toNat + (bs.length + extra.length) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full extra) =
      ptsTo bufPtr .full (bs ++ extra) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.ptsTo_append_at bufPtr bs extra hbd

theorem encodeVarint_len_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.encodeVarint_len_pos v

theorem bv64_cap_ne_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = true → False :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.bv64_cap_ne_len hlt hcap

theorem bv64_ofNat_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarint.bv64_ofNat_add_one hn

/-! ## 2. V5 Lowering Soundness (Dead-Pruned `Vec::reserve_for_push` Paths) -/

private def evDeadBids : List Nat := [4, 8, 12, 16, 20, 24, 30, 31, 32, 37, 38]

private def evHintsDead : Arm64AtomHints :=
  { cliSpqrSendVarint_hints with
    callees := []
    blocks := cliSpqrSendVarint_hints.blocks.zipIdx.map fun (bh, i) =>
      if evDeadBids.contains i then { bh with dead := true } else bh }

private def evFnDead : V4Fn :=
  { cliSpqrSendVarint_l1 with
    blocks := cliSpqrSendVarint_l1.blocks.zipIdx.map fun (b, i) =>
      if evDeadBids.contains i then { b with ops := [], term := .unreachable } else b }

private theorem ev_atom_dead_ok :
    checkArm64Atom ratchetEncodeVarintAtom cliSpqrSendVarint_ccTable evHintsDead evFnDead = true := by
  decide +kernel

private theorem ev_no_tls : fnUsesTlsBase evFnDead = false := by decide +kernel

private theorem ev_no_live_call_reloc :
    ∀ r ∈ ratchetEncodeVarintAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → ¬ isLiveAtomOffset evHintsDead r.offset := by
  unfold isLiveAtomOffset; decide +kernel

private theorem ev_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr ratchetEncodeVarintAtom.id) ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) cliSpqrSendVarint_ccTable)
      cliSpqrSendVarint_cc 48 .sysv evFnDead := by
  have hVen : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded ratchetEncodeVarintAtom evHintsDead pl :=
    Entails.trans (by sep_cancel)
      (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive =>
        absurd hlive (ev_no_live_call_reloc r hr hk))
  exact arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers
    onExit ratchetEncodeVarintAtom pl ctx cliSpqrSendVarint_ccTable cliSpqrSendVarint_cc
    evHintsDead evFnDead (Arm64EnvCtx.empty (fun _ => 0#64) cliSpqrSendVarint_ccTable)
    (by decide) (fun _ hl => hl) ev_no_tls hctx hVen ev_atom_dead_ok
    (fun _ _ _ _ h => nomatch h)

/-! ## 3. Pure LEB128 & `BufCell` Helpers -/

private theorem abiCallOk_pre_materialize_uninit {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {addr : BitVec 64} {len : Nat}
    {P : MachineRegs → SepProp}
    (hPre : ∀ rb, spec.pre rb ⊢ ptsToUninit addr len ∗ P rb)
    (hBody : ∀ initBs : List (BitVec 8), initBs.length = len →
      AbiCallOk onExit entry ctx { spec with pre := fun rb => ptsTo addr .full initBs ∗ P rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb stack hsp hstack
  refine AtomSep.Reaches.conseq (by sep_rw [hPre rb]; sep_perm) (fun _ => Entails.refl _) ?_
  refine AtomSep.Reaches.materialize_uninit addr len fun initBs hlen => ?_
  have hb := hBody initBs hlen rb stack hsp hstack
  dsimp only at hb
  exact AtomSep.Reaches.conseq (by sep_perm) (fun _ => Entails.refl _) hb

private def mkB (val : BitVec 64) (k : Nat) : BitVec 8 := (val >>> k).truncate 8 ||| 0x80#8

private def evPrefix (val : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => evPrefix val n ++ [mkB val (7 * n)]

private theorem evPrefix_length (val : BitVec 64) : ∀ n, (evPrefix val n).length = n
  | 0 => rfl
  | n + 1 => by simp [evPrefix, evPrefix_length val n]

private def evRetVal (val : BitVec 64) : BitVec 64 :=
  ((encodeVarint val).getLast
    (List.ne_nil_of_length_pos (by have := encodeVarint_len_pos val; omega))).zeroExtend 64

private theorem evRetVal_eq_of_lt {val lastVal : BitVec 64} {pref : List (BitVec 8)}
    (hlt : lastVal < 0x80#64) (heq : encodeVarint val = pref ++ [lastVal.truncate 8]) :
    lastVal = evRetVal val := by
  unfold evRetVal
  have hne : encodeVarint val ≠ [] :=
    List.ne_nil_of_length_pos (by have := encodeVarint_len_pos val; omega)
  have hlast : (encodeVarint val).getLast hne = lastVal.truncate 8 := by
    have h1 := congrArg List.getLast? heq
    rw [List.getLast?_eq_some_getLast hne, List.getLast?_concat] at h1
    exact Option.some.inj h1
  rw [hlast]; apply BitVec.eq_of_toNat_eq
  have hltN : lastVal.toNat < 128 := hlt
  change lastVal.toNat = ((lastVal.setWidth 8).setWidth 64).toNat
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : lastVal.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : lastVal.toNat < 2 ^ 64)]

private theorem list_set_take_succ : ∀ (xs : List (BitVec 8)) (k : Nat) (b : BitVec 8),
    k < xs.length → (xs.set k b).take (k + 1) = xs.take k ++ [b]
  | [], _, _, hk => by simp at hk
  | _ :: _, 0, _, _ => by simp
  | x :: xs, k + 1, b, hk => by simp [list_set_take_succ xs k b (by simp at hk; omega)]

private theorem ev_trunc_or80_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (x ||| 0xffffff80#32)) = x.truncate 8 ||| 0x80#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit : (0xffffff80#32 : BitVec 32).getLsbD i = (0x80#8 : BitVec 8).getLsbD i := by
    have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and, show i < 64 by omega, hbit]

private theorem ev_trunc_or80_64 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  rw [ev_trunc_or80_32]; congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp

private theorem ev_trunc_or80_lsr32 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 ((BitVec.truncate 32 v >>> k) ||| 0xffffff80#32)) =
      (v >>> k).truncate 8 ||| 0x80#8 := by
  rw [ev_trunc_or80_32]; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, show k + i < 32 by omega]

private theorem bv64_and_msb_eq_zero_iff (v : BitVec 64) :
    (v &&& 9223372036854775808#64 == 0#64) = true ↔ v.getLsbD 63 = false := by
  constructor
  · intro h; simpa [BitVec.getLsbD_and] using congrArg (fun x : BitVec 64 => x.getLsbD 63) (eq_of_beq h)
  · intro h; apply beq_iff_eq.mpr; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i = 63
    · subst h63; rw [h]; rfl
    · have hm : (9223372036854775808#64 : BitVec 64).getLsbD i = false := by
        rw [show (9223372036854775808#64 : BitVec 64) = 1#64 <<< 63 by decide, BitVec.getLsbD_shiftLeft]
        simp [hi, show ¬ (63 ≤ i) by omega]
      rw [hm, Bool.and_false]

private theorem ule_iff_not_lt {a b : BitVec 64} : a.ule b = true ↔ ¬ b < a := by
  simp only [BitVec.ule, decide_eq_true_eq, BitVec.lt_def]; omega

private theorem not_ule_iff_lt {a b : BitVec 64} : (!a.ule b) = true ↔ b < a := by
  simp only [Bool.not_eq_true', BitVec.ule, decide_eq_false_iff_not, BitVec.lt_def]; omega

private theorem bv64_sub_eq_zero_false {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n == 0#64) = true) : False := by
  have hsame : BitVec.ofNat 64 cap = BitVec.ofNat 64 n := by
    rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 cap) (BitVec.ofNat 64 n), eq_of_beq h, BitVec.zero_add]
  exact bv64_cap_ne_len hlt hcap (beq_iff_eq.mpr hsame)

private theorem bufCell_read_u64 (base v : BitVec 64) :
    (BufCell.init base .full (Arm64.leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  rw [BufCell.read_init_zero base .full (Arm64.leBytes64 v) .w64 (by simp) (by simp [MemW.bytes]),
    List.take_of_length_le (by simp [MemW.bytes]), ProofLib.V4.Tactics.val_decodeLE_w64]

private theorem bufCell_write_u64 (base vOld vNew : BitVec 64) :
    (BufCell.init base .full (Arm64.leBytes64 vOld)).write base .w64 (.int .w64 vNew) =
      some [.init base .full (Arm64.leBytes64 vNew)] := by
  rw [BufCell.write_init_zero base (Arm64.leBytes64 vOld) .w64 (.int .w64 vNew) (by simp) (by simp [MemW.bytes])]
  simp [ProofLib.Core.V5.updateBytes, ProofLib.V4.Val.encodeLE, Arm64.leBytes64]

/-! ## 4. Tier-1 `BufReaches` CFG-Table Proof -/

private abbrev evVecMem (vecPtr bufPtr : BitVec 64) (cap curLen : Nat)
    (curBuf : List (BitVec 8)) : BufMem :=
  [ .init vecPtr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)),
    .init (vecPtr + 8#64) .full (Arm64.leBytes64 bufPtr),
    .init (vecPtr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 curLen)),
    .init bufPtr .full curBuf ]

private def evCutBlocks : List BlockId := [0, 1, 5, 9, 13, 17, 21, 25, 27, 33, 35]

private abbrev evStageInv (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (k stage : Nat) (expectedVs vs : List Val) (m : BufMem) : Prop :=
  ∃ curBuf : List (BitVec 8),
    k = 10 - stage ∧ vs = expectedVs ∧
    m = evVecMem vecPtr bufPtr cap (bs.length + stage) curBuf ∧
    curBuf.length = bs.length + (encodeVarint val).length ∧
    curBuf.take (bs.length + stage) = bs ++ evPrefix val stage ∧
    encodeVarint val = evPrefix val stage ++ encodeVarintAux (10 - stage) (val >>> (7 * stage)) ∧
    ¬ (val >>> (7 * stage)) < 0x80#64

private def evInv (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (b : BlockId) (vs : List Val) (_rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  let v64 := Val.int .w64
  let capV := v64 (BitVec.ofNat 64 cap)
  let lenV (s : Nat) := v64 (BitVec.ofNat 64 (bs.length + s))
  match b with
  | 0 =>
    ∃ curBuf : List (BitVec 8),
      k = 11 ∧ vs = [v64 val, v64 vecPtr] ∧
      m = evVecMem vecPtr bufPtr cap bs.length curBuf ∧
      curBuf.length = bs.length + (encodeVarint val).length ∧ curBuf.take bs.length = bs
  | 1 => evStageInv val vecPtr bufPtr cap bs k 0 [v64 val, v64 vecPtr, v64 (BitVec.ofNat 64 bs.length), capV] vs m
  | 5 => evStageInv val vecPtr bufPtr cap bs k 1 [v64 val, v64 vecPtr, lenV 1, capV, v64 bufPtr] vs m
  | 9 => evStageInv val vecPtr bufPtr cap bs k 2 [v64 val, v64 vecPtr, lenV 2, capV, v64 bufPtr] vs m
  | 13 => evStageInv val vecPtr bufPtr cap bs k 3 [v64 val, v64 vecPtr, lenV 3, capV, v64 (val >>> 28)] vs m
  | 17 => evStageInv val vecPtr bufPtr cap bs k 4 [v64 val, v64 vecPtr, lenV 4, capV, v64 bufPtr, v64 (val >>> 35), v64 (val >>> 28)] vs m
  | 21 => evStageInv val vecPtr bufPtr cap bs k 5 [v64 val, v64 vecPtr, lenV 5, capV, v64 bufPtr, v64 (val >>> 35), v64 (val >>> 42)] vs m
  | 25 => evStageInv val vecPtr bufPtr cap bs k 6 [v64 val, v64 vecPtr, lenV 6, capV, v64 (val >>> 49), v64 (val >>> 42)] vs m
  | 27 => evStageInv val vecPtr bufPtr cap bs k 7 [v64 val, v64 vecPtr, lenV 7, capV, v64 (val >>> 56), v64 bufPtr, v64 (val >>> 49)] vs m
  | 33 => evStageInv val vecPtr bufPtr cap bs k 8 [v64 vecPtr, lenV 8, capV, v64 (val >>> 56), v64 bufPtr] vs m
  | 35 =>
    ∃ (stage : Nat) (lastVal : BitVec 64) (curBuf : List (BitVec 8)),
      k = 1 ∧ vs = [v64 lastVal, v64 vecPtr, lenV stage, capV] ∧
      m = evVecMem vecPtr bufPtr cap (bs.length + stage) curBuf ∧
      curBuf.length = bs.length + (encodeVarint val).length ∧
      curBuf.take (bs.length + stage) = bs ++ evPrefix val stage ∧
      encodeVarint val = evPrefix val stage ++ [lastVal.truncate 8] ∧ lastVal < 0x80#64
  | _ => False

set_option hygiene false in
local macro "ev_stage_preamble" stage:num "," rem:num "," shNext:num : tactic => `(tactic| (
  rename_i hJump hInv
  rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake, henc, hge⟩
  have hencStep : encodeVarint val =
      evPrefix val ($stage + 1) ++ encodeVarintAux $rem (val >>> $shNext) := by
    have h1 := encodeVarint_step (f := $rem) hge
    try rw [bv_shr_shr] at h1
    rw [henc, h1]; simp [evPrefix, mkB]
  have hL := congrArg List.length hencStep
  simp only [List.length_append, evPrefix_length] at hL
  have hrem := rem_pos $rem (val >>> $shNext)
  have hstFit : bs.length + ($stage + 2) ≤ cap := by omega
  have hstBuf : bs.length + $stage < curBuf.length := by omega
  buf_steps; buf_branch
  · rename_i hcap
    exact absurd hcap (fun h => bv64_sub_eq_zero_false (by omega) hcap63 h)))

set_option hygiene false in
local macro "ev_stage_finish" stage:num "," shCur:num : tactic => `(tactic| (
  have htake' : (curBuf.set (bs.length + $stage) (mkB val $shCur)).take (bs.length + ($stage + 1)) =
      bs ++ evPrefix val ($stage + 1) := by
    rw [show bs.length + ($stage + 1) = (bs.length + $stage) + 1 by omega,
      list_set_take_succ curBuf (bs.length + $stage) _ hstBuf, htake,
      show evPrefix val ($stage + 1) = evPrefix val $stage ++ [mkB val $shCur] from rfl,
      List.append_assoc]
  have hlen' : (curBuf.set (bs.length + $stage) (mkB val $shCur)).length =
      bs.length + (encodeVarint val).length := by simp [hlen]))

set_option hygiene false in
local macro "ev_go_next" "(" nb:num "," nk:num "," stage:num "," shCur:num "," byteRw:term "," hge':term ")" : tactic => `(tactic| (
  exact hJump $nb (by decide) _ _ _ $nk (by omega)
    ⟨curBuf.set (bs.length + $stage) (mkB val $shCur), rfl,
      by simp only [bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64),
        Nat.add_assoc, Nat.add_zero],
      by simp only [evVecMem, $byteRw:term, mkB, BitVec.ushiftRight_zero,
        bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64),
        Nat.add_assoc, Nat.add_zero, List.cons_append, List.nil_append],
      hlen', htake', hencStep, $hge'⟩))

set_option hygiene false in
local macro "ev_go_done" "(" stage:num "," shCur:num "," shNext:num "," byteRw:term "," hlt':term ")" : tactic => `(tactic| (
  buf_enter; buf_pure
  exact hJump 35 (by decide) _ _ _ 1 (by omega)
    ⟨$stage + 1, val >>> $shNext, curBuf.set (bs.length + $stage) (mkB val $shCur), rfl,
      by simp only [bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64),
        Nat.add_assoc, Nat.add_zero, BitVec.zero_or],
      by simp only [evVecMem, $byteRw:term, mkB, BitVec.ushiftRight_zero,
        bv64_ofNat_add_one (by omega : bs.length + $stage + 1 < 2 ^ 64),
        Nat.add_assoc, Nat.add_zero, List.cons_append, List.nil_append],
      hlen', htake', by rw [hencStep, encodeVarint_term $hlt'], $hlt'⟩))

set_option hygiene false in
local macro "ev_store_pair" stage:num "," shCur:num : tactic => `(tactic| (
  buf_store 3; · exact BufCell.write_init_w8 bufPtr curBuf (bs.length + $stage) _ (by omega) hstBuf
  buf_steps; buf_store 2; · exact bufCell_write_u64 _ _ _
  ev_stage_finish $stage, $shCur))

set_option hygiene false in
local macro "ev_store_cap_pair" stage:num "," shCur:num : tactic => `(tactic| (
  buf_store 3; · exact BufCell.write_init_w8 bufPtr curBuf (bs.length + $stage) _ (by omega) hstBuf
  buf_steps; buf_load 0; · exact bufCell_read_u64 _ _
  buf_steps; buf_store 2; · exact bufCell_write_u64 _ _ _
  ev_stage_finish $stage, $shCur))

private theorem ev_bufReaches (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs initBs : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap)
    (hcap63 : cap < 2 ^ 63)
    (hinit : initBs.length = (encodeVarint val).length) :
    BufReaches (promoteFn evFnDead Mem2RegPlan.empty) (fun _ => 0#64) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (evRetVal val)] nrs) ∧
        m' = evVecMem vecPtr bufPtr cap (bs.length + (encodeVarint val).length)
          (bs ++ encodeVarint val))
      0 [.int .w64 val, .int .w64 vecPtr] (initRegs Mem2RegPlan.empty)
      (evVecMem vecPtr bufPtr cap bs.length (bs ++ initBs)) := by
  refine BufReaches.of_cfgTable_blocks (pfn := promoteFn evFnDead Mem2RegPlan.empty)
    (symAddr := fun _ => 0#64) (ab := ab) (tls := 0#64)
    evCutBlocks (evInv val vecPtr bufPtr cap bs) ?_ 0 (by decide) _ _ _ 11
    ⟨bs ++ initBs, rfl, rfl, rfl, by simp [hinit], by simp⟩
  v5_cfg_cases [0, 1, 5, 9, 13, 17, 21, 25, 27, 33, 35]
  case block_0 =>
    rename_i hJump hInv; rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake⟩
    buf_steps; buf_load 2; · exact bufCell_read_u64 _ _
    buf_load 0; · exact bufCell_read_u64 _ _
    buf_steps; buf_branch
    · rename_i hbr; have hlt : val < 0x80#64 := not_ule_iff_lt.mp hbr
      exact hJump 35 (by decide) _ _ _ 1 (by omega)
        ⟨0, val, curBuf, rfl, by simp, by simp, hlen, by simpa [evPrefix] using htake,
          by simpa [evPrefix] using encodeVarint_1 hlt, hlt⟩
    · rename_i hbr; have hge : ¬ val < 0x80#64 := ule_iff_not_lt.mp (by simpa using hbr)
      exact hJump 1 (by decide) _ _ _ 10 (by omega)
        ⟨curBuf, rfl, by simp, by simp, hlen, by simpa [evPrefix] using htake,
          by simp [evPrefix, encodeVarint], hge⟩
  case block_1 =>
    ev_stage_preamble 0, 9, 7
    · buf_steps; buf_load 1; · exact bufCell_read_u64 _ _
      buf_steps; ev_store_pair 0, 0; buf_branch
      · rename_i hbr
        ev_go_next (5, 9, 0, 0, ev_trunc_or80_64, (hs_4000_iff val).mp (ule_iff_not_lt.mp hbr))
      · rename_i hbr
        ev_go_done (0, 0, 7, ev_trunc_or80_64, (shr7_lt_80_iff val).mpr (not_ule_iff_lt.mp (by simpa using hbr)))
  case block_5 =>
    ev_stage_preamble 1, 8, 14
    · buf_steps; ev_store_pair 1, 7; buf_branch
      · rename_i hbr
        ev_go_next (9, 8, 1, 7, ev_trunc_or80_lsr32 val 7 (by decide), (hs_200000_iff val).mp (ule_iff_not_lt.mp hbr))
      · rename_i hbr
        ev_go_done (1, 7, 14, ev_trunc_or80_lsr32 val 7 (by decide), (shr14_lt_80_iff val).mpr (not_ule_iff_lt.mp (by simpa using hbr)))
  case block_9 =>
    ev_stage_preamble 2, 7, 21
    · buf_steps; ev_store_cap_pair 2, 14; buf_steps; buf_branch
      · rename_i hbr
        ev_go_next (13, 7, 2, 14, ev_trunc_or80_lsr32 val 14 (by decide),
          mt (shr_lt_80_iff_next_zero val 21 (by decide)).mp (by simpa using hbr))
      · rename_i hbr
        ev_go_done (2, 14, 21, ev_trunc_or80_lsr32 val 14 (by decide),
          (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa using hbr))
  case block_13 =>
    ev_stage_preamble 3, 6, 28
    · buf_steps; buf_load 1; · exact bufCell_read_u64 _ _
      buf_steps; ev_store_pair 3, 21; buf_steps; buf_branch
      · rename_i hbr
        ev_go_next (17, 6, 3, 21, ev_trunc_or80_lsr32 val 21 (by decide),
          mt (shr_lt_80_iff_next_zero val 28 (by decide)).mp (by simpa using hbr))
      · rename_i hbr
        ev_go_done (3, 21, 28, ev_trunc_or80_lsr32 val 21 (by decide),
          (shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa using hbr))
  case block_17 =>
    ev_stage_preamble 4, 5, 35
    · buf_steps; ev_store_pair 4, 28; buf_steps; buf_branch
      · rename_i hbr
        ev_go_next (21, 5, 4, 28, ev_trunc_or80_64,
          mt (shr_lt_80_iff_next_zero val 35 (by decide)).mp (by simpa using hbr))
      · rename_i hbr
        ev_go_done (4, 28, 35, ev_trunc_or80_64,
          (shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa using hbr))
  case block_21 =>
    ev_stage_preamble 5, 4, 42
    · buf_steps; ev_store_cap_pair 5, 35; buf_steps; buf_branch
      · rename_i hbr
        ev_go_next (25, 4, 5, 35, ev_trunc_or80_64,
          mt (shr_lt_80_iff_next_zero val 42 (by decide)).mp (by simpa using hbr))
      · rename_i hbr
        ev_go_done (5, 35, 42, ev_trunc_or80_64,
          (shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa using hbr))
  case block_25 =>
    ev_stage_preamble 6, 3, 49
    · buf_steps; buf_load 1; · exact bufCell_read_u64 _ _
      buf_steps; ev_store_pair 6, 42; buf_steps; buf_branch
      · rename_i hbr
        ev_go_done (6, 42, 49, ev_trunc_or80_64,
          (shr_lt_80_iff_next_zero val 49 (by decide)).mpr (eq_of_beq hbr))
      · rename_i hbr
        ev_go_next (27, 3, 6, 42, ev_trunc_or80_64,
          mt (shr_lt_80_iff_next_zero val 49 (by decide)).mp (by simpa using hbr))
  case block_27 =>
    ev_stage_preamble 7, 2, 56
    · buf_steps; ev_store_pair 7, 49; buf_steps; buf_branch
      · rename_i hbr
        have hmsb : val.getLsbD 63 = true := by
          cases h63 : val.getLsbD 63
          · exact absurd (eq_of_beq ((bv64_and_msb_eq_zero_iff val).mpr h63)) (by simpa using hbr)
          · rfl
        have hge' : ¬ (val >>> 56) < 0x80#64 := fun hlt => by
          have hf := (shr56_lt_80_iff_msb_false val).mp hlt; rw [hmsb] at hf; cases hf
        ev_go_next (33, 2, 7, 49, ev_trunc_or80_64, hge')
      · rename_i hbr
        ev_go_done (7, 49, 56, ev_trunc_or80_64,
          (shr56_lt_80_iff_msb_false val).mpr ((bv64_and_msb_eq_zero_iff val).mp (by simpa using hbr)))
  case block_33 =>
    rename_i hJump hInv; rcases hInv with ⟨curBuf, rfl, rfl, rfl, hlen, htake, henc, hge⟩
    have hmsb : val.getLsbD 63 = true := by
      cases h63 : val.getLsbD 63
      · exact absurd ((shr56_lt_80_iff_msb_false val).mpr h63) hge
      · rfl
    have henc9 : encodeVarint val = evPrefix val 9 ++ [(1#64 : BitVec 64).truncate 8] := by
      have h1 := encodeVarint_step (f := 1) hge
      rw [bv_shr_shr, shr63_of_msb_true val hmsb,
        encodeVarint_term (by decide : (1#64 : BitVec 64) < 0x80#64)] at h1
      rw [henc, h1]; simp [evPrefix, mkB]
    have hL := congrArg List.length henc9
    simp only [List.length_append, evPrefix_length, List.length_singleton] at hL
    have hstFit : bs.length + 10 ≤ cap := by omega
    have hstBuf : bs.length + 8 < curBuf.length := by omega
    buf_steps; buf_branch
    · rename_i hcap; exact absurd hcap (fun h => bv64_sub_eq_zero_false (by omega) hcap63 h)
    · buf_steps; ev_store_cap_pair 8, 56; buf_br
      exact hJump 35 (by decide) _ _ _ 1 (by omega)
        ⟨9, 1#64, curBuf.set (bs.length + 8) (mkB val 56), rfl,
          by simp only [bv64_ofNat_add_one (by omega : bs.length + 8 + 1 < 2 ^ 64), Nat.add_assoc],
          by
            simp only [evVecMem, mkB, bv64_ofNat_add_one (by omega : bs.length + 8 + 1 < 2 ^ 64),
              Nat.add_assoc, List.cons_append, List.nil_append]
            rw [← byte9_msb_true_eq val hmsb],
          hlen', htake', henc9, by decide⟩
  case block_35 =>
    rename_i hJump hInv
    rcases hInv with ⟨stage, lastVal, curBuf, rfl, rfl, rfl, hlen, htake, henc, hlt⟩
    have hst : bs.length + stage + 1 = bs.length + (encodeVarint val).length := by
      have := congrArg List.length henc
      simp only [List.length_append, evPrefix_length, List.length_singleton] at this; omega
    buf_steps; buf_branch
    · rename_i hcap; exact absurd hcap (fun h => bv64_sub_eq_zero_false (by omega) hcap63 h)
    · buf_steps; buf_load 1; · exact bufCell_read_u64 _ _
      buf_steps; buf_store 3; · exact BufCell.write_init_w8 bufPtr curBuf (bs.length + stage) _ (by omega) (by omega)
      buf_steps; buf_store 2; · exact bufCell_write_u64 _ _ _
      buf_ret
      refine ⟨⟨_, by rw [evRetVal_eq_of_lt hlt henc]⟩, ?_⟩
      have hbufEq : curBuf.set (bs.length + stage) (lastVal.truncate 8) = bs ++ encodeVarint val := by
        have ht := list_set_take_succ curBuf (bs.length + stage) (lastVal.truncate 8) (by omega)
        rw [List.take_of_length_le (by simp [hlen]; omega)] at ht
        rw [ht, htake, henc, List.append_assoc]
      simp only [evVecMem, bv64_ofNat_add_one (by omega : bs.length + stage + 1 < 2 ^ 64), hst, hbufEq,
        List.cons_append, List.nil_append]

/-! ## 5. Exported `AbiCallOk` Contracts -/

/-- Core `CodeAtomLoaded` contract for `ratchetEncodeVarintAtom` (`247i`). -/
theorem ratchet_encode_varint_cap_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded ratchetEncodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr ratchetEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  let capOk : Prop :=
    bs.length + (encodeVarint val).length ≤ cap ∧
    vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
  let tailRes : SepProp :=
    ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + (encodeVarint val).length))
      (cap - (bs.length + (encodeVarint val).length))
  let vecHdr : SepProp :=
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length)
  let restPre : MachineRegs → SepProp := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ capOk⌝ ∗ vecHdr ∗ ptsTo bufPtr .full bs ∗ tailRes
  refine abiCallOk_pre_materialize_uninit (addr := bufPtr + BitVec.ofNat 64 bs.length)
    (len := (encodeVarint val).length) (P := restPre) ?_ fun initBs hinit => ?_
  · intro rb
    dsimp only [prostEncodeVarintCapSpec, restPre, vecHdr, tailRes]; unfold SpqrByteVecCapOwn
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hfit⟩ =>
      AtomSep.pure_sepConj_elim_left fun ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩ => ?_
    have hvpos := encodeVarint_len_pos val
    have hcapNe : cap ≠ 0 := by omega
    simp only [hcapNe, ↓reduceIte]
    rw [uninit_split_at bufPtr bs.length (encodeVarint val).length cap hfit hbufBd]
    refine Entails.trans (AtomSep.pure_sepConj_intro_left (φ := rb.x0 = val ∧ rb.x1 = vecPtr ∧ capOk)
      ⟨hx0, hx1, hfit, hvec24, hcap63, hbufNe, hbufBd⟩ (Entails.refl _)) (by sep_perm)
  · let v4Spec : V4CallSpec SepProp :=
      { cc := cliSpqrSendVarint_l1.cc
        pre := fun args =>
          ⌜args = [.int .w64 val, .int .w64 vecPtr] ∧ capOk⌝ ∗
            vecHdr ∗ ptsTo bufPtr .full (bs ++ initBs) ∗ tailRes
        post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val) }
    refine abiCallOk_of_funcIR_buf_noTpidr_conseq
      (fn := evFnDead) (plan := Mem2RegPlan.empty) (hValid := by decide) (hNil := rfl)
      (hStack := Nat.le_refl 48) (hLower := ev_lowerSound hctx) (spec := v4Spec) ?_ ?_ ?_
    · intro rb
      dsimp only [prostEncodeVarintCapSpec, restPre, v4Spec, vecHdr, tailRes,
        ProofLib.Arm64.V4.readCallConvArgs, cliSpqrSendVarint_cc]
      rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_pure_swap, AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hfit, hvec24, hcap63, hbufNe, hbufBd⟩ => ?_
      refine AtomSep.pure_sepConj_intro_left
        ⟨by change [Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] = _; rw [hx0, hx1],
          hfit, hvec24, hcap63, hbufNe, hbufBd⟩ ?_
      rw [← ptsTo_append_at bufPtr bs initBs (by omega)]; sep_perm
    · intro _ _; exact Entails.refl _
    · intro args ab
      dsimp only [v4Spec, vecHdr, tailRes]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hargs, hfit, hvec24, hcap63, hbufNe, hbufBd⟩ => ?_
      subst hargs; have hvpos := encodeVarint_len_pos val; have hcapNe : cap ≠ 0 := by omega
      refine bufWitness_intro (F := tailRes) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
        (ev_bufReaches val vecPtr bufPtr cap bs initBs ab hfit hcap63 hinit) ?_ ?_
      · simp only [interpBufMem, ProofLib.Core.V5.interpBufCell,
          ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo, ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj,
          ProofLib.Arm64.V4.arm64V4Arch_logic_emp, AtomSep.ptsToU64]; sep_perm
      · unfold SpqrByteVecCapOwn
        simp only [hcapNe, ↓reduceIte, List.length_append, interpBufMem,
          ProofLib.Core.V5.interpBufCell, tailRes,
          ProofLib.Arm64.V4.arm64V4Arch_logic_ptsTo, ProofLib.Arm64.V4.arm64V4Arch_logic_sepConj,
          ProofLib.Arm64.V4.arm64V4Arch_logic_emp, AtomSep.ptsToU64]
        refine AtomSep.pure_sepConj_intro_left ⟨hvec24, hfit, hcap63, hbufNe, hbufBd⟩ (by sep_perm)

/-- Pre-reserved `prost::encoding::varint::encode_varint` (`ratchetEncodeVarintAtom`, `247i`)
over `CliSpqrSendLoadedCtx`. -/
theorem ratchet_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr ratchetEncodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  ratchet_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
    (Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel))

end LibsignalBinary.Proofs.Cli.SpqrSendVarint
