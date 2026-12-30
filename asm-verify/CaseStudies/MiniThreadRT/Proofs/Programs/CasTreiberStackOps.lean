/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackGhost
import ProofLib.Arm64.Concurrent.Lib.Ipm
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.RegProj
import Iris.BI.DerivedLaws
import ProofLib.Arm64.BV.EvalPure
import ProofLib.Core.BV.FlagsCore

/-!
# Lock-Free Treiber Push & Pop Machine Proofs (`CasTreiberStackOps`)

Exports the concrete linked addresses, program word tables, stack-slot split/join helpers,
frozen `WorkerArg` predicate, and parametric machine-code specifications `treiber_push_spec`
and `treiber_pop_spec` over an abstract `rt : MiniThreadRTIface Extra casTreiberAddrs`
(zero concrete runtime or camera coupling, zero `Generated.*` imports).
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Runtime
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Programs.RegProj

/-! ## 1. Linked Addresses, Program Word Tables, & Shared Helpers -/

public abbrev mtReadStdinPc     : BitVec 64 := 0x10101dc#64
public abbrev startPc           : BitVec 64 := 0x1010218#64
public abbrev mtAtomicU64InitPc : BitVec 64 := 0x1010228#64
public abbrev mtAtomicU64LoadPc : BitVec 64 := 0x1010230#64
public abbrev mtAtomicU64CasPc  : BitVec 64 := 0x1010238#64
public abbrev mtWgInitPc        : BitVec 64 := 0x101024c#64
public abbrev mtWgAddPc         : BitVec 64 := 0x1010254#64
public abbrev mtWgDonePc        : BitVec 64 := 0x101025c#64
public abbrev mtWgWaitPc        : BitVec 64 := 0x1010280#64
public abbrev mtSpawnPc         : BitVec 64 := 0x10102ac#64
public abbrev treiberPushPc     : BitVec 64 := 0x10102f4#64
public abbrev treiberPopPc      : BitVec 64 := 0x1010348#64
public abbrev pushWorkerPc      : BitVec 64 := 0x10103b4#64
public abbrev popWorkerPc       : BitVec 64 := 0x10103f8#64
public abbrev cMainPc           : BitVec 64 := 0x1010494#64

public abbrev gHeadAddr         : BitVec 64 := 0x10206b0#64
public abbrev gNodesAddr        : BitVec 64 := 0x10206b8#64
public abbrev gWgPushAddr       : BitVec 64 := 0x10406b8#64
public abbrev gPopCntAddr       : BitVec 64 := 0x10406c0#64
public abbrev gPopSumAddr       : BitVec 64 := 0x10406e0#64
public abbrev gPopXorAddr       : BitVec 64 := 0x1040700#64
public abbrev gWgPopAddr        : BitVec 64 := 0x1040720#64
public abbrev gDataAddr         : BitVec 64 := 0x1040724#64
public abbrev gArgsAddr         : BitVec 64 := 0x1050728#64
public abbrev gPushStacksAddr   : BitVec 64 := 0x1050790#64
public abbrev gPopStacksAddr    : BitVec 64 := 0x1058790#64

public abbrev casTreiberAddrs : MtRuntimeAddrs :=
  { startAddr           := startPc
    cMainAddr           := cMainPc
    readStdinLimitAddr  := mtReadStdinPc
    spawnAddr           := mtSpawnPc
    atomicU64InitAddr   := some mtAtomicU64InitPc
    atomicU64LoadAddr   := some mtAtomicU64LoadPc
    atomicU64CasAddr    := some mtAtomicU64CasPc
    wgInitAddr          := some mtWgInitPc
    wgAddAddr           := some mtWgAddPc
    wgDoneAddr          := some mtWgDonePc
    wgWaitAddr          := some mtWgWaitPc }

public abbrev treiberPushWords : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xd503201f#32, 0x10081de8#32, 0xa9014ff4#32
  , 0x2a0003e9#32, 0x8b205114#32, 0xd503201f#32, 0x10081d13#32
  , 0xb2600135#32, 0xaa1303e0#32, 0x97ffffc5#32, 0x92607c08#32
  , 0xaa0003e1#32, 0xaa1303e0#32, 0x8b150102#32, 0xb9000a81#32
  , 0x97ffffc1#32, 0x34ffff00#32, 0xa9414ff4#32, 0xa8c257fe#32
  , 0xd65f03c0#32 ]

public abbrev treiberPopWords : List (BitVec 32) :=
  [ 0xf81d0ffe#32, 0xa90157f6#32, 0xd503201f#32, 0x10081b35#32
  , 0xa9024ff4#32, 0xd503201f#32, 0x10081a93#32, 0xd2c00036#32
  , 0xaa1303e0#32, 0x97ffffb1#32, 0xaa0003f4#32, 0x3100069f#32
  , 0x54000140#32, 0x8b3452a8#32, 0x92607e89#32, 0xaa1303e0#32
  , 0xaa1403e1#32, 0xb9400908#32, 0xaa080128#32, 0x8b160102#32
  , 0x97ffffa8#32, 0x34fffe60#32, 0x2a1403e0#32, 0xa9424ff4#32
  , 0xa94157f6#32, 0xf84307fe#32, 0xd65f03c0#32 ]

/-- Persistent frozen `WorkerArg` struct (`{id, start, end}`) at `argAddr`. -/
public def workerArgFrozen {Extra : Nat → Iris.GFunctor}
    (argAddr : BitVec 64) (w lo hi : Nat) : MtIPropFor Extra :=
  iprop(ptsTo64 argAddr .discard (BitVec.ofNat 64 w) ∗
        ptsTo64 (argAddr + 8#64) .discard (BitVec.ofNat 64 lo) ∗
        ptsTo64 (argAddr + 16#64) .discard (BitVec.ofNat 64 hi))

public instance instPersistentWorkerArgFrozen {Extra : Nat → Iris.GFunctor}
    (argAddr : BitVec 64) (w lo hi : Nat) :
    Persistent (workerArgFrozen (Extra := Extra) argAddr w lo hi) := by
  unfold workerArgFrozen; infer_instance

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d := by decide) :
    a + b + c = a + d := by rw [BitVec.add_assoc, h]

private theorem mod16_sub_const {sp c : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hc : c.toNat % 16 = 0 := by decide) : (sp - c).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; omega

public theorem ptsToBytes_split_8 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : 8 ≤ bs.length) (hb : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v : BitVec 64, ptsTo64 addr (.own 1) v ∗
            ptsToBytes (addr + 8#64) (.own 1) (bs.drop 8)) := by
  rw [ptsToBytes_split_ptsTo64 (Extra := Extra) addr (.own 1) bs hlen hb]
  mt_start as ⟨h0, h1⟩
  mt_exists (Arm64.word64OfBytesLE bs 0)
  mt_splitl [h0]; · mt_exact h0
  mt_exact h1

public theorem ptsToBytes_split_16 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v0 v1 : BitVec 64, ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1) := by
  refine (ptsToBytes_split_8 addr bs (by omega) (by omega)).trans (BI.exists_elim fun v0 => ?_)
  refine (BI.sep_mono_right (ptsToBytes_split_8 (addr + 8#64) (bs.drop 8) (by simp [hlen]) (by simp [hlen]))).trans ?_
  refine BI.sep_exists_left.mp.trans (BI.exists_elim fun v1 => ?_)
  mt_start as ⟨h0, ⟨h1, _⟩⟩
  mt_exists v0, v1
  mt_splitl [h0]; · mt_exact h0
  mt_exact h1

public theorem ptsToBytes_split_32 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 : BitVec 64,
        ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
        ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3) := by
  rw [ptsToBytes_split_at (Extra := Extra) addr (.own 1) bs 16 (by omega) (by omega)]
  refine (BI.sep_mono (ptsToBytes_split_16 addr (bs.take 16) (by simp [hlen]))
    (ptsToBytes_split_16 (addr + 16#64) (bs.drop 16) (by simp [hlen]))).trans ?_
  rw [bv64_add_add addr 16#64 8#64 24#64]
  mt_start as ⟨⟨%v0, ⟨%v1, ⟨h0, h1⟩⟩⟩, ⟨%v2, ⟨%v3, ⟨h2, h3⟩⟩⟩⟩
  mt_exists v0, v1, v2, v3
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact h3

public theorem ptsToBytes_split_48 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 48) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 : BitVec 64,
        ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
        ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3 ∗
        ptsTo64 (addr + 32#64) (.own 1) v4 ∗ ptsTo64 (addr + 40#64) (.own 1) v5) := by
  rw [ptsToBytes_split_at (Extra := Extra) addr (.own 1) bs 32 (by omega) (by omega)]
  refine (BI.sep_mono (ptsToBytes_split_32 addr (bs.take 32) (by simp [hlen]))
    (ptsToBytes_split_16 (addr + 32#64) (bs.drop 32) (by simp [hlen]))).trans ?_
  rw [bv64_add_add addr 32#64 8#64 40#64]
  mt_start as ⟨⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩⟩⟩⟩⟩, ⟨%v4, ⟨%v5, ⟨h4, h5⟩⟩⟩⟩
  mt_exists v0, v1, v2, v3, v4, v5
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · mt_exact h3
  mt_splitl [h4]; · mt_exact h4
  mt_exact h5

public theorem ptsToBytes_join_32 {Extra : Nat → Iris.GFunctor}
    (addr v0 v1 v2 v3 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
          ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3) ⊢
      iprop(∃ bs' : List (BitVec 8), ⌜bs'.length = 32⌝ ∗ ptsToBytes addr (.own 1) bs') := by
  let bs := leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3
  have h8 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
  have hlen : bs.length = 32 := by simp only [bs, List.length_append, h8]
  have heq : ptsToBytes (Extra := Extra) addr (.own 1) bs =
      iprop(ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
            ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3) := by
    simp only [bs, List.append_assoc]
    rw [ptsToBytes_append addr (.own 1) (leBytes64 v0) _ (by simp only [List.length_append, h8]; omega), h8]
    rw [ptsToBytes_append (addr + 8#64) (.own 1) (leBytes64 v1) _ (by simp only [List.length_append, h8]; omega),
        h8, bv64_add_add addr 8#64 8#64 16#64]
    rw [ptsToBytes_append (addr + 16#64) (.own 1) (leBytes64 v2) _ (by simp only [h8]; omega),
        h8, bv64_add_add addr 16#64 8#64 24#64]
    simp only [ptsToBytes_leBytes64_eq]
  mt_start as ⟨h0, ⟨h1, ⟨h2, h3⟩⟩⟩
  mt_exists bs
  mt_splitl []; · mt_pure; exact hlen
  rw [heq]
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_exact h3

public theorem ptsToBytes_join_48 {Extra : Nat → Iris.GFunctor}
    (addr v0 v1 v2 v3 v4 v5 : BitVec 64) :
    iprop(ptsTo64 (Extra := Extra) addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
          ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3 ∗
          ptsTo64 (addr + 32#64) (.own 1) v4 ∗ ptsTo64 (addr + 40#64) (.own 1) v5) ⊢
      iprop(∃ bs' : List (BitVec 8), ⌜bs'.length = 48⌝ ∗ ptsToBytes addr (.own 1) bs') := by
  let bs := leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2 ++ leBytes64 v3 ++ leBytes64 v4 ++ leBytes64 v5
  have h8 (v : BitVec 64) : (leBytes64 v).length = 8 := rfl
  have hlen : bs.length = 48 := by simp only [bs, List.length_append, h8]
  have heq : ptsToBytes (Extra := Extra) addr (.own 1) bs =
      iprop(ptsTo64 addr (.own 1) v0 ∗ ptsTo64 (addr + 8#64) (.own 1) v1 ∗
            ptsTo64 (addr + 16#64) (.own 1) v2 ∗ ptsTo64 (addr + 24#64) (.own 1) v3 ∗
            ptsTo64 (addr + 32#64) (.own 1) v4 ∗ ptsTo64 (addr + 40#64) (.own 1) v5) := by
    simp only [bs, List.append_assoc]
    rw [ptsToBytes_append addr (.own 1) (leBytes64 v0) _ (by simp only [List.length_append, h8]; omega), h8]
    rw [ptsToBytes_append (addr + 8#64) (.own 1) (leBytes64 v1) _ (by simp only [List.length_append, h8]; omega),
        h8, bv64_add_add addr 8#64 8#64 16#64]
    rw [ptsToBytes_append (addr + 16#64) (.own 1) (leBytes64 v2) _ (by simp only [List.length_append, h8]; omega),
        h8, bv64_add_add addr 16#64 8#64 24#64]
    rw [ptsToBytes_append (addr + 24#64) (.own 1) (leBytes64 v3) _ (by simp only [List.length_append, h8]; omega),
        h8, bv64_add_add addr 24#64 8#64 32#64]
    rw [ptsToBytes_append (addr + 32#64) (.own 1) (leBytes64 v4) _ (by simp only [h8]; omega),
        h8, bv64_add_add addr 32#64 8#64 40#64]
    simp only [ptsToBytes_leBytes64_eq]
  mt_start as ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩⟩
  mt_exists bs
  mt_splitl []; · mt_pure; exact hlen
  rw [heq]
  mt_splitl [h0]; · mt_exact h0
  mt_splitl [h1]; · mt_exact h1
  mt_splitl [h2]; · mt_exact h2
  mt_splitl [h3]; · mt_exact h3
  mt_splitl [h4]; · mt_exact h4
  mt_exact h5

public theorem bv64_uxtw4_eq (idx : Nat) (hidx : idx < 2 ^ 32) :
    (BitVec.ofNat 32 idx).zeroExtend 64 <<< 4 = BitVec.ofNat 64 (16 * idx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mul_comm idx 16]

public theorem cmn_w_1_z_iff (w : BitVec 32) :
    (w + 1#32 == 0#32) = decide (w = tsEmpty) := by
  by_cases h : w = tsEmpty
  · subst h; decide
  · have hne : w + 1#32 ≠ 0#32 := fun heq => h (by unfold tsEmpty; bv_omega)
    simp [h, beq_false_of_ne hne]

/-! ## 2. O(1) Local Stepping Macros & Pure-Instruction Evaluators -/

private theorem wpStop_cw_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc :=
  (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans (wpStop_pure_step halign heval)

private theorem wpStop_cw_pure_later {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {word : BitVec 32}
    {rb rb' : MachineRegs} (idx : Nat)
    (hget : ws[idx]? = some word)
    (hpc : pc = base + BitVec.ofNat 64 (4 * idx))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ▷ (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  refine (BI.sep_mono_left (codeWords_lookup idx hget hpc)).trans ?_
  have h := wpStop_pure_step_later (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E)
    (L := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) halign heval
  refine Entails.trans ?_ h
  mt_start as ⟨#hcw, ⟨#htr, ⟨hreg, hL⟩⟩⟩
  mt_splitl []; · mt_exact hcw
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hL]; · mt_exact hL
  mt_intro hK hreg'
  mt_specialize hK with hreg'
  mt_exact hK

local macro "cw_step " hCW:ident "," htr:ident "," hreg:ident "," base:term "," ws:term "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure (base := $base) (ws := $ws) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_intro $hregPat))

local macro "cw_step_later " hCW:ident "," htr:ident "," hreg:ident "," base:term "," ws:term "," idx:num "," hev:term : tactic => do
  let hregPat ← `(mtPat| $hreg:ident)
  `(tactic| (
    apply MtEnvsEntails.apply_entails (wpStop_cw_pure_later (base := $base) (ws := $ws) $idx rfl (by decide) (by decide) $hev)
    mt_splitl []; (focus mt_exact $hCW)
    mt_splitl []; (focus mt_exact $htr)
    mt_splitl [$hreg]; (focus mt_exact $hreg)
    mt_next
    mt_intro $hregPat))

local macro "push_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step $hCW, $htr, $hreg, treiberPushPc, treiberPushWords, $idx, $hev)

local macro "push_step_later " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step_later $hCW, $htr, $hreg, treiberPushPc, treiberPushWords, $idx, $hev)

local macro "pop_step " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step $hCW, $htr, $hreg, treiberPopPc, treiberPopWords, $idx, $hev)

local macro "pop_step_later " hCW:ident "," htr:ident "," hreg:ident "," idx:num "," hev:term : tactic =>
  `(tactic| cw_step_later $hCW, $htr, $hreg, treiberPopPc, treiberPopWords, $idx, $hev)

private theorem ev_nop (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd503201f#32 rb = some (pc + 4#64, rb) :=
  evalPureWord?_of_dec (inst := .nop) (by decide) (by decide) rfl

private theorem ev_mov64 (pc : BitVec 64) (word : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64,
      readReg_W64, writeReg_W64, readReg64_xzr, BitVec.zero_or]
    simp)

private theorem ev_mov32 (pc : BitVec 64) (word : BitVec 32) (rd rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (((rb.readReg64 rm).truncate 32).zeroExtend 64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift32,
      readReg_W32, writeReg_W32, readReg64_xzr]
    simp)

private theorem ev_orr64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ||| rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_adr (pc : BitVec 64) (word : BitVec 32) (rd : Reg) (imm target : BitVec 64)
    (rb : MachineRegs) (hdec : Arm64.decode word = some (.adr false rd imm))
    (htgt : pc + imm = target) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd target) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAdrPure, Bool.false_eq_true, ↓reduceIte, htgt])

private theorem ev_add64 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubShift .W64 .ADD rd rn rm .LSL 0)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + rb.readReg64 rm)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, shiftVal, shift64, readReg_W64, writeReg_W64]
    simp)

private theorem ev_add_uxtw4 (pc : BitVec 64) (word : BitVec 32) (rd rn rm : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubExt .W64 .ADD rd rn rm .UXTW 4)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + (((rb.readReg64 rm).truncate 32).zeroExtend 64 <<< 4))) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubExtPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, extendVal, readReg_W64, writeReg_W64])

private theorem ev_and_hi32 (pc : BitVec 64) (word : BitVec 32) (rd rn : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalImm .W64 .AND rd rn 0xffffffff00000000#64)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn &&& 0xffffffff00000000#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?]
    rfl)

private theorem ev_orr_bit32 (pc : BitVec 64) (word : BitVec 32) (rd rn : Reg) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalImm .W64 .ORR rd rn 0x100000000#64)) :
    evalPureWord? pc word rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn ||| 0x100000000#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?]
    rfl)

private theorem ev_movz_bit32 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2c00036#32 rb = some (pc + 4#64, rb.writeReg64 .x22 0x100000000#64) :=
  evalPureWord?_of_dec (inst := .moveWide .W64 .MOVZ .x22 1#16 32) (by decide) rfl (by
    simp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, writeReg_W64]
    rfl)

private theorem ev_bl (pc : BitVec 64) (word : BitVec 32) (off target : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg64 .x30 (pc + 4#64)) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, htgt])

private theorem ev_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.readReg64 .x30, rb) :=
  evalPureWord?_of_dec (inst := .ret .x30) (by decide) rfl rfl

private theorem ev_cbz_w0 (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W32 false .x0 off)) :
    evalPureWord? pc word rb =
      some (if rb.x0.truncate 32 = 0#32 then pc + off else pc + 4#64, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    simp only [AtomSep.evalPureInstr?, readReg_W32, readReg64_x0]
    by_cases h : rb.x0.truncate 32 = 0#32
    · rw [h]; simp
    · have h64 : (rb.x0.truncate 32).zeroExtend 64 ≠ 0#64 := fun heq => h (by bv_omega)
      simp only [h, ↓reduceIte, beq_false_of_ne h64, Bool.false_eq_true])

private theorem ev_cmn_w20_1 (pc : BitVec 64) (rb : MachineRegs) :
    ∃ ps : PState, ps.z = decide (rb.x20.truncate 32 = tsEmpty) ∧
      evalPureWord? pc 0x3100069f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0x3100069f#32 = some (.addSubImm .W32 .ADDS .xzr .x20 1#12 false) := by decide
  refine ⟨AtomSep.addPState (rb.x20.truncate 32) 1#32, ?_, evalPureWord?_of_dec hdec rfl ?_⟩
  · rw [AtomSep.addPState_z, cmn_w_1_z_iff]
  · simp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
      AtomSep.applyOptPState, Bool.false_eq_true, ↓reduceIte, readReg_W32,
      readReg64_x20, writeReg_W32, writeReg64_xzr]
    simp [AtomSep.addPState]

private theorem ev_beq (pc : BitVec 64) (word : BitVec 32) (off : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bCond .EQ off)) :
    evalPureWord? pc word rb =
      some (if rb.pstate.z then pc + off else pc + 4#64, rb) :=
  evalPureWord?_of_dec hdec rfl (by
    by_cases hz : rb.pstate.z <;> simp only [AtomSep.evalPureInstr?, ConditionHolds, hz, ↓reduceIte, Bool.false_eq_true])

-- Hoisted pure evaluation lemmas for `treiber_push` and `treiber_pop`
private theorem ev_push_2 (rb : MachineRegs) :
    evalPureWord? 0x10102fc#64 0x10081de8#32 rb = some (0x10102fc#64 + 4#64, rb.writeReg64 .x8 gNodesAddr) :=
  ev_adr 0x10102fc#64 0x10081de8#32 .x8 (gNodesAddr - 0x10102fc#64) gNodesAddr rb (by decide) (by decide)
private theorem ev_push_4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2a0003e9#32 rb = some (pc + 4#64, rb.writeReg64 .x9 (((rb.readReg64 .x0).truncate 32).zeroExtend 64)) :=
  ev_mov32 pc 0x2a0003e9#32 .x9 .x0 rb (by decide)
private theorem ev_push_5 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b205114#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x8 + (((rb.readReg64 .x0).truncate 32).zeroExtend 64 <<< 4))) :=
  ev_add_uxtw4 pc 0x8b205114#32 .x20 .x8 .x0 rb (by decide)
private theorem ev_push_7 (rb : MachineRegs) :
    evalPureWord? 0x1010310#64 0x10081d13#32 rb = some (0x1010310#64 + 4#64, rb.writeReg64 .x19 gHeadAddr) :=
  ev_adr 0x1010310#64 0x10081d13#32 .x19 (gHeadAddr - 0x1010310#64) gHeadAddr rb (by decide) (by decide)
private theorem ev_push_8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xb2600135#32 rb = some (pc + 4#64, rb.writeReg64 .x21 (rb.readReg64 .x9 ||| 0x100000000#64)) :=
  ev_orr_bit32 pc 0xb2600135#32 .x21 .x9 rb (by decide)
private theorem ev_push_9 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1303e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (rb.readReg64 .x19)) :=
  ev_mov64 pc 0xaa1303e0#32 .x0 .x19 rb (by decide)
private theorem ev_push_10 (rb : MachineRegs) :
    evalPureWord? 0x101031c#64 0x97ffffc5#32 rb = some (mtAtomicU64LoadPc, rb.writeReg64 .x30 (0x101031c#64 + 4#64)) :=
  ev_bl 0x101031c#64 0x97ffffc5#32 (mtAtomicU64LoadPc - 0x101031c#64) mtAtomicU64LoadPc rb (by decide) (by decide)
private theorem ev_push_11 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x92607c08#32 rb = some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x0 &&& 0xffffffff00000000#64)) :=
  ev_and_hi32 pc 0x92607c08#32 .x8 .x0 rb (by decide)
private theorem ev_push_12 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003e1#32 rb = some (pc + 4#64, rb.writeReg64 .x1 (rb.readReg64 .x0)) :=
  ev_mov64 pc 0xaa0003e1#32 .x1 .x0 rb (by decide)
private theorem ev_push_14 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b150102#32 rb = some (pc + 4#64, rb.writeReg64 .x2 (rb.readReg64 .x8 + rb.readReg64 .x21)) :=
  ev_add64 pc 0x8b150102#32 .x2 .x8 .x21 rb (by decide)
private theorem ev_push_16 (rb : MachineRegs) :
    evalPureWord? 0x1010334#64 0x97ffffc1#32 rb = some (mtAtomicU64CasPc, rb.writeReg64 .x30 (0x1010334#64 + 4#64)) :=
  ev_bl 0x1010334#64 0x97ffffc1#32 (mtAtomicU64CasPc - 0x1010334#64) mtAtomicU64CasPc rb (by decide) (by decide)
private theorem ev_push_17 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x34ffff00#32 rb = some (if rb.x0.truncate 32 = 0#32 then pc + (-32#64) else pc + 4#64, rb) :=
  ev_cbz_w0 pc 0x34ffff00#32 (-32#64) rb (by decide)

private theorem ev_pop_3 (rb : MachineRegs) :
    evalPureWord? 0x1010354#64 0x10081b35#32 rb = some (0x1010354#64 + 4#64, rb.writeReg64 .x21 gNodesAddr) :=
  ev_adr 0x1010354#64 0x10081b35#32 .x21 (gNodesAddr - 0x1010354#64) gNodesAddr rb (by decide) (by decide)
private theorem ev_pop_6 (rb : MachineRegs) :
    evalPureWord? 0x1010360#64 0x10081a93#32 rb = some (0x1010360#64 + 4#64, rb.writeReg64 .x19 gHeadAddr) :=
  ev_adr 0x1010360#64 0x10081a93#32 .x19 (gHeadAddr - 0x1010360#64) gHeadAddr rb (by decide) (by decide)
private theorem ev_pop_9 (rb : MachineRegs) :
    evalPureWord? 0x101036c#64 0x97ffffb1#32 rb = some (mtAtomicU64LoadPc, rb.writeReg64 .x30 (0x101036c#64 + 4#64)) :=
  ev_bl 0x101036c#64 0x97ffffb1#32 (mtAtomicU64LoadPc - 0x101036c#64) mtAtomicU64LoadPc rb (by decide) (by decide)
private theorem ev_pop_10 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0003f4#32 rb = some (pc + 4#64, rb.writeReg64 .x20 (rb.readReg64 .x0)) :=
  ev_mov64 pc 0xaa0003f4#32 .x20 .x0 rb (by decide)
private theorem ev_pop_12 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000140#32 rb = some (if rb.pstate.z then pc + 40#64 else pc + 4#64, rb) :=
  ev_beq pc 0x54000140#32 40#64 rb (by decide)
private theorem ev_pop_13 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b3452a8#32 rb = some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x21 + (((rb.readReg64 .x20).truncate 32).zeroExtend 64 <<< 4))) :=
  ev_add_uxtw4 pc 0x8b3452a8#32 .x8 .x21 .x20 rb (by decide)
private theorem ev_pop_14 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x92607e89#32 rb = some (pc + 4#64, rb.writeReg64 .x9 (rb.readReg64 .x20 &&& 0xffffffff00000000#64)) :=
  ev_and_hi32 pc 0x92607e89#32 .x9 .x20 rb (by decide)
private theorem ev_pop_16 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e1#32 rb = some (pc + 4#64, rb.writeReg64 .x1 (rb.readReg64 .x20)) :=
  ev_mov64 pc 0xaa1403e1#32 .x1 .x20 rb (by decide)
private theorem ev_pop_18 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa080128#32 rb = some (pc + 4#64, rb.writeReg64 .x8 (rb.readReg64 .x9 ||| rb.readReg64 .x8)) :=
  ev_orr64 pc 0xaa080128#32 .x8 .x9 .x8 rb (by decide)
private theorem ev_pop_19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x8b160102#32 rb = some (pc + 4#64, rb.writeReg64 .x2 (rb.readReg64 .x8 + rb.readReg64 .x22)) :=
  ev_add64 pc 0x8b160102#32 .x2 .x8 .x22 rb (by decide)
private theorem ev_pop_20 (rb : MachineRegs) :
    evalPureWord? 0x1010398#64 0x97ffffa8#32 rb = some (mtAtomicU64CasPc, rb.writeReg64 .x30 (0x1010398#64 + 4#64)) :=
  ev_bl 0x1010398#64 0x97ffffa8#32 (mtAtomicU64CasPc - 0x1010398#64) mtAtomicU64CasPc rb (by decide) (by decide)
private theorem ev_pop_21 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x34fffe60#32 rb = some (if rb.x0.truncate 32 = 0#32 then pc + (-52#64) else pc + 4#64, rb) :=
  ev_cbz_w0 pc 0x34fffe60#32 (-52#64) rb (by decide)
private theorem ev_pop_22 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2a1403e0#32 rb = some (pc + 4#64, rb.writeReg64 .x0 (((rb.readReg64 .x20).truncate 32).zeroExtend 64)) :=
  ev_mov32 pc 0x2a1403e0#32 .x0 .x20 rb (by decide)

/-- Callee-saved registers `x22..x29` untouched by `treiber_push`. -/
private def PushCalleeRest (rb rbL : MachineRegs) : Prop :=
  rbL.x22 = rb.x22 ∧ rbL.x23 = rb.x23 ∧ rbL.x24 = rb.x24 ∧ rbL.x25 = rb.x25 ∧
  rbL.x26 = rb.x26 ∧ rbL.x27 = rb.x27 ∧ rbL.x28 = rb.x28 ∧ rbL.x29 = rb.x29

/-- Callee-saved registers `x23..x29` untouched by `treiber_pop`. -/
private def PopCalleeRest (rb rbL : MachineRegs) : Prop :=
  rbL.x23 = rb.x23 ∧ rbL.x24 = rb.x24 ∧ rbL.x25 = rb.x25 ∧ rbL.x26 = rb.x26 ∧
  rbL.x27 = rb.x27 ∧ rbL.x28 = rb.x28 ∧ rbL.x29 = rb.x29

/-! ## 3. Parametric `treiber_push(uint32_t idx)` Specification (`0x10102f4`, 32B stack) -/

private theorem treiber_push_loop
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_head : AtomSep.MtIris.Namespace} {E : CoPset}
    {g : CasGhost} {idx : Nat} {rb : MachineRegs}
    (hsub : N_head.mask ⊆ E)
    (hsp32 : (rb.sp - 32#64).toNat % 16 = 0)
    (hidx : idx < g.n) :
    iprop(rt.RuntimeCode ∗ codeWords treiberPushPc treiberPushWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ erasedTrace) ⊢
      iprop(∀ (rbL : MachineRegs) (oldN : BitVec 32),
        ⌜rbL.sp = rb.sp - 32#64 ∧ rbL.x19 = gHeadAddr ∧
         rbL.x20 = nodeValAddr g.gNodes idx ∧
         rbL.x21 = (BitVec.ofNat 32 idx).zeroExtend 64 ||| 0x100000000#64 ∧
         PushCalleeRest rb rbL⌝ -∗
        regsOwnAt tid rbL -∗ exclMonAt tid none -∗
        ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) oldN -∗
        ptsTo64 (rb.sp - 32#64) (.own 1) rb.x30 -∗ ptsTo64 (rb.sp - 32#64 + 8#64) (.own 1) rb.x21 -∗
        ptsTo64 (rb.sp - 32#64 + 16#64) (.own 1) rb.x20 -∗ ptsTo64 (rb.sp - 32#64 + 24#64) (.own 1) rb.x19 -∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (∃ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ ∗ ptsToBytes (rb.sp - 32#64) (.own 1) stkBs') -∗
          setElem g.γPushed idx -∗
          wpStop Program.pureMem stop tid E rb.x30) -∗
        wpStop Program.pureMem stop tid E 0x1010318#64) := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hatom, #htr⟩⟩⟩
  mt_loeb as hIH
  mt_intro %rbL %oldN %hinvL hreg hex hnext hs0 hs1 hs2 hs3 hK
  obtain ⟨hspL, hx19L, hx20L, hx21L, hcalL⟩ := hinvL
  -- +24 (0x1010318): mov x0, x19 ; +28 (0x101031c): bl mt_atomic_u64_load
  push_step hCW, htr, hreg, 9, (ev_push_9 0x1010318#64 rbL)
  let rb9 := rbL.writeReg64 .x0 (rbL.readReg64 .x19)
  push_step hCW, htr, hreg, 10, (ev_push_10 rb9)
  let rbLoad := rb9.writeReg64 .x30 0x1010320#64
  apply MtEnvsEntails.apply_entails (rt.atomic_u64_load_spec (N := N_head) (a := gHeadAddr) (J := headInv g)
    (P_in := iprop(emp)) (P_out := fun _ => iprop(emp)) (rb := rbLoad)
    rfl hsub (by reg_proj [rbLoad, rb9, hx19L])
    (fun _ => BI.sep_emp.mp.trans (Iris.fupd_intro.trans (Iris.fupd_mono BI.sep_emp.mpr))))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro %oldVal hreg _
  rw [show rbLoad.x30 = 0x1010320#64 by reg_proj [rbLoad]]
  let rb10 := rbLoad.writeReg64 .x0 oldVal
  -- +2c..+38 (0x1010320..0x101032c): and x8, x0, hi32; mov x1, x0; mov x0, x19; add x2, x8, x21
  push_step hCW, htr, hreg, 11, (ev_push_11 0x1010320#64 rb10)
  let rb11 := rb10.writeReg64 .x8 (rb10.readReg64 .x0 &&& 0xffffffff00000000#64)
  push_step hCW, htr, hreg, 12, (ev_push_12 0x1010324#64 rb11)
  let rb12 := rb11.writeReg64 .x1 (rb11.readReg64 .x0)
  push_step hCW, htr, hreg, 13, (ev_push_9 0x1010328#64 rb12)
  let rb13 := rb12.writeReg64 .x0 (rb12.readReg64 .x19)
  push_step hCW, htr, hreg, 14, (ev_push_14 0x101032c#64 rb13)
  let rb14 := rb13.writeReg64 .x2 (rb13.readReg64 .x8 + rb13.readReg64 .x21)
  -- +3c (0x1010330): str w1, [x20, #0x8]
  have hnext_ea : rb14.readReg64 .x20 + 8#64 = nodeNextAddr g.gNodes idx := by
    reg_proj [rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx20L]
    unfold nodeValAddr nodeNextAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply MtEnvsEntails.apply_entails (wpStop_str32_offset (Extra := Extra) (pc := 0x1010330#64) (word := 0xb9000a81#32)
    (rt := .x1) (rn := .x20) (off := 8#64) (ea := nodeNextAddr g.gNodes idx)
    (old := oldN) (rb := rb14) (r := none)
    (by decide) (by decide) (by decide) hnext_ea)
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPushPc) (ws := treiberPushWords) 15 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hnext]; · mt_exact hnext
  mt_intro hreg hex hnext
  have hstr_val : (rb14.readReg64 .x1).truncate 32 = tsIdx oldVal := by
    reg_proj [rb14, rb13, rb12, rb11, rb10]; rfl
  rw [hstr_val]
  -- +40 (0x1010334): bl mt_atomic_u64_cas
  push_step hCW, htr, hreg, 16, (ev_push_16 rb14)
  let rbPreCas := rb14.writeReg64 .x30 0x1010338#64
  have hdesired : rbPreCas.x2 = tsPack (tsTag oldVal + 1#32) (BitVec.ofNat 32 idx) := by
    reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx21L]
    exact tsPack_push_arith oldVal (BitVec.ofNat 32 idx)
  apply MtEnvsEntails.apply_entails (rt.atomic_u64_cas_spec (N := N_head) (a := gHeadAddr) (J := headInv g)
    (expected := oldVal) (desired := tsPack (tsTag oldVal + 1#32) (BitVec.ofNat 32 idx))
    (P_in := ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) (tsIdx oldVal))
    (Q_ok := setElem g.γPushed idx)
    (Q_fail := fun _ => ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) (tsIdx oldVal))
    (rb := rbPreCas) (r := none)
    rfl hsub (by reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx19L])
    (by reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10]) hdesired
    (ghost_push_cas_ok (g := g) (E := E \ N_head.mask) (old := oldVal) (idx := idx) hidx)
    (fun _ _ => Iris.fupd_intro))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hnext]; · mt_exact hnext
  mt_intro %rbC %hcalC hreg hex hres
  rw [show rbPreCas.x30 = 0x1010338#64 by reg_proj [rbPreCas]]
  have hspC : rbC.sp = rb.sp - 32#64 := by
    rw [hcalC.sp_eq]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hspL]
  have hx19C : rbC.x19 = gHeadAddr := by
    rw [hcalC.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx19L]
  have hx20C : rbC.x20 = nodeValAddr g.gNodes idx := by
    rw [hcalC.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx20L]
  have hx21C : rbC.x21 = (BitVec.ofNat 32 idx).zeroExtend 64 ||| 0x100000000#64 := by
    rw [hcalC.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, hx21L]
  have hcalC_rest : PushCalleeRest rb rbC := by
    obtain ⟨c22, c23, c24, c25, c26, c27, c28, c29⟩ := hcalL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcalC.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c22]
    · rw [hcalC.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c23]
    · rw [hcalC.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c24]
    · rw [hcalC.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c25]
    · rw [hcalC.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c26]
    · rw [hcalC.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c27]
    · rw [hcalC.2.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c28]
    · rw [hcalC.2.2.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb14, rb13, rb12, rb11, rb10, rbLoad, rb9, c29]
  mt_cases hres as (hOk | hFail)
  · -- CAS succeeded (`rbC.x0 = 1#64`): fall through +44 (`cbz w0`), restore callee-saved, `ret`
    mt_cases hOk as ⟨%hx0_1, hpush_elem⟩
    have hcbz_ft : evalPureWord? 0x1010338#64 0x34ffff00#32 rbC = some (0x101033c#64, rbC) := by
      rw [ev_push_17 0x1010338#64 rbC, hx0_1]; rfl
    push_step hCW, htr, hreg, 17, hcbz_ft
    -- +48 (0x101033c): ldp x20, x19, [sp, #0x10]
    apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x101033c#64) (word := 0xa9414ff4#32)
      (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 16#64) (ea := rb.sp - 32#64 + 16#64)
      (dq := .own 1) (v1 := rb.x20) (v2 := rb.x19) (rb := rbC)
      (by decide) (by decide) (fun _ => by rw [hspC]; exact hsp32) (by reg_proj [hspC]))
    rw [bv64_add_add (rb.sp - 32#64) 16#64 8#64 24#64]
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPushPc) (ws := treiberPushWords) 18 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_intro hreg hs2 hs3
    let rb18 := (rbC.writeReg64 .x20 rb.x20).writeReg64 .x19 rb.x19
    -- +4c (0x1010340): ldp x30, x21, [sp], #0x20
    apply MtEnvsEntails.apply_entails (wpStop_ldp64_postIdx (Extra := Extra) (pc := 0x1010340#64) (word := 0xa8c257fe#32)
      (rt1 := .x30) (rt2 := .x21) (rn := .sp) (off := 32#64) (ea := rb.sp - 32#64)
      (dq := .own 1) (v1 := rb.x30) (v2 := rb.x21) (rb := rb18)
      (by decide) (by decide) (fun _ => by reg_proj [rb18, hspC]; exact hsp32) (by reg_proj [rb18, hspC]))
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPushPc) (ws := treiberPushWords) 19 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs1]; · mt_exact hs1
    mt_intro hreg hs0 hs1
    let rbRet := ((rb18.writeReg64 .sp (rb.sp - 32#64 + 32#64)).writeReg64 .x30 rb.x30).writeReg64 .x21 rb.x21
    -- +50 (0x1010344): ret
    push_step hCW, htr, hreg, 20, (ev_ret 0x1010344#64 rbRet)
    rw [show rbRet.readReg64 .x30 = rb.x30 by reg_proj [rbRet]]
    have hcal_final : PreservesCalleeRegs rb rbRet := by
      obtain ⟨c22, c23, c24, c25, c26, c27, c28, c29⟩ := hcalC_rest
      reg_proj [PreservesCalleeRegs, rbRet, rb18, BitVec.sub_add_cancel,
        c22, c23, c24, c25, c26, c27, c28, c29]
    mt_apply (entails_cut (ptsToBytes_join_32 (Extra := Extra) (rb.sp - 32#64) rb.x30 rb.x21 rb.x20 rb.x19))
    mt_splitl [hs0, hs1, hs2, hs3]
    · mt_splitl [hs0]; · mt_exact hs0
      mt_splitl [hs1]; · mt_exact hs1
      mt_splitl [hs2]; · mt_exact hs2
      mt_exact hs3
    mt_intro hStk'
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hcal_final))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hCalP
    mt_specialize hK with %rbRet hCalP hreg hex hStk' hpush_elem
    mt_exact hK
  · -- CAS failed (`rbC.x0 = 0#64`): branch back to `0x1010318` stripping `▷ LoopBody`
    mt_cases hFail as ⟨%hx0_0, ⟨_, ⟨_, hnext'⟩⟩⟩
    have hcbz_bt : evalPureWord? 0x1010338#64 0x34ffff00#32 rbC = some (0x1010318#64, rbC) := by
      rw [ev_push_17 0x1010338#64 rbC, hx0_0]; rfl
    push_step_later hCW, htr, hreg, 17, hcbz_bt
    have hinvC : rbC.sp = rb.sp - 32#64 ∧ rbC.x19 = gHeadAddr ∧
        rbC.x20 = nodeValAddr g.gNodes idx ∧
        rbC.x21 = (BitVec.ofNat 32 idx).zeroExtend 64 ||| 0x100000000#64 ∧
        PushCalleeRest rb rbC := ⟨hspC, hx19C, hx20C, hx21C, hcalC_rest⟩
    mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinvC))
    mt_splitl []; · exact MtEnvsEntails.emp_intro
    mt_intro hInvC
    mt_specialize hIH with %rbC %(tsIdx oldVal) hInvC hreg hex hnext' hs0 hs1 hs2 hs3 hK
    mt_frame

public theorem treiber_push_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_head : AtomSep.MtIris.Namespace} {E : CoPset}
    {g : CasGhost} {idx : Nat} {oldNext : BitVec 32}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (hsub : N_head.mask ⊆ E)
    (hgNodes : g.gNodes = gNodesAddr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hstk : stkBs.length = 32)
    (hx0 : rb.x0.truncate 32 = BitVec.ofNat 32 idx)
    (hidx : idx < g.n)
    (hn_bound : g.n < 2 ^ 32 - 1) :
    iprop(rt.RuntimeCode ∗ codeWords treiberPushPc treiberPushWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          ptsTo32 (nodeNextAddr g.gNodes idx) (.own 1) oldNext ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            (∃ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ ∗ ptsToBytes (rb.sp - 32#64) (.own 1) stkBs') -∗
            setElem g.γPushed idx -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E treiberPushPc := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_left (ptsToBytes_split_32 _ stkBs hstk)))))))).trans ?_
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hatom, ⟨#htr, ⟨hreg, ⟨hex, ⟨⟨%s0, ⟨%s1, ⟨%s2, ⟨%s3, ⟨hs0, ⟨hs1, ⟨hs2, hs3⟩⟩⟩⟩⟩⟩⟩, ⟨hnext, hK⟩⟩⟩⟩⟩⟩⟩⟩
  have hsp32 : (rb.sp - 32#64).toNat % 16 = 0 := mod16_sub_const hsp
  -- +00 (0x10102f4): stp x30, x21, [sp, #-0x20]!
  apply MtEnvsEntails.apply_entails (wpStop_stp64_preIdx (Extra := Extra) (pc := 0x10102f4#64) (word := 0xa9be57fe#32)
    (rt1 := .x30) (rt2 := .x21) (rn := .sp) (off := -32#64) (ea := rb.sp - 32#64)
    (rb := rb) (r := r) (old1 := s0) (old2 := s1)
    (by decide) (by decide) (fun _ => hsp) (by reg_proj [BitVec.add_neg_eq_sub]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPushPc) (ws := treiberPushWords) 0 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs0]; · mt_exact hs0
  mt_splitl [hs1]; · mt_exact hs1
  mt_intro hreg hex hs0 hs1
  let rb0 := rb.writeReg64 .sp (rb.sp - 32#64)
  -- +04 (0x10102f8): nop ; +08 (0x10102fc): adr x8, gNodesAddr
  push_step hCW, htr, hreg, 1, (ev_nop 0x10102f8#64 rb0)
  push_step hCW, htr, hreg, 2, (ev_push_2 rb0)
  let rb2 := rb0.writeReg64 .x8 gNodesAddr
  -- +0c (0x1010300): stp x20, x19, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x1010300#64) (word := 0xa9014ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 16#64) (ea := rb.sp - 32#64 + 16#64)
    (rb := rb2) (r := none) (old1 := s2) (old2 := s3)
    (by decide) (by decide) (fun _ => by reg_proj [rb2, rb0]; exact hsp32) (by reg_proj [rb2, rb0]))
  rw [bv64_add_add (rb.sp - 32#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPushPc) (ws := treiberPushWords) 3 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hex hs2 hs3
  -- +10 (0x1010304): mov w9, w0
  push_step hCW, htr, hreg, 4, (ev_push_4 0x1010304#64 rb2)
  let rb4 := rb2.writeReg64 .x9 (((rb2.readReg64 .x0).truncate 32).zeroExtend 64)
  -- +14 (0x1010308): add x20, x8, w0, uxtw #4
  push_step hCW, htr, hreg, 5, (ev_push_5 0x1010308#64 rb4)
  let rb5 := rb4.writeReg64 .x20 (rb4.readReg64 .x8 + (((rb4.readReg64 .x0).truncate 32).zeroExtend 64 <<< 4))
  -- +18 (0x101030c): nop ; +1c (0x1010310): adr x19, gHeadAddr ; +20 (0x1010314): orr x21, x9, #0x100000000
  push_step hCW, htr, hreg, 6, (ev_nop 0x101030c#64 rb5)
  push_step hCW, htr, hreg, 7, (ev_push_7 rb5)
  let rb7 := rb5.writeReg64 .x19 gHeadAddr
  push_step hCW, htr, hreg, 8, (ev_push_8 0x1010314#64 rb7)
  let rb8 := rb7.writeReg64 .x21 (rb7.readReg64 .x9 ||| 0x100000000#64)
  -- Normalize saved values on stack slots and enter `treiber_push_loop`
  rw [show rb.readReg64 .x30 = rb.x30 by reg_proj [],
      show rb.readReg64 .x21 = rb.x21 by reg_proj [],
      show rb2.readReg64 .x20 = rb.x20 by reg_proj [rb2, rb0],
      show rb2.readReg64 .x19 = rb.x19 by reg_proj [rb2, rb0]]
  have hinv0 : rb8.sp = rb.sp - 32#64 ∧ rb8.x19 = gHeadAddr ∧
      rb8.x20 = nodeValAddr g.gNodes idx ∧
      rb8.x21 = (BitVec.ofNat 32 idx).zeroExtend 64 ||| 0x100000000#64 ∧
      PushCalleeRest rb rb8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · reg_proj [rb8, rb7, rb5, rb4, rb2, rb0]
    · reg_proj [rb8, rb7]
    · reg_proj [rb8, rb7, rb5, rb4, rb2, rb0, hx0]
      rw [bv64_uxtw4_eq idx (by omega), hgNodes]; rfl
    · reg_proj [rb8, rb7, rb5, rb4, rb2, rb0, hx0]
    · reg_proj [PushCalleeRest, rb8, rb7, rb5, rb4, rb2, rb0]
  mt_apply (entails_cut (treiber_push_loop rt (stop := stop) (tid := tid) (N_head := N_head)
    (E := E) (g := g) (idx := idx) (rb := rb) hsub hsp32 hidx))
  mt_splitl []
  · mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_exact htr
  mt_intro hLoop
  mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinv0))
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro hInv0
  mt_specialize hLoop with %rb8 %oldNext hInv0 hreg hex hnext hs0 hs1 hs2 hs3 hK
  mt_exact hLoop

/-! ## 4. Parametric `treiber_pop()` Specification (`0x1010348`, 48B stack) -/

private theorem treiber_pop_epilogue
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {g : CasGhost} {w : Fin g.workers} {k : Nat}
    {rb rbE : MachineRegs} {s1 : BitVec 64}
    (hsp48 : (rb.sp - 48#64).toNat % 16 = 0)
    (hspE : rbE.sp = rb.sp - 48#64)
    (hcalE : PopCalleeRest rb rbE) :
    iprop(codeWords treiberPopPc treiberPopWords ∗
          erasedTrace ∗ regsOwnAt tid rbE ∗ exclMonAt tid none ∗
          ptsTo64 (rb.sp - 48#64) (.own 1) rb.x30 ∗ ptsTo64 (rb.sp - 48#64 + 8#64) (.own 1) s1 ∗
          ptsTo64 (rb.sp - 48#64 + 16#64) (.own 1) rb.x22 ∗ ptsTo64 (rb.sp - 48#64 + 24#64) (.own 1) rb.x21 ∗
          ptsTo64 (rb.sp - 48#64 + 32#64) (.own 1) rb.x20 ∗ ptsTo64 (rb.sp - 48#64 + 40#64) (.own 1) rb.x19 ∗
          ((⌜rbE.x20.truncate 32 = tsEmpty⌝ ∗ ghostHalf (g.γWcnt w) k ∗
              ∃ nexts : List (BitVec 32), shot (Extra := Extra) g.γFrozen nexts ∗ shot (Extra := Extra) g.γEmpty ())
           ∨
           (∃ idx : Nat, ⌜idx < g.n ∧ (rbE.x20.truncate 32).zeroExtend 64 = (BitVec.ofNat 32 idx).zeroExtend 64⌝ ∗
              ghostHalf (g.γWcnt w) (k + 1) ∗ setElem (Extra := Extra) g.γPopped idx)) ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            (∃ stkBs' : List (BitVec 8), ⌜stkBs'.length = 48⌝ ∗ ptsToBytes (rb.sp - 48#64) (.own 1) stkBs') -∗
            ((⌜rb'.x0.truncate 32 = tsEmpty⌝ ∗ ghostHalf (g.γWcnt w) k ∗
                ∃ nexts : List (BitVec 32), shot g.γFrozen nexts ∗ shot g.γEmpty ())
             ∨
             (∃ idx : Nat, ⌜idx < g.n ∧ rb'.x0 = (BitVec.ofNat 32 idx).zeroExtend 64⌝ ∗
                ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx)) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E 0x10103a0#64 := by
  mt_start as ⟨#hCW, ⟨#htr, ⟨hreg, ⟨hex, ⟨hs0, ⟨hs1, ⟨hs2, ⟨hs3, ⟨hs4, ⟨hs5, ⟨hpost, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- +58 (0x10103a0): mov w0, w20
  pop_step hCW, htr, hreg, 22, (ev_pop_22 0x10103a0#64 rbE)
  let rb22 := rbE.writeReg64 .x0 (((rbE.readReg64 .x20).truncate 32).zeroExtend 64)
  -- +5c (0x10103a4): ldp x20, x19, [sp, #0x20]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x10103a4#64) (word := 0xa9424ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 32#64) (ea := rb.sp - 48#64 + 32#64)
    (dq := .own 1) (v1 := rb.x20) (v2 := rb.x19) (rb := rb22)
    (by decide) (by decide) (fun _ => by reg_proj [rb22, hspE]; exact hsp48) (by reg_proj [rb22, hspE]))
  rw [bv64_add_add (rb.sp - 48#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 23 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hs4 hs5
  let rb23 := (rb22.writeReg64 .x20 rb.x20).writeReg64 .x19 rb.x19
  -- +60 (0x10103a8): ldp x22, x21, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_ldp64_offset (Extra := Extra) (pc := 0x10103a8#64) (word := 0xa94157f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 16#64) (ea := rb.sp - 48#64 + 16#64)
    (dq := .own 1) (v1 := rb.x22) (v2 := rb.x21) (rb := rb23)
    (by decide) (by decide) (fun _ => by reg_proj [rb23, rb22, hspE]; exact hsp48) (by reg_proj [rb23, rb22, hspE]))
  rw [bv64_add_add (rb.sp - 48#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 24 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hs2 hs3
  let rb24 := (rb23.writeReg64 .x22 rb.x22).writeReg64 .x21 rb.x21
  -- +64 (0x10103ac): ldr x30, [sp], #0x30
  apply MtEnvsEntails.apply_entails (wpStop_ldr64_postIdx (Extra := Extra) (pc := 0x10103ac#64) (word := 0xf84307fe#32)
    (rt := .x30) (rn := .sp) (off := 48#64) (ea := rb.sp - 48#64)
    (dq := .own 1) (v := rb.x30) (rb := rb24)
    (by decide) (by decide) (fun _ => by reg_proj [rb24, rb23, rb22, hspE]; exact hsp48)
    (by reg_proj [rb24, rb23, rb22, hspE]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 25 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hs0
  let rbRet := (rb24.writeReg64 .sp (rb.sp - 48#64 + 48#64)).writeReg64 .x30 rb.x30
  -- +68 (0x10103b0): ret
  pop_step hCW, htr, hreg, 26, (ev_ret 0x10103b0#64 rbRet)
  rw [show rbRet.readReg64 .x30 = rb.x30 by reg_proj [rbRet]]
  have hcal_ret : PreservesCalleeRegs rb rbRet := by
    obtain ⟨c23, c24, c25, c26, c27, c28, c29⟩ := hcalE
    reg_proj [PreservesCalleeRegs, rbRet, rb24, rb23, rb22, BitVec.sub_add_cancel,
      c23, c24, c25, c26, c27, c28, c29]
  have hx0_ret : rbRet.x0 = (rbE.x20.truncate 32).zeroExtend 64 := by
    reg_proj [rbRet, rb24, rb23, rb22]
  have hx0_tr : rbRet.x0.truncate 32 = rbE.x20.truncate 32 := by
    rw [hx0_ret]; exact BitVec.setWidth_setWidth_of_le (rbE.x20.truncate 32) (by decide)
  mt_apply (entails_cut (ptsToBytes_join_48 (Extra := Extra) (rb.sp - 48#64) rb.x30 s1 rb.x22 rb.x21 rb.x20 rb.x19))
  mt_splitl [hs0, hs1, hs2, hs3, hs4, hs5]
  · mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs1]; · mt_exact hs1
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_exact hs5
  mt_intro hStk'
  mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hcal_ret))
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro hCalP
  rw [← hx0_ret, ← hx0_tr]
  mt_specialize hK with %rbRet hCalP hreg hex hStk' hpost
  mt_exact hK

private theorem treiber_pop_loop
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_head N_handoff : AtomSep.MtIris.Namespace} {E : CoPset}
    {g : CasGhost} {w : Fin g.workers} {k : Nat}
    {rb : MachineRegs} {s1 : BitVec 64}
    (hsub_head : N_head.mask ⊆ E)
    (hsub_ho : N_handoff.mask ⊆ E \ N_head.mask)
    (hgNodes : g.gNodes = gNodesAddr)
    (hsp48 : (rb.sp - 48#64).toNat % 16 = 0)
    (hn_pos : 0 < g.n)
    (hn_bound : g.n < 2 ^ 32 - 1) :
    iprop(rt.RuntimeCode ∗ codeWords treiberPopPc treiberPopWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗ inv N_handoff.mask (handoffInv g) ∗
          erasedTrace) ⊢
      iprop(∀ (rbL : MachineRegs),
        ⌜rbL.sp = rb.sp - 48#64 ∧ rbL.x19 = gHeadAddr ∧ rbL.x21 = gNodesAddr ∧
         rbL.x22 = 0x100000000#64 ∧ PopCalleeRest rb rbL⌝ -∗
        regsOwnAt tid rbL -∗ exclMonAt tid none -∗ ghostHalf (g.γWcnt w) k -∗
        ptsTo64 (rb.sp - 48#64) (.own 1) rb.x30 -∗ ptsTo64 (rb.sp - 48#64 + 8#64) (.own 1) s1 -∗
        ptsTo64 (rb.sp - 48#64 + 16#64) (.own 1) rb.x22 -∗ ptsTo64 (rb.sp - 48#64 + 24#64) (.own 1) rb.x21 -∗
        ptsTo64 (rb.sp - 48#64 + 32#64) (.own 1) rb.x20 -∗ ptsTo64 (rb.sp - 48#64 + 40#64) (.own 1) rb.x19 -∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (∃ stkBs' : List (BitVec 8), ⌜stkBs'.length = 48⌝ ∗ ptsToBytes (rb.sp - 48#64) (.own 1) stkBs') -∗
          ((⌜rb'.x0.truncate 32 = tsEmpty⌝ ∗ ghostHalf (g.γWcnt w) k ∗
              ∃ nexts : List (BitVec 32), shot g.γFrozen nexts ∗ shot g.γEmpty ())
           ∨
           (∃ idx : Nat, ⌜idx < g.n ∧ rb'.x0 = (BitVec.ofNat 32 idx).zeroExtend 64⌝ ∗
              ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx)) -∗
          wpStop Program.pureMem stop tid E rb.x30) -∗
        wpStop Program.pureMem stop tid E 0x1010368#64) := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hatom, ⟨#hho_inv, #htr⟩⟩⟩⟩
  mt_loeb as hIH
  mt_intro %rbL %hinvL hreg hex hwk hs0 hs1 hs2 hs3 hs4 hs5 hK
  obtain ⟨hspL, hx19L, hx21L, hx22L, hcalL⟩ := hinvL
  -- +20 (0x1010368): mov x0, x19 ; +24 (0x101036c): bl mt_atomic_u64_load
  pop_step hCW, htr, hreg, 8, (ev_push_9 0x1010368#64 rbL)
  let rb8 := rbL.writeReg64 .x0 (rbL.readReg64 .x19)
  pop_step hCW, htr, hreg, 9, (ev_pop_9 rb8)
  let rbLoad := rb8.writeReg64 .x30 0x1010370#64
  apply MtEnvsEntails.apply_entails (rt.atomic_u64_load_spec (N := N_head) (a := gHeadAddr) (J := headInv g)
    (P_in := inv N_handoff.mask (handoffInv g))
    (P_out := fun v => iprop(∃ nexts : List (BitVec 32), ⌜nexts.length = g.n⌝ ∗
      shot g.γFrozen nexts ∗ nodesNextFrozen g.gNodes g.n nexts ∗
      ((⌜tsIdx v = tsEmpty⌝ ∗ shot g.γEmpty ()) ∨
       ⌜∃ idx < g.n, tsIdx v = BitVec.ofNat 32 idx⌝)))
    (rb := rbLoad)
    rfl hsub_head (by reg_proj [rbLoad, rb8, hx19L])
    (fun v => BI.sep_comm.mp.trans (ghost_pop_load_step (g := g) (N_handoff := N_handoff.mask) (E := E \ N_head.mask) (v := v) hsub_ho hn_pos)))
  mt_splitl []; · mt_exact hrt
  mt_splitl []; · mt_exact hatom
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl []; · mt_exact hho_inv
  mt_intro %oldVal hreg ⟨%nexts, ⟨_, ⟨#hshotF, ⟨#hfrz, hcase⟩⟩⟩⟩
  rw [show rbLoad.x30 = 0x1010370#64 by reg_proj [rbLoad]]
  let rb9 := rbLoad.writeReg64 .x0 oldVal
  -- +28 (0x1010370): mov x20, x0
  pop_step hCW, htr, hreg, 10, (ev_pop_10 0x1010370#64 rb9)
  let rb10 := rb9.writeReg64 .x20 (rb9.readReg64 .x0)
  -- +2c (0x1010374): cmn w20, #0x1
  obtain ⟨psCmn, hpsZ, hevalCmn⟩ := ev_cmn_w20_1 0x1010374#64 rb10
  pop_step hCW, htr, hreg, 11, hevalCmn
  let rbBeq := rb10.setPState psCmn
  have hx20_beq : rbBeq.x20 = oldVal := by reg_proj [rbBeq, rb10, rb9]
  have hsp_beq : rbBeq.sp = rb.sp - 48#64 := by reg_proj [rbBeq, rb10, rb9, rbLoad, rb8, hspL]
  mt_cases hcase as (hEmpty | hNonEmpty)
  · -- Stack empty (`tsIdx oldVal = tsEmpty`): `b.eq 0x10103a0` TAKEN -> `treiber_pop_epilogue`
    mt_cases hEmpty as ⟨%hts_empty, #hshotE⟩
    have hbeq_t : evalPureWord? 0x1010378#64 0x54000140#32 rbBeq = some (0x10103a0#64, rbBeq) := by
      rw [ev_pop_12 0x1010378#64 rbBeq]
      have hz : rbBeq.pstate.z = true := by
        rw [show rbBeq.pstate = psCmn by reg_proj [rbBeq], hpsZ]
        rw [show rb10.x20 = oldVal by reg_proj [rb10, rb9], show oldVal.truncate 32 = tsIdx oldVal from rfl, hts_empty]
        rfl
      rw [hz]; rfl
    pop_step hCW, htr, hreg, 12, hbeq_t
    have hcalE : PopCalleeRest rb rbBeq := by
      obtain ⟨c23, c24, c25, c26, c27, c28, c29⟩ := hcalL
      reg_proj [PopCalleeRest, rbBeq, rb10, rb9, rbLoad, rb8, c23, c24, c25, c26, c27, c28, c29]
    apply MtEnvsEntails.apply_entails (treiber_pop_epilogue (Extra := Extra) (g := g) (w := w) (k := k)
      (rb := rb) (rbE := rbBeq) (s1 := s1) hsp48 hsp_beq hcalE)
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hs0]; · mt_exact hs0
    mt_splitl [hs1]; · mt_exact hs1
    mt_splitl [hs2]; · mt_exact hs2
    mt_splitl [hs3]; · mt_exact hs3
    mt_splitl [hs4]; · mt_exact hs4
    mt_splitl [hs5]; · mt_exact hs5
    mt_splitl [hwk]
    · apply MtEnvsEntails.apply_entails (BI.or_intro_left_trans .rfl)
      mt_splitl []; · mt_pure; rw [hx20_beq]; exact hts_empty
      mt_splitl [hwk]; · mt_exact hwk
      mt_exists nexts
      mt_splitl []; · mt_exact hshotF
      mt_exact hshotE
    mt_exact hK
  · -- Non-empty (`tsIdx oldVal = BitVec.ofNat 32 idx`, `idx < g.n`): `b.eq` NOT taken
    mt_cases hNonEmpty as %hexIdx
    obtain ⟨idx, hidx, hts_idx⟩ := hexIdx
    have hne_empty : tsIdx oldVal ≠ tsEmpty := by
      rw [hts_idx]; unfold tsEmpty
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)] at this
      omega
    have hbeq_f : evalPureWord? 0x1010378#64 0x54000140#32 rbBeq = some (0x101037c#64, rbBeq) := by
      rw [ev_pop_12 0x1010378#64 rbBeq]
      have hz : rbBeq.pstate.z = false := by
        rw [show rbBeq.pstate = psCmn by reg_proj [rbBeq], hpsZ]
        rw [show rb10.x20 = oldVal by reg_proj [rb10, rb9], show oldVal.truncate 32 = tsIdx oldVal from rfl]
        exact decide_eq_false hne_empty
      rw [hz]; rfl
    pop_step hCW, htr, hreg, 12, hbeq_f
    -- +34 (0x101037c): add x8, x21, w20, uxtw #4
    pop_step hCW, htr, hreg, 13, (ev_pop_13 0x101037c#64 rbBeq)
    let rb13 := rbBeq.writeReg64 .x8 (rbBeq.readReg64 .x21 + (((rbBeq.readReg64 .x20).truncate 32).zeroExtend 64 <<< 4))
    -- +38..+40 (0x1010380..0x1010388): and x9, x20, hi32; mov x0, x19; mov x1, x20
    pop_step hCW, htr, hreg, 14, (ev_pop_14 0x1010380#64 rb13)
    let rb14 := rb13.writeReg64 .x9 (rb13.readReg64 .x20 &&& 0xffffffff00000000#64)
    pop_step hCW, htr, hreg, 15, (ev_push_9 0x1010384#64 rb14)
    let rb15 := rb14.writeReg64 .x0 (rb14.readReg64 .x19)
    pop_step hCW, htr, hreg, 16, (ev_pop_16 0x1010388#64 rb15)
    let rb16 := rb15.writeReg64 .x1 (rb15.readReg64 .x20)
    -- +44 (0x101038c): ldr w8, [x8, #0x8] from persistent `nodesNextFrozen_lookup idx hidx`
    have hnext_ea : rb16.readReg64 .x8 + 8#64 = nodeNextAddr g.gNodes idx := by
      reg_proj [rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx21L]
      rw [← hgNodes, show oldVal.truncate 32 = tsIdx oldVal from rfl, hts_idx, bv64_uxtw4_eq idx (by omega)]
      unfold nodeNextAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply MtEnvsEntails.apply_entails (wpStop_ldr32_offset (Extra := Extra) (pc := 0x101038c#64) (word := 0xb9400908#32)
      (rt := .x8) (rn := .x8) (off := 8#64) (ea := nodeNextAddr g.gNodes idx)
      (dq := .discard) (v := nexts.getD idx 0#32) (rb := rb16)
      (by decide) (by decide) (by decide) hnext_ea)
    mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 17 rfl (by decide)); mt_exact hCW
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl []; · apply MtEnvsEntails.apply_entails (nodesNextFrozen_lookup idx hidx); mt_exact hfrz
    mt_intro hreg _
    let rb17 := rb16.writeReg64 .x8 ((nexts.getD idx 0#32).zeroExtend 64)
    -- +48 (0x1010390): orr x8, x9, x8 ; +4c (0x1010394): add x2, x8, x22 ; +50 (0x1010398): bl mt_atomic_u64_cas
    pop_step hCW, htr, hreg, 18, (ev_pop_18 0x1010390#64 rb17)
    let rb18 := rb17.writeReg64 .x8 (rb17.readReg64 .x9 ||| rb17.readReg64 .x8)
    pop_step hCW, htr, hreg, 19, (ev_pop_19 0x1010394#64 rb18)
    let rb19 := rb18.writeReg64 .x2 (rb18.readReg64 .x8 + rb18.readReg64 .x22)
    pop_step hCW, htr, hreg, 20, (ev_pop_20 rb19)
    let rbPreCas := rb19.writeReg64 .x30 0x101039c#64
    have hdesired : rbPreCas.x2 = tsPack (tsTag oldVal + 1#32) (nexts.getD idx 0#32) := by
      reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx22L]
      exact tsPack_pop_arith oldVal (nexts.getD idx 0#32)
    apply MtEnvsEntails.apply_entails (rt.atomic_u64_cas_spec (N := N_head) (a := gHeadAddr) (J := headInv g)
      (expected := oldVal) (desired := tsPack (tsTag oldVal + 1#32) (nexts.getD idx 0#32))
      (P_in := iprop(shot g.γFrozen nexts ∗ ghostHalf (g.γWcnt w) k))
      (Q_ok := iprop(ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx))
      (Q_fail := fun _ => iprop(shot g.γFrozen nexts ∗ ghostHalf (g.γWcnt w) k))
      (rb := rbPreCas) (r := none)
      rfl hsub_head
      (by reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx19L])
      (by reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9])
      hdesired
      (ghost_pop_cas_ok (g := g) (E := E \ N_head.mask) (old := oldVal) (nexts := nexts) (idx := idx) (w := w) (k := k) hidx hn_bound hts_idx)
      (fun _ _ => Iris.fupd_intro))
    mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_splitl [hex]; · mt_exact hex
    mt_splitl [hwk]; · mt_splitl []; · mt_exact hshotF
                       mt_exact hwk
    mt_intro %rbC %hcalC hreg hex hres
    rw [show rbPreCas.x30 = 0x101039c#64 by reg_proj [rbPreCas]]
    have hspC : rbC.sp = rb.sp - 48#64 := by
      rw [hcalC.sp_eq]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, hsp_beq]
    have hx19C : rbC.x19 = gHeadAddr := by
      rw [hcalC.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx19L]
    have hx20C : rbC.x20 = oldVal := by
      rw [hcalC.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, hx20_beq]
    have hx21C : rbC.x21 = gNodesAddr := by
      rw [hcalC.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx21L]
    have hx22C : rbC.x22 = 0x100000000#64 := by
      rw [hcalC.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, hx22L]
    have hcalC_rest : PopCalleeRest rb rbC := by
      obtain ⟨c23, c24, c25, c26, c27, c28, c29⟩ := hcalL
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcalC.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c23]
      · rw [hcalC.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c24]
      · rw [hcalC.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c25]
      · rw [hcalC.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c26]
      · rw [hcalC.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c27]
      · rw [hcalC.2.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c28]
      · rw [hcalC.2.2.2.2.2.2.2.2.2.2.1]; reg_proj [rbPreCas, rb19, rb18, rb17, rb16, rb15, rb14, rb13, rbBeq, rb10, rb9, rbLoad, rb8, c29]
    mt_cases hres as (hOk | hFail)
    · -- Pop CAS succeeded (`rbC.x0 = 1#64`): fall through `cbz w0` to `0x10103a0` (`treiber_pop_epilogue`)
      mt_cases hOk as ⟨%hx0_1, ⟨hwk1, helem⟩⟩
      have hcbz_ft : evalPureWord? 0x101039c#64 0x34fffe60#32 rbC = some (0x10103a0#64, rbC) := by
        rw [ev_pop_21 0x101039c#64 rbC, hx0_1]; rfl
      pop_step hCW, htr, hreg, 21, hcbz_ft
      apply MtEnvsEntails.apply_entails (treiber_pop_epilogue (Extra := Extra) (g := g) (w := w) (k := k)
        (rb := rb) (rbE := rbC) (s1 := s1) hsp48 hspC hcalC_rest)
      mt_splitl []; · mt_exact hCW
      mt_splitl []; · mt_exact htr
      mt_splitl [hreg]; · mt_exact hreg
      mt_splitl [hex]; · mt_exact hex
      mt_splitl [hs0]; · mt_exact hs0
      mt_splitl [hs1]; · mt_exact hs1
      mt_splitl [hs2]; · mt_exact hs2
      mt_splitl [hs3]; · mt_exact hs3
      mt_splitl [hs4]; · mt_exact hs4
      mt_splitl [hs5]; · mt_exact hs5
      mt_splitl [hwk1, helem]
      · apply MtEnvsEntails.apply_entails (BI.or_intro_right_trans .rfl); mt_exists idx
        mt_splitl []
        · mt_pure; exact ⟨hidx, by rw [hx20C]; exact congrArg (BitVec.zeroExtend 64) hts_idx⟩
        mt_splitl [hwk1]; · mt_exact hwk1
        mt_exact helem
      mt_exact hK
    · -- Pop CAS failed (`rbC.x0 = 0#64`): retry at `0x1010368` stripping `▷ LoopBody`
      mt_cases hFail as ⟨%hx0_0, ⟨_, ⟨_, ⟨_, hwk'⟩⟩⟩⟩
      have hcbz_bt : evalPureWord? 0x101039c#64 0x34fffe60#32 rbC = some (0x1010368#64, rbC) := by
        rw [ev_pop_21 0x101039c#64 rbC, hx0_0]; rfl
      pop_step_later hCW, htr, hreg, 21, hcbz_bt
      have hinvC : rbC.sp = rb.sp - 48#64 ∧ rbC.x19 = gHeadAddr ∧ rbC.x21 = gNodesAddr ∧
          rbC.x22 = 0x100000000#64 ∧ PopCalleeRest rb rbC := ⟨hspC, hx19C, hx21C, hx22C, hcalC_rest⟩
      mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinvC))
      mt_splitl []; · exact MtEnvsEntails.emp_intro
      mt_intro hInvC
      mt_specialize hIH with %rbC hInvC hreg hex hwk' hs0 hs1 hs2 hs3 hs4 hs5 hK
      mt_frame

public theorem treiber_pop_spec
    {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (GhostVarUR Nat)]
    [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR (List (BitVec 32)))]
    [InConstG Extra (OneShotUR Unit)]
    (rt : MiniThreadRTIface Extra casTreiberAddrs)
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_head N_handoff : AtomSep.MtIris.Namespace} {E : CoPset}
    {g : CasGhost} {w : Fin g.workers} {k : Nat}
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (hsub_head : N_head.mask ⊆ E)
    (hsub_ho : N_handoff.mask ⊆ E \ N_head.mask)
    (hgNodes : g.gNodes = gNodesAddr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hstk : stkBs.length = 48)
    (hn_pos : 0 < g.n)
    (hn_bound : g.n < 2 ^ 32 - 1) :
    iprop(rt.RuntimeCode ∗ codeWords treiberPopPc treiberPopWords ∗
          rt.AtomicU64 N_head gHeadAddr (headInv g) ∗
          inv N_handoff.mask (handoffInv g) ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 48#64) (.own 1) stkBs ∗
          ghostHalf (g.γWcnt w) k ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            (∃ stkBs' : List (BitVec 8), ⌜stkBs'.length = 48⌝ ∗ ptsToBytes (rb.sp - 48#64) (.own 1) stkBs') -∗
            ((⌜rb'.x0.truncate 32 = tsEmpty⌝ ∗ ghostHalf (g.γWcnt w) k ∗
                ∃ nexts : List (BitVec 32), shot g.γFrozen nexts ∗ shot g.γEmpty ())
             ∨
             (∃ idx : Nat, ⌜idx < g.n ∧ rb'.x0 = (BitVec.ofNat 32 idx).zeroExtend 64⌝ ∗
                ghostHalf (g.γWcnt w) (k + 1) ∗ setElem g.γPopped idx)) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E treiberPopPc := by
  haveI := rt.persistent_RuntimeCode
  haveI := rt.persistent_AtomicU64 N_head gHeadAddr (headInv g)
  refine (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_left (ptsToBytes_split_48 _ stkBs hstk))))))))).trans ?_
  mt_start as ⟨#hrt, ⟨#hCW, ⟨#hatom, ⟨#hho_inv, ⟨#htr, ⟨hreg, ⟨hex, ⟨⟨%s0, ⟨%s1, ⟨%s2, ⟨%s3, ⟨%s4, ⟨%s5, ⟨hs0, ⟨hs1, ⟨hs2, ⟨hs3, ⟨hs4, hs5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨hwk, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := mod16_sub_const hsp
  -- +00 (0x1010348): str x30, [sp, #-0x30]!
  apply MtEnvsEntails.apply_entails (wpStop_str64_preIdx (Extra := Extra) (pc := 0x1010348#64) (word := 0xf81d0ffe#32)
    (rt := .x30) (rn := .sp) (off := -48#64) (ea := rb.sp - 48#64)
    (rb := rb) (r := r) (old := s0)
    (by decide) (by decide) (fun _ => hsp) (by reg_proj [BitVec.add_neg_eq_sub]))
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 0 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs0]; · mt_exact hs0
  mt_intro hreg hex hs0
  let rb0 := rb.writeReg64 .sp (rb.sp - 48#64)
  -- +04 (0x101034c): stp x22, x21, [sp, #0x10]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x101034c#64) (word := 0xa90157f6#32)
    (rt1 := .x22) (rt2 := .x21) (rn := .sp) (off := 16#64) (ea := rb.sp - 48#64 + 16#64)
    (rb := rb0) (r := none) (old1 := s2) (old2 := s3)
    (by decide) (by decide) (fun _ => by reg_proj [rb0]; exact hsp48) (by reg_proj [rb0]))
  rw [bv64_add_add (rb.sp - 48#64) 16#64 8#64 24#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 1 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs2]; · mt_exact hs2
  mt_splitl [hs3]; · mt_exact hs3
  mt_intro hreg hex hs2 hs3
  -- +08 (0x1010350): nop ; +0c (0x1010354): adr x21, gNodesAddr
  pop_step hCW, htr, hreg, 2, (ev_nop 0x1010350#64 rb0)
  pop_step hCW, htr, hreg, 3, (ev_pop_3 rb0)
  let rb3 := rb0.writeReg64 .x21 gNodesAddr
  -- +10 (0x1010358): stp x20, x19, [sp, #0x20]
  apply MtEnvsEntails.apply_entails (wpStop_stp64_offset (Extra := Extra) (pc := 0x1010358#64) (word := 0xa9024ff4#32)
    (rt1 := .x20) (rt2 := .x19) (rn := .sp) (off := 32#64) (ea := rb.sp - 48#64 + 32#64)
    (rb := rb3) (r := none) (old1 := s4) (old2 := s5)
    (by decide) (by decide) (fun _ => by reg_proj [rb3, rb0]; exact hsp48) (by reg_proj [rb3, rb0]))
  rw [bv64_add_add (rb.sp - 48#64) 32#64 8#64 40#64]
  mt_splitl []; · apply MtEnvsEntails.apply_entails (codeWords_lookup (pc := treiberPopPc) (ws := treiberPopWords) 4 rfl (by decide)); mt_exact hCW
  mt_splitl []; · mt_exact htr
  mt_splitl [hreg]; · mt_exact hreg
  mt_splitl [hex]; · mt_exact hex
  mt_splitl [hs4]; · mt_exact hs4
  mt_splitl [hs5]; · mt_exact hs5
  mt_intro hreg hex hs4 hs5
  -- +14 (0x101035c): nop ; +18 (0x1010360): adr x19, gHeadAddr ; +1c (0x1010364): mov x22, #0x100000000
  pop_step hCW, htr, hreg, 5, (ev_nop 0x101035c#64 rb3)
  pop_step hCW, htr, hreg, 6, (ev_pop_6 rb3)
  let rb6 := rb3.writeReg64 .x19 gHeadAddr
  pop_step hCW, htr, hreg, 7, (ev_movz_bit32 0x1010364#64 rb6)
  let rb7 := rb6.writeReg64 .x22 0x100000000#64
  -- Normalize saved values on stack slots and enter `treiber_pop_loop`
  rw [show rb.readReg64 .x30 = rb.x30 by reg_proj [],
      show rb0.readReg64 .x22 = rb.x22 by reg_proj [rb0],
      show rb0.readReg64 .x21 = rb.x21 by reg_proj [rb0],
      show rb3.readReg64 .x20 = rb.x20 by reg_proj [rb3, rb0],
      show rb3.readReg64 .x19 = rb.x19 by reg_proj [rb3, rb0]]
  have hinv0 : rb7.sp = rb.sp - 48#64 ∧ rb7.x19 = gHeadAddr ∧ rb7.x21 = gNodesAddr ∧
      rb7.x22 = 0x100000000#64 ∧ PopCalleeRest rb rb7 := by
    reg_proj [PopCalleeRest, rb7, rb6, rb3, rb0]
  mt_apply (entails_cut (treiber_pop_loop rt (stop := stop) (tid := tid) (N_head := N_head)
    (N_handoff := N_handoff) (E := E) (g := g) (w := w) (k := k) (rb := rb) (s1 := s1)
    hsub_head hsub_ho hgNodes hsp48 hn_pos hn_bound))
  mt_splitl []
  · mt_splitl []; · mt_exact hrt
    mt_splitl []; · mt_exact hCW
    mt_splitl []; · mt_exact hatom
    mt_splitl []; · mt_exact hho_inv
    mt_exact htr
  mt_intro hLoop
  mt_apply (entails_cut (BI.pure_intro (P := iprop(emp : MtIPropFor Extra)) hinv0))
  mt_splitl []; · exact MtEnvsEntails.emp_intro
  mt_intro hInv0
  mt_specialize hLoop with %rb7 hInv0 hreg hex hwk hs0 hs1 hs2 hs3 hs4 hs5 hK
  mt_exact hLoop

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
