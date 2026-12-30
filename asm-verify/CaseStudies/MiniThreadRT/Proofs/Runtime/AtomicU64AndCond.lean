/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.TreiberStack
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.Decode
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Concurrent Specifications for `mt_atomic_u64_*` and `mt_cond_*`

Placement-generic (`pc : BitVec 64` with `pc.toNat % 4 = 0`, `{Extra : Nat → Iris.GFunctor}`)
`MtWpUnified` (`wpStop Program.pureMem`) specifications for 7 runtime functions in
`CaseStudies/MiniThreadRT/Implementation/mt/mt.c`:

1. **64-bit Unsigned Atomic CAS** (`mt_atomic_u64_init`, `mt_atomic_u64_load`, `mt_atomic_u64_cas`)
   against `AtomicU64Inv N a J` (open invariant with arbitrary `[∀ v, Timeless (J v)]`).
2. **Blocking Futex Condition Variable** (`mt_cond_init`, `mt_cond_wait`, `mt_cond_signal`,
   `mt_cond_broadcast`) against `CondInv N c`, with `mt_cond_wait` parameterized over an abstract
   `MutexPred` and `h_unlock` / `h_lock` contracts matching `Runtime/Interface.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs)
open AtomSep.MtIris
open AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 1. Compiled Machine Words & `MtAtoms` Consistency Checks -/

@[expose] public def mtAtomicU64InitWords : List (BitVec 32) :=
  [0xf9000001#32, 0xd65f03c0#32]

@[expose] public def mtAtomicU64LoadWords : List (BitVec 32) :=
  [0xc8dffc00#32, 0xd65f03c0#32]

@[expose] public def mtAtomicU64CasWords : List (BitVec 32) :=
  [0xaa0103e8#32, 0xc8e8fc02#32, 0xeb01011f#32, 0x1a9f17e0#32, 0xd65f03c0#32]

@[expose] public def mtCondInitWords : List (BitVec 32) :=
  [0xb900001f#32, 0xd65f03c0#32]

@[expose] public def mtCondWaitWordsWith (bUnlock bLock : BitVec 32) : List (BitVec 32) :=
  [ 0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32,
    0x88dffc14#32, 0xaa0103e0#32, bUnlock,
    0xaa1303e0#32, 0x52801001#32, 0xaa1403e2#32, 0xaa1f03e3#32,
    0x52800c48#32, 0xd4000001#32,
    0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32, bLock ]

@[expose] public def mtCondWaitWords (waitPc unlockPc lockPc : BitVec 64) : List (BitVec 32) :=
  mtCondWaitWordsWith
    (Arm64.Obj.branchWord 0x94000000#32 (waitPc + 0x18#64) unlockPc)
    (Arm64.Obj.branchWord 0x14000000#32 (waitPc + 0x40#64) lockPc)

@[expose] public def mtCondSignalWords : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, 0x52800022#32, 0xb8680008#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

@[expose] public def mtCondBroadcastWords : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, 0x12b00002#32, 0xb8680008#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

section AtomConsistency
open CaseStudies.MiniThreadRT.Mt

private theorem mt_atomic_u64_initAtom_eq :
    mt_atomic_u64_initAtom.bytes = wordsToBytes mtAtomicU64InitWords ∧
    mt_atomic_u64_initAtom.relocs = [] := by decide

private theorem mt_atomic_u64_loadAtom_eq :
    mt_atomic_u64_loadAtom.bytes = wordsToBytes mtAtomicU64LoadWords ∧
    mt_atomic_u64_loadAtom.relocs = [] := by decide

private theorem mt_atomic_u64_casAtom_eq :
    mt_atomic_u64_casAtom.bytes = wordsToBytes mtAtomicU64CasWords ∧
    mt_atomic_u64_casAtom.relocs = [] := by decide

private theorem mt_cond_initAtom_eq :
    mt_cond_initAtom.bytes = wordsToBytes mtCondInitWords ∧
    mt_cond_initAtom.relocs = [] := by decide

private theorem mt_cond_waitAtom_eq :
    mt_cond_waitAtom.bytes = wordsToBytes (mtCondWaitWordsWith 0x94000000#32 0x14000000#32) ∧
    mt_cond_waitAtom.relocs =
      [ { offset := 0x18, kind := .call26, target := .sym "mt_mutex_unlock" false, addend := 0 }
      , { offset := 0x40, kind := .jump26, target := .sym "mt_mutex_lock" false, addend := 0 } ] := by
  decide

private theorem mt_cond_signalAtom_eq :
    mt_cond_signalAtom.bytes = wordsToBytes mtCondSignalWords ∧
    mt_cond_signalAtom.relocs = [] := by decide

private theorem mt_cond_broadcastAtom_eq :
    mt_cond_broadcastAtom.bytes = wordsToBytes mtCondBroadcastWords ∧
    mt_cond_broadcastAtom.relocs = [] := by decide

end AtomConsistency

/-! ## 2. Private BI, Register, Branch, and Stack-Frame Helpers -/

private theorem bv64_add_add (a b c d : BitVec 64) (h : b + c = d) : a + b + c = a + d := by
  rw [BitVec.add_assoc, h]

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P : MtIPropFor Extra} (h : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro h) .rfl)

private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {P Q : MtIPropFor Extra}
    (h : ∀ x : α, Iris.BI.Entails (BIBase.sep (Φ x) P) Q) :
    Iris.BI.Entails (BIBase.sep (BIBase.exists Φ) P) Q :=
  BI.sep_exists_right.mp.trans (BI.exists_elim h)

private theorem later_exists_inhabited {Extra : Nat → Iris.GFunctor} {α : Type} [Inhabited α]
    (Φ : α → MtIPropFor Extra) :
    Iris.BI.Entails (BIBase.later (BIBase.exists Φ)) (BIBase.exists fun x => BIBase.later (Φ x)) :=
  later_exists.mpr

private theorem or_intro_l_ent {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra} :
    A ⊢ iprop(A ∨ B) :=
  Iris.BI.or_intro_left_trans .rfl

private theorem or_intro_r_ent {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra} :
    B ⊢ iprop(A ∨ B) :=
  Iris.BI.or_intro_right_trans .rfl

private theorem writeReg64_x0 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 .x0 v = { rb with x0 := v } := by
  simp [MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg64_x8 (rb : MachineRegs) (v : BitVec 64) :
    rb.writeReg64 .x8 v = { rb with x8 := v } := by
  simp [MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x20 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x20 (v.zeroExtend 64) = { rb with x20 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem wpStop_pure_at {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (pc : BitVec 64) (ws : List (BitVec 32)) (i : Nat) {w : BitVec 32}
    {pc' : BitVec 64} (rb : MachineRegs) {rb' : MachineRegs}
    (ha : (pc + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0)
    (hget : ws[i]? = some w) (heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗
            wpStop Program.pureMem stop tid E pc')) ⊢
      wpStop Program.pureMem stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  refine wpStop_step_run_lc (wpOneStep_evalPureWord ha heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗
      wpStop Program.pureMem stop tid E pc')) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, hK⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc + BitVec.ofNat 64 (4 * i)) (ws := ws) i hget rfl)
    mt_exact hCode
  · mt_start as ⟨hLc, ⟨hR, hK⟩⟩
    mt_specialize hK with hLc hR
    mt_exact hK

private theorem wpStop_ret_at {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (pc : BitVec 64) (ws : List (BitVec 32)) (i : Nat) (rb : MachineRegs)
    (ha : (pc + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0)
    (hget : ws[i]? = some 0xd65f03c0#32) :
    iprop(codeWords (Extra := Extra) pc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E (pc + BitVec.ofNat 64 (4 * i)) := by
  have heval : evalPureWord? (pc + BitVec.ofNat 64 (4 * i)) 0xd65f03c0#32 rb = some (rb.x30, rb) := rfl
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hRegs, hK⟩⟩⟩
  mt_apply (wpStop_pure_at pc ws i rb ha hget heval)
  mt_frame
  mt_intro _ hR
  mt_specialize hK with hR
  mt_exact hK

private theorem wpStop_bl_branchWord {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc dest : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc dest) :
    iprop(codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E pc := by
  have hdec : Arm64.decode (Arm64.Obj.branchWord 0x94000000#32 pc dest) =
      some (.bl (dest - pc)) :=
    AtomSep.decode_branchWord_bl (w := 0x94000000#32) (by decide) hrange
  have heval : evalPureWord? pc (Arm64.Obj.branchWord 0x94000000#32 pc dest) rb =
      some (dest, { rb with x30 := pc + 4#64 }) := by
    have hpc : pc + (dest - pc) = dest := by bv_omega
    dsimp only [evalPureWord?]
    rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr, hpc]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid { rb with x30 := pc + 4#64 } -∗
      wpStop prog stop tid E dest))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR
  mt_exact hK

private theorem wpStop_b_branchWord {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc dest : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hrange : Arm64.Obj.BranchInRange pc dest) :
    iprop(codeWord (Extra := Extra) pc (Arm64.Obj.branchWord 0x14000000#32 pc dest) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E pc := by
  have hdec : Arm64.decode (Arm64.Obj.branchWord 0x14000000#32 pc dest) =
      some (.b (dest - pc)) :=
    AtomSep.decode_branchWord_b (w := 0x14000000#32) (by decide) hrange
  have heval : evalPureWord? pc (Arm64.Obj.branchWord 0x14000000#32 pc dest) rb =
      some (dest, rb) := by
    have hpc : pc + (dest - pc) = dest := by bv_omega
    dsimp only [evalPureWord?]
    rw [hdec]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, hpc]
  refine wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
    (R := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb -∗
      wpStop prog stop tid E dest))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨hLc, ⟨hR, hK⟩⟩
  mt_specialize hK with hLc hR
  mt_exact hK

private theorem mtCodeBytes_of_codeWords {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (ws : List (BitVec 32)) (hlen : 4 * ws.length ≤ 2 ^ 64) :
    codeWords (Extra := Extra) pc ws ⊢ mtCodeBytes pc (wordsToBytes ws) := by
  induction ws generalizing pc with
  | nil =>
    simp only [codeWords_nil, wordsToBytes, List.flatMap_nil, mtCodeBytes]
    have h1 : atTid mainTid (AtomSep.fragCodeAt pc []) = {} := by
      apply MtMachineFrag.ext
      · funext t
        change (if t == mainTid then AtomSep.MtIris.toThreadCpu (AtomSep.fragCodeAt pc []) else {}) = {}
        split <;> rfl
      · apply AtomSep.LinuxMemFrag.ext
        · funext a; rfl
        · funext a; simp [AtomSep.MtIris.atTid, AtomSep.fragCodeAt]; rfl
        · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    rw [h1, ownMtFrag_unit]
  | cons w ws ih =>
    simp only [codeWords_cons, wordsToBytes, List.flatMap_cons, mtCodeBytes]
    have hlen_ws : 4 * ws.length ≤ 2 ^ 64 := by simp at hlen; omega
    have hlen_tot : (leBytes32 w).length + (ws.flatMap leBytes32).length ≤ 2 ^ 64 := by
      have : (ws.flatMap leBytes32).length = 4 * ws.length := wordsToBytes_length ws
      rw [leBytes32_length, this]; simp at hlen; omega
    rw [AtomSep.fragCodeAt_append hlen_tot, leBytes32_length, atTid_op, ownMtFrag_op, ← codeWord_eq]
    exact sep_mono .rfl (ih (pc + 4#64) hlen_ws)

private theorem codeWords_subslice {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (ws : List (BitVec 32)) :
    ∀ (i : Nat) (sub : List (BitVec 32)),
      (∀ k (hk : k < sub.length), ws[i + k]? = some sub[k]) →
      codeWords (Extra := Extra) pc ws ⊢ codeWords (pc + BitVec.ofNat 64 (4 * i)) sub
  | _, [], _ => by
    rw [codeWords_nil]
    exact affine
  | i, w :: sub, h => by
    rw [codeWords_cons]
    have hw : ws[i]? = some w := by
      have h0 := h 0 (by simp)
      simpa using h0
    have hrest : ∀ k (hk : k < sub.length), ws[(i + 1) + k]? = some sub[k] := by
      intro k hk
      have := h (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have haddr : pc + BitVec.ofNat 64 (4 * i) + 4#64 = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
      bv_omega
    rw [haddr]
    mt_start as #hC
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := pc) (addr := pc + BitVec.ofNat 64 (4 * i)) (ws := ws) i hw rfl)
      mt_exact hC
    · mt_apply (codeWords_subslice pc ws (i + 1) sub hrest)
      mt_exact hC

private def mkFixedPl (pc : BitVec 64) : LinkPlacement :=
  { atomAddr := fun _ => pc, symAddr := fun _ => 0#64, gotSlot := fun _ => 0#64 }

private theorem codeAtomRealizesWords_self_noReloc (atom : CodeAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hrel : atom.relocs = []) :
    ∀ (n off : Nat) (bs : List (BitVec 8)),
      codeAtomRealizesWords atom pl base n off bs bs = true
  | 0, _, _ => rfl
  | 1, _, _ => by
    simp [codeAtomRealizesWords, relocSiteAt, hrel]
  | k' + 2, off, bs => by
    simp only [codeAtomRealizesWords, relaxableAdrpAddAt, relaxableGotPairAt,
      relaxableTlsIePairAt, relocSiteAt, hrel, List.find?_nil, beq_self_eq_true, Bool.true_and]
    exact codeAtomRealizesWords_self_noReloc atom pl base hrel (k' + 1) (off + 4) (bs.drop 4)

private theorem codeAtomRealizesSlice_self_noReloc (atom : CodeAtom) (pc : BitVec 64)
    (hrel : atom.relocs = []) (halign_atom : atom.align = 4)
    (hlen4 : atom.bytes.length % 4 = 0)
    (hpc_align : pc.toNat % 4 = 0)
    (hpc_bound : pc.toNat + atom.bytes.length ≤ 2 ^ 48) :
    codeAtomRealizesSlice atom (mkFixedPl pc) atom.bytes = true := by
  unfold codeAtomRealizesSlice
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    mkFixedPl, halign_atom, Nat.max_self, hrel, List.not_mem_nil, false_implies, implies_true]
  exact ⟨hlen4, trivial, hpc_align, decide_eq_true hpc_bound,
    ⟨trivial, codeAtomRealizesWords_self_noReloc atom (mkFixedPl pc) pc hrel (atom.bytes.length / 4) 0 atom.bytes⟩⟩

/-! ## 3. 64-Bit Unsigned Atomic CAS (`mt_atomic_u64_*`) -/

/-- Invariant body pairing `ptsTo64 a (.own 1) v` with an arbitrary user ghost predicate `J v`. -/
public def atomicU64Body {Extra : Nat → Iris.GFunctor}
    (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(∃ v : BitVec 64, ptsTo64 a (.own 1) v ∗ J v)

/-- Open-invariant protocol for an 8-byte-aligned 64-bit atomic cell `a`. -/
public def AtomicU64Inv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜a.toNat % 8 = 0⌝ ∗ inv N.mask (atomicU64Body a J))

public instance instPersistentAtomicU64Inv {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (a : BitVec 64) (J : BitVec 64 → MtIPropFor Extra) :
    Persistent (AtomicU64Inv (Extra := Extra) N a J) := by
  unfold AtomicU64Inv; infer_instance

/-- Allocate `AtomicU64Inv N a J` from `ptsTo64 a (.own 1) v0 ∗ J v0`. -/
public theorem atomicU64_alloc {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {a v0 : BitVec 64} (J : BitVec 64 → MtIPropFor Extra)
    (ha : a.toNat % 8 = 0) :
    iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢
      iprop(|={E}=> AtomicU64Inv N a J) := by
  have hbody : iprop(ptsTo64 (Extra := Extra) a (.own 1) v0 ∗ J v0) ⊢
      BIBase.later (atomicU64Body a J) := by
    mt_start as ⟨hPt, hJ⟩
    mt_modintro; unfold atomicU64Body; mt_exists v0; mt_frame
  refine (hbody.trans (inv_alloc_ns N E (atomicU64Body a J))).trans
    (AtomSep.MtIris.fupd_mono ?_)
  unfold AtomicU64Inv
  exact pure_intro_sep_l ha

/-- `mt_atomic_u64_init(a, v)`: stores `rb.x1` into `[x0]`, preserving all registers and clearing
    `exclMon` to `none`. -/
public theorem mt_atomic_u64_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc a : BitVec 64} {old : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = a) :
    iprop(codeWords (Extra := Extra) pc mtAtomicU64InitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo64 a (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have hea : rb.readReg64 .x0 + 0#64 = a := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have hx1 : rb.readReg64 .x1 = rb.x1 := rfl
  refine wpStop_step_run_lc
    (wpOneStep_str64 (Extra := Extra) (old := old) (r := r) halign
      (by decide : Arm64.decode 0xf9000001#32 = some (.str .W64 .x1 (.Offset .x0 0#64)))
      (by decide) hea)
    (R := iprop(codeWords pc mtAtomicU64InitWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 a (.own 1) rb.x1 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hPt, hK⟩⟩⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicU64InitWords) 0 (by decide) (by bv_omega))
    mt_exact hCode
  · rw [hx1]
    mt_start as ⟨_, ⟨⟨hRegs', ⟨hExcl', hPt'⟩⟩, ⟨#hCode', ⟨#hErased', hK'⟩⟩⟩⟩
    mt_apply (wpStop_ret_at pc mtAtomicU64InitWords 1 rb ha4 (by decide))
    mt_frame
    mt_intro hR
    mt_specialize hK' with hR hExcl' hPt'
    mt_exact hK'

/-- `mt_atomic_u64_load(a)` (`Timeless` `J`, zero `£ 1` required): executes `ldar x0, [x0]` against
    `AtomicU64Inv N a J`, returning the observed value `v` in `x0`. -/
public theorem mt_atomic_u64_load_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
    {P_in : MtIPropFor Extra} {P_out : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = a)
    (hshift : ∀ v : BitVec 64,
      iprop(J v ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J v ∗ P_out v)) :
    iprop(codeWords (Extra := Extra) pc mtAtomicU64LoadWords ∗ AtomicU64Inv N a J ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ P_in ∗
          (∀ v : BitVec 64,
            regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ v : BitVec 64,
    regsOwnAt tid { rb with x0 := v } -∗ P_out v -∗ wpStop Program.pureMem stop tid E rb.x30)
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hPin, hK⟩⟩⟩⟩⟩
  dsimp only [AtomicU64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := atomicU64Body a J)
    (R := iprop(codeWords pc mtAtomicU64LoadWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold atomicU64Body
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(ptsTo64 a (.own 1) v ∗ J v))
      (R := iprop(codeWords pc mtAtomicU64LoadWords ∗ erasedTrace ∗
        regsOwnAt tid rb ∗ P_in ∗ Post))
      .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar64 (Extra := Extra) (v := v) (dq := .own 1) halign
        (by decide : Arm64.decode 0xc8dffc00#32 = some (.ldarStlr .W64 true .x0 .x0))
        (by decide) hx0 ha)
      (R := iprop(J v ∗ codeWords pc mtAtomicU64LoadWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJv⟩, ⟨#hC, ⟨#hE, ⟨hR, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtAtomicU64LoadWords) 0 (by decide) (BitVec.add_zero pc).symm)
      mt_exact hC
    · rw [threadContOf_runnable, wpModeStop_div, writeReg64_x0]
      mt_start as ⟨⟨hR1, hPt1⟩, ⟨hJv, ⟨#hC1, ⟨#hE1, ⟨hPi, hP⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hshift v))
      mt_splitl [hJv, hPi]; · mt_frame
      · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hPout⟩
        mt_modintro
        mt_splitl [hPt1, hJnew]
        · mt_modintro; mt_exists v; mt_frame
        · mt_apply (wpStop_ret_at pc mtAtomicU64LoadWords 1 { rb with x0 := v } ha4 (by decide))
          mt_frame
          mt_intro hR2
          dsimp only [Post]
          mt_specialize hP with %v hR2 hPout
          mt_exact hP

private theorem eval_mov_x8_x1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0103e8#32 rb = some (pc + 4#64, { rb with x8 := rb.x1 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xaa0103e8#32 = some (.logicalShift .W64 .ORR .x8 .xzr .x1 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_cmp_x8_x1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xeb01011f#32 rb =
      some (pc + 4#64, { rb with pstate := AtomSep.subPState rb.x8 rb.x1 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xeb01011f#32 = some (.addSubShift .W64 .SUBS .xzr .x8 .x1 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState]

private theorem subPState_z (a b : BitVec 64) :
    (AtomSep.subPState a b).z = (a == b) := by
  unfold AtomSep.subPState AtomSep.AddWithCarry
  simp only [↓reduceIte]
  have hres : (1#(64 + 1) + ((~~~b).zeroExtend (64 + 1) + a.zeroExtend (64 + 1))).truncate 64 = a - b := by
    bv_omega
  rw [hres]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by intro heq; apply h; bv_omega
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem eval_cset_w0_eq (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x1a9f17e0#32 rb =
      some (pc + 4#64, { rb with x0 := if rb.pstate.z then 1#64 else 0#64 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x1a9f17e0#32 = some (.condSelect .W32 .CSINC .x0 .xzr .xzr .NE) by decide]
  cases hz : rb.pstate.z <;>
    simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalCondSelectPure_csinc,
      Arm64.ConditionHolds, hz, MachineRegs.readReg,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] <;>
    rfl

/-- `mt_atomic_u64_cas(a, expected, desired)` (`Timeless` `J`, zero `£ 1` required):
    atomically executes `casal x8, x2, [x0]` against `AtomicU64Inv N a J`, returning `1` in `x0`
    on success (applying `hshift_ok`) or `0` in `x0` on failure (applying `hshift_fail`), while
    preserving `PreservesCalleeRegs` and clearing `exclMon` to `none`. -/
public theorem mt_atomic_u64_cas_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc a expected desired : BitVec 64} {J : BitVec 64 → MtIPropFor Extra} [∀ v, Timeless (J v)]
    {P_in Q_ok : MtIPropFor Extra} {Q_fail : BitVec 64 → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = a) (hx1 : rb.x1 = expected) (hx2 : rb.x2 = desired)
    (hshift_ok : iprop(J expected ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J desired ∗ Q_ok))
    (hshift_fail : ∀ old : BitVec 64, old ≠ expected →
      iprop(J old ∗ P_in) ⊢ iprop(|={E \ N.mask}=> J old ∗ Q_fail old)) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtAtomicU64CasWords ∗ AtomicU64Inv N a J ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ P_in ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ Q_ok) ∨ (⌜rb'.x0 = 0#64⌝ ∗ ∃ old : BitVec 64, ⌜old ≠ expected⌝ ∗ Q_fail old)) -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let Post : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
    regsOwnAt tid rb' -∗ exclMonAt tid none -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ Q_ok) ∨ (⌜rb'.x0 = 0#64⌝ ∗ ∃ old : BitVec 64, ⌜old ≠ expected⌝ ∗ Q_fail old)) -∗
    wpStop Program.pureMem stop tid E rb.x30)
  let rb1 : MachineRegs := { rb with x8 := expected }
  have hpc0 : pc + BitVec.ofNat 64 (4 * 0) = pc := BitVec.add_zero pc
  have hev0 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 0)) 0xaa0103e8#32 rb = some (pc + 4#64, rb1) := by
    rw [hpc0, eval_mov_x8_x1]; simp [rb1, hx1]
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hInv, ⟨#hErased, ⟨hRegs, ⟨hExcl, ⟨hPin, hK⟩⟩⟩⟩⟩⟩⟩
  dsimp only [AtomicU64Inv]
  mt_cases hInv as ⟨%ha, #hInvRaw⟩
  conv => arg 3; rw [← hpc0]
  mt_apply (wpStop_pure_at pc mtAtomicU64CasWords 0 rb (by rw [hpc0]; exact halign) (by decide) hev0)
  mt_frame
  mt_intro _ hRegs1
  conv => rhs; rw [← wpModeStop_div]
  mt_apply (wpModeStop_step_inv (m := .div) (I := atomicU64Body a J)
    (R := iprop(mtCpuLse ∗ codeWords pc mtAtomicU64CasWords ∗ erasedTrace ∗
      regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ P_in ∗ Post))
    hsub .rfl ?_)
  · mt_frame
  · unfold atomicU64Body
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun old => ?_)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(ptsTo64 a (.own 1) old ∗ J old))
      (R := iprop(mtCpuLse ∗ codeWords pc mtAtomicU64CasWords ∗ erasedTrace ∗
        regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ P_in ∗ Post))
      .rfl ?_
    have hea1 : rb1.readReg64 .x0 = a := by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
    have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by bv_omega
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_cas64 (Extra := Extra) (old := old) (r := r) ha4
        (by decide : Arm64.decode 0xc8e8fc02#32 = some (.cas .W64 true true .x8 .x0 .x2))
        (by decide) hea1 ha)
      (R := iprop(J old ∗ codeWords pc mtAtomicU64CasWords ∗ erasedTrace ∗ P_in ∗ Post))
      ?_ ?_
    · mt_start as ⟨⟨hPt, hJold⟩, ⟨#hLse, ⟨#hC, ⟨#hE, ⟨hR, ⟨hEx, ⟨hPi, hP⟩⟩⟩⟩⟩⟩⟩
      mt_frame
      mt_apply (codeWords_lookup (pc := pc) (addr := pc + 4#64) (ws := mtAtomicU64CasWords) 1 (by decide) (by bv_omega))
      mt_exact hC
    · rw [threadContOf_runnable, wpModeStop_div, hpc8, writeReg64_x8]
      have hrb1_x8 : rb1.readReg64 .x8 = expected := by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr]
      have hrb1_x2 : rb1.readReg64 .x2 = desired := by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr, hx2]
      rw [hrb1_x8, hrb1_x2]
      let rb2 : MachineRegs := { rb1 with x8 := old }
      let rb3 : MachineRegs := { rb2 with pstate := AtomSep.subPState old expected }
      have hev2 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 2)) 0xeb01011f#32 rb2 = some (pc + 12#64, rb3) := by
        have hpc2 : pc + BitVec.ofNat 64 (4 * 2) = pc + 8#64 := rfl
        have hpc12 : pc + 8#64 + 4#64 = pc + 12#64 := bv64_add_add pc _ _ _ rfl
        rw [hpc2, eval_cmp_x8_x1, hpc12]
        have h2x8 : rb2.x8 = old := rfl
        have h2x1 : rb2.x1 = expected := hx1
        simp [rb3, h2x8, h2x1]
      by_cases hEq : old = expected
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte]
        mt_start as ⟨⟨hR2, ⟨hPt2, hEx2⟩⟩, ⟨hJold, ⟨#hC2, ⟨#hE2, ⟨hPi, hP⟩⟩⟩⟩⟩
        mt_apply (entails_cut hshift_ok)
        mt_splitl [hJold, hPi]; · mt_frame
        · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hQok⟩
          mt_modintro
          mt_splitl [hPt2, hJnew]
          · mt_modintro; mt_exists desired; mt_frame
          · let rb4 : MachineRegs := { rb3 with x0 := 1#64 }
            have hev3 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 3)) 0x1a9f17e0#32 rb3 = some (pc + 16#64, rb4) := by
              have hpc3 : pc + BitVec.ofNat 64 (4 * 3) = pc + 12#64 := rfl
              have hpc16 : pc + 12#64 + 4#64 = pc + 16#64 := bv64_add_add pc _ _ _ rfl
              rw [hpc3, eval_cset_w0_eq, hpc16]
              have hz : rb3.pstate.z = true := by
                change (AtomSep.subPState old old).z = true
                rw [subPState_z]; simp
              simp [hz, rb4]
            have hpc2 : pc + 8#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
            rw [hpc2]
            mt_apply (wpStop_pure_at pc mtAtomicU64CasWords 2 rb2 ha8 (by decide) hev2)
            mt_frame; mt_intro _ hR3
            have hpc3 : pc + 12#64 = pc + BitVec.ofNat 64 (4 * 3) := by bv_omega
            rw [hpc3]
            mt_apply (wpStop_pure_at pc mtAtomicU64CasWords 3 rb3 ha12 (by decide) hev3)
            mt_frame; mt_intro _ hR4
            have hpc4 : pc + 16#64 = pc + BitVec.ofNat 64 (4 * 4) := by bv_omega
            rw [hpc4]
            mt_apply (wpStop_ret_at pc mtAtomicU64CasWords 4 rb4 ha16 (by decide))
            mt_frame; mt_intro hR5
            dsimp only [Post]
            have hCallee : PreservesCalleeRegs rb rb4 := PreservesCalleeRegs.refl rb
            have hX30 : rb4.x30 = rb.x30 := rfl
            rw [hX30]
            mt_specialize hP with %rb4
            mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hCallee))
            mt_splitl []; · mt_frame
            · mt_intro hCs
              mt_specialize hP with hCs hR5 hEx2
              mt_apply hP
              mt_apply or_intro_l_ent
              mt_splitl []
              · mt_pure; rfl
              · mt_exact hQok
      · have hbeq : (old == expected) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        mt_start as ⟨⟨hR2, ⟨hPt2, hEx2⟩⟩, ⟨hJold, ⟨#hC2, ⟨#hE2, ⟨hPi, hP⟩⟩⟩⟩⟩
        mt_apply (entails_cut (hshift_fail old hEq))
        mt_splitl [hJold, hPi]; · mt_frame
        · mt_intro hMod; mt_mod hMod as hRes; mt_cases hRes as ⟨hJnew, hQfail⟩
          mt_modintro
          mt_splitl [hPt2, hJnew]
          · mt_modintro; mt_exists old; mt_frame
          · let rb4 : MachineRegs := { rb3 with x0 := 0#64 }
            have hev3 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 3)) 0x1a9f17e0#32 rb3 = some (pc + 16#64, rb4) := by
              have hpc3 : pc + BitVec.ofNat 64 (4 * 3) = pc + 12#64 := rfl
              have hpc16 : pc + 12#64 + 4#64 = pc + 16#64 := bv64_add_add pc _ _ _ rfl
              rw [hpc3, eval_cset_w0_eq, hpc16]
              have hz : rb3.pstate.z = false := by
                change (AtomSep.subPState old expected).z = false
                rw [subPState_z]; exact hbeq
              simp [hz, rb4]
            have hpc2 : pc + 8#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
            rw [hpc2]
            mt_apply (wpStop_pure_at pc mtAtomicU64CasWords 2 rb2 ha8 (by decide) hev2)
            mt_frame; mt_intro _ hR3
            have hpc3 : pc + 12#64 = pc + BitVec.ofNat 64 (4 * 3) := by bv_omega
            rw [hpc3]
            mt_apply (wpStop_pure_at pc mtAtomicU64CasWords 3 rb3 ha12 (by decide) hev3)
            mt_frame; mt_intro _ hR4
            have hpc4 : pc + 16#64 = pc + BitVec.ofNat 64 (4 * 4) := by bv_omega
            rw [hpc4]
            mt_apply (wpStop_ret_at pc mtAtomicU64CasWords 4 rb4 ha16 (by decide))
            mt_frame; mt_intro hR5
            dsimp only [Post]
            have hCallee : PreservesCalleeRegs rb rb4 := PreservesCalleeRegs.refl rb
            have hX30 : rb4.x30 = rb.x30 := rfl
            rw [hX30]
            mt_specialize hP with %rb4
            mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hCallee))
            mt_splitl []; · mt_frame
            · mt_intro hCs
              mt_specialize hP with hCs hR5 hEx2
              mt_apply hP
              mt_apply or_intro_r_ent
              mt_splitl []
              · mt_pure; rfl
              · mt_exists old
                mt_splitl []
                · mt_pure; exact hEq
                · mt_exact hQfail

/-! ## 4. Blocking Futex Condition Variable (`mt_cond_*`) -/

/-- Condition-variable invariant body owning the 32-bit futex sequence word at `c`. -/
public def condBody {Extra : Nat → Iris.GFunctor} (c : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ s : BitVec 32, ptsTo32 c (.own 1) s)

public instance instTimelessCondBody {Extra : Nat → Iris.GFunctor} (c : BitVec 64) :
    Timeless (condBody (Extra := Extra) c) := by
  unfold condBody; infer_instance

/-- Persistent futex condition-variable invariant at namespace `N` and address `c`. -/
public def CondInv {Extra : Nat → Iris.GFunctor} (N : AtomSep.MtIris.Namespace) (c : BitVec 64) : MtIPropFor Extra :=
  iprop(⌜c.toNat % 4 = 0 ∧ c.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗ inv N.mask (condBody c))

public instance instPersistentCondInv {Extra : Nat → Iris.GFunctor} (N : AtomSep.MtIris.Namespace) (c : BitVec 64) :
    Persistent (CondInv (Extra := Extra) N c) := by
  unfold CondInv; infer_instance

/-- Allocate `CondInv N c` from exclusive ownership of a 4-byte-aligned user-VA word `c`. -/
public theorem cond_alloc {Extra : Nat → Iris.GFunctor}
    (N : AtomSep.MtIris.Namespace) (E : CoPset) {c : BitVec 64}
    (halign : c.toNat % 4 = 0) (hva : c.toNat + 4 ≤ USER_VA_LIMIT) :
    ptsTo32 (Extra := Extra) c (.own 1) 0#32 ⊢ iprop(|={E}=> CondInv N c) := by
  have hbody : ptsTo32 (Extra := Extra) c (.own 1) 0#32 ⊢ BIBase.later (condBody c) := by
    mt_start as hPt
    mt_modintro; unfold condBody; mt_exists 0#32; mt_exact hPt
  refine (hbody.trans (inv_alloc_ns N E (condBody c))).trans (AtomSep.MtIris.fupd_mono ?_)
  unfold CondInv
  exact pure_intro_sep_l ⟨halign, hva⟩

/-- `mt_cond_init(c)`: stores `0` into `[x0]`, preserving all registers and clearing `exclMon`. -/
public theorem mt_cond_init_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc c : BitVec 64} {old : BitVec 32} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = c) :
    iprop(codeWords (Extra := Extra) pc mtCondInitWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 c (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 c (.own 1) 0#32 -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hea : rb.readReg64 .x0 + 0#64 = c := by
    simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have hxzr : (rb.readReg64 .xzr).truncate 32 = 0#32 := rfl
  refine wpStop_step_run_lc
    (wpOneStep_str32 (Extra := Extra) (old := old) (r := r) halign
      (by decide : Arm64.decode 0xb900001f#32 = some (.str .W32 .xzr (.Offset .x0 0#64)))
      (by decide) hea)
    (R := iprop(codeWords pc mtCondInitWords ∗ erasedTrace ∗
      (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo32 c (.own 1) 0#32 -∗
        wpStop Program.pureMem stop tid E rb.x30)))
    ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc) (ws := mtCondInitWords) 0 (by decide) (by bv_omega))
    mt_exact hCode
  · rw [hxzr]
    mt_start as ⟨_, ⟨⟨hR', ⟨hPt', hEx'⟩⟩, ⟨#hCode', ⟨#hEr', hK'⟩⟩⟩⟩
    mt_apply (wpStop_ret_at pc mtCondInitWords 1 rb ha4 (by decide))
    mt_frame
    mt_intro hR2
    mt_specialize hK' with hR2 hEx' hPt'
    mt_exact hK'

/-! ### 4a. `mt_cond_wait` Prologue/Epilogue & Full Proof -/

private def condWaitProlAtom : CodeAtom :=
  { id := ⟨"mt_cond_wait_prol", 0⟩
    bytes := wordsToBytes [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32]
    align := 4, relocs := [] }

private def condWaitEpilAtom : CodeAtom :=
  { id := ⟨"mt_cond_wait_epil", 0⟩
    bytes := wordsToBytes [0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32]
    align := 4, relocs := [] }

private abbrev condWaitSavedStk (x30_0 x21_0 x20_0 x19_0 : BitVec 64) : List (BitVec 8) :=
  leBytes64 x30_0 ++ leBytes64 x21_0 ++ leBytes64 x20_0 ++ leBytes64 x19_0

private theorem condWaitSavedStk_length (a b c d : BitVec 64) :
    (condWaitSavedStk a b c d).length = 32 := by
  simp [condWaitSavedStk, leBytes64]

private theorem wpStop_condWait_prologue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    {stkBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 16 ≤ 2 ^ 48)
    (hsp16 : rb.sp.toNat % 16 = 0) (hstk : stkBs.length = 32) :
    iprop(codeWords (Extra := Extra) pc [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗
          (regsOwnAt tid { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1 } -∗
            exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) (condWaitSavedStk rb.x30 rb.x21 rb.x20 rb.x19) -∗
            wpStop Program.pureMem stop tid E (pc + 16#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := condWaitSavedStk rb.x30 rb.x21 rb.x20 rb.x19
  let rbOut : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1 }
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice condWaitProlAtom pl condWaitProlAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc condWaitProlAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq condWaitProlAtom = true := by decide
  let ro : MtRoFrame := MtRoFrame.codeAtom condWaitProlAtom pl condWaitProlAtom.bytes hreal hpure
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes (rb.sp - 32#64) stkBs (by omega)
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (rb.sp - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 16#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr condWaitProlAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded condWaitProlAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 16#64 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk))) := by
    have hsp_sub16 : (rb.sp - 32#64).toNat % 16 = 0 := by bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (stkBs.take 16))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (stkBs.drop 16))) := by
      have hcat : stkBs = stkBs.take 16 ++ stkBs.drop 16 := (List.take_append_drop 16 stkBs).symm
      have hl1 : (stkBs.take 16).length = 16 := by simp [hstk]
      have hl2 : (stkBs.drop 16).length = 16 := by simp [hstk]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hl1, hl2]), hl1]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    have hjoin : AtomSep.Entails
        (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x30 ++ leBytes64 rb.x21))
          (AtomSep.ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)))
        (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) := by
      have hcat : savedStk = (leBytes64 rb.x30 ++ leBytes64 rb.x21) ++ (leBytes64 rb.x20 ++ leBytes64 rb.x19) := by
        dsimp only [savedStk, condWaitSavedStk]; simp [List.append_assoc]
      have hj := AtomSep.ptsTo_append (addr := rb.sp - 32#64) (dq := .full)
        (bs1 := leBytes64 rb.x30 ++ leBytes64 rb.x21)
        (bs2 := leBytes64 rb.x20 ++ leBytes64 rb.x19)
        (by simp [leBytes64])
      have hl1 : (leBytes64 rb.x30 ++ leBytes64 rb.x21).length = 16 := by simp [leBytes64]
      rw [hl1] at hj
      conv => rhs; rw [hcat, hj]
      exact AtomSep.Entails.rfl
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono AtomSep.Entails.rfl hjoin)
    exact by sep_perm
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := rwFrame) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded condWaitProlAtom pl)
    (P_pre := AtomSep.ptsTo (rb.sp - 32#64) .full stkBs)
    (P_reg := fun pc' rb' => pc' = pc + 16#64 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) (r0 := r)
    (fun mem hmin => MtRoFrame.memPool_codeAtom hreal hpure hmin)
    (fun mem hmr _ => AtomSep.Entails.trans (AtomSep.sepConj_mono (MtRwFrame.memPool_ptsTo_full hmr)
      (AtomSep.affine_elim _)) (by rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.rfl))
    hreaches
    (fun sf h_post _ ⟨hpc', hrb'⟩ _ hholds => by
      have hlen_sv : savedStk.length = 32 := condWaitSavedStk_length _ _ _ _
      have hholds' : AtomSep.GroundHoldsAt sf h_post
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp - 32#64) .full savedStk) AtomSep.emp) := by
        simpa [AtomSep.sepConj_emp] using hholds
      have hread := groundHoldsAt_ptsTo_full_readBytes hholds'
      rw [hlen_sv] at hread
      rw [hpc', hrb']
      simp only [rwFrame, MtRwFrame.postProp_ptsToBytes, hstk, hread]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨hStk, ⟨_, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [rwFrame, ro, K, pl, mkFixedPl, condWaitProlAtom,
    MtRwFrame.preProp_ptsToBytes, MtRoFrame.ownFrag_codeAtom]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_apply (mtCodeBytes_of_codeWords pc [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32] (by decide))
  mt_exact hCode

private theorem wpStop_condWait_epilogue {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc sp0 x30_0 x21_0 x20_0 x19_0 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hbound : pc.toNat + 12 ≤ 2 ^ 48)
    (hsp16 : sp0.toNat % 16 = 0) (hsp : rb.sp = sp0 - 32#64) :
    iprop(codeWords (Extra := Extra) pc [0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32] ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes (sp0 - 32#64) (.own 1) (condWaitSavedStk x30_0 x21_0 x20_0 x19_0) ∗
          (regsOwnAt tid { rb with sp := sp0, x0 := rb.x21, x19 := x19_0, x20 := x20_0, x21 := x21_0, x30 := x30_0 } -∗
            exclMonAt tid none -∗
            ptsToBytes (sp0 - 32#64) (.own 1) (condWaitSavedStk x30_0 x21_0 x20_0 x19_0) -∗
            wpStop Program.pureMem stop tid E (pc + 12#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  let savedStk := condWaitSavedStk x30_0 x21_0 x20_0 x19_0
  let rbOut : MachineRegs := { rb with sp := sp0, x0 := rb.x21, x19 := x19_0, x20 := x20_0, x21 := x21_0, x30 := x30_0 }
  let pl := mkFixedPl pc
  have hreal : codeAtomRealizesSlice condWaitEpilAtom pl condWaitEpilAtom.bytes = true :=
    codeAtomRealizesSlice_self_noReloc condWaitEpilAtom pc rfl rfl (by decide) halign hbound
  have hpure : codeAtomIsPureSeq condWaitEpilAtom = true := by decide
  let roCode : MtRoFrame := MtRoFrame.codeAtom condWaitEpilAtom pl condWaitEpilAtom.bytes hreal hpure
  have hlenSaved : savedStk.length = 32 := condWaitSavedStk_length _ _ _ _
  let roStk : MtRoFrame := MtRoFrame.ptsToBytes (sp0 - 32#64) (.own 1) savedStk (by omega)
  let ro : MtRoFrame := roCode.sep roStk
  let K : MtIPropFor Extra := iprop(
    regsOwnAt tid rbOut -∗ exclMonAt tid none -∗
      ptsToBytes (sp0 - 32#64) (.own 1) savedStk -∗
      wpStop Program.pureMem stop tid E (pc + 12#64))
  have hreaches : AtomSep.Reaches (fun _ => False) (pl.atomAddr condWaitEpilAtom.id)
      (AtomSep.sepConj (CodeAtomLoaded condWaitEpilAtom pl)
        (AtomSep.sepConj (AtomSep.regsOwn rb) (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)))
      (fun pc' => AtomSep.sepExists fun rb' =>
        AtomSep.sepConj (AtomSep.pure (pc' = pc + 12#64 ∧ rb' = rbOut))
          (AtomSep.sepConj (AtomSep.regsOwn rb') AtomSep.emp)) := by
    have hsp_sub16 : rb.sp.toNat % 16 = 0 := by rw [hsp]; bv_omega
    have hsp_add32 : rb.sp + 32#64 = sp0 := by rw [hsp]; bv_omega
    have hsplit : AtomSep.Entails (AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
        (AtomSep.sepConj (AtomSep.ptsTo rb.sp .discarded (leBytes64 x30_0))
          (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 8#64) .discarded (leBytes64 x21_0))
            (AtomSep.sepConj (AtomSep.ptsTo (rb.sp + 16#64) .discarded (leBytes64 x20_0))
              (AtomSep.ptsTo (rb.sp + 24#64) .discarded (leBytes64 x19_0))))) := by
      rw [← hsp]
      have hcat : savedStk = leBytes64 x30_0 ++ (leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0)) := by
        dsimp only [savedStk, condWaitSavedStk]; simp [List.append_assoc]
      have hs1 := AtomSep.ptsTo_append (addr := rb.sp) (dq := .discarded)
        (bs1 := leBytes64 x30_0) (bs2 := leBytes64 x21_0 ++ (leBytes64 x20_0 ++ leBytes64 x19_0))
        (by simp [leBytes64])
      have hs2 := AtomSep.ptsTo_append (addr := rb.sp + 8#64) (dq := .discarded)
        (bs1 := leBytes64 x21_0) (bs2 := leBytes64 x20_0 ++ leBytes64 x19_0) (by simp [leBytes64])
      have hs3 := AtomSep.ptsTo_append (addr := rb.sp + 16#64) (dq := .discarded)
        (bs1 := leBytes64 x20_0) (bs2 := leBytes64 x19_0) (by simp [leBytes64])
      have hl8 : (leBytes64 x30_0).length = 8 := by simp [leBytes64]
      have hl8' : (leBytes64 x21_0).length = 8 := by simp [leBytes64]
      have hl8'' : (leBytes64 x20_0).length = 8 := by simp [leBytes64]
      have ha16 : rb.sp + 8#64 + 8#64 = rb.sp + 16#64 := by bv_omega
      have ha24 : rb.sp + 16#64 + 8#64 = rb.sp + 24#64 := by bv_omega
      rw [hl8] at hs1; rw [hl8', ha16] at hs2; rw [hl8'', ha24] at hs3
      conv => lhs; rw [hcat, hs1, hs2, hs3]
      exact AtomSep.Entails.rfl
    refine AtomSep.Reaches.conseq (AtomSep.sepConj_mono AtomSep.Entails.rfl
      (AtomSep.sepConj_mono AtomSep.Entails.rfl hsplit)) (fun _ => AtomSep.Entails.rfl) ?_
    sym_steps
    refine AtomSep.Reaches.conseq ?_ (fun _ => AtomSep.Entails.rfl) (AtomSep.Reaches.refl_post _ _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rbOut)
    refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    rw [hsp_add32]
    change AtomSep.Entails (AtomSep.sepConj (AtomSep.regsOwn rbOut) _) _
    exact AtomSep.sepConj_mono AtomSep.Entails.rfl (AtomSep.affine_elim _)
  have hlift := reaches_ground_to_wpStop (Extra := Extra) (stop := stop) (tid := tid) (E := E)
    (entryPc := pc) (rb := rb) (rw := MtRwFrame.empty) (ro := ro) (F := K)
    (ctx := CodeAtomLoaded condWaitEpilAtom pl)
    (P_pre := AtomSep.ptsTo (sp0 - 32#64) .discarded savedStk)
    (P_reg := fun pc' rb' => pc' = pc + 12#64 ∧ rb' = rbOut)
    (R_post := fun _ _ => AtomSep.emp) (r0 := r)
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [ro, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
            simp only [ro, roStk, MtRoFrame.sep_roDom, ha, Bool.or_true])
          (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
    hreaches
    (fun sf _ _ ⟨hpc', hrb'⟩ _ _ => by
      rw [hpc', hrb']
      simp only [ro, roCode, roStk, MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_ptsToBytes]
      dsimp only [K, mtPtsToBytes]
      rw [← ptsToBytes_eq]
      mt_start as ⟨hK, ⟨hR, ⟨_, ⟨⟨_, hStk⟩, ⟨_, hEx⟩⟩⟩⟩⟩
      mt_specialize hK with hR hEx hStk; mt_exact hK)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hStk, hK⟩⟩⟩⟩⟩
  mt_apply hlift
  simp only [ro, roCode, roStk, K, pl, mkFixedPl, condWaitEpilAtom, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  dsimp only [mtPtsToBytes]
  rw [← ptsToBytes_eq]
  mt_frame
  mt_splitl []
  · mt_frame
  · mt_apply (mtCodeBytes_of_codeWords pc [0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32] (by decide))
    mt_exact hCode

private theorem wpStop_cond_ldar {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset} {pc c : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = c) (hsub : N_c.mask ⊆ E) :
    iprop(CondInv (Extra := Extra) N_c c ∗
          codeWord pc 0x88dffc14#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (∀ s : BitVec 32, regsOwnAt tid { rb with x20 := s.zeroExtend 64 } -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hInv, ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩
  dsimp only [CondInv]
  mt_cases hInv as ⟨%hc, #hInvRaw⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := condBody c)
    (R := iprop(codeWord pc 0x88dffc14#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (∀ s : BitVec 32, regsOwnAt tid { rb with x20 := s.zeroExtend 64 } -∗
        wpStop Program.pureMem stop tid E (pc + 4#64))))
    hsub .rfl ?_)
  · mt_frame
  · unfold condBody
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun s => ?_)
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 c (.own 1) s)
      (R := iprop(codeWord pc 0x88dffc14#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
        (∀ s : BitVec 32, regsOwnAt tid { rb with x20 := s.zeroExtend 64 } -∗
          wpStop Program.pureMem stop tid E (pc + 4#64)))) .rfl ?_
    have hea : rb.readReg64 .x0 = c := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar32 (Extra := Extra) (v := s) (dq := .own 1) halign
        (by decide : Arm64.decode 0x88dffc14#32 = some (.ldarStlr .W32 true .x0 .x20))
        (by decide) hea hc.1)
      (R := iprop(∀ s : BitVec 32, regsOwnAt tid { rb with x20 := s.zeroExtend 64 } -∗
        wpStop Program.pureMem stop tid E (pc + 4#64)))
      (by mt_start as ⟨hPt, ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩⟩; mt_frame) ?_
    rw [threadContOf_runnable, wpModeStop_div, writeReg_w32_x20]
    refine Entails.trans ?_ Iris.fupd_intro
    mt_start as ⟨⟨hR1, hPt1⟩, hK⟩
    mt_splitl [hPt1]
    · mt_modintro; mt_exists s; mt_exact hPt1
    · mt_specialize hK with %s hR1; mt_exact hK

private theorem wpStop_cond_futex_wait {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset} {pc c : BitVec 64}
    {rb : MachineRegs} {F : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : (rb.x1.truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT)
    (htimeout : rb.x3 = 0#64)
    (huaddr : rb.x0 = c)
    (hsub : N_c.mask ⊆ E) :
    iprop(CondInv (Extra := Extra) N_c c ∗ (£ 1 : MtIPropFor Extra) ∗
          codeWord pc svc0WordU ∗ erasedTrace ∗ regsOwnAt tid rb ∗ F ∗
          (∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x0 := ret } -∗ F -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  mt_start as ⟨#hInv, ⟨hLc, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hF, hK⟩⟩⟩⟩⟩⟩
  dsimp only [CondInv]
  mt_cases hInv as ⟨%hc, #hInvRaw⟩
  mt_apply (wpStop_futex_wait_inv_lc (dq := .own 1)
    (I := condBody c)
    (R := iprop(F ∗ (∀ ret : BitVec 64, (£ 1 : MtIPropFor Extra) -∗
      regsOwnAt tid { rb with x0 := ret } -∗ F -∗ wpStop Program.pureMem stop tid E (pc + 4#64))))
    rfl halign hnr hop htimeout huaddr hc.1 hc.2 hsub
    .rfl
    (by unfold condBody; mt_start as hI; mt_cases hI as ⟨%v, hPt⟩; mt_exists v; mt_splitl [hPt]
        · mt_exact hPt
        · mt_intro hPt'; mt_exists v; mt_exact hPt')
    (fun ret _ => by
      mt_start as ⟨hLc', ⟨hR', ⟨hF', hK'⟩⟩⟩
      mt_specialize hK' with %ret hLc' hR' hF'; mt_exact hK'))
  mt_frame

private theorem eval_mov_x0_x1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa0103e0#32 rb = some (pc + 4#64, { rb with x0 := rb.x1 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xaa0103e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_mov_x0_x19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1303e0#32 rb = some (pc + 4#64, { rb with x0 := rb.x19 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xaa1303e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_movz_w1_128 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801001#32 rb = some (pc + 4#64, { rb with x1 := 128#64 }) := rfl

private theorem eval_mov_x2_x20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e2#32 rb = some (pc + 4#64, { rb with x2 := rb.x20 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xaa1403e2#32 = some (.logicalShift .W64 .ORR .x2 .xzr .x20 .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_mov_x3_xzr (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1f03e3#32 rb = some (pc + 4#64, { rb with x3 := 0#64 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0xaa1f03e3#32 = some (.logicalShift .W64 .ORR .x3 .xzr .xzr .LSL 0) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.evalLogicalPure, AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64,
    MachineRegs.readReg, MachineRegs.readReg64,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem eval_movz_w8_98 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800c48#32 rb = some (pc + 4#64, { rb with x8 := 98#64 }) := rfl

private theorem eval_movz_w8_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800028#32 rb = some (pc + 4#64, { rb with x8 := 1#64 }) := rfl

private theorem eval_movz_w1_129 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801021#32 rb = some (pc + 4#64, { rb with x1 := 129#64 }) := rfl

private theorem eval_movz_w2_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800022#32 rb = some (pc + 4#64, { rb with x2 := 1#64 }) := rfl

private theorem eval_movn_w2_7fffffff (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x12b00002#32 rb = some (pc + 4#64, { rb with x2 := 0x7fffffff#64 }) := by
  dsimp only [evalPureWord?]
  rw [show Arm64.decode 0x12b00002#32 = some (.moveWide .W32 .MOVN .x2 0x8000#16 16) by decide]
  simp [isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

/-- `mt_cond_wait(c, m)`: saves callee-saved registers in a 32-byte stack frame, loads `c`'s
    sequence number via `ldar`, releases `m` via `h_unlock`, blocks in `FUTEX_WAIT_PRIVATE`,
    restores callee-saved registers and stack, and tail-calls `h_lock` to reacquire `m`.
    Parameterized over an abstract `MutexPred` and `MutexCode` so it stays independent of
    `Sync.lean`. -/
public theorem mt_cond_wait_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c N_m : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc unlockPc lockPc c m : BitVec 64}
    {MutexPred : AtomSep.MtIris.Namespace → BitVec 64 → MtIPropFor Extra → MtIPropFor Extra}
    {MutexCode : MtIPropFor Extra} [Persistent MutexCode]
    {R : MtIPropFor Extra} [Persistent (MutexPred N_m m R)]
    {stkBs : List (BitVec 8)} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hbound : pc.toNat + 68 ≤ 2 ^ 48)
    (hUnlockRange : Arm64.Obj.BranchInRange (pc + 0x18#64) unlockPc)
    (hLockRange : Arm64.Obj.BranchInRange (pc + 0x40#64) lockPc)
    (hsub_c : N_c.mask ⊆ E)
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hx0 : rb.x0 = c) (hx1 : rb.x1 = m) (hstk : stkBs.length = 32)
    (h_unlock : ∀ (rb_u : MachineRegs) (r_u : ExclRes), rb_u.x0 = m →
      iprop(MutexCode ∗ MutexPred N_m m R ∗ erasedTrace ∗ regsOwnAt tid rb_u ∗ exclMonAt tid r_u ∗ R ∗
            (regsOwnAt tid rb_u -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid E rb_u.x30)) ⊢
        wpStop Program.pureMem stop tid E unlockPc)
    (h_lock : ∀ (rb_l : MachineRegs) (r_l : ExclRes), rb_l.x0 = m →
      iprop(MutexCode ∗ MutexPred N_m m R ∗ erasedTrace ∗ regsOwnAt tid rb_l ∗ exclMonAt tid r_l ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb_l rb'⌝ -∗ regsOwnAt tid rb' -∗
              exclMonAt tid none -∗ R -∗ wpStop Program.pureMem stop tid E rb_l.x30)) ⊢
        wpStop Program.pureMem stop tid E lockPc) :
    iprop(codeWords (Extra := Extra) pc (mtCondWaitWords pc unlockPc lockPc) ∗
          MutexCode ∗ CondInv N_c c ∗ MutexPred N_m m R ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes (rb.sp - 32#64) (.own 1) stkBs ∗ R ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ R -∗ wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have hprol_sub : codeWords (Extra := Extra) pc (mtCondWaitWords pc unlockPc lockPc) ⊢
      codeWords pc [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32] := by
    have h := codeWords_subslice (Extra := Extra) pc (mtCondWaitWords pc unlockPc lockPc) 0
      [0xa9be57fe#32, 0xa9014ff4#32, 0xaa0003f3#32, 0xaa0103f5#32]
      (fun k hk => by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl)
    simpa [BitVec.add_zero] using h
  have hepil_sub : codeWords (Extra := Extra) pc (mtCondWaitWords pc unlockPc lockPc) ⊢
      codeWords (pc + 0x34#64) [0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32] := by
    have h := codeWords_subslice (Extra := Extra) pc (mtCondWaitWords pc unlockPc lockPc) 13
      [0xa9414ff4#32, 0xaa1503e0#32, 0xa8c257fe#32]
      (fun k hk => by
        match k, hk with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)
    simpa [show BitVec.ofNat 64 (4 * 13) = 0x34#64 by decide] using h
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (pc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (pc + 0x18#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha28 : (pc + 28#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha32 : (pc + 32#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha36 : (pc + 36#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha40 : (pc + 40#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha44 : (pc + 44#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha48 : (pc + 48#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha52 : (pc + 0x34#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha64 : (pc + 0x40#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have hbound_epil : (pc + 0x34#64).toNat + 12 ≤ 2 ^ 48 := by
    have hlt : pc.toNat + 52 < 2 ^ 64 := by omega
    have hadd : (pc + 0x34#64).toNat = pc.toNat + 52 := by
      rw [BitVec.toNat_add, show (0x34#64).toNat = 52 by decide, Nat.mod_eq_of_lt hlt]
    omega
  mt_start as ⟨#hCode, ⟨#hMuCode, ⟨#hCond, ⟨#hMu, ⟨#hEr, ⟨hRegs, ⟨hExcl, ⟨hStk, ⟨hR, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 1. Prologue (+00..+0c): stp x30, x21; stp x20, x19; mov x19, x0; mov x21, x1
  mt_apply (wpStop_condWait_prologue (r := r) halign (by omega) hsp16 hstk)
  mt_frame
  mt_splitl []
  · mt_apply hprol_sub; mt_exact hCode
  · mt_intro hRegs1 hExcl1 hStk1
    let rb1 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1 }
    -- 2. +10: ldar w20, [x0]
    mt_apply (wpStop_cond_ldar (c := c) (rb := rb1) ha16 (by simp [rb1, hx0]) hsub_c)
    mt_frame
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 16#64)
        (ws := mtCondWaitWords pc unlockPc lockPc) 4 (by rfl) rfl)
      mt_exact hCode
    · mt_intro %s hRegs2
      let rb2 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64 }
      let rb3 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x0 := m }
      have hpc20 : pc + 16#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 5) := bv64_add_add pc _ _ _ rfl
      conv => arg 3; rw [hpc20]
      -- 3. +14: mov x0, x1
      have hev5 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 5)) 0xaa0103e0#32 rb2 = some (pc + 0x18#64, rb3) := by
        rw [eval_mov_x0_x1]
        have h2 : pc + BitVec.ofNat 64 (4 * 5) + 4#64 = pc + 0x18#64 := bv64_add_add pc _ _ _ rfl
        simp [rb3, rb2, h2, hx1]
      mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 5 rb2 ha20 (by rfl) hev5)
      mt_frame
      mt_intro _ hRegs3
      -- 4. +18: bl mt_mutex_unlock
      mt_apply (wpStop_bl_branchWord (rb := rb3) ha24 hUnlockRange)
      mt_frame
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 0x18#64)
          (ws := mtCondWaitWords pc unlockPc lockPc) 6 (by rfl) rfl)
        mt_exact hCode
      · mt_intro _ hRegs4
        let rb4 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x0 := m, x30 := pc + 0x18#64 + 4#64 }
        mt_apply (h_unlock rb4 none rfl)
        mt_frame
        mt_intro hRegs5 hExcl5
        -- 5. +1c..+2c: mov x0, x19; mov w1, #128; mov x2, x20; mov x3, xzr; mov w8, #98
        let rb6 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := c }
        let rb7 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := c, x1 := 128#64 }
        let rb8 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := c, x1 := 128#64, x2 := s.zeroExtend 64 }
        let rb9 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := c, x1 := 128#64, x2 := s.zeroExtend 64, x3 := 0#64 }
        let rb10 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := c, x1 := 128#64, x2 := s.zeroExtend 64, x3 := 0#64, x8 := 98#64 }
        have hpc28 : rb4.x30 = pc + BitVec.ofNat 64 (4 * 7) := bv64_add_add pc _ _ _ rfl
        conv => arg 3; rw [hpc28]
        have hev7 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 7)) 0xaa1303e0#32 rb4 = some (pc + BitVec.ofNat 64 (4 * 8), rb6) := by
          rw [eval_mov_x0_x19]
          have h2 : pc + BitVec.ofNat 64 (4 * 7) + 4#64 = pc + BitVec.ofNat 64 (4 * 8) := bv64_add_add pc _ _ _ rfl
          simp [rb6, rb4, h2, hx0]
        mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 7 rb4 ha28 (by rfl) hev7)
        mt_frame; mt_intro _ hRegs6
        have hev8 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 8)) 0x52801001#32 rb6 = some (pc + BitVec.ofNat 64 (4 * 9), rb7) := by
          rw [eval_movz_w1_128]
          have h2 : pc + BitVec.ofNat 64 (4 * 8) + 4#64 = pc + BitVec.ofNat 64 (4 * 9) := bv64_add_add pc _ _ _ rfl
          rw [h2]
        mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 8 rb6 ha32 (by rfl) hev8)
        mt_frame; mt_intro _ hRegs7
        have hev9 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 9)) 0xaa1403e2#32 rb7 = some (pc + BitVec.ofNat 64 (4 * 10), rb8) := by
          rw [eval_mov_x2_x20]
          have h2 : pc + BitVec.ofNat 64 (4 * 9) + 4#64 = pc + BitVec.ofNat 64 (4 * 10) := bv64_add_add pc _ _ _ rfl
          simp [rb8, rb7, h2]
        mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 9 rb7 ha36 (by rfl) hev9)
        mt_frame; mt_intro _ hRegs8
        have hev10 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 10)) 0xaa1f03e3#32 rb8 = some (pc + BitVec.ofNat 64 (4 * 11), rb9) := by
          rw [eval_mov_x3_xzr]
          have h2 : pc + BitVec.ofNat 64 (4 * 10) + 4#64 = pc + BitVec.ofNat 64 (4 * 11) := bv64_add_add pc _ _ _ rfl
          rw [h2]
        mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 10 rb8 ha40 (by rfl) hev10)
        mt_frame; mt_intro _ hRegs9
        have hev11 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 11)) 0x52800c48#32 rb9 = some (pc + 48#64, rb10) := by
          rw [eval_movz_w8_98]
          have h2 : pc + BitVec.ofNat 64 (4 * 11) + 4#64 = pc + 48#64 := bv64_add_add pc _ _ _ rfl
          rw [h2]
        mt_apply (wpStop_pure_at pc (mtCondWaitWords pc unlockPc lockPc) 11 rb9 ha44 (by rfl) hev11)
        mt_frame; mt_intro hLc10 hRegs10
        -- 6. +30: svc #0 (FUTEX_WAIT_PRIVATE)
        mt_apply (wpStop_cond_futex_wait (c := c) (rb := rb10) ha48 rfl
          (by dsimp only [rb10]; decide) rfl rfl hsub_c
          (F := iprop(exclMonAt tid none ∗ ptsToBytes (rb.sp - 32#64) (.own 1) (condWaitSavedStk rb.x30 rb.x21 rb.x20 rb.x19) ∗
            (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
              ∀ stkBs' : List (BitVec 8), ⌜stkBs'.length = 32⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
              ptsToBytes (rb.sp - 32#64) (.own 1) stkBs' -∗ R -∗ wpStop Program.pureMem stop tid E rb.x30))))
        mt_frame
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 48#64)
            (ws := mtCondWaitWords pc unlockPc lockPc) 12 (by rfl) rfl)
          mt_exact hCode
        · mt_intro %ret _ hRegs11 ⟨hExcl11, ⟨hStk11, hK11⟩⟩
          -- 7. +34..+3c: Epilogue (ldp x20, x19; mov x0, x21; ldp x30, x21)
          have hpc52 : pc + 48#64 + 4#64 = pc + 0x34#64 := bv64_add_add pc _ _ _ rfl
          conv => arg 3; rw [hpc52]
          let rb11 : MachineRegs := { rb with sp := rb.sp - 32#64, x19 := rb.x0, x21 := rb.x1, x20 := s.zeroExtend 64, x30 := pc + 0x18#64 + 4#64, x0 := ret, x1 := 128#64, x2 := s.zeroExtend 64, x3 := 0#64, x8 := 98#64 }
          mt_apply (wpStop_condWait_epilogue (sp0 := rb.sp) (x30_0 := rb.x30) (x21_0 := rb.x21)
            (x20_0 := rb.x20) (x19_0 := rb.x19) (rb := rb11) (r := none) ha52 hbound_epil hsp16 rfl)
          mt_frame
          mt_splitl []
          · mt_apply hepil_sub; mt_exact hCode
          · mt_intro hRegs12 hExcl12 hStk12
            -- 8. +40: b mt_mutex_lock (tail call)
            let rb12 : MachineRegs := { rb with x0 := rb.x1, x1 := 128#64, x2 := s.zeroExtend 64, x3 := 0#64, x8 := 98#64 }
            have hpc64 : pc + 0x34#64 + 12#64 = pc + 0x40#64 := bv64_add_add pc _ _ _ rfl
            conv => arg 3; rw [hpc64]
            mt_apply (wpStop_b_branchWord (rb := rb12) ha64 hLockRange)
            mt_frame
            mt_splitl []
            · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 0x40#64)
                (ws := mtCondWaitWords pc unlockPc lockPc) 16 (by rfl) rfl)
              mt_exact hCode
            · mt_intro _ hRegs13
              have hrb12_x0 : rb12.x0 = m := hx1
              have hrb12_callee : PreservesCalleeRegs rb rb12 := by
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              mt_apply (h_lock rb12 none hrb12_x0)
              mt_frame
              mt_intro %rb' %hCs' hRegs14 hExcl14 hR14
              have hrb12_x30 : rb12.x30 = rb.x30 := rfl
              rw [hrb12_x30]
              have hCalleeFinal : PreservesCalleeRegs rb rb' := hrb12_callee.trans hCs'
              let savedStk := condWaitSavedStk rb.x30 rb.x21 rb.x20 rb.x19
              mt_specialize hK11 with %rb'
              mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hCalleeFinal))
              mt_splitl []; · mt_frame
              · mt_intro hCsFinal
                mt_specialize hK11 with hCsFinal %savedStk
                mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) (condWaitSavedStk_length rb.x30 rb.x21 rb.x20 rb.x19)))
                mt_splitl []; · mt_frame
                · mt_intro hLenFinal
                  mt_specialize hK11 with hLenFinal hRegs14 hExcl14 hStk12 hR14
                  mt_exact hK11

/-! ### 4b. `mt_cond_signal` and `mt_cond_broadcast` -/

private theorem wpStop_cond_ldaddl {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset} {pc c : BitVec 64}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = c) (hsub : N_c.mask ⊆ E) :
    iprop(mtCpuLse ∗ CondInv (Extra := Extra) N_c c ∗
          codeWord pc 0xb8680008#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpStop Program.pureMem stop tid E pc := by
  conv => rhs; rw [← wpModeStop_div]
  mt_start as ⟨#hLse, ⟨#hInv, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hK⟩⟩⟩⟩⟩⟩
  dsimp only [CondInv]
  mt_cases hInv as ⟨%hc, #hInvRaw⟩
  mt_apply (wpModeStop_step_inv (m := .div) (I := condBody c)
    (R := iprop(mtCpuLse ∗ codeWord pc 0xb8680008#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ exclMonAt tid none -∗
        wpStop Program.pureMem stop tid E (pc + 4#64))))
    hsub .rfl ?_)
  · mt_frame
  · unfold condBody
    refine (sep_mono (later_exists_inhabited _) .rfl).trans (exists_elim_sep_l fun v => ?_)
    refine wpOneStepModeStop_timeless_step (A := ptsTo32 c (.own 1) v)
      (R := iprop(mtCpuLse ∗ codeWord pc 0xb8680008#32 ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
        (∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
          regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ exclMonAt tid none -∗
          wpStop Program.pureMem stop tid E (pc + 4#64)))) .rfl ?_
    have hea : rb.readReg64 .x0 = c := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_atomicRmw32 (Extra := Extra) (old := v) (r := r) halign
        (by decide : Arm64.decode 0xb8680008#32 = some (.atomicRmw .ADD .W32 false true .x8 .x0 .x8))
        (by decide) hea hc.1)
      (R := iprop(∀ v : BitVec 32, (£ 1 : MtIPropFor Extra) -∗
        regsOwnAt tid { rb with x8 := v.zeroExtend 64 } -∗ exclMonAt tid none -∗
        wpStop Program.pureMem stop tid E (pc + 4#64)))
      (by mt_start as ⟨hPt, ⟨#hLse, ⟨#hC, ⟨#hEr, ⟨hR, ⟨hEx, hK⟩⟩⟩⟩⟩⟩; mt_frame) ?_
    rw [threadContOf_runnable, wpModeStop_div, writeReg_w32_x8]
    refine Entails.trans ?_ Iris.fupd_intro
    mt_start as ⟨hLc, ⟨⟨hR1, ⟨hPt1, hEx1⟩⟩, hK⟩⟩
    mt_splitl [hPt1]
    · mt_modintro
      mt_exists ((evalAtomicOp .ADD .W32 (v.zeroExtend 64) (rb.readReg64 .x8)).truncate 32)
      mt_exact hPt1
    · mt_specialize hK with %v hLc hR1 hEx1; mt_exact hK

private abbrev condWakeWords (w2Word : BitVec 32) : List (BitVec 32) :=
  [ 0x52800028#32, 0x52801021#32, w2Word, 0xb8680008#32,
    0x52800c48#32, 0xd4000001#32, 0xd65f03c0#32 ]

private theorem wpStop_cond_wake_common {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc c : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (w2Word : BitVec 32) (maxWake : BitVec 64)
    (halign : pc.toNat % 4 = 0) (hsub : N_c.mask ⊆ E) (hx0 : rb.x0 = c)
    (hev2 : ∀ rb', evalPureWord? (pc + BitVec.ofNat 64 (4 * 2)) w2Word rb' =
      some (pc + 12#64, { rb' with x2 := maxWake })) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc (condWakeWords w2Word) ∗ CondInv N_c c ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc := by
  have ha4 : (pc + 4#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha8 : (pc + 8#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha12 : (pc + 12#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha16 : (pc + 16#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha20 : (pc + 20#64).toNat % 4 = 0 := mod4_add halign (by decide)
  have ha24 : (pc + 24#64).toNat % 4 = 0 := mod4_add halign (by decide)
  let rb1 : MachineRegs := { rb with x8 := 1#64 }
  let rb2 : MachineRegs := { rb with x8 := 1#64, x1 := 129#64 }
  let rb3 : MachineRegs := { rb with x8 := 1#64, x1 := 129#64, x2 := maxWake }
  have hpc0 : pc + BitVec.ofNat 64 (4 * 0) = pc := by bv_omega
  have hev0 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 0)) 0x52800028#32 rb = some (pc + BitVec.ofNat 64 (4 * 1), rb1) := by
    rw [eval_movz_w8_1]
    have h2 : pc + BitVec.ofNat 64 (4 * 0) + 4#64 = pc + BitVec.ofNat 64 (4 * 1) := by bv_omega
    rw [h2]
  have hev1 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 1)) 0x52801021#32 rb1 = some (pc + BitVec.ofNat 64 (4 * 2), rb2) := by
    rw [eval_movz_w1_129]
    have h2 : pc + BitVec.ofNat 64 (4 * 1) + 4#64 = pc + BitVec.ofNat 64 (4 * 2) := by bv_omega
    rw [h2]
  mt_start as ⟨#hLse, ⟨#hCode, ⟨#hCond, ⟨#hEr, ⟨hRegs, ⟨hExcl, hK⟩⟩⟩⟩⟩⟩
  conv => arg 3; rw [← hpc0]
  mt_apply (wpStop_pure_at pc (condWakeWords w2Word) 0 rb (by rw [hpc0]; exact halign) (by rfl) hev0)
  mt_frame; mt_intro _ hRegs1
  mt_apply (wpStop_pure_at pc (condWakeWords w2Word) 1 rb1 ha4 (by rfl) hev1)
  mt_frame; mt_intro _ hRegs2
  mt_apply (wpStop_pure_at pc (condWakeWords w2Word) 2 rb2 ha8 (by rfl) (hev2 rb2))
  mt_frame; mt_intro _ hRegs3
  -- +0c: ldaddl w8, w8, [x0]
  mt_apply (wpStop_cond_ldaddl (c := c) (rb := rb3) (r := r) ha12 (by simp [rb3, hx0]) hsub)
  mt_frame
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := pc) (addr := pc + 12#64) (ws := condWakeWords w2Word) 3 (by rfl) (by bv_omega))
    mt_exact hCode
  · mt_intro %v _ hRegs4 hExcl4
    let rb4 : MachineRegs := { rb with x1 := 129#64, x2 := maxWake, x8 := v.zeroExtend 64 }
    let rb5 : MachineRegs := { rb with x1 := 129#64, x2 := maxWake, x8 := 98#64 }
    have hpc16 : pc + 12#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 4) := by bv_omega
    rw [hpc16]
    -- +10: mov w8, #98
    have hev4 : evalPureWord? (pc + BitVec.ofNat 64 (4 * 4)) 0x52800c48#32 rb4 = some (pc + 20#64, rb5) := by
      rw [eval_movz_w8_98]
      have h2 : pc + BitVec.ofNat 64 (4 * 4) + 4#64 = pc + 20#64 := by bv_omega
      rw [h2]
    mt_apply (wpStop_pure_at pc (condWakeWords w2Word) 4 rb4 ha16 (by rfl) hev4)
    mt_frame; mt_intro _ hRegs5
    -- +14: svc #0 (FUTEX_WAKE_PRIVATE)
    dsimp only [CondInv]
    mt_cases hCond as ⟨%hc, _⟩
    mt_apply (wpStop_futex_wake_private_lc (prog := Program.pureMem) (stop := stop) (tid := tid) (E := E)
      (uaddr := c) (rb := rb5) rfl ha20 rfl rfl
      (by simp [rb5, hx0]) hc.1 hc.2
      (F := iprop(codeWords pc (condWakeWords w2Word) ∗ erasedTrace ∗ exclMonAt tid none ∗
        (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          wpStop Program.pureMem stop tid E rb.x30)))
      .rfl
      (fun n _ => by
        let rb6 : MachineRegs := { rb with x1 := 129#64, x2 := maxWake, x8 := 98#64, x0 := BitVec.ofNat 64 n }
        have hpc24 : pc + 20#64 + 4#64 = pc + BitVec.ofNat 64 (4 * 6) := by bv_omega
        rw [hpc24]
        mt_start as ⟨_, ⟨hRegs6, ⟨#hCode6, ⟨#hEr6, ⟨hExcl6, hK6⟩⟩⟩⟩⟩
        mt_apply (wpStop_ret_at pc (condWakeWords w2Word) 6 rb6 ha24 (by rfl))
        mt_frame; mt_intro hRegs7
        have hX30 : rb6.x30 = rb.x30 := rfl
        have hCallee : PreservesCalleeRegs rb rb6 := PreservesCalleeRegs.refl rb
        rw [hX30]
        mt_specialize hK6 with %rb6
        mt_apply (entails_cut (pure_intro (PROP := MtIPropFor Extra) hCallee))
        mt_splitl []; · mt_frame
        · mt_intro hCs
          mt_specialize hK6 with hCs hRegs7 hExcl6
          mt_exact hK6))
    mt_frame
    mt_apply (codeWords_lookup (pc := pc) (addr := pc + 20#64) (ws := condWakeWords w2Word) 5 (by rfl) (by bv_omega))
    mt_exact hCode

/-- `mt_cond_signal(c)`: atomically increments `c`'s sequence word via `ldaddl` and wakes up to 1
    waiter via `FUTEX_WAKE_PRIVATE(c, 1)`. -/
public theorem mt_cond_signal_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc c : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N_c.mask ⊆ E) (hx0 : rb.x0 = c) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtCondSignalWords ∗ CondInv N_c c ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_cond_wake_common 0x52800022#32 1#64 halign hsub hx0 fun rb' => by
    rw [eval_movz_w2_1]
    have h2 : pc + BitVec.ofNat 64 (4 * 2) + 4#64 = pc + 12#64 := by bv_omega
    rw [h2]

/-- `mt_cond_broadcast(c)`: atomically increments `c`'s sequence word via `ldaddl` and wakes up to
    `INT_MAX` waiters via `FUTEX_WAKE_PRIVATE(c, 0x7fffffff)`. -/
public theorem mt_cond_broadcast_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N_c : AtomSep.MtIris.Namespace} {E : CoPset}
    {pc c : BitVec 64} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hsub : N_c.mask ⊆ E) (hx0 : rb.x0 = c) :
    iprop(mtCpuLse ∗ codeWords (Extra := Extra) pc mtCondBroadcastWords ∗ CondInv N_c c ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗ regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E pc :=
  wpStop_cond_wake_common 0x12b00002#32 0x7fffffff#64 halign hsub hx0 fun rb' => by
    rw [eval_movn_w2_7fffffff]
    have h2 : pc + BitVec.ofNat 64 (4 * 2) + 4#64 = pc + 12#64 := by bv_omega
    rw [h2]

end CaseStudies.MiniThreadRT.Proofs.Runtime
