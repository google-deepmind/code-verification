/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Wp
import ProofLib.X86.Core.Decode
import ProofLib.X86.Core.Model
import ProofLib.Core.LinuxMemHelpers
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# x86-64 Concurrent Instruction, Memory, & Atomic RMW Step Rules (`ProofLib.X86.Concurrent.Steps`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Provides `wpOneStepStop` and `wpStop` execution rules over
  `ProofLib.X86.Concurrent.{World,Invariants,Wp}`:
  1. Instruction fetch (`codeBytes_fetchInst`, `codeBytes_fetchMem`, `codeBytes_subslice`) and
     `MtStep` inversion (`mtStep_exec_inv`).
  2. Master single-step rules for pure instructions (`wpOneStep_pure_instr`, `wpOneStep_pure_det`),
     fractional reads (`wpOneStep_inst_read_mem`, `wpOneStep_mem_read_bytes`), and exclusive
     reads/writes/RMWs (`wpOneStep_inst_rw_mem`, `wpOneStep_mem_write_bytes`).
  3. Concrete rules for 8/32/64-bit loads/stores, `push`/`pop`/`call`/`ret`, 16-byte `movups`,
     and atomic RMWs (`xchgMem32`, `lockXadd64`, `lockCmpxchg32`/`64`, `lockAdd32`, `lockInc32`, `lockDec32`).
  4. `wpStop` stepping and invariant-opening combinators (`wpStop_step_one`, `wpStop_pure_*`,
     `wpStop_inv_step_lc`, `wpStop_inv_*`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AsmCore X86 X86.Process X86.World
open AtomSep (DiscreteVal LinuxMemFrag)
open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA

/-! ## 0. Small BI, Address, Arithmetic, & Byte Helpers -/

private theorem sep_pure_elim_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans (Iris.BI.pure_elim_left h)
private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra} (h : φ) (hPQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro h) hPQ)
private theorem swap3 {Extra : ExtraGF} {A B C : X86MtIPropFor Extra} : iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)
private theorem pure_elim_keep {Extra : ExtraGF} {φ : Prop} {P Q : X86MtIPropFor Extra} (hφ : P ⊢ ⌜φ⌝) (h : φ → P ⊢ Q) : P ⊢ Q :=
  (Iris.BI.and_intro hφ .rfl).trans (Iris.BI.pure_elim_left h)
private theorem coPset_empty_subset (E : CoPset) : (∅ : CoPset) ⊆ E := fun _ h => False.elim (CoPset.mem_empty h)
private theorem fupd_empty_mask_intro {Extra : ExtraGF} {E : CoPset} {P : X86MtIPropFor Extra} : P ⊢ iprop(|={E, ∅}=> P) :=
  (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subset E)) .rfl)).trans
    (fupd_frame_r.trans (fupd_mono Iris.BI.sep_elim_right))

/-- Pure effective-offset evaluation from `(rb, rip, addr, insnLen)` (ignoring segment overrides). -/
@[expose] def evalEffectiveOffsetRegs (rb : X86Regs) (rip : BitVec 64) (addr : MemAddr) (insnLen : Nat) : BitVec 64 :=
  let raw :=
    if addr.ripRel then rip + BitVec.ofNat 64 insnLen + addr.disp
    else (match addr.base with | some r => rb.readReg64 r | none => 0#64) +
         (match addr.index with | some (r, sc) => rb.readReg64 r <<< sc.shift | none => 0#64) + addr.disp
  if addr.addr32 then (raw.truncate 32).zeroExtend 64 else raw

theorem evalEffectiveOffsetRegs_baseDisp (rb : X86Regs) (rip : BitVec 64) (r : Reg64) (disp : BitVec 64) (len : Nat) :
    evalEffectiveOffsetRegs rb rip { base := some r, disp := disp } len = rb.readReg64 r + disp := by simp [evalEffectiveOffsetRegs]
theorem evalAddr_eq_evalEffectiveOffsetRegs {s : X86.State} {rb : X86Regs} {rip : BitVec 64} {addr : MemAddr} {len : Nat}
    (hrip : s.rip = rip) (hrb : X86Regs.ofState s = rb) (hseg : addr.seg = .none) :
    evalAddr s addr len = evalEffectiveOffsetRegs rb rip addr len := by subst hrip; subst hrb; simp only [evalAddr, hseg]; rfl

theorem read8_of_readBytes {m : X86.Memory} {addr : BitVec 64} {b : BitVec 8} (h : m.readBytes addr 1 = [b]) : m.read8 addr = b := by
  simp only [AsmCore.Mem.readBytes, List.cons.injEq, and_true] at h; exact h
theorem read32_of_readBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32} (h : m.readBytes addr 4 = AsmCore.leBytes32 v) : m.read32 addr = v := by
  simp only [AsmCore.Mem.readBytes, AsmCore.leBytes32, List.cons.injEq, and_true] at h; rcases h with ⟨h0, h1, h2, h3⟩
  rw [show addr + 1#64 + 1#64 = addr + 2#64 by bv_omega] at h2; rw [show addr + 1#64 + 1#64 + 1#64 = addr + 3#64 by bv_omega] at h3
  unfold AsmCore.Mem.read32; rw [show addr + 0#64 = addr by bv_omega, h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; repeat any_goals split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
theorem read64_of_readBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64} (h : m.readBytes addr 8 = AsmCore.leBytes64 v) : m.read64 addr = v := by
  simp only [AsmCore.Mem.readBytes, AsmCore.leBytes64, List.cons.injEq, and_true] at h; rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [show addr + 1#64 + 1#64 = addr + 2#64 by bv_omega] at h2; rw [show addr + 1#64 + 1#64 + 1#64 = addr + 3#64 by bv_omega] at h3
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 by bv_omega] at h4; rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 5#64 by bv_omega] at h5
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 6#64 by bv_omega] at h6; rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 7#64 by bv_omega] at h7
  unfold AsmCore.Mem.read64; rw [show addr + 0#64 = addr by bv_omega, h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; repeat any_goals split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem write8_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (b : BitVec 8) : m.write8 addr b = m.writeBytes addr [b] := rfl
theorem write32_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (v : BitVec 32) : m.write32 addr v = m.writeBytes addr (AsmCore.leBytes32 v) := by
  simp only [AsmCore.Mem.write32, AsmCore.leBytes32, AsmCore.Mem.writeBytes, show addr + 0#64 = addr by bv_omega,
    show addr + 1#64 + 1#64 = addr + 2#64 by bv_omega, show addr + 2#64 + 1#64 = addr + 3#64 by bv_omega]
theorem write64_eq_writeBytes (m : X86.Memory) (addr v : BitVec 64) : m.write64 addr v = m.writeBytes addr (AsmCore.leBytes64 v) := by
  simp only [AsmCore.Mem.write64, AsmCore.leBytes64, AsmCore.Mem.writeBytes, show addr + 0#64 = addr by bv_omega,
    show addr + 1#64 + 1#64 = addr + 2#64 by bv_omega, show addr + 2#64 + 1#64 = addr + 3#64 by bv_omega,
    show addr + 3#64 + 1#64 = addr + 4#64 by bv_omega, show addr + 4#64 + 1#64 = addr + 5#64 by bv_omega,
    show addr + 5#64 + 1#64 = addr + 6#64 by bv_omega, show addr + 6#64 + 1#64 = addr + 7#64 by bv_omega]
theorem write128_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (v : BitVec 128) : m.write128 addr v = m.writeBytes addr (AsmCore.leBytes128 v) := by
  unfold AsmCore.Mem.write128 AsmCore.leBytes128; simp only [write64_eq_writeBytes]
  have hcat : ∀ (m0 : X86.Memory) (a : BitVec 64) (l1 l2 : List (BitVec 8)),
      m0.writeBytes a (l1 ++ l2) = (m0.writeBytes a l1).writeBytes (a + BitVec.ofNat 64 l1.length) l2 := by
    intro m0 a l1 l2; induction l1 generalizing m0 a with
    | nil => simp [AsmCore.Mem.writeBytes]
    | cons b tl ih =>
      simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
      rw [ih (m0.write8 a b) (a + 1#64)]; congr 1; rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 1 + BitVec.ofNat 64 tl.length = BitVec.ofNat 64 (tl.length + 1); rw [← BitVec.ofNat_add, Nat.add_comm]
  rw [hcat]; rfl

private theorem and_mask32_eq_zext (x : BitVec 64) : (x &&& 0x00000000ffffffff#64) = (x.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq; have hm : (0x00000000ffffffff#64 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
private theorem zext32_and_mask32 (a : BitVec 32) : (a.zeroExtend 64 &&& 0x00000000ffffffff#64) = a.zeroExtend 64 := by
  rw [and_mask32_eq_zext]; congr 1; bv_omega
private theorem and_mask64_eq (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  apply BitVec.eq_of_toNat_eq; have hm : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  simp only [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
theorem computeAdd_D32_fst (a b : BitVec 32) (df : Bool) : ((computeAdd .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df).1).truncate 32 = a + b := by
  simp only [computeAdd, opSizeMask, and_mask32_eq_zext, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
  have := a.isLt; have := b.isLt; omega
theorem computeAdd_Q64_fst (a b : BitVec 64) (df : Bool) : (computeAdd .Q64 a b false df).1 = a + b := by
  simp only [computeAdd, opSizeMask, and_mask64_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
theorem computeSub_D32_fst (a b : BitVec 32) (df : Bool) : ((computeSub .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df).1).truncate 32 = a - b := by
  simp only [computeSub, opSizeMask, and_mask32_eq_zext, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]; bv_omega
theorem computeSub_D32_zf (a b : BitVec 32) (df : Bool) : (computeSub .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df).2.zf = (a == b) := by
  simp only [computeSub, opSizeMask, zext32_and_mask32, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  rw [and_mask32_eq_zext]; by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (fun hz => h (by bv_omega))]
theorem computeSub_Q64_zf (a b : BitVec 64) (df : Bool) : (computeSub .Q64 a b false df).2.zf = (a == b) := by
  simp only [computeSub, opSizeMask, and_mask64_eq, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, beq_false_of_ne (fun hz => h (by bv_omega))]

/-! ## 1. Fetch, `codeBytes`, `AlwaysStepPreserved`, & `MtStep` Inversion -/

/-- Typeclass witnessing that `always` is preserved across every non-terminating `applyThreadSingle`
    instruction step (`sRaw.status = .Running`) of `prog`. -/
class AlwaysStepPreserved (prog : X86.Program) (always : MtState → List X86.Effect → Prop) : Prop where
  step : ∀ (ms : MtState) (tr : List X86.Effect) (tid : Tid) (ts : ThreadState) (sRaw : X86.State),
    always ms tr → ms.shared.groupExit = none → ms.threads tid = some ts →
    ts.status = .Running → sRaw.status = .Running →
    always (ms.applyThreadSingle tid ts sRaw)
      (tr ++ mtStepEffects prog ms tid (ms.applyThreadSingle tid ts sRaw))

instance instAlwaysStepPreservedTrue (prog : X86.Program) : AlwaysStepPreserved prog (fun _ _ => True) where
  step _ _ _ _ _ _ _ _ _ _ := trivial

theorem program_pureMem_externAt_none (rip : BitVec 64) : Program.pureMem.externAt? rip = none := rfl

/-- Extract `X86.fetchInst g.shared.mem rip = some (inst, len)` from `fragCodeAt rip bs`. -/
theorem codeBytes_fetchInst_raw {g : GhostMtState} {rip : BitVec 64} {bs : List (BitVec 8)} {inst : Instr} {len : Nat}
    (hrel : X86MtMachineRelProp g (fragOfLinux (LinuxMemFrag.fragCodeAt rip bs)))
    (hdec : X86.decode bs = some (inst, len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    X86.fetchInst g.shared.mem rip = some (inst, len) := by
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hbytes : ∀ (i : Nat) (hi : i < bs.length),
      g.shared.mem.perm (rip + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      g.shared.mem.isLazyFree (rip + BitVec.ofNat 64 i) = false ∧
      g.shared.mem.read8 (rip + BitVec.ofNat 64 i) = bs[i]'hi := by
    intro i hi
    have hdiff := AtomSep.LinuxMem.sub_add_ofNat64_toNat (addr := rip) (i := i) (by omega)
    have hIdx : ((rip + BitVec.ofNat 64 i) - rip).toNat < bs.length := by rw [hdiff]; exact hi
    have hsome : (fragOfLinux (LinuxMemFrag.fragCodeAt rip bs)).linux.codeMem (rip + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨bs[(rip + BitVec.ofNat 64 i - rip).toNat]'hIdx⟩) := by
      simp only [fragOfLinux, LinuxMemFrag.fragCodeAt, hlen64, ↓reduceIte, hIdx, ↓reduceDIte]
    obtain ⟨b, hag, hp, hnlf, hr8⟩ := hrel.2.2.2.2.2.1 _ _ hsome
    have hb : bs[(rip + BitVec.ofNat 64 i - rip).toNat]'hIdx = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag)
    exact ⟨hp, hnlf, hr8.trans (hb.symm.trans (by congr 1))⟩
  unfold X86.fetchInst
  obtain ⟨_, hread⟩ := X86.readExecBytes_eq_append hle15 fun i hi => ⟨by rw [(hbytes i hi).1]; rfl, (hbytes i hi).2.2⟩
  dsimp only; rw [hread, X86.decode_append hdec]
  have hce : g.shared.mem.canExec rip len = true :=
    X86.canExec_of_rx fun i hi => ⟨(hbytes i (Nat.lt_of_lt_of_le hi hlen)).1, (hbytes i (Nat.lt_of_lt_of_le hi hlen)).2.1⟩
  simp [hpos, hce]

/-- Extract `prog.fetchMem g.shared.mem rip = some (inst, len)` for any hook-free `rip`. -/
theorem codeBytes_fetchMem {prog : X86.Program} {g : GhostMtState} {rip : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {len : Nat} (hrel : X86MtMachineRelProp g (fragOfLinux (LinuxMemFrag.fragCodeAt rip bs)))
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    prog.fetchMem g.shared.mem rip = some (inst, len) := by
  unfold CpuProgram.fetchMem; simp only [hext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact codeBytes_fetchInst_raw hrel hdec hpos hlen hle15

/-- Extract `Program.pureMem.fetchMem g.shared.mem rip = some (inst, len)`. -/
theorem codeBytes_fetchInst {g : GhostMtState} {rip : BitVec 64} {bs : List (BitVec 8)} {inst : Instr} {len : Nat}
    (hrel : X86MtMachineRelProp g (fragOfLinux (LinuxMemFrag.fragCodeAt rip bs)))
    (hdec : X86.decode bs = some (inst, len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    Program.pureMem.fetchMem g.shared.mem rip = some (inst, len) :=
  codeBytes_fetchMem hrel (program_pureMem_externAt_none rip) hdec hpos hlen hle15

/-- Extract any contiguous subslice from persistent `codeBytes base bs`. -/
theorem codeBytes_subslice {Extra : ExtraGF} {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hbound : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    codeBytes (Extra := Extra) base bs ⊢ codeBytes (base + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len := (List.take_append_drop len (bs.drop off)).symm
  conv => lhs; rw [h1, codeBytes_append (by rw [← List.length_append, ← h1]; exact h64), List.length_take_of_le (by omega)]
  refine Iris.BI.sep_elim_right.trans ?_
  conv => lhs; rw [h2, codeBytes_append (by rw [← List.length_append, ← h2, List.length_drop]; omega)]
  exact Iris.BI.sep_elim_left

/-- Invert a deterministic non-`SYSCALL` `MtStep` transition at a fetched instruction. -/
theorem mtStep_exec_inv {prog : X86.Program} {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {inst : Instr} {len : Nat} (hts : ms.threads tid = some ts) (_hrun : ts.status = .Running)
    (hawake : ts.futexWait = none) (hfetch : prog.fetchMem ms.shared.mem ts.rip = some (inst, len))
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false) (hstep : MtStep prog ms tid ms') :
    ∃ sRaw : X86.State,
      (execInstPure inst len (ms.toThreadSingle ts)).Agrees sRaw ∧ ms' = ms.applyThreadSingle tid ts sRaw := by
  cases hstep with
  | exec _ htid _ _ hf _ _ hag => rw [hts] at htid; cases htid; rw [hfetch] at hf; cases hf; exact ⟨_, hag, rfl⟩
  | exec_nondet _ htid _ _ hf hnd _ => rw [hts] at htid; cases htid; rw [hfetch] at hf; cases hf; rw [hnotNondet] at hnd; cases hnd
  | exec_svc _ htid _ _ hf _ => rw [hts] at htid; cases htid; rw [hfetch] at hf; cases hf; exact absurd rfl hnotSvc
  | halt_unmapped _ htid _ _ hf _ => rw [hts] at htid; cases htid; rw [hfetch] at hf; cases hf
  | futex_spurious_wake _ htid _ hw => rw [hts] at htid; cases htid; rw [hawake] at hw; cases hw
  | futex_deadlock_stutter _ htid _ hw _ => rw [hts] at htid; cases htid; rw [hawake] at hw; cases hw

/-! ## 2. Master Single-Step Engine & Generic Instruction Rules -/

/-- Architectural post-condition for a single non-faulting instruction executing from `s`. -/
abbrev ExecPost (s : X86.State) (res : EvalResult LinuxOsState LinuxVmMeta)
    (rip' : BitVec 64) (rbExec : X86Regs) (ug : BitVec 16) (uf : RFlagsMask) (m' : X86.Memory) : Prop :=
  res.state.status = .Running ∧ res.state.rip = rip' ∧ X86Regs.ofState res.state = rbExec ∧
  res.undefGpr = ug ∧ res.undefFlags = uf ∧ res.state.mem = m' ∧ res.state.os = s.os ∧
  res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.cpu = s.cpu ∧
  res.state.vecHi = VecHiFile.empty ∧ res.state.kmasks = KMaskRegFile.empty

private theorem execStatus_beq_running : (ExecStatus.Running == ExecStatus.Running) = true := rfl
private theorem execStatus_beq_running_false {st : ExecStatus} (h : st ≠ .Running) :
    (st == .Running) = false := by cases st <;> first | exact absurd rfl h | rfl

private theorem mtStep_implies_runnable {prog : X86.Program} {ms ms' : MtState} {tid : Tid}
    (hstep : MtStep prog ms tid ms') :
    ms.shared.groupExit = none ∧ ∃ ts, ms.threads tid = some ts ∧ ts.status = .Running := by
  cases hstep with
  | exec h h1 h2 | exec_nondet h h1 h2 | exec_svc h h1 h2 | halt_unmapped h h1 h2
  | futex_spurious_wake h h1 h2 | futex_deadlock_stutter h h1 h2 => exact ⟨h, _, h1, h2⟩

private theorem wpOneStep_dead_branch {Extra : ExtraGF} {E : CoPset} {φ ψ : Prop}
    {P : X86MtIPropFor Extra} {F : Tid → MtState → X86MtIPropFor Extra} {step : Tid → MtState → Prop}
    (hψ : ψ) (hno : ∀ os ms', step os ms' → False) :
    P ⊢ iprop(|={E, ∅}=> (⌜φ⌝ ∨ ⌜ψ⌝ ∗ ∀ os ms', ⌜step os ms'⌝ -∗ F os ms')) :=
  (Iris.BI.affine.trans (Iris.BI.Entails.trans (sep_pure_intro_l hψ
    (Iris.BI.forall_intro fun os => Iris.BI.forall_intro fun ms' =>
      Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hs => False.elim (hno os ms' hs)))))
    Iris.BI.or_intro_r)).trans fupd_empty_mask_intro

private theorem codeBytes_rel_agree {Extra : ExtraGF} (g : GhostMtState) (rip : BitVec 64) (bs : List (BitVec 8)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ codeBytes rip bs) ⊢
      ⌜X86MtMachineRelProp g (fragOfLinux (LinuxMemFrag.fragCodeAt rip bs))⌝ := by
  rw [codeBytes_eq]; exact ownMtStateAuth_frag_agree g _

private theorem agreeExcept_exists_intro {Extra : ExtraGF} {tid : Tid} {ug : BitVec 16} {uf : RFlagsMask}
    {rbExec rb' : X86Regs} (h : X86Regs.agreeExcept ug uf rbExec rb') :
    regsOwnAt (Extra := Extra) tid rb' ⊢ iprop(∃ r : X86Regs, ⌜X86Regs.agreeExcept ug uf rbExec r⌝ ∗ regsOwnAt tid r) :=
  Iris.BI.Entails.trans (sep_pure_intro_l h .rfl)
    (Iris.BI.exists_intro (Ψ := fun r => iprop(⌜X86Regs.agreeExcept ug uf rbExec r⌝ ∗ regsOwnAt tid r)) rb')

private theorem agreeExcept_det_elim {Extra : ExtraGF} {tid : Tid} {rbExec : X86Regs} :
    iprop(∃ rb' : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rbExec rb'⌝ ∗
      regsOwnAt (Extra := Extra) tid rb') ⊢ regsOwnAt tid rbExec :=
  Iris.BI.exists_elim fun _ => sep_pure_elim_l fun h => by rw [(X86Regs.agreeExcept_zero_iff).mp h]

private theorem mem_upd_exists_intro {Extra : ExtraGF} {g : GhostMtState} {m' : X86.Memory}
    {P : X86.Memory → Prop} {MPre MPost : X86MtIPropFor Extra} (hp : P m')
    (hu : iprop(ownMtStateAuth (Extra := Extra) g ∗ MPre) ⊢
      |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m' }) ∗ MPost)) :
    iprop(ownMtStateAuth (Extra := Extra) g ∗ MPre) ⊢
      ∃ m : X86.Memory, ⌜P m⌝ ∗ |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m }) ∗ MPost) :=
  (sep_pure_intro_l hp hu).trans (Iris.BI.exists_intro (Ψ := fun m => iprop(⌜P m⌝ ∗
    |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m }) ∗ MPost))) m')

private theorem wpOneStep_exec_core {Extra : ExtraGF}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} [hAlways : AlwaysStepPreserved prog always]
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {rip rip' : BitVec 64} {bs : List (BitVec 8)} {inst : Instr} {len : Nat}
    {rb rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask} {MPre MPost : X86MtIPropFor Extra}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (hmem : ∀ (g : GhostMtState) (ts : ThreadState),
      MtStateWf cpuPre g → g.threads tid = some ts → ts.status = .Running →
      ts.rip = rip → X86Regs.ofState (g.toThreadSingle ts) = rb →
      ts.vecHi = VecHiFile.empty → ts.kmasks = KMaskRegFile.empty →
      iprop(ownMtStateAuth (Extra := Extra) g ∗ MPre) ⊢
        ∃ m' : X86.Memory,
          ⌜ExecPost (g.toThreadSingle ts) (execInstPure inst len (g.toThreadSingle ts))
              rip' rbExec ug uf m' ∧ X86UserVaMapped m'⌝ ∗
          |==> iprop(ownMtStateAuth (g.withShared { g.shared with mem := m' }) ∗ MPost))
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ MPre) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
          (∃ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbExec rb'⌝ ∗ regsOwnAt tid rb') ∗ MPost))
        always cpuPre := by
  rw [wpOneStepStop_eq]
  refine Iris.BI.forall_intro fun g => Iris.BI.forall_intro fun tr =>
    Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun hguard => ?_)))
  rw [mtStateInterpStop_eq, threadCanStepOrDone_eq]
  cases hge : g.shared.groupExit with
  | some _ => exact wpOneStep_dead_branch (Or.inl (by simp)) fun _ _ ⟨_, hs⟩ => by have := (mtStep_implies_runnable hs).1; rw [GhostMtState.shared] at hge; rw [hge] at this; cases this
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    cases hl : g.lthreads tid with
    | none => exact wpOneStep_dead_branch (Or.inr (by simp)) fun _ _ ⟨⟨_, h1, _, _⟩, _⟩ => by cases h1
    | some p =>
      rcases p with ⟨os, ts⟩
      have hts : g.threads tid = some ts := GhostMtState.threads_eq_some_of_lthreads hl
      by_cases hrun : ts.status = .Running
      · obtain ⟨hrip, hfw⟩ := hguard ts hts hrun
        let SRest : X86MtIPropFor Extra := iprop(ownSpawnAuth (mtIsMultiThreaded g) ∗ blockedRegsPool g (g.nextTid - 1))
        have hpull :
            iprop((codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ MPre) ∗
                  ownMtStateAuth g ∗ ownSpawnAuth (mtIsMultiThreaded g) ∗
                  ⌜MtStateWf cpuPre g⌝ ∗ ⌜always g.ms tr⌝ ∗
                  ⌜g.procStatus = .Running ∨ stop g.ms tr⌝ ∗ blockedRegsPool g (g.nextTid - 1)) ⊢
              iprop(⌜MtStateWf cpuPre g ∧ always g.ms tr⌝ ∗
                ((ownMtStateAuth g ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ MPre) ∗ SRest)) := by
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
              ((Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans Iris.BI.pure_and.mp)
              Iris.BI.sep_elim_right))))).trans ?_
          exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
            ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))).trans
            ((Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
              ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
              ((Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans
                Iris.BI.sep_assoc.mp)).trans
                (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))))
        refine hpull.trans (sep_pure_elim_l fun ⟨hwf, halw⟩ => ?_)
        refine pure_elim_keep (Iris.BI.sep_elim_left.trans (Iris.BI.sep_assoc.mpr.trans
          ((Iris.BI.sep_mono (codeBytes_rel_agree g rip bs) .rfl).trans Iris.BI.sep_elim_left))) fun hcodeRel => ?_
        refine pure_elim_keep (Iris.BI.sep_elim_left.trans
          ((Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans
            (regsOwnAt_agree g tid rb))) fun ⟨ts0, hts0, hrb0, hvec0, hkm0⟩ => ?_
        rw [hts] at hts0; cases hts0
        have hms_ts : g.ms.threads os = some ts := ((mtStateWf_coupled hwf).2.1 tid os ts hl hrun).2.2
        have hfetch : prog.fetchMem g.shared.mem ts.rip = some (inst, len) :=
          hrip ▸ codeBytes_fetchMem hcodeRel hext hdec hpos hlen hle15
        have hprog : ∃ ms', MtStep prog g.ms os ms' :=
          ⟨g.ms.applyThreadSingle os ts (execInstPure inst len (g.ms.toThreadSingle ts)).state,
            MtStep.exec hge hms_ts hrun hfw hfetch hnotSvc (Or.inl hnotNondet)
              ⟨RegFile.agreeExceptMask_refl _ _ _, rfl, rfl, rfl, rfl,
               ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        refine (Iris.BI.sep_mono ((Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans
          Iris.BI.sep_comm.mp)).trans Iris.BI.sep_assoc.mpr) .rfl).trans ?_
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono (hmem g ts hwf hts hrun hrip hrb0 hvec0 hkm0) .rfl) .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono (Iris.BI.exists_elim fun m' =>
          Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl))
        refine Iris.BI.sep_assoc.mp.trans (sep_pure_elim_l fun ⟨hres, hva'⟩ => ?_)
        refine (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono
          (fupd_mask_subseteq (E1 := E) (E2 := ∅) (coPset_empty_subset E)) .rfl)).trans
          (fupd_frame_r.trans (fupd_mono (Iris.BI.Entails.trans (sep_pure_intro_l (Or.inr (Or.inr hprog)) ?_) Iris.BI.or_intro_r)))
        refine Iris.BI.forall_intro fun os' => Iris.BI.forall_intro fun ms' =>
          Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (sep_pure_elim_l fun ⟨⟨_, hl', _, _⟩, hstep⟩ => ?_))
        cases hl'
        obtain ⟨sRaw, hag, rfl⟩ := mtStep_exec_inv hms_ts hrun hfw hfetch hnotSvc hnotNondet hstep
        obtain ⟨hrunR, hripR, hrbR, hugR, hufR, hmemR, hosR, hfsR, hgsR, hcpuR, hvecR, hkmR⟩ := hres
        have hrun' := hag.2.2.2.2.2.2.2.2.2.2.1.trans hrunR; have hrip' := hag.2.2.2.2.1.trans hripR
        have hmem' := hag.2.2.2.2.2.2.2.2.2.1.trans hmemR; have hos' := hag.2.2.2.2.2.2.2.2.2.2.2.2.trans hosR
        have hfs' := hag.2.2.2.2.2.2.2.1.trans hfsR; have hgs' := hag.2.2.2.2.2.2.2.2.1.trans hgsR
        have hcpu' := hag.2.2.2.2.2.2.2.2.2.2.2.1.trans hcpuR
        have hvec' := hag.2.2.1.trans hvecR; have hkm' := hag.2.2.2.1.trans hkmR
        have hhi32 : (execInstPure inst len (g.toThreadSingle ts)).undefGprHi32 = 0#16 :=
          X86.Model.execInstPure_undefGprHi32_zero hnoHi32
        have hagreeRb : X86Regs.agreeExcept ug uf rbExec (X86Regs.ofState sRaw) :=
          ⟨RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [← hhi32, ← hugR, ← hrbR]; exact hag.1),
           by rw [← hrbR]; exact hag.2.1,
           by rw [← hufR, ← hrbR]; exact hag.2.2.2.2.2.1, by rw [← hrbR]; exact hag.2.2.2.2.2.2.1,
           by rw [← hrbR]; exact hag.2.2.1⟩
        let g1 : GhostMtState := g.withShared { g.shared with mem := m' }
        let ts' : ThreadState := {
          regs := sRaw.regs, xmms := sRaw.xmms, vecHi := sRaw.vecHi, kmasks := sRaw.kmasks,
          rip := sRaw.rip, rflags := sRaw.rflags, mxcsr := sRaw.mxcsr, fsBase := sRaw.fsBase,
          gsBase := sRaw.gsBase, status := sRaw.status, sigAltStack := ts.sigAltStack,
          sigMask := ts.sigMask, sigPending := ts.sigPending, clearChildTid := ts.clearChildTid, futexWait := none }
        let g' : GhostMtState := g.applyThreadSingle tid ts sRaw
        have hg'_ms : g'.ms = g.ms.applyThreadSingle os ts sRaw := GhostMtState.applyThreadSingle_ms_of_some hl
        have hmsEq : g' = g1.setThread tid ts' := by
          apply GhostMtState.ext
          · rw [hg'_ms, GhostMtState.setThread_ms_of_some (show g1.lthreads tid = some (os, ts) from hl)]
            unfold MtState.applyThreadSingle MtState.setThread
            simp only [hrun', hmem', hcpu', hos', g1, GhostMtState.withShared, GhostMtState.shared,
              GhostMtState.toThreadSingle, MtState.toThreadSingle, ts']
          · funext t
            rw [GhostMtState.applyThreadSingle_lthreads_of_some hl,
              GhostMtState.setThread_lthreads_of_some (show g1.lthreads tid = some (os, ts) from hl)]
            simp only [hos', ts', g1, GhostMtState.withShared, GhostMtState.toThreadSingle, MtState.toThreadSingle]
          · simp [g', g1]
        have hsigTs := hwf.2.2.2.2.2.2.2.1.2 tid ts hts
        have hwf' : MtStateWf cpuPre g' := mtStateWf_applyThreadSingle hwf hts hrun (hcpu' ▸ hwf.1) (fun _ => ⟨hvec', hkm'⟩)
          (hmem' ▸ hva') (by rw [hos']; exact hwf.2.2.2.2.2.2.2.1.1) (by rw [hos']; exact hsigTs)
        have halw' : always g'.ms (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) := by
          rw [hg'_ms]; exact hAlways.step g.ms tr os ts sRaw halw hge hms_ts hrun hrun'
        have hge' : g'.shared.groupExit = none := by
          simp [GhostMtState.shared, hg'_ms, MtState.applyThreadSingle, hrun']
          exact hge
        have hts' : g'.threads tid = some ts' := by
          rw [GhostMtState.applyThreadSingle_threads_of_some hl]
          simp [ts', hos', GhostMtState.toThreadSingle, MtState.toThreadSingle]
        have hoth : ∀ t, 1 ≤ t → t ≤ g.nextTid - 1 → t ≠ tid → g'.threads t = g.threads t :=
          fun _ _ _ hne => GhostMtState.applyThreadSingle_threads_ne g ts sRaw hne
        have hnt' : g'.nextTid = g.nextTid := GhostMtState.applyThreadSingle_nextTid g tid ts sRaw
        have hblk' : blockedRegsPool (Extra := Extra) g' (g'.nextTid - 1) = blockedRegsPool g (g.nextTid - 1) :=
          blockedRegsPool_applyThreadSingle hts hfw
        have htn' : threadNext g' tid = .running rip' := by
          rw [threadNext_eq]; simp [hge', hts', ts', hrun', execStatus_beq_running, hrip']
        have hupd : iprop((|==> iprop(ownMtStateAuth (Extra := Extra) g1 ∗ MPost)) ∗ regsOwnAt tid rb) ⊢
            |==> iprop(ownMtStateAuth g' ∗ regsOwnAt tid (X86Regs.ofState sRaw) ∗ MPost) := by
          refine Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
          refine swap3.trans ((Iris.BI.sep_mono (regsOwnAt_update (Extra := Extra) g1 tid ts ts' rb
            (X86Regs.ofState sRaw) hts rfl hvec' hkm' hfs' hgs' rfl rfl rfl hsigTs) .rfl).trans
            (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))); rw [hmsEq]; exact Iris.BI.sep_assoc.mp
        have hsi' : iprop(ownMtStateAuth (Extra := Extra) g' ∗ SRest) ⊢
            MtStateInterpStop prog stop g'
              (tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) always cpuPre := by
          have hmt_eq : mtIsMultiThreaded g' = mtIsMultiThreaded g := by simp [mtIsMultiThreaded, hnt']
          simpa only [hge', Option.isNone_none, ↓reduceIte, hmt_eq, hblk', SRest] using
            mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop) (always := always) (cpuPre := cpuPre)
              (tr := tr ++ mtStepEffects prog g.ms os (g.ms.applyThreadSingle os ts sRaw)) hwf' halw' (Or.inl ((mtStateWf_procStatus_running_iff hwf').mpr hge'))
        refine Iris.BI.later_intro.trans (Iris.BI.later_mono (Iris.BI.wand_intro ?_))
        have hstepU : iprop(((|==> iprop(ownMtStateAuth (Extra := Extra) g1 ∗ MPost)) ∗ regsOwnAt tid rb ∗ SRest) ∗ (£ 1 : X86MtIPropFor Extra)) ⊢
            |={∅, ∅}=> iprop((ownMtStateAuth g' ∗ SRest) ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (X86Regs.ofState sRaw) ∗ MPost) :=
          ((Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans (Iris.BI.sep_mono ((Iris.BI.sep_mono (hupd.trans bupd_fupd) .rfl).trans fupd_frame_r) .rfl)).trans
            (fupd_frame_r.trans (fupd_mono ((Iris.BI.sep_mono swap3 .rfl).trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))))
        refine (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl hstepU)).trans
          (Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans ((fupd_mono ?_).trans fupd_trans)))
        refine Iris.BI.sep_comm.mp.trans (fupd_frame_r.trans (fupd_mono (Iris.BI.emp_sep.mp.trans ?_)))
        refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro g')
        rw [htn', hnt', ite_eq_right (fun hc => absurd hc (Nat.lt_irrefl _))]
        refine sep_pure_intro_l ⟨hg'_ms, ghostStepCompat_applyThreadSingle g tid ts sRaw⟩ ?_
        refine Iris.BI.sep_mono hsi' (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono
          (sep_pure_intro_l rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (agreeExcept_exists_intro hagreeRb) .rfl)))
          (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono (wokenRegsPool_same_other hoth) .rfl))))
      · have hnotrun : ts.isRunnable = false := by simp [ThreadState.isRunnable, execStatus_beq_running_false hrun]
        exact wpOneStep_dead_branch (Or.inr (Or.inl hnotrun)) fun _ _ ⟨⟨_, hl', hrun', _⟩, _⟩ => by
          cases hl'; exact hrun hrun'

section MasterAndConcreteSteps

variable {Extra : ExtraGF} {prog : X86.Program}
  {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
  [hAlways : AlwaysStepPreserved prog always] {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset}
  {rip rip' ea : BitVec 64} {bs : List (BitVec 8)} {len : Nat} {rb : X86Regs}
include hAlways

/-- Generic single-step rule for any pure (non-memory-modifying) x86-64 instruction. -/
theorem wpOneStep_pure_instr {inst : Instr} {rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      ExecPost s (execInstPure inst len s) rip' rbExec ug uf s.mem)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        ∃ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbExec rb'⌝ ∗ regsOwnAt tid rb')) always cpuPre :=
  (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr).trans
    ((wpOneStep_exec_core (MPre := iprop(emp)) (MPost := iprop(emp)) hext hdec hpos hlen hle15 hnotSvc hnotNondet
      (fun ms ts hwf _ hrun hrip hrb hvec hkm =>
        mem_upd_exists_intro ⟨heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1, hwf.2.2.2.2.2.2.1⟩
          Iris.BIUpdate.intro) hnoHi32).trans
      (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp)))

/-- Deterministic specialization of `wpOneStep_pure_instr` (`undefGpr = 0`, `undefFlags = .none`). -/
theorem wpOneStep_pure_det {inst : Instr} {rb' : X86Regs}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      ExecPost s (execInstPure inst len s) rip' rb' 0#16 RFlagsMask.none s.mem)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb) ⊢
      wpOneStepStop prog stop childWp tid E rip
        (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb')) always cpuPre :=
  (wpOneStep_pure_instr hext hdec hpos hlen hle15 hnotSvc hnotNondet heval hnoHi32).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl agreeExcept_det_elim))

/-- Master rule for any instruction reading `[addr, addr + memBs.length)` under fractional `dq`. -/
theorem wpOneStep_inst_read_mem {addr : BitVec 64} {memBs : List (BitVec 8)} {dq : DFrac}
    {inst : Instr} {rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr memBs.length = true → s.mem.readBytes addr memBs.length = memBs →
      ExecPost s (execInstPure inst len s) rip' rbExec ug uf s.mem)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr dq memBs) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        (∃ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbExec rb'⌝ ∗ regsOwnAt tid rb') ∗ ptsToBytes addr dq memBs)) always cpuPre :=
  wpOneStep_exec_core hext hdec hpos hlen hle15 hnotSvc hnotNondet (fun ms ts hwf _ hrun hrip hrb hvec hkm =>
    pure_elim_keep (ptsToBytes_read_agree ms addr dq memBs) fun ⟨hcr, hrbBytes⟩ =>
      mem_upd_exists_intro ⟨heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcr hrbBytes, hwf.2.2.2.2.2.2.1⟩
        Iris.BIUpdate.intro) hnoHi32

/-- Deterministic specialization of `wpOneStep_inst_read_mem`. -/
theorem wpOneStep_mem_read_bytes {addr : BitVec 64} {memBs : List (BitVec 8)} {dq : DFrac} {inst : Instr} {rb' : X86Regs}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr memBs.length = true → s.mem.readBytes addr memBs.length = memBs →
      ExecPost s (execInstPure inst len s) rip' rb' 0#16 RFlagsMask.none s.mem)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr dq memBs) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid rb' ∗ ptsToBytes addr dq memBs)) always cpuPre :=
  (wpOneStep_inst_read_mem hext hdec hpos hlen hle15 hnotSvc hnotNondet heval hnoHi32).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono agreeExcept_det_elim .rfl)))

/-- Master rule for any instruction reading/writing `[addr, addr + oldBs.length)` under `.own 1`
    (also covering no-write paths like mismatched `LOCK CMPXCHG` where `mem` is unchanged). -/
theorem wpOneStep_inst_rw_mem {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    {inst : Instr} {rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false) (hlenEq : oldBs.length = newBs.length)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr oldBs.length = true → s.mem.canWrite addr oldBs.length = true →
      s.mem.readBytes addr oldBs.length = oldBs →
      ExecPost s (execInstPure inst len s) rip' rbExec ug uf (s.mem.writeBytes addr newBs) ∨
      (ExecPost s (execInstPure inst len s) rip' rbExec ug uf s.mem ∧ newBs = oldBs))
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr (.own 1) oldBs) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        (∃ rb' : X86Regs, ⌜X86Regs.agreeExcept ug uf rbExec rb'⌝ ∗ regsOwnAt tid rb') ∗ ptsToBytes addr (.own 1) newBs)) always cpuPre := by
  refine wpOneStep_exec_core hext hdec hpos hlen hle15 hnotSvc hnotNondet (fun ms ts hwf _ hrun hrip hrb hvec hkm =>
    pure_elim_keep (by rw [ptsToBytes_eq]; exact ownMtStateAuth_frag_agree ms _) fun hmemRel => ?_) hnoHi32
  have hcr := AtomSep.linuxMemRel_ptsTo_canRead hmemRel.2.2.2.2
  have hcw := (AtomSep.linuxMemRel_ptsTo_canWrite_full hmemRel.2.2.2.2).2
  have hrbBytes := AtomSep.linuxMemRel_ptsTo_readBytes hmemRel.2.2.2.2
  rcases heval (ms.toThreadSingle ts) hrun hrip hrb hvec hkm hwf.1 hcr hcw hrbBytes with hresW | ⟨hresS, hnewEq⟩
  · exact mem_upd_exists_intro ⟨hresW, AtomSep.LinuxMem.writeBytes_userVaMapped hwf.2.2.2.2.2.2.1 addr newBs⟩
      (ptsToBytes_write_update ms addr hlenEq)
  · subst hnewEq; exact mem_upd_exists_intro ⟨hresS, hwf.2.2.2.2.2.2.1⟩ Iris.BIUpdate.intro

/-- Deterministic specialization of `wpOneStep_inst_rw_mem`. -/
theorem wpOneStep_mem_write_bytes {addr : BitVec 64} {oldBs newBs : List (BitVec 8)} {inst : Instr} {rb' : X86Regs}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false) (hlenEq : oldBs.length = newBs.length)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      s.mem.canRead addr oldBs.length = true → s.mem.canWrite addr oldBs.length = true →
      s.mem.readBytes addr oldBs.length = oldBs →
      ExecPost s (execInstPure inst len s) rip' rb' 0#16 RFlagsMask.none (s.mem.writeBytes addr newBs) ∨
      (ExecPost s (execInstPure inst len s) rip' rb' 0#16 RFlagsMask.none s.mem ∧ newBs = oldBs))
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsToBytes addr (.own 1) oldBs) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running rip'⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid rb' ∗ ptsToBytes addr (.own 1) newBs)) always cpuPre :=
  (wpOneStep_inst_rw_mem hext hdec hpos hlen hle15 hnotSvc hnotNondet hlenEq heval hnoHi32).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono agreeExcept_det_elim .rfl)))

/-! ## 3. Concrete Load, Store, Stack/Control, & SSE Step Rules -/

local macro "x86_step_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [ExecPost, execInstPure, execInstWithSvc, readOperand, readRmOperand, readOpSize,
    writeRmOperand, writeOpSize, OpSize.bytes, EvalResult.pure, CpuState.setRip, CpuState.setMem,
    CpuState.setRFlags, CpuState.readRegSize, CpuState.readReg8, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeRegSize, CpuState.writeReg8, CpuState.writeReg32,
    CpuState.writeReg64, CpuState.readXmm, X86Regs.ofState, X86Regs.readReg8, X86Regs.readReg32,
    X86Regs.readReg64, X86Regs.readXmm, X86Regs.writeReg8, X86Regs.writeReg32, X86Regs.writeReg64,
    X86Regs.setRFlags, $ts,*])

theorem wpOneStep_load8 {dst : Reg8} {addr : MemAddr} {dq : DFrac} {b : BitVec 8}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .B8 (.reg8 dst) (.mem addr), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo8 ea dq b) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg8 dst b) ∗ ptsTo8 ea dq b)) always cpuPre := by
  rw [ptsTo8_eq]; refine wpOneStep_mem_read_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl fun s hrun hrip hrb hvec hkm _ hcr hrbBytes => ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr8 := read8_of_readBytes hrbBytes
  have htr : (b.zeroExtend 64).truncate 8 = b := (by bv_omega); change s.mem.canRead ea 1 = true at hcr; subst hrb; subst hrip; x86_step_simp [hea, hcr, hr8, htr, hrun, hvec, hkm]
theorem wpOneStep_load32 {dst : Reg64} {addr : MemAddr} {dq : DFrac} {v : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem addr), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg32 dst v) ∗ ptsTo32 ea dq v)) always cpuPre := by
  rw [ptsTo32_eq]; refine wpOneStep_mem_read_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl fun s hrun hrip hrb hvec hkm _ hcr hrbBytes => ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  have htr : (v.zeroExtend 64).truncate 32 = v := (by bv_omega); change s.mem.canRead ea 4 = true at hcr; subst hrb; subst hrip; x86_step_simp [hea, hcr, hr32, htr, hrun, hvec, hkm]
theorem wpOneStep_load64 {dst : Reg64} {addr : MemAddr} {dq : DFrac} {v : BitVec 64}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem addr), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg64 dst v) ∗ ptsTo64 ea dq v)) always cpuPre := by
  rw [ptsTo64_eq]; refine wpOneStep_mem_read_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl fun s hrun hrip hrb hvec hkm _ hcr hrbBytes => ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr64 := read64_of_readBytes hrbBytes
  change s.mem.canRead ea 8 = true at hcr; subst hrb; subst hrip; x86_step_simp [hea, hcr, hr64, hrun, hvec, hkm]
theorem wpOneStep_store8 {addr : MemAddr} {src : Reg8} {oldB : BitVec 8}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .B8 (.mem addr) (.reg8 src), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo8 ea (.own 1) oldB) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo8 ea (.own 1) (rb.readReg8 src))) always cpuPre := by
  rw [ptsTo8_eq, ptsTo8_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; change s.mem.canWrite ea 1 = true at hcw; subst hrb; subst hrip; x86_step_simp [hea, hcw, write8_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_store32 {addr : MemAddr} {src : Reg64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .D32 (.mem addr) (.reg src), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) (rb.readReg32 src))) always cpuPre := by
  rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip; x86_step_simp [hea, hcw, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_store32_imm {addr : MemAddr} {imm : BitVec 64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .D32 (.mem addr) (.imm imm), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) (imm.truncate 32))) always cpuPre := by
  rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have htr : (imm &&& opSizeMask .D32).truncate 32 = imm.truncate 32 := by simp only [opSizeMask, and_mask32_eq_zext]; bv_omega
  change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip; x86_step_simp [hea, hcw, htr, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_store64 {addr : MemAddr} {src : Reg64} {oldV : BitVec 64}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.mov .Q64 (.mem addr) (.reg src), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) (rb.readReg64 src))) always cpuPre := by
  rw [ptsTo64_eq, ptsTo64_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; change s.mem.canWrite ea 8 = true at hcw; subst hrb; subst hrip; x86_step_simp [hea, hcw, write64_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_push64 {src : Reg64} {oldV : BitVec 64} (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.push .Q64 (.reg src), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) (rb.readReg64 src))) always cpuPre := by
  rw [ptsTo64_eq, ptsTo64_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  subst hrb; subst hrip; change s.mem.canWrite (s.regs.get .rsp - 8#64) 8 = true at hcw; x86_step_simp [hcw, write64_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_pop64 {dst : Reg64} {dq : DFrac} {v : BitVec 64} (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.pop .Q64 (.reg dst), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp) dq v) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid ((rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)).writeReg64 dst v) ∗ ptsTo64 (rb.readReg64 .rsp) dq v)) always cpuPre := by
  rw [ptsTo64_eq]; refine wpOneStep_mem_read_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl fun s hrun hrip hrb hvec hkm _ hcr hrbBytes => ?_
  subst hrb; subst hrip; have hr64 := read64_of_readBytes (by simpa [X86Regs.ofState, X86Regs.readReg64] using hrbBytes)
  change s.mem.canRead (s.regs.get .rsp) 8 = true at hcr; x86_step_simp [hcr, hr64, hrun, hvec, hkm]
theorem wpOneStep_call_rel32 {disp oldV : BitVec 64} (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.callRel disp, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len + disp)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) (rip + BitVec.ofNat 64 len))) always cpuPre := by
  rw [ptsTo64_eq, ptsTo64_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  subst hrb; subst hrip; change s.mem.canWrite (s.regs.get .rsp - 8#64) 8 = true at hcw; x86_step_simp [hcw, write64_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_call_reg {tgt : Reg64} {oldV : BitVec 64} (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.callInd (.reg tgt), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rb.readReg64 tgt)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) ∗ ptsTo64 (rb.readReg64 .rsp - 8#64) (.own 1) (rip + BitVec.ofNat 64 len))) always cpuPre := by
  rw [ptsTo64_eq, ptsTo64_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  subst hrb; subst hrip; change s.mem.canWrite (s.regs.get .rsp - 8#64) 8 = true at hcw; x86_step_simp [hcw, write64_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_ret {retRip : BitVec 64} {imm16 : BitVec 16} {dq : DFrac} (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.ret imm16, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 (rb.readReg64 .rsp) dq retRip) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running retRip⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64 + imm16.zeroExtend 64)) ∗ ptsTo64 (rb.readReg64 .rsp) dq retRip)) always cpuPre := by
  rw [ptsTo64_eq]; refine wpOneStep_mem_read_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl fun s hrun hrip hrb hvec hkm _ hcr hrbBytes => ?_
  subst hrb; subst hrip; have hr64 := read64_of_readBytes (by simpa [X86Regs.ofState, X86Regs.readReg64] using hrbBytes)
  change s.mem.canRead (s.regs.get .rsp) 8 = true at hcr; x86_step_simp [hcr, hr64, hrun, hvec, hkm]
theorem wpOneStep_movups_store {oldBs : List (BitVec 8)} {addr : MemAddr} {src : XmmReg}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.sseMove128 .movups (.mem addr) (.xmm src), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) (holdLen : oldBs.length = 16) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗
        regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) (AsmCore.leBytes128 (rb.readXmm src)))) always cpuPre := by
  refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl (by simp [holdLen, AsmCore.leBytes128, AsmCore.leBytes64]) fun s hrun hrip hrb hvec hkm _ _ hcw _ => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva
  have hal1 : (SseMoveKind.movups == .movaps) = false := rfl; have hal2 : (SseMoveKind.movups == .movdqa) = false := rfl
  rw [holdLen] at hcw; subst hrb; subst hrip; x86_step_simp [evalSseMove128, readXmmRm128, writeMem128, hea, hcw, hal1, hal2, write128_eq_writeBytes, hrun, hvec, hkm]

/-! ## 4. Atomic x86-64 RMW Single-Step Rules -/

theorem wpOneStep_xchgMem32 {addr : MemAddr} {reg : Reg64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.xchgMem .D32 addr (.reg reg), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg32 reg oldV) ∗ ptsTo32 ea (.own 1) (rb.readReg32 reg))) always cpuPre := by
  rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  have htr2 : (oldV.zeroExtend 64).truncate 32 = oldV := by bv_omega
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip; x86_step_simp [hea, hcr, hcw, hr32, htr2, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_lockXadd64 {addr : MemAddr} {reg : Reg64} {oldV : BitVec 64}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockXadd .Q64 addr (.reg reg), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let flags := (computeAdd .Q64 oldV (rb.readReg64 reg) false rb.rflags.df).2
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid ((rb.writeReg64 reg oldV).setRFlags flags) ∗ ptsTo64 ea (.own 1) (oldV + rb.readReg64 reg))) always cpuPre := by
  dsimp only; rw [ptsTo64_eq, ptsTo64_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr64 := read64_of_readBytes hrbBytes
  change s.mem.canRead ea 8 = true at hcr; change s.mem.canWrite ea 8 = true at hcw; subst hrb; subst hrip
  have hsum := computeAdd_Q64_fst oldV (s.regs.get reg) s.rflags.df; x86_step_simp [evalXadd, hea, hcr, hcw, hr64, hsum, write64_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_lockCmpxchg32 {addr : MemAddr} {reg : Reg64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockCmpxchg .D32 addr (.reg reg), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let matched := rb.readReg32 .rax == oldV
    let flags := (computeSub .D32 ((rb.readReg32 .rax).zeroExtend 64) (oldV.zeroExtend 64) false rb.rflags.df).2
    let rb' := (if matched then rb else rb.writeReg32 .rax oldV).setRFlags flags
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) (if matched then rb.readReg32 reg else oldV))) always cpuPre := by
  dsimp only; rw [ptsTo32_eq, ptsTo32_eq]
  refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl (by split <;> rfl) fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  have htr2 : (oldV.zeroExtend 64).truncate 32 = oldV := by bv_omega
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip
  have hzf := computeSub_D32_zf ((s.regs.get .rax).truncate 32) oldV s.rflags.df
  have htr1 : (((s.regs.get reg).truncate 32).zeroExtend 64).truncate 32 = (s.regs.get reg).truncate 32 := by bv_omega
  by_cases hm : ((s.regs.get .rax).truncate 32 == oldV) = true
  · left; x86_step_simp [evalCmpxchg, hea, hcr, hcw, hr32, hzf, hm, htr1, write32_eq_writeBytes, hrun, hvec, hkm]
  · right; x86_step_simp [evalCmpxchg, hea, hcr, hcw, hr32, hzf, hm, htr2, hrun, hvec, hkm]
theorem wpOneStep_lockCmpxchg64 {addr : MemAddr} {reg : Reg64} {oldV : BitVec 64}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockCmpxchg .Q64 addr (.reg reg), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let matched := rb.readReg64 .rax == oldV
    let flags := (computeSub .Q64 (rb.readReg64 .rax) oldV false rb.rflags.df).2
    let rb' := (if matched then rb else rb.writeReg64 .rax oldV).setRFlags flags
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo64 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ ptsTo64 ea (.own 1) (if matched then rb.readReg64 reg else oldV))) always cpuPre := by
  dsimp only; rw [ptsTo64_eq, ptsTo64_eq]
  refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl (by split <;> rfl) fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr64 := read64_of_readBytes hrbBytes
  change s.mem.canRead ea 8 = true at hcr; change s.mem.canWrite ea 8 = true at hcw; subst hrb; subst hrip
  have hzf := computeSub_Q64_zf (s.regs.get .rax) oldV s.rflags.df
  by_cases hm : (s.regs.get .rax == oldV) = true
  · left; x86_step_simp [evalCmpxchg, hea, hcr, hcw, hr64, hzf, hm, write64_eq_writeBytes, hrun, hvec, hkm]
  · right; x86_step_simp [evalCmpxchg, hea, hcr, hcw, hr64, hzf, hm, hrun, hvec, hkm]
theorem wpOneStep_lockAdd32 {addr : MemAddr} {reg : Reg64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockAlu .add .D32 addr (.reg reg), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let flags := (computeAdd .D32 (oldV.zeroExtend 64) ((rb.readReg32 reg).zeroExtend 64) false rb.rflags.df).2
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV + rb.readReg32 reg))) always cpuPre := by
  dsimp only; rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip
  have hsum := computeAdd_D32_fst oldV ((s.regs.get reg).truncate 32) s.rflags.df; x86_step_simp [evalAlu, hea, hcr, hcw, hr32, hsum, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_lockAdd32_imm {addr : MemAddr} {imm : BitVec 64} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockAlu .add .D32 addr (.imm imm), len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let flags := (computeAdd .D32 (oldV.zeroExtend 64) ((imm.truncate 32).zeroExtend 64) false rb.rflags.df).2
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV + imm.truncate 32))) always cpuPre := by
  dsimp only; rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  have himm : imm &&& opSizeMask .D32 = (imm.truncate 32).zeroExtend 64 := by simp only [opSizeMask, and_mask32_eq_zext]
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip
  have hsum := computeAdd_D32_fst oldV (imm.truncate 32) s.rflags.df; x86_step_simp [evalAlu, hea, hcr, hcw, hr32, himm, hsum, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_lockInc32 {addr : MemAddr} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockIncDec .inc .D32 addr, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let flags := { (computeAdd .D32 (oldV.zeroExtend 64) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV + 1#32))) always cpuPre := by
  dsimp only; rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip
  have hsum : ((computeAdd .D32 (oldV.zeroExtend 64) 1#64 false s.rflags.df).1).truncate 32 = oldV + 1#32 := by
    simpa [show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] using computeAdd_D32_fst oldV 1#32 s.rflags.df
  x86_step_simp [evalUnary, hea, hcr, hcw, hr32, hsum, write32_eq_writeBytes, hrun, hvec, hkm]
theorem wpOneStep_lockDec32 {addr : MemAddr} {oldV : BitVec 32}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (.lockIncDec .dec .D32 addr, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea) :
    let flags := { (computeSub .D32 (oldV.zeroExtend 64) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) oldV) ⊢
      wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(⌜tn = .running (rip + BitVec.ofNat 64 len)⌝ ∗ (£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV - 1#32))) always cpuPre := by
  dsimp only; rw [ptsTo32_eq, ptsTo32_eq]; refine wpOneStep_mem_write_bytes hext hdec hpos hlen hle15 (fun h => by cases h) rfl rfl fun s hrun hrip hrb hvec hkm _ hcr hcw hrbBytes => Or.inl ?_
  have hea := (evalAddr_eq_evalEffectiveOffsetRegs hrip hrb hseg).trans hva; have hr32 := read32_of_readBytes hrbBytes
  change s.mem.canRead ea 4 = true at hcr; change s.mem.canWrite ea 4 = true at hcw; subst hrb; subst hrip
  have hsub : ((computeSub .D32 (oldV.zeroExtend 64) 1#64 false s.rflags.df).1).truncate 32 = oldV - 1#32 := by
    simpa [show (1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl] using computeSub_D32_fst oldV 1#32 s.rflags.df
  x86_step_simp [evalUnary, hea, hcr, hcw, hr32, hsub, write32_eq_writeBytes, hrun, hvec, hkm]

end MasterAndConcreteSteps

/-! ## 5. `wpStop` Stepping & Invariant-Opening Wrappers -/

section WpStopCombinators

variable {Extra : ExtraGF} {prog : X86.Program}
  {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
  {tid : Tid} {E : CoPset} {rip rip' ea : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
  {rb : X86Regs} {I R : X86MtIPropFor Extra}

/-- Bind any single-step `wpOneStepStop` rule returning `⌜tn = .running rip'⌝ ∗ B` into `wpStop`. -/
theorem wpStop_step_one {A B : X86MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip
      (fun tn => iprop(⌜tn = .running rip'⌝ ∗ B)) always cpuPre)
    (hcont : iprop(B ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre) :
    iprop(A ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine (((Iris.BI.sep_mono hstep .rfl).trans wpOneStepStop_frame_r).trans
    (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun tn =>
      Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (Iris.BI.sep_assoc.mp.trans
        (sep_pure_elim_l fun htn => ?_))))))).trans wpStop_bind_step
  subst htn; rw [threadContOf_running, ← wpStop_eq_carrier]; exact hcont

/-- Generic invariant-opening atomic step combinator for `wpStop`. -/
theorem wpStop_inv_step_lc {N : Namespace} {α : Type _} {nextRip : α → BitVec 64}
    {A B Rest : α → X86MtIPropFor Extra} (hsub : N.mask ⊆ E)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ x : α, A x ∗ Rest x))
    (hstep : ∀ x : α, A x ⊢ wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid (E \ N.mask) rip
        (fun tn => iprop(⌜tn = .running (nextRip x)⌝ ∗ B x)) always cpuPre)
    (hclose : ∀ x : α, iprop(B x ∗ Rest x) ⊢ |={E \ N.mask, E \ N.mask}=>
        iprop(I ∗ wpStop prog stop tid E (nextRip x) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_intro ?_))).trans (wpStop_inv_open_lc (I := I) hsub)
  refine (Iris.BI.sep_comm.mp.trans hopen).trans ((fupd_mono ?_).trans wpOneStepStop_fupd_open)
  refine Iris.BI.exists_elim fun x => ((Iris.BI.sep_mono (hstep x) .rfl).trans wpOneStepStop_frame_r).trans
    (wpOneStepStop_mono (fun _ _ _ => .rfl) fun tn => Iris.BI.sep_assoc.mp.trans (sep_pure_elim_l fun htn => ?_))
  subst htn; rw [threadContOf_running, ← wpStop_eq_carrier]; exact hclose x

private theorem wpStop_inv_code_regs_3 {N : Namespace} {α : Type _} {nextRip : α → BitVec 64}
    {M B1 B2 B3 Rest : α → X86MtIPropFor Extra} (hsub : N.mask ⊆ E)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ x : α, M x ∗ Rest x))
    (hstep : ∀ x : α, iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ M x) ⊢
        wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid (E \ N.mask) rip
          (fun tn => iprop(⌜tn = .running (nextRip x)⌝ ∗ B1 x ∗ B2 x ∗ B3 x)) always cpuPre)
    (hclose : ∀ x : α, iprop(B1 x ∗ B2 x ∗ B3 x ∗ Rest x) ⊢ |={E \ N.mask, E \ N.mask}=>
        iprop(I ∗ wpStop prog stop tid E (nextRip x) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  refine wpStop_inv_step_lc (A := fun x => iprop(codeBytes rip bs ∗ regsOwnAt tid rb ∗ M x))
    (nextRip := nextRip) (B := fun x => iprop(B1 x ∗ B2 x ∗ B3 x)) (Rest := Rest) hsub ?_ hstep
    (fun x => (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)).trans (hclose x))
  have hshuf : iprop(I ∗ codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ R) ⊢
      iprop((codeBytes rip bs ∗ regsOwnAt tid rb) ∗ (I ∗ R)) :=
    (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans
      (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
  refine hshuf.trans ((Iris.BI.sep_mono .rfl hopen).trans (fupd_frame_l.trans (fupd_mono ?_)))
  refine Iris.BI.sep_comm.mp.trans ((Iris.BI.sep_mono (Iris.BI.exists_elim fun x => Iris.BI.wand_intro ?_) .rfl).trans (Iris.BI.wand_elim .rfl))
  refine Iris.BI.Entails.trans ?_ (Iris.BI.exists_intro x)
  exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl))

section WithAlways

variable [hAlways : AlwaysStepPreserved prog always] {N : Namespace} {addr : MemAddr}
include hAlways

theorem wpStop_pure_instr {inst : Instr} {rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      ExecPost s (execInstPure inst len s) rip' rbExec ug uf s.mem)
    (hcont : ∀ rb' : X86Regs, X86Regs.agreeExcept ug uf rbExec rb' →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre := by
  refine Iris.BI.sep_assoc.mpr.trans (wpStop_step_one (wpOneStep_pure_instr hext hdec hpos hlen hle15 hnotSvc hnotNondet heval hnoHi32) ?_)
  refine ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp).trans
    ((Iris.BI.sep_mono (Iris.BI.exists_elim fun rb' => Iris.BI.wand_intro
      (Iris.BI.sep_assoc.mp.trans (sep_pure_elim_l fun hagr =>
        (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))).trans (hcont rb' hagr)))) .rfl).trans
      (Iris.BI.wand_elim .rfl))

theorem wpStop_pure_det {inst : Instr} {rb' : X86Regs}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      ExecPost s (execInstPure inst len s) rip' rb' 0#16 RFlagsMask.none s.mem)
    (hcont : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  Iris.BI.sep_assoc.mpr.trans (wpStop_step_one (wpOneStep_pure_det hext hdec hpos hlen hle15 hnotSvc hnotNondet heval hnoHi32) (Iris.BI.sep_assoc.mp.trans hcont))

/-- Ergonomic `wpStop` pure step rule taking a single equation for `execInstPure inst len s`. -/
theorem wpStop_pure_step_eval {inst : Instr} {rbExec : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (hEval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      execInstPure inst len s = { state := { rbExec.withState s with rip := rip' }, undefFlags := uf, undefGpr := ug })
    (hcont : ∀ rb' : X86Regs, X86Regs.agreeExcept ug uf rbExec rb' →
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hvecExec : rb.vecHi = VecHiFile.empty → rbExec.vecHi = VecHiFile.empty := by intro h; simpa using h) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_pure_instr hext hdec hpos hlen hle15 hnotSvc hnotNondet
    (fun s hrun hrip hrb hvec hkm hcpu => by
      have hrbVec : rb.vecHi = VecHiFile.empty := by rw [← hrb]; exact hvec
      rw [hEval s hrun hrip hrb hvec hkm hcpu]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvecExec hrbVec, hkm⟩) hcont hnoHi32

theorem wpStop_pure_step_eval_det {inst : Instr} {rb' : X86Regs}
    (hext : prog.externAt? rip = none) (hdec : X86.decode bs = some (inst, len))
    (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hnotSvc : inst ≠ .syscall) (hnotNondet : inst.isNondetHw = false)
    (hEval : ∀ s : X86.State, s.status = .Running → s.rip = rip → X86Regs.ofState s = rb →
      s.vecHi = VecHiFile.empty → s.kmasks = KMaskRegFile.empty → cpuPre s.cpu →
      execInstPure inst len s = EvalResult.pure { rb'.withState s with rip := rip' })
    (hcont : iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E rip' always cpuPre)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hvecExec : rb.vecHi = VecHiFile.empty → rb'.vecHi = VecHiFile.empty := by intro h; simpa using h) :
    iprop(codeBytes (Extra := Extra) rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_pure_det hext hdec hpos hlen hle15 hnotSvc hnotNondet
    (fun s hrun hrip hrb hvec hkm hcpu => by
      have hrbVec : rb.vecHi = VecHiFile.empty := by rw [← hrb]; exact hvec
      rw [hEval s hrun hrip hrb hvec hkm hcpu]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvecExec hrbVec, hkm⟩) hcont hnoHi32

theorem wpStop_inv_xchgMem32 {reg : Reg64} {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.xchgMem .D32 addr (.reg reg), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg32 reg oldV) ∗ ptsTo32 ea (.own 1) (rb.readReg32 reg) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_xchgMem32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockCmpxchg32 {reg : Reg64} {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockCmpxchg .D32 addr (.reg reg), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, let matched := rb.readReg32 .rax == oldV; let flags := (computeSub .D32 ((rb.readReg32 .rax).zeroExtend 64) (oldV.zeroExtend 64) false rb.rflags.df).2
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid ((if matched then rb else rb.writeReg32 .rax oldV).setRFlags flags) ∗ ptsTo32 ea (.own 1) (if matched then rb.readReg32 reg else oldV) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockCmpxchg32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockCmpxchg64 {reg : Reg64} {Rest : BitVec 64 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 addr (.reg reg), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 64, ptsTo64 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 64, let matched := rb.readReg64 .rax == oldV; let flags := (computeSub .Q64 (rb.readReg64 .rax) oldV false rb.rflags.df).2
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid ((if matched then rb else rb.writeReg64 .rax oldV).setRFlags flags) ∗ ptsTo64 ea (.own 1) (if matched then rb.readReg64 reg else oldV) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockCmpxchg64 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockXadd64 {reg : Reg64} {Rest : BitVec 64 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockXadd .Q64 addr (.reg reg), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 64, ptsTo64 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 64, let flags := (computeAdd .Q64 oldV (rb.readReg64 reg) false rb.rflags.df).2
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid ((rb.writeReg64 reg oldV).setRFlags flags) ∗ ptsTo64 ea (.own 1) (oldV + rb.readReg64 reg) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockXadd64 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockAdd32 {reg : Reg64} {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockAlu .add .D32 addr (.reg reg), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, let flags := (computeAdd .D32 (oldV.zeroExtend 64) ((rb.readReg32 reg).zeroExtend 64) false rb.rflags.df).2
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV + rb.readReg32 reg) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockAdd32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockInc32 {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockIncDec .inc .D32 addr, len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, let flags := { (computeAdd .D32 (oldV.zeroExtend 64) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV + 1#32) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockInc32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_lockDec32 {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.lockIncDec .dec .D32 addr, len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, let flags := { (computeSub .D32 (oldV.zeroExtend 64) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
      iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.setRFlags flags) ∗ ptsTo32 ea (.own 1) (oldV - 1#32) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_lockDec32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_load32 {dst : Reg64} {Rest : DFrac × BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.mem addr), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ p : DFrac × BitVec 32, ptsTo32 (Extra := Extra) ea p.1 p.2 ∗ Rest p))
    (hclose : ∀ p : DFrac × BitVec 32, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg32 dst p.2) ∗ ptsTo32 ea p.1 p.2 ∗ Rest p) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun p => wpOneStep_load32 (dq := p.1) (v := p.2) hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_store32 {src : Reg64} {Rest : BitVec 32 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.mov .D32 (.mem addr) (.reg src), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ oldV : BitVec 32, ptsTo32 (Extra := Extra) ea (.own 1) oldV ∗ Rest oldV))
    (hclose : ∀ oldV : BitVec 32, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) (rb.readReg32 src) ∗ Rest oldV) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun _ => wpOneStep_store32 hext hdec hpos hlen hle15 hseg hva) hclose
theorem wpStop_inv_load64 {dst : Reg64} {Rest : DFrac × BitVec 64 → X86MtIPropFor Extra} (hsub : N.mask ⊆ E) (hext : prog.externAt? rip = none)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem addr), len)) (hpos : 1 ≤ len) (hlen : len ≤ bs.length) (hle15 : bs.length ≤ 15) (hseg : addr.seg = .none) (hva : evalEffectiveOffsetRegs rb rip addr len = ea)
    (hopen : iprop(I ∗ R) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(∃ p : DFrac × BitVec 64, ptsTo64 (Extra := Extra) ea p.1 p.2 ∗ Rest p))
    (hclose : ∀ p : DFrac × BitVec 64, iprop((£ 1 : X86MtIPropFor Extra) ∗ regsOwnAt tid (rb.writeReg64 dst p.2) ∗ ptsTo64 ea p.1 p.2 ∗ Rest p) ⊢ |={E \ N.mask, E \ N.mask}=> iprop(I ∗ wpStop prog stop tid E (rip + BitVec.ofNat 64 len) always cpuPre)) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ codeBytes rip bs ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E rip always cpuPre :=
  wpStop_inv_code_regs_3 hsub hopen (fun p => wpOneStep_load64 (dq := p.1) (v := p.2) hext hdec hpos hlen hle15 hseg hva) hclose

end WithAlways
end WpStopCombinators

end X86.Concurrent
