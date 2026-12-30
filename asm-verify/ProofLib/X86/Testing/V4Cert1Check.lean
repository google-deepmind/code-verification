/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.X86.V4.L0Machine
public import ProofLib.X86.Testing.V4FreezeCheck
public import ProofLib.X86.Testing.V4StressCtUpper
public import ProofLib.X86.Testing.V4StressMemDivSys

/-!
# ProofLib V4 x86-64 Cert 1 Checker & Multi-SP Prologue Instantiation (`ProofLib.X86.V4.Cert1Check`)

- **Layer / Role**: Untrusted x86-64 V4 Cert 1 & prologue instantiation (`prooflib-x86`,
  `Role::Proof`, zero `Arm64` and zero `prooflib-arm64` imports).
- **Purpose**: Instantiates the shared `ProofLib.Core.V4.L1.Cert1` and
  `ProofLib.Core.V4.L1.Prologue` interfaces directly on `x86L0Machine` (`X86.State`, `X86.Instr`,
  `x86V4Arch`) across:
  1. Computable `x86CheckData` (`checkEntry` checking `x86CallConvTable`, `x86LocsNodup` on
     arg/ret/preserved locations, and `x86FnWf`; `checkBlock` checking static PC skeleton alignment,
     non-empty instructions, and fail-closed `x86OpLeakOk`) and `mkX86Cert1Checker`;
  2. All 8 mandatory adversarial CISC shapes (`FreezeCheck.lean`) from real decoded `X86.Instr`
     streams (`l0ToL1_sound_of_check_acyclic` for acyclic shapes 1–3 & 5–8; sharded
     `checkL0L1Slice` + `ListForall2.append_zipIdx` + `l0ToL1_sound_of_blocks_fuel` for cyclic
     shape 4);
  3. All 3 Gate 1 stress functions (`StressCtUpper.lean`, `StressMemDivSys.lean`):
     - Stress #1 (`x86CtUpperLoopL1` → `x86CtUpperLoopL2`): 2-slice sharded Cert 1 + end-to-end
       `L0 → L1 → L2` refinement in both `.erased` and `.traced` modes;
     - Stress #2 (`x86MemRmwRepMemcpyFn`): 2-slice sharded Cert 1 + `Prologue.lean` multi-SP
       verification (`prologueShapeWf`, `applySpAdjusts_of_wf`, `epilogue_restores_sp`,
       `carve_allocas_from_frame`, `reclaim_allocas_to_frame`, `checkSpillDemote`, `retSlotRes`);
     - Stress #3 (`x86DivModSyscallFn`): forward-acyclic Cert 1 total-correctness soundness in both
       `.erased` and `.traced` modes;
  4. Negative fail-closed CT test (`x86Cert1_traced_rejects_varTime_addsd`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.L1
open _root_.X86 (baseDispAddr)
open scoped X86.SepNotation

local instance (priority := high) : DecidableEq X86Loc := x86LocDecEq
local instance (priority := high) : DecidableEq x86V4Arch.Loc := x86LocDecEq

/-! ## 1. Computable Cert 1 Data (`x86CheckData`) & `mkX86Cert1Checker` -/

/-- Cross-module kernel-reducible `Nodup` check for `X86Loc` lists via `x86LocIdx`. -/
@[expose] def x86LocsNodup : List X86Loc → Bool
  | [] => true
  | l :: rest => !rest.any (fun x => x86LocIdx x == x86LocIdx l) && x86LocsNodup rest

theorem x86LocsNodup_sound : ∀ ls : List X86Loc, x86LocsNodup ls = true → ls.Nodup
  | [], _ => .nil
  | l :: rest, h => by
      simp only [x86LocsNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at h
      refine List.nodup_cons.mpr ⟨fun hmem => h.1 l hmem rfl, x86LocsNodup_sound rest h.2⟩

/-- Fail-closed op leakage admissibility under `lm`: in `.traced` mode, any `Op.isaRaw` whose
    `x86RawTable` timing is `.varTime` (or unregistered) is rejected. -/
@[expose] def x86OpLeakOk (lm : LeakModel) : Op → Bool
  | .isaRaw r _ =>
      match lm with
      | .erased => true
      | .traced =>
          match rawTiming? x86RawTable r with
          | some .varTime => false
          | some _ => true
          | none => false
  | _ => true

/-- Per-block Cert 1 structural & CT check: aligned static PC skeleton, non-empty decoded
    instructions, and every op admissible under `x86OpLeakOk lm`. -/
@[expose] def x86CheckBlockCore (lm : LeakModel) (mb : MachBlock X86.Instr)
    (blk : V4Block) : Bool :=
  (mb.staticPcs.length == mb.insns.length) && !mb.insns.isEmpty && blk.ops.all (x86OpLeakOk lm)

/-- Entry Cert 1 check verifying `x86CallConvTable.lookup`, entry/block-count alignment,
    `x86LocsNodup` across arg/ret/preserved locations, and `x86FnWf`. -/
@[expose] def x86CheckEntry (mcfg : MachCFG X86.Instr) (fn : V4Fn) : Bool :=
  match x86CallConvTable.lookup fn.cc with
  | none => false
  | some cc =>
      (mcfg.entry == fn.entry) && (mcfg.blocks.length == fn.blocks.length) &&
      x86LocsNodup cc.argLocs && x86LocsNodup cc.retLocs && x86LocsNodup cc.preservedLocs &&
      x86FnWf fn

/-- Pure computable Cert 1 checker data for `x86L0Machine` (zero `SepProp`/`ctx` dependencies so
    `checkL0L1` and `checkL0L1Slice` reduce cleanly via `decide +kernel`). -/
@[expose] def x86CheckData (lm : LeakModel) : L1CheckData X86.Instr where
  checkEntry := x86CheckEntry
  checkBlock := fun _ _ _ mb blk => x86CheckBlockCore lm mb blk

/-- Per-block entry location map for the x86-64 Cert 1 checker: entry block uses `cc.argLocs`
    directly; auxiliary blocks map block parameters onto System V AMD64 parameter registers. -/
@[expose] def x86EntryLocs (_mcfg : MachCFG X86.Instr) (fn : V4Fn) (blkId : BlockId) :
    LocMap X86Loc :=
  letI : DecidableEq X86Loc := x86LocDecEq
  if blkId == fn.entry then
    match x86CallConvTable.lookup fn.cc with
    | some cc => LocMap.ofParams cc.argLocs
    | none => []
  else
    match fn.blocks[blkId]? with
    | some blk =>
        match blk.params.length with
        | 1 => LocMap.ofParams [.gpr .rax]
        | 2 => LocMap.ofParams [.gpr .rdi, .gpr .rsi]
        | 3 => LocMap.ofParams [.gpr .rdi, .gpr .rsi, .gpr .rcx]
        | 4 => LocMap.ofParams [.gpr .rdi, .gpr .rsi, .gpr .rcx, .gpr .rax]
        | 5 => LocMap.ofParams [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .rbx]
        | 6 => LocMap.ofParams [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9]
        | _ => []
    | none => []

/-- Per-block callee-saved tracking map for the x86-64 Cert 1 checker. -/
@[expose] def x86BlkSaved (_mcfg : MachCFG X86.Instr) (fn : V4Fn) (_blkId : BlockId) :
    PreservedMap X86Loc :=
  letI : DecidableEq X86Loc := x86LocDecEq
  match x86CallConvTable.lookup fn.cc with
  | some cc => PreservedMap.allInReg (.gpr .rsp) cc
  | none => []

/-- Per-block simulation witness hypothesis shared by `mkX86Cert1Checker` callers. -/
abbrev X86BlockSimHyp (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp) : Prop :=
  ∀ (mcfg : MachCFG X86.Instr) (fn : V4Fn) (cc : CallConv X86Loc)
    (blkId : BlockId) (mb : MachBlock X86.Instr) (blk : V4Block),
    x86CallConvTable.lookup fn.cc = some cc →
    x86CheckBlockCore lm mb blk = true →
    BlockSimOk (x86L0Machine cfg) lm ctx cc mcfg (x86EntryLocs mcfg fn) (fun _ => 0)
      (x86BlkSaved mcfg fn) (fun _ => .inReg) blkId mb blk

/-- Construct a concrete decidable `L1BlockChecker` tying `x86CheckData lm` to `x86L0Machine cfg`,
    enabling single-file `l0ToL1_sound_of_check_acyclic` and sharded `l0ToL1_sound_of_blocks_fuel`. -/
@[expose] def mkX86Cert1Checker (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    L1BlockChecker X86.SepProp x86V4Arch X86.Instr (x86L0Machine cfg) lm ctx where
  data := x86CheckData lm
  ccTable := x86CallConvTable
  entryLocs := x86EntryLocs
  blkSpOff := fun _ _ _ => 0
  blkSaved := x86BlkSaved
  blkRetState := fun _ _ _ => .inReg
  checkEntry_sound := by
    intro mcfg fn h
    simp only [x86CheckData, x86CheckEntry] at h
    cases hcc : x86CallConvTable.lookup fn.cc with
    | none => rw [hcc] at h; cases h
    | some cc =>
        rw [hcc] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨cc, rfl, h.1.1.1.1.1, ?_, rfl, ?_, rfl,
          x86LocsNodup_sound cc.argLocs h.1.1.1.2, h.1.1.1.1.2⟩
        · simp only [x86EntryLocs, beq_self_eq_true, ↓reduceIte, hcc]; rfl
        · simp only [x86BlkSaved, hcc]; rfl
  checkBlock_sound := hBlockSim

/-- Whole-function forward-acyclic `L0 → L1` entailment on `x86L0Machine`. -/
abbrev X86AcyclicSound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (fn : V4Fn) (cc : CallConv X86Loc) (entryPc : BitVec 64) : Prop :=
  ∀ (envCtx : X86EnvCtx) (v4Cfg : X86CallCfg) (fs : FrameState X86Loc)
    (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (entryArgs : List Val) (tr0 : List X86.Effect) (s0 : X86.State),
    (l1Ctx (x86L0Machine cfg) lm ctx ∗
      L1EntryRel (x86L0Machine cfg) lm v4Cfg cc fs entryArgs tr0 s0 ∗
      wpFn x86V4Arch lm envCtx v4Cfg fn fs.ab post tailPost onExit entryArgs) ⊢
    (x86L0Machine cfg).wpAtEff onExit entryPc
      (L1ExitRel (x86L0Machine cfg) lm v4Cfg cc fs post tailPost)

/-- Whole-function fuel-indexed `L0 → L1` (or `L0 → L1 → L2`) entailment on `x86L0Machine`. -/
abbrev X86FuelSound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (mcfg : MachCFG X86.Instr) (fnL1 fnSpec : V4Fn) (cc : CallConv X86Loc)
    (entryPc : BitVec 64) : Prop :=
  ∀ (envCtx : X86EnvCtx) (v4Cfg : X86CallCfg) (fs : FrameState X86Loc)
    (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (entryArgs : List Val) (tr0 : List X86.Effect) (s0 : X86.State),
    (l1Ctx (x86L0Machine cfg) lm ctx ∗
      L1EntryRel (x86L0Machine cfg) lm v4Cfg cc fs entryArgs tr0 s0 ∗
      wpFn x86V4Arch lm envCtx v4Cfg fnSpec fs.ab post tailPost onExit entryArgs) ⊢
    (x86L0Machine cfg).wpAtEff onExit entryPc
      (L1FuelPost (x86L0Machine cfg) lm v4Cfg cc mcfg fs
        (x86EntryLocs mcfg fnL1) (fun _ => 0) (x86BlkSaved mcfg fnL1) (fun _ => .inReg)
        post tailPost)

/-- Shared 2-slice sharded Cert 1 composition helper (`checkL0L1Slice` + `ListForall2.append_zipIdx`
    → `l0ToL1_sound_of_blocks_fuel`) on `x86L0Machine`. -/
theorem x86Sharded2_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx)
    (mcfg : MachCFG X86.Instr) (fn : V4Fn) (cc : CallConv X86Loc) (entryMb : MachBlock X86.Instr)
    (n0 n1 : Nat)
    (hEntry : (x86CheckData lm).checkEntry mcfg fn = true)
    (hS0 : checkL0L1Slice (x86CheckData lm) mcfg fn 0 n0 = true)
    (hS1 : checkL0L1Slice (x86CheckData lm) mcfg fn n0 n1 = true)
    (hSplitM : (mcfg.blocks.drop 0).take n0 ++ (mcfg.blocks.drop n0).take n1 = mcfg.blocks)
    (hSplitF : (fn.blocks.drop 0).take n0 ++ (fn.blocks.drop n0).take n1 = fn.blocks)
    (hLen0 : ((mcfg.blocks.drop 0).take n0).length = n0)
    (hcc : x86CallConvTable.lookup fn.cc = some cc)
    (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    X86FuelSound cfg lm ctx mcfg fn fn cc entryMb.addr := by
  intro envCtx v4Cfg fs post tailPost onExit entryArgs tr0 s0
  have hComb := ListForall2.append_zipIdx n0
    (l0L1Slice_ok (x86CheckData lm) mcfg fn 0 n0 hS0)
    (l0L1Slice_ok (x86CheckData lm) mcfg fn n0 n1 hS1) (by simpa using hLen0)
  rw [hSplitM, hSplitF] at hComb
  exact l0ToL1_sound_of_blocks_fuel (mkX86Cert1Checker cfg lm ctx hBlockSim) mcfg fn hEntry hComb
    cc hcc envCtx v4Cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb 0

/-! ## 2. Concrete Decoded `MachCFG X86.Instr` & Cert 1 Soundness for All 8 Adversarial Shapes -/

/-- Build a `MachBlock X86.Instr` from a base PC and `(byteOffset, X86.Instr)` entries. -/
@[expose] def mkX86MachBlock (base : BitVec 64) (entries : List (Nat × X86.Instr)) :
    MachBlock X86.Instr where
  addr := match entries with | (off, _) :: _ => base + BitVec.ofNat 64 off | [] => base
  insns := entries.map Prod.snd
  staticPcs := entries.map (fun p => base + BitVec.ofNat 64 p.1)

/-- Shape 1 (`add [rdi], eax; ret`) from `decode_x86AddMem32`. -/
@[expose] def x86Shape1MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x401000#64
      [(0x00, .alu .add .D32 (.mem { base := some .rdi, disp := 0#64 }) (.reg .rax)),
       (0x02, .ret 0#16)]] }

/-- Shape 2 (`mov al, bl; ret`) from `decode_x86MovAlBl`. -/
@[expose] def x86Shape2MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x402000#64
      [(0x00, .mov .B8 (.reg8 .al) (.reg8 .bl)), (0x02, .ret 0#16)]] }

/-- Shape 3 (`inc rax; imul rax, rbx; bsf rax, rbx; shl rax, cl; ret`) from `FreezeCheck`. -/
@[expose] def x86Shape3MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x403000#64
      [(0x00, .unary .inc .Q64 (.reg .rax)), (0x03, .imul2 .Q64 .rax (.reg .rbx)),
       (0x07, .bsf .Q64 .rax (.reg .rbx)), (0x0B, .shift .shl .Q64 (.reg .rax) .cl),
       (0x0E, .ret 0#16)]] }

/-- Shape 4 (`rep movsq` 3-block cyclic CFG) from `decode_x86RepMovsq`. -/
@[expose] def x86Shape4MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks :=
      [ mkX86MachBlock 0x404000#64 [(0x00, .test .Q64 (.reg .rcx) (.reg .rcx)), (0x03, .jccRel .e 0x03#64)],
        mkX86MachBlock 0x404000#64 [(0x05, .movs .Q64 .rep)],
        mkX86MachBlock 0x404000#64 [(0x08, .ret 0#16)] ] }

/-- Shape 5 (`push rbx; call +0x10; pop rbx; ret`) from `FreezeCheck`. -/
@[expose] def x86Shape5MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x405000#64
      [(0x00, .push .Q64 (.reg .rbx)), (0x01, .callRel 0x10#64),
       (0x06, .pop .Q64 (.reg .rbx)), (0x07, .ret 0#16)]] }

/-- Shape 6 (`div rcx; ret`) from `decode_x86DivRcx`. -/
@[expose] def x86Shape6MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x406000#64
      [(0x00, .mulDiv .div .Q64 (.reg .rcx)), (0x03, .ret 0#16)]] }

/-- Shape 7 (`movaps xmm0, [rdi]; ret`) from `decode_x86Movaps`. -/
@[expose] def x86Shape7MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x407000#64
      [(0x00, .sseMove128 .movaps (.xmm .xmm0) (.mem { base := some .rdi, disp := 0#64 })),
       (0x03, .ret 0#16)]] }

/-- Shape 8 (`syscall; ret`) from `decode_x86Syscall`. -/
@[expose] def x86Shape8MachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x408000#64
      [(0x00, .syscall), (0x02, .ret 0#16)]] }

/-- Single-file Cert 1 `decide +kernel` certificates + forward-acyclicity checks across all 7
    acyclic adversarial x86-64 shapes (1, 2, 3, 5, 6, 7, 8) in BOTH `.erased` and `.traced`. -/
theorem x86Shapes_acyclic_cert1_ok (lm : LeakModel) :
    (checkL0L1 (x86CheckData lm) x86Shape1MachCfg x86_shape1_addMem32 = true ∧
      fnIsForwardAcyclic x86_shape1_addMem32 = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape2MachCfg x86_shape2_movAlBl_lo = true ∧
      fnIsForwardAcyclic x86_shape2_movAlBl_lo = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape3MachCfg x86_shape3_flagTriState = true ∧
      fnIsForwardAcyclic x86_shape3_flagTriState = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape5MachCfg x86_shape5_implicitStackCall = true ∧
      fnIsForwardAcyclic x86_shape5_implicitStackCall = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape6MachCfg x86_shape6_div128By64 = true ∧
      fnIsForwardAcyclic x86_shape6_div128By64 = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape7MachCfg x86_shape7_alignedSseLoad128 = true ∧
      fnIsForwardAcyclic x86_shape7_alignedSseLoad128 = true) ∧
    (checkL0L1 (x86CheckData lm) x86Shape8MachCfg x86_shape8_syscallKillRcxR11 = true ∧
      fnIsForwardAcyclic x86_shape8_syscallKillRcxR11 = true) := by
  cases lm
  · exact ⟨⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩⟩
  · exact ⟨⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩, ⟨by decide +kernel, by decide⟩,
      ⟨by decide +kernel, by decide⟩⟩

/-- Shared single-file forward-acyclic Cert 1 soundness wrapper on `x86L0Machine`. -/
theorem x86Acyclic_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx)
    (mcfg : MachCFG X86.Instr) (fn : V4Fn) (cc : CallConv X86Loc) (entryMb : MachBlock X86.Instr)
    (hAcyc : fnIsForwardAcyclic fn = true) (hChk : checkL0L1 (x86CheckData lm) mcfg fn = true)
    (hcc : x86CallConvTable.lookup fn.cc = some cc) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    X86AcyclicSound cfg lm ctx fn cc entryMb.addr :=
  fun envCtx v4Cfg fs post tailPost onExit entryArgs tr0 s0 =>
    l0ToL1_sound_of_check_acyclic (mkX86Cert1Checker cfg lm ctx hBlockSim)
      mcfg fn hAcyc hChk cc hcc envCtx v4Cfg fs post tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

theorem x86_shape1_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape1_addMem32 (x86CallConvs[ccRmwFlags]'(by decide)) 0x401000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape1MachCfg x86_shape1_addMem32 _ _
    (x86Shapes_acyclic_cert1_ok lm).1.2 (x86Shapes_acyclic_cert1_ok lm).1.1 rfl rfl

theorem x86_shape2_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape2_movAlBl_lo (x86CallConvs[ccSysv2]'(by decide)) 0x402000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape2MachCfg x86_shape2_movAlBl_lo _ _
    (x86Shapes_acyclic_cert1_ok lm).2.1.2 (x86Shapes_acyclic_cert1_ok lm).2.1.1 rfl rfl

theorem x86_shape3_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape3_flagTriState (x86CallConvs[ccFlagTriState]'(by decide)) 0x403000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape3MachCfg x86_shape3_flagTriState _ _
    (x86Shapes_acyclic_cert1_ok lm).2.2.1.2 (x86Shapes_acyclic_cert1_ok lm).2.2.1.1 rfl rfl

theorem x86_shape5_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape5_implicitStackCall (x86CallConvs[ccSysv2]'(by decide)) 0x405000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape5MachCfg x86_shape5_implicitStackCall _ _
    (x86Shapes_acyclic_cert1_ok lm).2.2.2.1.2 (x86Shapes_acyclic_cert1_ok lm).2.2.2.1.1 rfl rfl

theorem x86_shape6_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape6_div128By64 (x86CallConvs[ccDiv128]'(by decide)) 0x406000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape6MachCfg x86_shape6_div128By64 _ _
    (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.1.2 (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.1.1 rfl rfl

theorem x86_shape7_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape7_alignedSseLoad128 (x86CallConvs[ccSysvVec1]'(by decide)) 0x407000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape7MachCfg x86_shape7_alignedSseLoad128 _ _
    (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.2.1.2 (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.2.1.1 rfl rfl

theorem x86_shape8_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel) (ctx : X86.SepProp)
    (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86_shape8_syscallKillRcxR11 (x86CallConvs[ccSysv6]'(by decide)) 0x408000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86Shape8MachCfg x86_shape8_syscallKillRcxR11 _ _
    (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.2.2.2 (x86Shapes_acyclic_cert1_ok lm).2.2.2.2.2.2.1 rfl rfl

/-- Cyclic Shape 4 (`x86_shape4_repMovsq`): sharded 2-slice Cert 1 (`[0]` + `[1, 2]`) composed via
    `ListForall2.append_zipIdx 1` and `l0ToL1_sound_of_blocks_fuel` across `.erased` and `.traced`. -/
theorem x86_shape4_repMovsq_sharded_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86FuelSound cfg lm ctx x86Shape4MachCfg x86_shape4_repMovsq x86_shape4_repMovsq
      (x86CallConvs[ccRepMovsq]'(by decide)) 0x404000#64 :=
  x86Sharded2_cert1_sound cfg lm ctx hBlockSim x86Shape4MachCfg x86_shape4_repMovsq _ _ 1 2
    (by cases lm <;> decide +kernel) (by cases lm <;> decide +kernel)
    (by cases lm <;> decide +kernel) rfl rfl rfl rfl rfl

/-! ## 3. Gate 1 Stress #1 (`x86CtUpperLoopL1` → `x86CtUpperLoopL2`, 4 Blocks, Cyclic) -/

/-- Build a `MachBlock X86.Instr` directly from a slice of a `(offset, instr, byteLen)` table. -/
@[expose] def mkX86MachBlockFromSpec (base : BitVec 64)
    (entries : List (Nat × X86.Instr × Nat)) : MachBlock X86.Instr :=
  mkX86MachBlock base (entries.map fun e => (e.1, e.2.1))

/-- Real 4-block decoded `MachCFG X86.Instr` for `x86_ct_upper_loop` directly slicing all 15
    decoded instructions of `x86CtUpperLoopSpec` (`0x00..0x26`):
    B0 (`0x00`, 1 insn), B1 (`0x02..0x05`, 2 insns), B2 (`0x07..0x24`, 11 insns), B3 (`0x26`, 1 insn). -/
@[expose] def x86CtUpperLoopMachCfg : MachCFG X86.Instr :=
  { entry := 0
    blocks :=
      [ mkX86MachBlockFromSpec 0x410000#64 (x86CtUpperLoopSpec.take 1),
        mkX86MachBlockFromSpec 0x410000#64 ((x86CtUpperLoopSpec.drop 1).take 2),
        mkX86MachBlockFromSpec 0x410000#64 ((x86CtUpperLoopSpec.drop 3).take 11),
        mkX86MachBlockFromSpec 0x410000#64 (x86CtUpperLoopSpec.drop 14) ] }

/-- Flattening `x86CtUpperLoopMachCfg.blocks` recovers the exact 15 decoded instructions of
    `x86CtUpperLoopInstrs` (verified byte-for-byte by `decode_x86CtUpperLoop_all`). -/
theorem x86CtUpperLoopMachCfg_insns_eq :
    x86CtUpperLoopMachCfg.blocks.flatMap (·.insns) = x86CtUpperLoopInstrs := rfl

/-- Stress #1 sharded 2-slice Cert 1 (`[0, 1]` + `[2, 3]`) → `l0ToL1_sound_of_blocks_fuel`
    across BOTH `LeakModel.erased` and `LeakModel.traced`. -/
theorem x86CtUpperLoop_sharded_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86FuelSound cfg lm ctx x86CtUpperLoopMachCfg x86CtUpperLoopL1 x86CtUpperLoopL1
      (x86CallConvs[ccSysv2]'(by decide)) 0x410000#64 :=
  x86Sharded2_cert1_sound cfg lm ctx hBlockSim x86CtUpperLoopMachCfg x86CtUpperLoopL1 _ _ 2 2
    (by cases lm <;> decide +kernel) (by cases lm <;> decide +kernel)
    (by cases lm <;> decide +kernel) rfl rfl rfl rfl rfl

/-- **Stress #1 End-to-End `L0 → L1 → L2` Composition**: chains sharded Cert 1
    (`x86CtUpperLoop_sharded_cert1_sound`) with Cert 2 (`x86CtUpperLoop_l2_refines lm`) into
    canonicalized `x86CtUpperLoopL2` across BOTH `LeakModel.erased` and `LeakModel.traced`. -/
theorem x86CtUpperLoop_endToEnd_l0_l1_l2 (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86FuelSound cfg lm ctx x86CtUpperLoopMachCfg x86CtUpperLoopL1 x86CtUpperLoopL2
      (x86CallConvs[ccSysv2]'(by decide)) 0x410000#64 := by
  intro envCtx v4Cfg fs post tailPost onExit entryArgs tr0 s0
  have hRef := x86CtUpperLoop_l2_refines lm envCtx v4Cfg fs.ab post tailPost onExit entryArgs
  have hPersEmp : x86V4Arch.logic.pers X86.emp = X86.emp :=
    x86V4Arch.logic.pers_eq_self X86.emp X86.sepPersistent_emp
  have hL2ToL1 :
      wpFn x86V4Arch lm envCtx v4Cfg x86CtUpperLoopL2 fs.ab post tailPost onExit entryArgs ⊢
      wpFn x86V4Arch lm envCtx v4Cfg x86CtUpperLoopL1 fs.ab post tailPost onExit entryArgs := by
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm) ?_
    rw [← hPersEmp]
    exact hRef
  exact X86.Entails.trans
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hL2ToL1))
    (x86CtUpperLoop_sharded_cert1_sound cfg lm ctx hBlockSim envCtx v4Cfg fs post tailPost
      onExit entryArgs tr0 s0)

/-! ## 4. Gate 1 Stress #2 (`x86MemRmwRepMemcpyFn`, 3 Blocks, Cyclic + Multi-SP Prologue) -/

/-- Real 3-block decoded `MachCFG X86.Instr` for `x86_mem_rmw_rep_memcpy` covering all 13 decoded
    instructions at `0x00..0x28` (`decode_x86MemRmwRepMemcpy_all`):
    B0 (`0x00..0x15`, 7 insns), B1 (`0x19`, `rep movsq`), B2 (`0x1C..0x28`, 5 insns). -/
@[expose] def x86MemRmwRepMachCfg : MachCFG X86.Instr :=
  { entry := 0
    blocks :=
      [ mkX86MachBlock 0x420000#64
          [ (0x00, .push .Q64 (.reg .rbx)), (0x01, .alu .sub .Q64 (.reg .rsp) (.imm 16#64)),
            (0x05, .sseMove128 .movdqa (.xmm .xmm0) (.mem (baseDispAddr .rsi 0#64))),
            (0x09, .sseBitwise .pxor .xmm0 (.xmm .xmm1)),
            (0x0D, .sseMove128 .movdqa (.mem (baseDispAddr .rdi 0#64)) (.xmm .xmm0)),
            (0x11, .alu .add .Q64 (.reg .rsi) (.imm 16#64)),
            (0x15, .alu .add .Q64 (.reg .rdi) (.imm 16#64)) ],
        mkX86MachBlock 0x420000#64 [(0x19, .movs .Q64 .rep)],
        mkX86MachBlock 0x420000#64
          [ (0x1C, .mov .D32 (.reg .rax) (.imm 16#64)),
            (0x21, .alu .add .D32 (.mem (baseDispAddr .rdx 0#64)) (.reg .rax)),
            (0x23, .alu .add .Q64 (.reg .rsp) (.imm 16#64)),
            (0x27, .pop .Q64 (.reg .rbx)), (0x28, .ret 0#16) ] ] }

theorem x86MemRmwRepMachCfg_insnCount :
    (x86MemRmwRepMachCfg.blocks.flatMap (·.insns)).length = 13 := rfl

/-- Stress #2 sharded 2-slice Cert 1 (`[0]` + `[1, 2]`) → `l0ToL1_sound_of_blocks_fuel`
    across BOTH `LeakModel.erased` and `LeakModel.traced`. -/
theorem x86MemRmwRep_sharded_cert1_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86FuelSound cfg lm ctx x86MemRmwRepMachCfg x86MemRmwRepMemcpyFn x86MemRmwRepMemcpyFn
      (x86CallConvs[ccSysv6]'(by decide)) 0x420000#64 :=
  x86Sharded2_cert1_sound cfg lm ctx hBlockSim x86MemRmwRepMachCfg x86MemRmwRepMemcpyFn _ _ 1 2
    (by cases lm <;> decide +kernel) (by cases lm <;> decide +kernel)
    (by cases lm <;> decide +kernel) rfl rfl rfl rfl rfl

/-- Multi-SP prologue well-formedness for `x86MemRmwRepPrologue` (`push rbx` `-8` + `sub rsp, 16` `-16`). -/
theorem x86MemRmwRepPrologue_wf : prologueShapeWf x86MemRmwRepPrologue = true := by decide

/-- Multi-SP prologue (`applySpAdjusts_of_wf`) settles `rsp` at `sp0 - 24#64`, and the epilogue
    (`epilogue_restores_sp`) restores `sp0`. -/
theorem x86MemRmwRepPrologue_sp_and_epilogue (sp0 : BitVec 64) :
    applySpAdjusts sp0 x86MemRmwRepPrologue.spAdjusts = sp0 - 24#64 ∧
    applySpAdjusts sp0 x86MemRmwRepPrologue.spAdjusts + 24#64 = sp0 :=
  ⟨applySpAdjusts_of_wf sp0 x86MemRmwRepPrologue x86MemRmwRepPrologue_wf,
   epilogue_restores_sp sp0 x86MemRmwRepPrologue x86MemRmwRepPrologue_wf⟩

/-- Carve `x86MemRmwRepMemcpyFn.allocas` (`[{ size := 24, align := 8 }]`, 24B) from the 24B stack
    frame and reclaim it back to `ptsToUninit frameBase 24` over `x86IpmLogic`. -/
theorem x86MemRmwRepPrologue_carve_and_reclaim (frameBase : BitVec 64) :
    let ab := packedAllocaBase frameBase x86MemRmwRepMemcpyFn.allocas
    X86.ptsToUninit frameBase 24 =
      (allocasUninit x86IpmLogic ab x86MemRmwRepMemcpyFn.allocas 0 ∗
        X86.ptsToUninit (frameBase + BitVec.ofNat 64 24) 0) ∧
    (allocasUninit x86IpmLogic ab x86MemRmwRepMemcpyFn.allocas 0 ∗
      X86.ptsToUninit (frameBase + BitVec.ofNat 64 24) 0) ⊢
      X86.ptsToUninit frameBase 24 :=
  ⟨carve_allocas_from_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase x86MemRmwRepMemcpyFn.allocas) x86MemRmwRepMemcpyFn.allocas
      24 0 rfl (by decide) (packedAllocaBase_layout frameBase _),
   reclaim_allocas_to_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase x86MemRmwRepMemcpyFn.allocas) x86MemRmwRepMemcpyFn.allocas
      24 0 rfl (by decide) (packedAllocaBase_layout frameBase _)⟩

/-- Alternative split of the 24B frame into a 16B local `alloca` slot plus 8B callee-saved `rbx`
    spill slack (`carve_allocas_from_frame` + `reclaim_allocas_to_frame`). -/
theorem x86MemRmwRepPrologue_carve_local16_spill8 (frameBase : BitVec 64) :
    let locals : List AllocaSlot := [{ size := 16, align := 16 }]
    let ab := packedAllocaBase frameBase locals
    X86.ptsToUninit frameBase 24 =
      (allocasUninit x86IpmLogic ab locals 0 ∗ X86.ptsToUninit (frameBase + BitVec.ofNat 64 16) 8) ∧
    (allocasUninit x86IpmLogic ab locals 0 ∗ X86.ptsToUninit (frameBase + BitVec.ofNat 64 16) 8) ⊢
      X86.ptsToUninit frameBase 24 :=
  ⟨carve_allocas_from_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase [{ size := 16, align := 16 }]) [{ size := 16, align := 16 }]
      24 8 rfl (by decide) (packedAllocaBase_layout frameBase _),
   reclaim_allocas_to_frame x86IpmLogic frameBase
      (packedAllocaBase frameBase [{ size := 16, align := 16 }]) [{ size := 16, align := 16 }]
      24 8 rfl (by decide) (packedAllocaBase_layout frameBase _)⟩

/-- Spill demotion for `x86MemRmwRepMemcpyFn`'s `.allocaAddr 0 16` (`[rsp + 16]` at settled
    `spOffset = -24` equals `entrySp - 8` = `rbx` save slot) and CISC implicit return slot. -/
@[expose] def x86MemRmwRepFrameSlot : SpillSlotDesc where
  slot := 0
  offsetFromEntrySp := -24
  size := 24

theorem x86MemRmwRepPrologue_spillDemote_rbx (cfg : X86.RunCfg) (envCtx : X86EnvCtx)
    (v4Cfg : X86CallCfg) (fs : FrameState X86Loc) (s : X86.State)
    (hOff : fs.spOffset = -24) (hSp : s.readReg64 .rsp = fs.currentSp)
    (hAb : fs.ab 0 = fs.entrySp + intToBv64 (-24)) :
    evalCorePureOp envCtx.symAddr fs.ab v4Cfg.tlsBase (.allocaAddr 0 16) [] =
      .int .w64 (s.readReg64 .rsp + intToBv64 16) :=
  evalCorePureOp_allocaAddr_eq_sp_disp (x86L0Machine cfg) envCtx v4Cfg fs s
    x86MemRmwRepFrameSlot 16 16 .w64 hSp hAb (by rw [hOff]; decide)

theorem x86Sysv6_retSlotRes (entrySp retAddr : BitVec 64) :
    retSlotRes x86IpmLogic (x86CallConvs[ccSysv6]'(by decide)) entrySp retAddr =
      X86.ptsTo entrySp .full (Val.encodeLE .w64 (.int .w64 retAddr)) :=
  retSlotRes_implicitStack x86IpmLogic (x86CallConvs[ccSysv6]'(by decide)) entrySp retAddr .full rfl

/-! ## 5. Gate 1 Stress #3 (`x86DivModSyscallFn`, 3 Blocks, Forward-Acyclic) -/

/-- Real 3-block decoded `MachCFG X86.Instr` for `x86_div_mod_and_syscall_write` covering all 9
    decoded instructions at `0x00..0x13` (`decode_x86DivModSyscall_all`):
    B0 (`0x00..0x03`, 2 insns), B1 (`0x05..0x10`, 5 insns), B2 (`0x11..0x13`, 2 insns). -/
@[expose] def x86DivModSyscallMachCfg : MachCFG X86.Instr :=
  { entry := 0
    blocks :=
      [ mkX86MachBlock 0x430000#64
          [(0x00, .test .Q64 (.reg .rcx) (.reg .rcx)), (0x03, .jccRel .e 0x0C#64)],
        mkX86MachBlock 0x430000#64
          [ (0x05, .mulDiv .div .Q64 (.reg .rcx)), (0x08, .unary .inc .Q64 (.reg .rax)),
            (0x0B, .shift .shl .Q64 (.reg .rax) .cl), (0x0E, .syscall), (0x10, .ret 0#16) ],
        mkX86MachBlock 0x430000#64
          [(0x11, .alu .xor .D32 (.reg .rax) (.reg .rax)), (0x13, .ret 0#16)] ] }

theorem x86DivModSyscallMachCfg_insnCount :
    (x86DivModSyscallMachCfg.blocks.flatMap (·.insns)).length = 9 := rfl

theorem x86DivModSyscall_acyclic : fnIsForwardAcyclic x86DivModSyscallFn = true := by decide

theorem x86DivModSyscall_cert1_ok (lm : LeakModel) :
    checkL0L1 (x86CheckData lm) x86DivModSyscallMachCfg x86DivModSyscallFn = true := by
  cases lm <;> decide +kernel

/-- Stress #3 forward-acyclic Cert 1 total-correctness soundness (`l0ToL1_sound_of_check_acyclic`)
    across BOTH `LeakModel.erased` and `LeakModel.traced`. -/
theorem x86DivModSyscall_cert1_acyclic_sound (cfg : X86.RunCfg) (lm : LeakModel)
    (ctx : X86.SepProp) (hBlockSim : X86BlockSimHyp cfg lm ctx) :
    X86AcyclicSound cfg lm ctx x86DivModSyscallFn (x86CallConvs[ccSysv6]'(by decide)) 0x430000#64 :=
  x86Acyclic_cert1_sound cfg lm ctx hBlockSim x86DivModSyscallMachCfg x86DivModSyscallFn
    (x86CallConvs[ccSysv6]'(by decide)) (x86DivModSyscallMachCfg.blocks[0]'(by decide))
    x86DivModSyscall_acyclic (x86DivModSyscall_cert1_ok lm) rfl rfl

/-! ## 6. Negative Fail-Closed CT Test (`addsd` `.varTime` Rejected in `.traced`) -/

/-- 1-block function containing a `.varTime` `rawAddsd` island (`addsd xmm0, xmm1`). -/
@[expose] def x86AddsdVarTimeFn : V4Fn where
  cc := ccSysvVec1
  entry := 0
  blocks := [{ params := [.int .w64], ops := [.undef .v128, .isaRaw rawAddsd [0, 0]], term := .ret [0] }]

/-- Decoded `MachCFG X86.Instr` for `addsd xmm0, xmm1; ret` (`decode_x86Addsd`). -/
@[expose] def x86AddsdVarTimeMachCfg : MachCFG X86.Instr :=
  { entry := 0, blocks := [mkX86MachBlock 0x440000#64
      [(0x00, .sseFpBin .add .f64 .xmm0 (.xmm .xmm1)), (0x04, .ret 0#16)]] }

/-- Fail-closed Cert 1 CT test: `checkL0L1 (x86CheckData .traced)` returns `false` on a block
    containing `rawAddsd` (`.varTime`), whereas `checkL0L1 (x86CheckData .erased)` returns `true`. -/
theorem x86Cert1_traced_rejects_varTime_addsd :
    checkL0L1 (x86CheckData .erased) x86AddsdVarTimeMachCfg x86AddsdVarTimeFn = true ∧
    checkL0L1 (x86CheckData .traced) x86AddsdVarTimeMachCfg x86AddsdVarTimeFn = false := by
  decide +kernel

end ProofLib.X86.V4
