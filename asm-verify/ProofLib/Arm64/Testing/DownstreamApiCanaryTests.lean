/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import Arm64.Trusted.ISA.State
public import Specs.Dsl.Core
public import Specs.Dsl.Ct
public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import ProofLib.Arm64.Effects.Hoare
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64AtomCps
public import ProofLib.Arm64.VDec.Lift.FnCert
import ProofLib.Arm64

/-!
# Downstream API Contract Canary Suite

Fast, CI-gated canary module exercising the core downstream proof contracts across:
1. Bounded and OOM `elfPartialRunsTo_of_loadState_*[_oom]_partialStopMon` wrappers and
   `ExecAt`/`Reaches.stop_diverge_loop_*_mt` (zero `hmon` / `hmon_oom` obligations).
2. `ReachesEff.ground_adequacy_stepReachesTrace` + `GroundHoldsAt.with_zvaGranuleOwn` /
   `with_cacheLineOwn` / `_with_hw` composing end-to-end with hardware-granule-parameterized
   constant-time subroutine contracts.
3. V4 `checkArm64Atom` and `checkCpsAtom` with parametric free `fn : V4Fn` (no manual `hNoStxr`),
   V4 `STXR`-bearing LL/SC atom certificates (`checkArm64AtomLlsc` + static monitor lifting), and
   V2 `liftFnBlockFast` cross-block `LDXR → branch → STXR` with `exclMon` entry hints.
4. `Specs.Dsl.Ct.CallEnv` construction, `Specs.Dsl.AapcsEntry` projections (including
   `pendingMovprfx`), and `CpuState` basic state/memory/hardware helpers.
-/

set_option autoImplicit false

namespace AtomSep.Testing.DownstreamApiCanary

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open VDec.Lift VDec.IR AsmCore

/-! ## 1. Bounded & OOM `partialStopMon` + `stop_diverge_loop_*_mt` (Zero `hmon`/`hmon_oom`) -/

public theorem canary_bounded_execAt_partialStopMon
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_execAt_partialStopMon_at g
    hparse hbrk hvalid hexec

public theorem canary_bounded_reaches_partialStopMon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_partialStopMon
    hparse hbrk hvalid hrun

public theorem canary_oom_execAt_partialStopMon
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at g
    hparse hbrk hvalid hexec

public theorem canary_oom_reaches_partialStopMon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon
    hparse hbrk hvalid hrun

public theorem canary_stop_diverge_loop_regs_mt
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {P_entry : SepProp} [SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {rb : MachineRegs} (post : BitVec 64 → SepProp)
    (hobs : P_entry ⊢ regsOwn rb)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb →
      (∀ mu mon, IsSingleThreadMonOf mu u mon →
        ∀ msf, MtSteps Program.pureMem mu msf → msf.procStatus = .Running) →
      onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  Reaches.stop_diverge_loop_regs_mt post hobs hEntry hMid hBack hne hstop

public theorem canary_stop_diverge_loop_here_mt
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {P_entry : SepProp} [SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    (post : BitVec 64 → SepProp)
    (hexcl : P_entry ⊢ exclMonOwn none)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      (∀ mu mon, IsSingleThreadMonOf mu u mon →
        ∀ msf, MtSteps Program.pureMem mu msf → msf.procStatus = .Running) →
      onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  Reaches.stop_diverge_loop_here_mt post hexcl hEntry hMid hBack hne hstop

/-! ## 2. `ReachesEff.ground_adequacy_stepReachesTrace` + Hardware Granule Tokens -/

public abbrev canaryPtsToAny (dstPtr : BitVec 64) (n : Nat) : SepProp :=
  ∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo dstPtr .full bs

/-- Composes a `zvaGranuleOwn g`-parameterized CT subroutine contract (matching the exact shape of
    hardware-granule-aware `memset` / `memclr` CT theorems) directly through
    `GroundHoldsAt.with_zvaGranuleOwn` and `ReachesEff.ground_adequacy_stepReachesTrace`. -/
public theorem canary_reachesEff_ground_adequacy_zva_ct_subroutine
    {s0 : State} {base dstPtr : BitVec 64} {n : Nat}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {codeCtx : SepProp} [SepPersistent codeCtx]
    {ctDelta : AsmCore.CacheLineSize → List Effect}
    (hrun : s0.status = .Running) (hpc : s0.pc = base)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> codeCtx)
    (hpre : GroundHoldsAt s0 h_pre (canaryPtsToAny dstPtr n))
    (hicache : ∀ a, frozenDom a = true → s0.mem.perm a = some Perm.rx → s0.icache a = .synced)
    (hsub : ∀ (g : AsmCore.CacheLineSize),
      ReachesEffAt (fun _ _ => False) base
        (codeCtx ∗ zvaGranuleOwn g ∗ ctTraceOwn [] ∗
          regsOwn (MachineRegs.ofState s0) ∗ canaryPtsToAny dstPtr n)
        (MachineRegs.ofState s0).x30
        (codeCtx ∗ zvaGranuleOwn g ∗ ctTraceOwn (ctDelta g) ∗
          (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) rb' ∧ rb'.x0 = dstPtr⌝ ∗
            regsOwn rb') ∗ canaryPtsToAny dstPtr n)) :
    StepReachesTrace Program.pureMem (fun sf eff_raw =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        (sf.pc = (MachineRegs.ofState s0).x30 ∧
          CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
          (MachineRegs.ofState sf).x0 = dstPtr) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (zvaGranuleOwn s0.zvaGranule ∗ canaryPtsToAny dstPtr n) ∧
        ctTrace? eff_raw = some (ctDelta s0.zvaGranule) ∧
        sf.dit = s0.dit) s0 [] := by
  have hInst := hsub s0.zvaGranule
  have hFramed := ReachesEff.frame
    (effectsOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded) hInst
  have hReach :
      ReachesEff (fun _ _ => False) base
        (codeCtx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (zvaGranuleOwn s0.zvaGranule ∗ canaryPtsToAny dstPtr n) ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
            ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = (MachineRegs.ofState s0).x30 ∧
            CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) rb' ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb' ∗ (zvaGranuleOwn s0.zvaGranule ∗ canaryPtsToAny dstPtr n) ∗
          (ctTraceOwn (ctDelta s0.zvaGranule) ∗ ditOwn .full s0.dit)) := by
    refine ReachesEff.conseq (by sep_perm) hFramed (fun pc' => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv (MachineRegs.ofState s0) rb' ∧ rb'.x0 = dstPtr⌝ ∗
          regsOwn rb') ∗
         (zvaGranuleOwn s0.zvaGranule ∗ canaryPtsToAny dstPtr n ∗
          ctTraceOwn (ctDelta s0.zvaGranule) ∗ ditOwn .full s0.dit))) ?_
    refine pure_sepConj_elim_left fun hpc' => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hcs, hx0⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left ⟨hpc', hcs, hx0⟩ ?_
    sep_perm
  exact ReachesEff.ground_adequacy_stepReachesTrace
    (R_post := fun _ _ => zvaGranuleOwn s0.zvaGranule ∗ canaryPtsToAny dstPtr n)
    (ctPost := fun _ _ => ctDelta s0.zvaGranule)
    (dqDit := .full) (ditPost := fun _ _ => s0.dit)
    hrun hpc hva hsig hd hm hfrozen hctx hpre.with_zvaGranuleOwn hReach hicache

/-! ## 3. V4 Parametric `checkArm64Atom`/`checkCpsAtom`, V4 `STXR` Cert, & V2 Cross-Block `LDXR→branch→STXR` -/

/-- Parametric V4 `checkArm64Atom` caller with free `fn : V4Fn` (no manual `hNoStxr`). -/
public theorem canary_v4_parametric_checkArm64Atom
    (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hNoCallees : hints.callees = [])
    (hNoData : hints.dataRefs = [])
    (hNoInd : hints.indCalls = [])
    (hNoGot : hints.gotRefs = [])
    (hNoSyms : hints.syms = [])
    (hNoIndC : hints.indCallees = [])
    (hNoGotP : hints.gotPairs = [])
    (hNoTlsD : hints.tlsDescRefs = [])
    (hNoTailA : hints.tailAllocCallees = [])
    (hNoIndE : hints.indCalleesExt = [])
    (hNoTailI : hints.tailAllocIndCallees = [])
    (hNoJtE : hints.jumpTablesExt = []) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
      cc (hints.frameSize + 0) .sysv (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit atom pl ctx
    ccTable cc hints fn envCtx 0 (fun _ => 0)
    hcc hPres hCode hVen hChk hNoTp
    (by intro _ h; rw [hNoCallees] at h; cases h)
    (by intro _ _ _ _ h; rw [hNoCallees] at h; cases h)
    (by intro _ h; rw [hNoData] at h; cases h)
    (by intro _ _ _ _ h; rw [hNoInd] at h; cases h)
    (by intro _ h; rw [hNoGot] at h; cases h)
    (by intro _ h; rw [hNoSyms] at h; cases h)
    (hTailTop := Or.inr (Or.inr (by intro _ h; rw [hNoCallees] at h; cases h)))
    (hIndStackLe := by intro _ h; rw [hNoIndC] at h; cases h)
    (hCallsInd := by intro _ _ _ _ _ h; rw [hNoIndC] at h; cases h)
    (hGotPairs := by intro _ h; rw [hNoGotP] at h; cases h)
    (hTlsDescRefs := by intro _ h; rw [hNoTlsD] at h; cases h)
    (hNoTailAlloc := by intro _ h; rw [hNoTailA] at h; cases h)
    (hIndExtEmpty := by intro _ h; rw [hNoIndE] at h; cases h)
    (hNoTailInd := hNoTailI)
    (hJtExtEmpty := by intro _ h; rw [hNoJtE] at h; cases h)

/-- Parametric V4 `checkCpsAtom` caller with free `fn : V4Fn` (no manual `hNoStxr`). -/
public theorem canary_v4_parametric_checkCpsAtom
    {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : CpsAtomHints} {fn : V4Fn}
    {envCtx : Arm64EnvCtx} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)]
    [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hChk : checkCpsAtom atom ccTable cc hints fn = true)
    (hEntryOff : hints.entryOff = 0)
    (hEntryArgs : hints.entryArgLocs = cc.argLocs)
    (hNoCps : hints.cpsCalls = [])
    (hCcNoRetSlot : cc.callerReturnSlot = false)
    (hPresCC : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hNoAdrp : hints.adrpSyms = [])
    (hNoCallees : hints.callees = [])
    (hNoInvokes : hints.invokes = [])
    (hWp : ∀ (tp : BitVec 64) (args : List ProofLib.V4.Val) (ab : ProofLib.V4.AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun _ => ⌜False⌝) (fun out _ => onExit out) args) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (V4CallSpec.toAbiSpec cc (hints.frameSize + hints.maxCalleeStack) spec) .sysv :=
  cpsAtom_abiCallOk_of_wp hChk hEntryOff hEntryArgs hNoCps hCcNoRetSlot hPresCC hCode hVen
    (by intro _ h; rw [hNoAdrp] at h; cases h)
    (by intro _ h; rw [hNoCallees] at h; cases h)
    (by intro _ h _ _ _ _ _ _; rw [hNoCallees] at h; cases h)
    (by intro _ h; rw [hNoInvokes] at h; cases h)
    (by intro _ _ _ _ _ _ h; rw [hNoInvokes] at h; cases h)
    hWp

@[expose] public def canaryLlscCc : CallConv Arm64Loc :=
  aapcs64CallConv 1 0 0 0 false

@[expose] public def canaryLlscCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some canaryLlscCc else none }

@[expose] public def canaryLlscAtom : CodeAtom :=
  { id := ⟨"canary_llsc", 0⟩
    debugName := "canary_llsc"
    align := 4
    bytes := [0x885ffc09#32, 0x7100013f#32, 0x540000a0#32, 0x1100052a#32,
              0x880bfc0a#32, 0x35ffff6b#32, 0xd65f03c0#32, 0xd65f03c0#32].flatMap Arm64.leBytes32
    relocs := [] }

@[expose] public def canaryLlscHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0x0, insnsLen := 3,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0],
          spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp canaryLlscCc,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 0xc, insnsLen := 3,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x9],
          spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp canaryLlscCc,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 0x18, insnsLen := 1,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [],
          spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp canaryLlscCc,
          retState := .inReg, freeSlots := [], dead := false },
        { off := 0x1c, insnsLen := 1,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [],
          spOff := 0, saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp canaryLlscCc,
          retState := .inReg, freeSlots := [], dead := false } ] }

@[expose] public def canaryLlscFn : V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .pure (.const .w64 3#64) [], .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
              .assert 0, .loadExcl .w32 .acquire 4, .pure (.zext .w32 .w64) [0],
              .pure (.trunc .w64 .w32) [0], .pure (.const .w32 0#32) [],
              .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [],
              .pure (.cmp .slt .w32) [1, 0], .pure (.cmp .eq .w32) [2, 1],
              .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5] ]
          term := .condBr 2 3 [] 1 [14, 8] },
        { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.trunc .w64 .w32) [0], .pure (.const .w32 1#32) [],
              .pure (.bin .add .w32) [1, 0], .pure (.zext .w32 .w64) [0],
              .pure (.const .w64 3#64) [], .pure (.bin .and .w64) [6, 0],
              .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
              .assert 0, .pure (.trunc .w64 .w32) [4], .storeExcl .w32 .release 10 0,
              .pure (.const .w64 0#64) [], .pure (.const .w64 1#64) [],
              .pure (.select (.int .w64)) [2, 1, 0], .pure (.trunc .w64 .w32) [0],
              .pure (.const .w32 0#32) [], .pure (.cmp .ne .w32) [1, 0] ]
          term := .condBr 0 0 [17] 2 [] },
        { params := [], ops := [], term := .ret [] },
        { params := [], ops := [], term := .ret [] } ] }

/-- V4 `STXR`-bearing LL/SC atom certificate check + static monitor lowering. -/
public theorem canary_v4_stxr_atom_cert_and_staticMon
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded canaryLlscAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded canaryLlscAtom pl) :
    checkArm64AtomLlsc canaryLlscAtom canaryLlscCcTable canaryLlscHints canaryLlscFn = true ∧
    checkArm64Atom canaryLlscAtom canaryLlscCcTable canaryLlscHints canaryLlscFn = false ∧
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr canaryLlscAtom.id) ctx envCtx
      canaryLlscCc 0 .sysv (FrameChunksAbLayout 0 []) canaryLlscFn := by
  have hLlsc : checkArm64AtomLlsc canaryLlscAtom canaryLlscCcTable canaryLlscHints canaryLlscFn = true := by
    decide +kernel
  have hPlain : checkArm64Atom canaryLlscAtom canaryLlscCcTable canaryLlscHints canaryLlscFn = false := by
    decide +kernel
  have hMon : fnStaticMonOk canaryLlscFn (inferEntryMon canaryLlscFn) = true := by
    decide +kernel
  refine ⟨hLlsc, hPlain,
    arm64AbiLowerSoundTermNoTpidrWith_of_mon (inferEntryMon canaryLlscFn) hMon
      (arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith onExit canaryLlscAtom pl ctx
        canaryLlscCcTable canaryLlscCc canaryLlscHints canaryLlscFn envCtx 0 (fun _ => 0)
        rfl (fun _ h => h) hCode hVen hLlsc (by decide +kernel)
        (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h))⟩

/-- V2 `liftFnBlockFast` + `liftFnAt` cross-block `LDXR → B.NE → STXR` with `exclMon` entry hints. -/
public theorem canary_v2_liftFnBlockFast_cross_block_ldxr_branch_stxr :
    let emptyLay : FrameLayout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    let calleeSymLocs : List (Loc × SymVal) :=
      CalleeReg.all.map fun c => (.gpr c.toIdx, .savedCallee c)
    let mkBin (rs : List (Loc × VDec.IR.Ty)) : FnBlockInHint :=
      { spOff := 0, symLocs := calleeSymLocs, ssaLocs := rs, hasFlags := false }
    let b1 : FnMachBlock :=
      { startOff := 12,
        insts := [
          { inst := .addSubImm .W32 .SUB (.gpr 1#5) (.gpr 1#5) 1#12 false },
          { inst := .stxr .W32 true (.gpr 3#5) (.gpr 0#5) (.gpr 1#5) }],
        term := some { inst := .cbz .W32 true (.gpr 3#5) (-20#64) } }
    let m : FnMachCFG := { entry := 0, symSigs := [], blocks := [
      { startOff := 0,
        insts := [
          { inst := .ldxr .W32 true (.gpr 0#5) (.gpr 2#5) },
          { inst := .addSubShift .W32 .SUBS .xzr (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
        term := some { inst := .bCond .NE 16#64 } },
      b1,
      { startOff := 24, insts := [], term := some { inst := .ret (.gpr 30#5) } }] }
    let offs : List Nat := [0, 12, 24]
    let hintsOk : FnHints :=
      { layout := emptyLay, retRegs := [],
        blockIns := [
          mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64)],
          { mkBin [(.gpr 1#5, .i64), (.gpr 0#5, .i64)] with exclMon := some (1, .W32) },
          mkBin []] }
    let hintsMissing : FnHints :=
      { layout := emptyLay, retRegs := [],
        blockIns := [
          mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64)],
          mkBin [(.gpr 1#5, .i64), (.gpr 0#5, .i64)],
          mkBin []] }
    (liftFnBlockFast offs hintsOk 1 b1).isSome = true ∧
    (liftFnBlockFast offs hintsMissing 1 b1).isNone = true ∧
    (liftFnAt m hintsOk).isSome = true := by
  decide +kernel

/-! ## 4. `Specs.Dsl.CallEnv`, `Specs.Dsl.AapcsEntry`, & `CpuState` Basic Helpers -/

public theorem canary_callEnv_and_aapcsEntry_and_cpuState
    (s0 : Arm64.State) (entryPc : BitVec 64)
    (haapcs : Specs.Dsl.AapcsEntry s0 entryPc)
    (m' : Arm64.Memory) :
    let cenvDefault : Specs.Dsl.CallEnv :=
      { sp := s0.sp, lr := s0.readReg64 Reg.lr, tpidrEl0 := s0.tpidrEl0,
        dit := s0.dit, exclFails := s0.exclFails }
    let cenvFromState : Specs.Dsl.CallEnv := Specs.Dsl.CallEnv.ofState s0
    let eenvFromState : Specs.Dsl.ExitEnv := Specs.Dsl.ExitEnv.ofState s0
    s0.pc = entryPc ∧
    s0.status = .Running ∧
    s0.spAligned = true ∧
    s0.sve.pendingMovprfx = none ∧
    cenvDefault.cpu = CpuProfile.baseline ∧
    cenvFromState.sp = s0.sp ∧
    cenvFromState.cpu = s0.cpu ∧
    eenvFromState.fpcr = s0.fpcr ∧
    eenvFromState.fpsr = s0.fpsr ∧
    (s0.storeMem m').mem = m' ∧
    (s0.storeMem m').exclMon = none ∧
    (s0.setMem m').mem = m' ∧
    (s0.setMem m').exclMon = s0.exclMon ∧
    s0.zvaGranule = s0.cpu.zvaGranule ∧
    s0.cacheLine = s0.cpu.cacheLine ∧
    (s0.advancePC).pc = s0.pc + 4#64 := by
  rcases haapcs with ⟨hpc, hrun, hsp, hmov⟩
  exact ⟨hpc, hrun, hsp, hmov, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. `CpuProfile`-Generalized Partial Adequacy & `fsTree` Adequacy Canaries (`*_cpu`) -/

public theorem canary_bounded_execAt_partialStopMon_cpu
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢ ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_execAt_partialStopMon_at_cpu g cpuPre
    hparse hbrk hvalid hexec

public theorem canary_oom_reaches_partialStopMon_cpu
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  AtomSep.Process.elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon_cpu cpuPre
    hparse hbrk hvalid hrun

public theorem canary_fsTree_adequacy_cpu
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : State} {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {oomS : State → Prop} {oomM : MtState → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs cpu = .ok s0)
    (h1 : (fullStateWorldTreeAt g s0 ∗ cpuProfileOwn s0.cpu) ⊢ ExecAt onExit img.entry)
    (h2 : (singleThreadMode ∗ fullStateWorldTreeAt g s0 ∗ cpuProfileOwn s0.cpu) ⊢ ExecAt onExit img.entry)
    (h3 : (fullStateWorldTreeAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oomM ∧
    SingleProcessRunsTo Program.pureMem s0 onExit oomS ∧
    (ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oomM ∨
      ∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) ∧
    (ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit oomM ∨
      ∃ u mu mon, MtSteps Program.pureMem (MtState.ofSingle s0) mu ∧
        IsSingleThreadMonOf mu u mon ∧ u.status = .Running ∧ onStop u) :=
  ⟨elf_loadState_adequacy_fsTree_at_cpu g htop hrlim hload h1,
   elf_loadState_adequacy_singleState_fsTree_at_cpu g htop hrlim hload h2,
   elf_loadState_adequacy_or_stop_fsTree_at_cpu g htop hrlim hload h3,
   elf_loadState_adequacy_or_stop_mt_fsTree_at_cpu g htop hrlim hload h3⟩

/-! ## 6. Strict Axiom Audit -/

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_bounded_execAt_partialStopMon_cpu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_bounded_execAt_partialStopMon_cpu

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_oom_reaches_partialStopMon_cpu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_oom_reaches_partialStopMon_cpu

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_fsTree_adequacy_cpu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_fsTree_adequacy_cpu

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_bounded_execAt_partialStopMon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_bounded_execAt_partialStopMon

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_oom_reaches_partialStopMon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_oom_reaches_partialStopMon

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_stop_diverge_loop_regs_mt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_stop_diverge_loop_regs_mt

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_reachesEff_ground_adequacy_zva_ct_subroutine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_reachesEff_ground_adequacy_zva_ct_subroutine

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_v4_parametric_checkArm64Atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_v4_parametric_checkArm64Atom

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_v4_parametric_checkCpsAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_v4_parametric_checkCpsAtom

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_v4_stxr_atom_cert_and_staticMon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_v4_stxr_atom_cert_and_staticMon

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_v2_liftFnBlockFast_cross_block_ldxr_branch_stxr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_v2_liftFnBlockFast_cross_block_ldxr_branch_stxr

/-- info: 'AtomSep.Testing.DownstreamApiCanary.canary_callEnv_and_aapcsEntry_and_cpuState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms canary_callEnv_and_aapcsEntry_and_cpuState

end AtomSep.Testing.DownstreamApiCanary
