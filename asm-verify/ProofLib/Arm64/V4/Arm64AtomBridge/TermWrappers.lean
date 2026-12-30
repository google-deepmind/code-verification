/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.Defs
public import ProofLib.Arm64.V4.Arm64AtomBridge.BlockSound

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls

/-!
# `Arm64AtomBridge.TermWrappers`

Top-level `Tpidr`/`NoTpidr`, `liveVeneers`, `noTls`, `TailAlloca`, and `NoTpidr*Sp` whole-atom cyclic soundness bridges.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

public section

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem supporting tail calls from
    functions with local allocas (reclaiming `allocaRes fn.allocas ab` before the tail call)
    and symbolic direct/indirect callee stack bounds. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack))
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hNoJumpTablesExt : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) (some .discarded) false (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (by intro h; cases h) (Or.inr (Or.inl rfl))
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndCalleesLe hTailIndCalleesLe
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoTailInd d hd))
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    (fun ab desc calleeCc sig spec hAb hHasCall hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hAb hHasCall hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb _ => hTailCalls ab desc calleeCc sig spec hAb,
      fun _ d _ _ _ _ _ hd => False.elim (hNoTailAlloc d hd),
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨indCalleeStack desc, sig, hIndStackLe desc hd, hSig, hSpec⟩)
    hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    (fun _ d _ hd => False.elim (hNoJumpTablesExt d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem supporting `.localAlloca` tail calls
    (`tailAllocCallees`, `tailAllocIndCallees`), indirect calls/tail-calls (`indCalleesExt`),
    and fused 16-bit relative jump tables (`jumpTablesExt`) via an `ab`-parameterized `envCtx`. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (tailAllocStack : Arm64AtomCalleeDesc → Nat := fun d => d.stackNeed)
    (indCalleeStack : Arm64IndCalleeDesc → Nat := fun d => d.stackNeed)
    (tailAllocIndStack : Arm64IndCalleeDesc → Nat := fun d => d.stackNeed)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack :=
      by intro _ h; cases h)
    (hIndStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeStack d ≤ maxCalleeStack :=
      by intro _ h; cases h)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees, tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack :=
      by intro _ h; cases h)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailAllocCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig calleeSpec)) := by intro _ _ _ _ _ _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (tgt : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd tgt desc.ccId spec →
      ctx ⊢ FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (tgt : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd tgt desc.ccId spec →
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig calleeSpec)) := by intro _ _ _ _ _ _ _ h; cases h)
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hJumpTables : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hNoPlainTailAlloca :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      hints.tailAllocCallees.isEmpty = false ∨
      fn.blocks.all (fun b =>
        match b.term with
        | .tailCall _ _ _ => false
        | _ => true) = true := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (by decide)))
    (hNoIndOrig : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64Atom checkArm64AtomHeaderFor at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) (some .discarded) false (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack tailAllocStack (fun d => d.stackNeed) indCalleeStack tailAllocIndStack
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (by intro h; cases h) (Or.inr (Or.inl rfl))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hTailAllocStackLe
    (fun d hd _ => False.elim (hNoIndOrig d hd))
    (fun d hd _ => False.elim (hNoIndOrig d hd))
    hIndStackLe
    (fun d hd => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hTailAllocIndStackLe
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    (fun ab desc calleeCc sig spec hAb _ hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hAb hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb hEmp hHasTail hd hCc hSig hCall => by
        rcases hNoPlainTailAlloca with hNoAlloc | hNonEmp | hNoTail
        · have hNoAlloc' : (hints.chunks.any fun | .localAlloca _ _ => true | _ => false) = false := by
            unfold frameChunksNoLocalAllocas at hNoAlloc
            rw [List.all_eq_true] at hNoAlloc
            rw [List.any_eq_false]
            intro c hc
            have h1 := hNoAlloc c hc
            cases c <;> simp at h1 ⊢
          have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc'
          have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
          rcases hCalls ab desc calleeCc sig spec hAb hd hCc hSig hCall with ⟨hNotUndef, hFnSpec⟩
          refine ⟨spec, fun args => ?_, fun _ _ => Entails.rfl, hNotUndef, hFnSpec⟩
          rw [hAlEmp]
          exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
        · rw [hEmp] at hNonEmp; cases hNonEmp
        · rcases hHasTail with ⟨b, hbMem, argVars, hbTerm⟩
          have hF := List.all_eq_true.mp hNoTail b hbMem
          simp [hbTerm] at hF,
      fun ab desc calleeCc sig spec hAb _ hd hCc hSig hCall => by
        rcases hTailAllocCalls ab desc calleeCc sig spec hAb hd hCc hSig hCall with
          ⟨hNotUndef, realSpec, hPre, hPost, hSpec⟩
        exact ⟨realSpec, hPre, hPost, hNotUndef, hSpec⟩,
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms hIndCalls
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndOrig d hd))
    hCallsInd hTailAllocIndCalls hJumpTables hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem exposing `FrameChunksAbLayout`
    and supporting symbolic callee stack bounds (`maxCalleeStack`, `calleeStack`). -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (by intro h; cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem exposing exact modulo-16
    alignment of every local alloca slot. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrMod16
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrMod16 onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv
      (fun s => (Int.emod (frameChunkAllocaOff hints.frameSize hints.chunks s) 16).toNat) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed
    Arm64IndCallDesc.stackNeed (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h) hCode
    (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk (by intro h; cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc (fun _ _ h => h) (fun _ _ h => h)
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, ⟨sp0, hSp0Al, _, rfl⟩, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨_, fun s => add_intToBv64_toNat_mod16 sp0 _ hSp0Al, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem allowing an arbitrary caller-chosen
    `Arm64EnvCtx` together with explicit `hints.syms` symbol bindings. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrRel_syms
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrRel (frameChunksAbRel hints.frameSize hints.chunks)
      onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (by intro h; cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc (fun _ _ h => h) (fun _ _ h => h)
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, ⟨sp0, _, _, rfl⟩, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨_, frameChunksAb_satisfies_rel sp0 hints.frameSize hints.chunks,
    Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem allowing an arbitrary caller-chosen
    `Arm64EnvCtx` when `hints.syms = []`. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrRel
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hNoSyms : hints.syms = [] := by rfl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrRel (frameChunksAbRel hints.frameSize hints.chunks)
      onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn :=
  arm64AtomBridge_abiLowerSoundTermTpidrRel_syms (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    hcc hPres hCode hVen hChk hCalls (fun _ h => by rw [hNoSyms] at h; cases h) hDataRefs
    hIndCalls hGotRefs hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with explicit `hints.syms` symbol
    bindings. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidr_syms
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hRel := arm64AtomBridge_abiLowerSoundTermTpidrRel_syms (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    hcc hPres hCode hVen hChk hCalls hSyms hDataRefs hIndCalls hGotRefs hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hRel tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hReach⟩

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hNoSyms : hints.syms = [] := by rfl)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hRel := arm64AtomBridge_abiLowerSoundTermTpidrRel (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    hcc hPres hCode hVen hChk hCalls hNoSyms hDataRefs hIndCalls hGotRefs hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hRel tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hReach⟩

/-- `tpidr`-free placement-generic Cert 1 cyclic soundness theorem exposing `FrameChunksAbLayout`
    and supporting symbolic callee stack bounds (`maxCalleeStack`, `calleeStack`), checked via
    `checkAtomNoTpidr atom hints = true`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Minimum-SP variant of `arm64AtomBridge_abiLowerSoundTermNoTpidrWith` exposing
    `FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- `tpidr`-free placement-generic Cert 1 cyclic soundness theorem exposing exact modulo-16
    alignment of every local alloca slot, checked via `checkAtomNoTpidr`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrMod16
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrMod16 onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv
      (fun s => (Int.emod (frameChunkAllocaOff hints.frameSize hints.chunks s) 16).toNat) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) none false onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed
    Arm64IndCallDesc.stackNeed (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h) hCode
    (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, ⟨sp0, hSp0Al, _, rfl⟩, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨_, fun s => add_intToBv64_toNat_mod16 sp0 _ hSp0Al, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- `tpidr`-free placement-generic Cert 1 cyclic soundness theorem checked via `checkAtomNoTpidr`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

theorem arm64AtomBridge_abiLowerSoundTermTpidrWithTailBounds
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen) hChk (fun h => by cases h) (Or.inl rfl)
    hStackLe hTailStackLe hNoTailAlloc hIndStackLe hTailIndStackLe
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, hLay.toLayout, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

theorem arm64AtomBridge_abiLowerSoundTermTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermTpidrWithTailBounds (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode hVen hChk
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hCalls hDataRefs indCalleeStack
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hCallsInd hGotPairs hTlsDescRefs hTailTop hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

theorem arm64AtomBridge_abiLowerSoundTermTpidrMod16_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrMod16 onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv
      (fun s => (Int.emod (frameChunkAllocaOff hints.frameSize hints.chunks s) 16).toNat) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed
    Arm64IndCallDesc.stackNeed (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen)
    hChk (by intro h; cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc (fun _ _ h => h) (fun _ _ h => h)
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, ⟨sp0, hSp0Al, _, rfl⟩, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨_, fun s => add_intToBv64_toNat_mod16 sp0 _ hSp0Al, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

theorem arm64AtomBridge_abiLowerSoundTermTpidr_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn :=
  (arm64AtomBridge_abiLowerSoundTermTpidrWithTailBounds (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed hcc hPres hCode hVen hChk
    (fun _ _ h => h) (fun _ _ h => h) hCalls hDataRefs
    Arm64IndCallDesc.stackNeed (fun _ _ h => h) (fun _ _ h => h) hCallsInd hGotPairs hTlsDescRefs
    (Or.inr (Or.inr (fun _ _ _ h => h))) hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt).forget

theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hNoTls hCode hVen hChk
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hCalls hDataRefs indCalleeStack
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hCallsInd hGotPairs hTlsDescRefs hTailTop hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hNoTls hCode
    (Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk hStackLe hCalls hDataRefs indCalleeStack hIndStackLe hCallsInd hGotPairs hTlsDescRefs hTailTop hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded` (skipping dead-block veneers), `ab`-dependent `envCtx`,
    tail-call reclamation of `allocaRes fn.allocas ab`, and symbolic direct/indirect callee
    stack bounds. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) none false (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndCalleesLe hTailIndCalleesLe
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoTailInd d hd))
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    (fun ab desc calleeCc sig spec hAb hHasCall hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hAb hHasCall hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb _ => hTailCalls ab desc calleeCc sig spec hAb,
      fun _ d _ _ _ _ _ hd => False.elim (hNoTailAlloc d hd),
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨indCalleeStack desc, sig, hIndStackLe desc hd, hSig, hSpec⟩)
    hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    hJumpTablesExt
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, tail-call reclamation of
    `allocaRes fn.allocas ab`, and symbolic direct/indirect callee stack bounds. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack indCalleeStack hcc hPres hNoTls hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hTailStackLe hIndStackLe hCalls hTailCalls
    hDataRefs hIndCalls hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd
    hGotPairs hTlsDescRefs hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- CPU-profile-generalized whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO
    `tpidrOwn` ownership obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`,
    outgoing-stack-argument support on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`,
    `desc.isTail = false`) SysV calls via `V4CallSpec.toCallSpecAtSp`, AND entry-`sp`-pinned layout
    `FrameChunksAbLayoutAt rb.sp hints.frameSize hints.chunks ab`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGenAtCpu (hNoStxr := hNoStxr) 0 none false (svcNoTpidr := false) (outerFlavor := .sysv) onExit (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk (fun _ => hCpu) (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndCalleesLe hTailIndCalleesLe
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoTailInd d hd))
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    (fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb _ hHas hd hCc hSig hCall =>
        let ⟨rs, hp, hq, hw, hf⟩ := hTailCalls ab desc calleeCc sig spec hAb hHas hd hCc hSig hCall
        ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
      fun _ d _ _ _ _ _ hd => False.elim (hNoTailAlloc d hd),
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨indCalleeStack desc, sig, hIndStackLe desc hd, hSig,
        Entails.trans hSpec (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (fun ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall =>
      Entails.trans (hCallsInd ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    hJumpTablesExt
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  have hReach := Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
    (hCore tp rb cap post tailPost hSpAl hCap)
  refine ⟨frameChunksAb rb.sp hints.frameSize hints.chunks, ⟨hSpAl, rfl⟩, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- CPU-profile-generalized whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO
    `tpidrOwn` ownership obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`,
    outgoing-stack-argument support on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`)
    SysV calls, AND entry-`sp`-pinned layout `FrameChunksAbLayoutAt rb.sp ...`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers_cpu (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hCpu hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`, outgoing-stack-argument support
    on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`, `desc.isTail = false`) SysV calls
    via `V4CallSpec.toCallSpecAtSp`, AND entry-`sp`-pinned layout
    `FrameChunksAbLayoutAt rb.sp hints.frameSize hints.chunks ab`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGenAt (hNoStxr := hNoStxr) 0 none false (svcNoTpidr := false) (outerFlavor := .sysv) onExit (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndCalleesLe hTailIndCalleesLe
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoTailInd d hd))
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    (fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb _ hHas hd hCc hSig hCall =>
        let ⟨rs, hp, hq, hw, hf⟩ := hTailCalls ab desc calleeCc sig spec hAb hHas hd hCc hSig hCall
        ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
      fun _ d _ _ _ _ _ hd => False.elim (hNoTailAlloc d hd),
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨indCalleeStack desc, sig, hIndStackLe desc hd, hSig,
        Entails.trans hSpec (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (fun ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall =>
      Entails.trans (hCallsInd ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    hJumpTablesExt
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  have hReach := Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
    (hCore tp rb cap post tailPost hSpAl hCap)
  refine ⟨frameChunksAb rb.sp hints.frameSize hints.chunks, ⟨hSpAl, rfl⟩, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, outgoing-stack-argument support on
    BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`) SysV calls, AND entry-`sp`-pinned
    layout `FrameChunksAbLayoutAt rb.sp hints.frameSize hints.chunks ab`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`, outgoing-stack-argument support
    on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`) SysV calls, and entry-`sp`-free
    `FrameChunksAbLayout` (for functions without incoming stack arguments). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd_liveVeneers_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hAt := arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers_cpu (hNoStxr := hNoStxr)
    onExit atom pl ctx ccTable cc hints fn envCtx maxCalleeStack calleeStack hcc hPres hCode hVen
    hChk hCpu hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hAt tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hLay.toLayout, hReach⟩

/-- CPU-profile-generalized whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO
    `tpidrOwn` ownership obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, and
    outgoing-stack-argument support on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`)
    SysV calls. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd_liveVeneers_cpu (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hCpu hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`, and outgoing-stack-argument
    support on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`) SysV calls. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hAt := arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers (hNoStxr := hNoStxr)
    onExit atom pl ctx ccTable cc hints fn envCtx maxCalleeStack calleeStack hcc hPres hCode hVen
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hAt tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hLay.toLayout, hReach⟩

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, and outgoing-stack-argument support
    on BOTH direct (`hCalls`) and non-tail indirect (`hIndCalls`) SysV calls. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`, outgoing-stack-argument call
    support (`V4CallSpec.toCallSpecAtSp`), AND entry-`sp`-pinned layout
    `FrameChunksAbLayoutAt rb.sp hints.frameSize hints.chunks ab` (exposing `sp0 = rb.sp` so
    incoming caller stack arguments at `[rb.sp + off .. rb.sp + off + N)` match
    `ab 0 + frameSize + off`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack hcc hPres hCode hVen hChk hStackLe hCalls
    hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨sig, hSig, Entails.trans hSpec FnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, outgoing-stack-argument call
    support, AND entry-`sp`-pinned layout `FrameChunksAbLayoutAt rb.sp hints.frameSize hints.chunks ab`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomLiveVeneersLoaded`, `ab`-dependent `envCtx`, and outgoing-stack-argument
    call support (`V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) none false (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndCalleesLe hTailIndCalleesLe
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => False.elim (hNoTailInd d hd))
    (fun _ _ _ _ _ => Entails.rfl) (fun _ _ _ _ _ => Entails.rfl)
    hCalls
    (Or.inr ⟨fun ab desc calleeCc sig spec hAb _ => hTailCalls ab desc calleeCc sig spec hAb,
      fun _ d _ _ _ _ _ hd => False.elim (hNoTailAlloc d hd),
      fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall => by
      obtain ⟨sig, hSig, hSpec⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      exact ⟨indCalleeStack desc, sig, hIndStackLe desc hd, hSig, hSpec⟩)
    hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    hJumpTablesExt
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Whole-atom placement-generic Cert 1 cyclic soundness theorem with ZERO `tpidrOwn` ownership
    obligations, `AtomVeneersLoaded`, `ab`-dependent `envCtx`, and outgoing-stack-argument call
    support (`V4CallSpec.toCallSpecAtSp`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)) := by
      exact fun _ _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCalls,
      indCalleeStack d ≤ (if d.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) :=
      by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ sig : CallSig,
        callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hTailIndCalleesLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by
      intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-! ### CPU-Profile-Generalized Top-Level Lowering Wrappers (`*_cpu`) -/

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermTpidrWith`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWith_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCoreCpu (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => hCpu) (by intro h; cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermTpidr`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermTpidr_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCoreCpu (hNoStxr := hNoStxr) (some .discarded) false onExit atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => hCpu) (by intro h; cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermNoTpidrWith`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCoreCpu (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => hCpu) (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermNoTpidr`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidr_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCoreCpu (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk (fun _ => hCpu) (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds_cpu (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hNoTls hCode hVen hChk hCpu
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hCalls hDataRefs indCalleeStack
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hCallsInd hGotPairs hTlsDescRefs hTailTop hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers_cpu (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hNoTls hCode
    (Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
    hChk hCpu hStackLe hCalls hDataRefs indCalleeStack hIndStackLe hCallsInd hGotPairs hTlsDescRefs hTailTop hIndCalls hGotRefs hSyms
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

end -- public section

end ProofLib.Arm64.V4
