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
import ProofLib.Arm64.V4.Arm64AtomBridge.FastBlockEq
import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepTailStandalone

/-!
# `Arm64AtomBridge.GoUnwind`

Go AArch64 `ABIInternal` whole-atom cyclic soundness bridges and dual-exit unwind core bridge.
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

private theorem arm64AtomBridge_goInternalOptCore
    (tpidrMode : Option Dfrac)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTopLe :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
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
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayout hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64Atom checkArm64AtomHeaderFor at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  have hAt := arm64AtomBridge_abiLowerSoundTermOptGenAt (hNoStxr := hNoStxr) 0 tpidrMode false (svcNoTpidr := false)
    (outerFlavor := .goInternal) onExit (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) (fun ab tailPost rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen) hChk hNoTp (Or.inr hNoSvc)
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndStackLe hTailIndStackLe
    (fun d hd => False.elim (hNoIndExt d hd)) (fun d hd => False.elim (hNoIndExt d hd))
    (fun d hd => by simp [hNoTailInd] at hd)
    (fun ab tailPost rets _ hNoAlloc => by
      have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
      have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
      rw [hAlEmp]
      exact bupd_mono (Entails.of_eq (emp_sepConj _)))
    (fun _ _ _ _ hNe => absurd hNoTailInd hNe)
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans (Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (Or.inl ⟨hTailTopLe, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
        let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
        ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
      fun _ _ _ _ => Entails.rfl⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
        UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    (fun _ desc calleeCc sig fnPtr spec _ hd hCc hSig hCall =>
      Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ _ _ _ _ _ _ hd => by simp [hNoTailInd] at hd)
    (fun _ d _ => hJumpTablesExt d)
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)
  intro tp rb cap post tailPost hSpAl hCap
  have hReach := Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
    (hAt tp rb cap post tailPost hSpAl hCap)
  simp only [PresRel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hReach
  exact ⟨frameChunksAb rb.sp hints.frameSize hints.chunks, ⟨rb.sp, hSpAl, rfl⟩, hReach⟩

public section

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`NoTpidr`, `checkAtomNoTpidr`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidr_goInternal
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .goInternal fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) none onExit atom pl ctx ccTable cc hints fn envCtx
    hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed hcc hPres
    hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) hNoIndExt hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`Tpidr`). -/
theorem arm64AtomBridge_abiLowerSoundTermTpidr_goInternal
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .goInternal fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) (some .discarded) onExit atom pl ctx ccTable cc hints fn envCtx
    hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed hcc hPres
    hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun h => by cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) hNoIndExt hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`NoTpidrWith`, `checkAtomNoTpidr`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .goInternal
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) none onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack indCalleeStack hcc hPres
    hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd) (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hNoIndExt hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, hLay, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`TpidrWith`). -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWith_goInternal
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
      (hints.frameSize + maxCalleeStack) .goInternal
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) (some .discarded) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack indCalleeStack hcc hPres
    hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun h => by cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd) (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hNoIndExt hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, hLay, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`NoTpidrWith_liveVeneers`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWith_goInternal_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
      (hints.frameSize + maxCalleeStack) .goInternal
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) none onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack indCalleeStack hcc hPres hCode hVen hChk
    (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls)))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd) (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hNoIndExt hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, hLay, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` Cert 1 cyclic soundness theorem (`TpidrWith_liveVeneers`). -/
theorem arm64AtomBridge_abiLowerSoundTermTpidrWith_goInternal_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
      (hints.frameSize + maxCalleeStack) .goInternal
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_goInternalOptCore (hNoStxr := hNoStxr) (some .discarded) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack indCalleeStack hcc hPres hCode hVen hChk
    (fun h => by cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd) (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hNoIndExt hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, hLay, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Frameless Go `ABIInternal` entry-`sp`-pinned Cert 1 cyclic soundness theorem (`NoTpidrAtSp_liveVeneers`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_goInternal_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
      (hints.frameSize + maxCalleeStack) .goInternal
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptGenAt (hNoStxr := hNoStxr) 0 none false (svcNoTpidr := false)
    (outerFlavor := .goInternal) onExit (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn
    envCtx (fun _ tailPost rets => |==> tailPost rets)
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen)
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
        Entails.trans (Entails.trans hSpec (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
          UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    (fun ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall =>
      Entails.trans (hCallsInd ab desc calleeCc sig fnPtr spec hAb hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  have hReach := Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
    (hCore tp rb cap post tailPost hSpAl hCap)
  refine ⟨frameChunksAb rb.sp hints.frameSize hints.chunks, ⟨hSpAl, rfl⟩, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Frameless Go `ABIInternal` entry-`sp`-pinned Cert 1 cyclic soundness theorem (`NoTpidrAtSp`). -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_goInternal
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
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
      (hints.frameSize + maxCalleeStack) .goInternal
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp_goInternal_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hDataRefs indCalleeStack hIndStackLe hIndCalls
    hGotRefs hSyms hIndCalleesLe hTailIndCalleesLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndExt hNoTailInd hJumpTablesExt

end -- public section

private theorem arm64AtomBridge_goLowerSoundTermOptGen
    (tpidrMode : Option Dfrac) {svcNoTpidr : Bool}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc)
          (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack
            (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → 8 ≤ rb.sp.toNat → hints.frameSize + maxCalleeStack ≤ cap →
      let ab : AllocaId → BitVec 64 := frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks
      Reaches onExit (pl.atomAddr atom.id)
        ((ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
         tpidrOpt tpidrMode tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
         tpidrOpt tpidrMode tp) := by
  let _ := hNoStxr
  unfold checkArm64AtomGo checkArm64AtomGoHeaderFor at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hReqBase, hGo⟩, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, hFrameBound⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hNodup⟩, hLenEq⟩, hEntryChk⟩, hBlocksChk⟩
  have hRedBytesEq : hints.redZoneBytes = 8 := by simp [Arm64AtomHints.redZoneBytes, hGo]
  have hBaseOffEq : hints.frameBaseOff = -(hints.frameSize : Int) - 8 := by
    simp [Arm64AtomHints.frameBaseOff, hGo]
  have hEntryBaseEq : ∀ sp, hints.stackEntryBase sp = sp - 8#64 := fun sp => by
    simp [Arm64AtomHints.stackEntryBase, hGo]
  have hRemBaseEq : ∀ sp, hints.stackRemBase sp = (sp - 8#64) - BitVec.ofNat 64 hints.frameSize := fun sp => by
    simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hGo]
  cases hEntryH : hints.blocks[fn.entry]? with
  | none => rw [hEntryH] at hEntryChk; simp at hEntryChk
  | some eh =>
    rw [hEntryH] at hEntryChk
    cases hEntryB : fn.blocks[fn.entry]? with
    | none => rw [hEntryB] at hEntryChk; simp at hEntryChk
    | some eb =>
      rw [hEntryB] at hEntryChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hEntryChk
      rcases hEntryChk with ⟨⟨⟨⟨⟨⟨⟨⟨hEhNotDead, hEhOff0⟩, hEbParamsLen⟩, hEhLocsEq⟩, hEhSp0⟩,
        hEhSavedEq⟩, hEhRetEq⟩, hEhFsPerm⟩, hEhD64Empty⟩
      have hEhLocs : eh.entryLocs = @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs :=
        arm64LocMapEq_sound' hEhLocsEq
      have hEhSaved : eh.saved = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hEhSavedEq
      have hEhRet : eh.retState = .inReg := by
        cases h : eh.retState <;> simp [h, SavedLocState.beq] at hEhRetEq; rfl
      have hEhD64Nil : eh.d64Spills = [] := List.isEmpty_iff.mp hEhD64Empty
      intro tp rb cap post tailPost hSpAl hSp8 hCap
      dsimp only
      let ab : AllocaId → BitVec 64 := frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks
      have hAbLayout : GoFrameChunksAbLayout hints.frameSize hints.chunks ab := ⟨rb.sp, hSpAl, rfl⟩
      rw [reaches_iff_reachesEff_erased]
      apply reachesEff_of_wpAtEff
      have hFrameLeCap : hints.frameSize ≤ cap := by omega
      let PadRes := frameChunksPadRes rb.sp hints.frameBaseOff hints.chunks
      let StackRem := StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗ PadRes
      let initFreeSlots := frameChunksInitSlots hints.frameBaseOff hints.chunks
      refine Entails.trans (Q := StackBelow (rb.sp - 8#64) cap ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
      refine Entails.trans (Q := ⌜hints.frameSize ≤ (rb.sp - 8#64).toNat⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hFrameLeSp8 => ?_)
      have hSub8ToNat : (rb.sp - 8#64).toNat = rb.sp.toNat - 8 := by
        have hLe : (8#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simpa using hSp8
        rw [BitVec.toNat_sub_of_le hLe]; rfl
      have hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb.sp.toNat := by
        rw [hRedBytesEq]; omega
      have hCarve : ptsToUninit (hints.stackRemBase rb.sp) hints.frameSize =
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) := by
        have hC := carve_frameChunks_eq_hints (entrySp := rb.sp) hFrameBytes hFrameBound hChunksAlloc
          (by rw [hEntryBaseEq]; exact hFrameLeSp8)
        simpa only [hBaseOffEq, ab, PadRes, initFreeSlots] using hC
      have hReclaim : (StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
          allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
          StackBelow (hints.stackEntryBase rb.sp) cap := by
        have hRearr : (StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
            (StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
              (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) :=
          Entails.antisymm (by sep_perm) (by sep_perm)
        rw [hRearr, ← hCarve, hRemBaseEq, hEntryBaseEq]
        have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
        simpa [hCapEq] using stackBelow_free_uninit (sp := rb.sp - 8#64) (rem := cap - hints.frameSize) hFrameLeSp8
      have hCarve' : ptsToUninit ((rb.sp - 8#64) - BitVec.ofNat 64 hints.frameSize) hints.frameSize =
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) := by
        rw [← hRemBaseEq]; exact hCarve
      rw [hCarve']
      let retTarget : BitVec 64 → SepProp := fun pc' =>
        (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
        tpidrOpt tpidrMode tp
      let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
      let Φ : BlockId → List Val → SepProp := fun b vs =>
        ∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc,
        ∀ₛ tr : List (AsmCore.Effect RegWidth), ∀ₛ s : _root_.Arm64.State,
          ⌜hints.blocks[b]? = some bh ∧ FsCompatOpt false rb ab fs⌝ -∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
            bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
          StackRem -∗
          freeSlotsRes rb.sp bh.freeSlots -∗
          d64SpillsRes fs bh.d64Spills -∗
          tpidrOpt tpidrMode tp -∗
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget
      have hIndStep : ∀ (b : BlockId) (vs : List Val),
          wpBlockStep (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
        intro b vs
        refine sepForall_intro fun bh => sepForall_intro fun fs =>
          sepForall_intro fun tr => sepForall_intro fun s =>
          sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat⟩ =>
          sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
        unfold wpBlockStep
        cases hBlk : fn.blocks[b]? with
        | none =>
            simp only [v4Opt_pure]
            refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | some blk =>
            simp only [arm64V4ArchOpt_emitLeak_erased, v4Opt_sepConj, emp_sepConj]
            have hBlkOk := checkArm64AtomBlocksAux_getElem? atom ccTable cc hints
              (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
              hBlocksChk b bh blk hBh hBlk
            have hBlkMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
            have hBhMem : bh ∈ hints.blocks := List.mem_of_getElem? hBh
            unfold checkArm64AtomBlock at hBlkOk
            cases hDead : bh.dead with
            | true =>
                rw [hDead] at hBlkOk
                simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
                rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermUnr⟩
                cases hT : blk.term <;> simp [hT] at hTermUnr
                rw [hOpsNil]
                simp only [wpOps, wpTerm, v4Opt_pure]
                exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
            | false =>
                rw [hDead] at hBlkOk
                simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                cases hStop : bh.stop with
                | true => rw [hStop] at hBlkOk; simp at hBlkOk
                | false =>
                rw [hStop] at hBlkOk
                simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                let stInit : Arm64StepState :=
                  { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                    retState := bh.retState, spills := hints.spills }
                cases hUndef : checkArm64AtomUndefLocs cc bh.undefLocs stInit blk.ops with
                | none => rw [hUndef] at hBlkOk; simp at hBlkOk
                | some uRes =>
                rcases uRes with ⟨st1, ops1⟩
                rw [hUndef] at hBlkOk; simp only [] at hBlkOk
                have hAbFs : fs.ab = ab := fsCompatOpt_ab hCompat
                have hOps1Sub := checkArm64AtomUndefLocs_ops_sub cc bh.undefLocs stInit st1 blk.ops ops1 hUndef
                have hLiveBlk : ∀ i < bh.insnsLen, isLiveAtomOffset hints (bh.off + i * 4) := fun i hi =>
                  isLiveAtomOffset_of_block hBhMem hDead (Nat.le_add_right _ _) (by omega)
                have hBlkNoTp : tpidrMode = none →
                    checkAtomNoMrsTpidrBlockInsns atom bh.insnsLen bh.off = true ∨
                    ops1.all (fun o => !opUsesTlsBase o) = true := fun hF => by
                  rcases hNoTp hF with hAll | hNoTlsFn
                  · left
                    unfold checkAtomNoMrsTpidr at hAll
                    have h1 := List.all_eq_true.mp hAll bh hBhMem
                    simpa only [hDead, Bool.false_eq_true, ↓reduceIte] using h1
                  · right
                    have hBlkAll := fnUsesTlsBase_block_ops hNoTlsFn hBlkMem
                    exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hBlkAll o (hOps1Sub o ho)
                have hBlkNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                    (tpidrMode = none ∧ checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off = true) ∨
                    ops1.all (fun o => !opUsesSyscall o) = true := by
                  rcases hNoSvc with hS0 | h | ⟨hN, hAll⟩ | hNoSvcFn
                  · exact Or.inl hS0
                  · exact Or.inr (Or.inl h)
                  · refine Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩))
                    unfold checkAtomNoTpidr at hAll
                    have h1 := List.all_eq_true.mp hAll bh hBhMem
                    simpa only [hDead, Bool.false_eq_true, ↓reduceIte] using h1
                  · right; right; right
                    have hBlkAll := fnUsesSyscall_block_ops hNoSvcFn hBlkMem
                    exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hBlkAll o (hOps1Sub o ho)
                let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗ d64SpillsRes fs bh.d64Spills ∗ tpidrOpt tpidrMode tp
                have hBlockSim := checkArm64AtomBlockInsns_sound (tpidrMode := tpidrMode) (exactPres := false)
                  (svcNoTpidr := svcNoTpidr) (outerFlavor := .goInternal) (trackSlots := false)
                  (atom := atom) (pl := pl) (ctx := ctx) (ccTable := ccTable) (cc := cc)
                  (hints := hints) (fn := fn) (onExit := onExit) (onUnwind := fun _ => ⌜False⌝) (envCtx := envCtx ab) (tp := tp)
                  (rb0 := rb) (cap := cap) (maxCalleeStack := maxCalleeStack)
                  (calleeStack := calleeStack) (tailAllocStack := fun d => d.stackNeed)
                  (indCalleeStack := fun d => d.stackNeed)
                  (indCalleeExtStack := fun d => d.stackNeed) (tailAllocIndStack := fun d => d.stackNeed)
                  (ab := ab) (blkId := b) (blkOps := blk.ops) (term := blk.term)
                  (post := fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (tailPost := fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (jump := Φ) (cont := innerTarget)
                  ⟨blk, hBlkMem, rfl, rfl⟩
                  hAlignAtom hFrameMod hSpAl hRedSp (fun _ => rfl)
                  (by rw [hBaseOffEq]; rfl) hCap hStackLe hTailStackLe
                  (fun d hd => False.elim (hNoTailAlloc d hd))
                  (fun d hd _ => False.elim (hNoIndCallees d hd))
                  (fun d hd _ => False.elim (hNoIndCallees d hd))
                  (fun d hd => False.elim (hNoIndExt d hd))
                  (fun d hd => False.elim (hNoIndExt d hd))
                  (fun d hd => False.elim (hNoTailInd d hd))
                  (fun _ => hPres) (fun h => by cases h)
                  hChunksAlloc hReclaim
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  hCode (fun _ => hVen)
                  (fun desc hd => hDataRefs ab desc hAbLayout hd)
                  (fun desc hd => hSyms ab desc hAbLayout hd)
                  (fun desc hd => hGotRefs ab desc hAbLayout hd)
                  (fun desc hd => hGotPairs ab desc hAbLayout hd)
                  (fun desc hd => hTlsDescRefs ab desc hAbLayout hd)
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ desc calleeCc spec hHasCall => by
                    rw [← goFrameChunksCallerSp_frameChunksAbAt rb.sp hints.frameSize hints.chunks]
                    exact hCalls ab desc calleeCc spec hAbLayout hHasCall)
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ desc calleeCc targetPc spec => by
                    rw [← goFrameChunksCallerSp_frameChunksAbAt rb.sp hints.frameSize hints.chunks]
                    exact hIndCalls ab desc calleeCc targetPc spec hAbLayout)
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ d _ _ _ hd => False.elim (hNoIndCallees d hd))
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ d _ _ _ hd => False.elim (hNoIndExt d hd))
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun d hd => hJumpTablesExt ab d hAbLayout hd)
                  (fun h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ h => Bool.noConfusion (hGo.symm.trans h))
                  (fun _ => Or.inl ⟨fun h => Bool.noConfusion (hGo.symm.trans h),
                    fun _ => hGoTailZero, hNoTailAlloc,
                    fun h => Bool.noConfusion (hGo.symm.trans h),
                    fun _ desc calleeCc spec ⟨argVars, hTermEq⟩ =>
                      hTailCalls ab desc calleeCc spec hAbLayout ⟨blk, hBlkMem, argVars, hTermEq⟩,
                    fun pc' rb' hPc' hCs => by
                      dsimp only [innerTarget, retTarget]
                      refine Entails.trans
                        (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb'))) ∗
                          (regsOwn rb' ∗
                            StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
                            PadRes ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp))
                        (by dsimp only [PadRes, initFreeSlots]; sep_perm) ?_
                      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                      refine Entails.trans
                        (Q := (regsOwn rb' ∗
                            (StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
                              allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) ∗
                            tailPost (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
                        (by sep_perm) (sepConj_mono_left _ ?_)
                      rw [hReclaim, hEntryBaseEq]
                      refine pure_sepConj_intro_left hPc' ?_
                      refine Entails.trans ?_ (sepExists_intro _ rb')
                      refine pure_sepConj_intro_left hCs ?_
                      exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩)
                  (fun tgt tgtArgs tgtBh fs' tr' s' _ hTgtBh hCompat' _ => by
                    let W := ⌜hints.blocks[tgt]? = some tgtBh ∧ FsCompatOpt false rb ab fs'⌝ -∗
                      l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
                        tgtBh.entryLocs tgtBh.saved tgtBh.retState tgtArgs.reverse tr' s' -∗
                      StackRem -∗
                      freeSlotsRes rb.sp tgtBh.freeSlots -∗
                      d64SpillsRes fs' tgtBh.d64Spills -∗
                      tpidrOpt tpidrMode tp -∗
                      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) innerTarget
                    have hElim : Φ tgt tgtArgs ⊢ W :=
                      Entails.trans (sepForall_elim _ tgtBh)
                        (Entails.trans (sepForall_elim _ fs')
                          (Entails.trans (sepForall_elim _ tr') (sepForall_elim _ s')))
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hElim)))))) ?_
                    refine Entails.trans (Q := W ∗
                      l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
                        tgtBh.entryLocs tgtBh.saved tgtBh.retState tgtArgs.reverse tr' s' ∗
                      StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
                      d64SpillsRes fs' tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp)
                      (by dsimp only [StackRem, PadRes]; sep_perm) ?_
                    dsimp only [W]
                    have hMP : ∀ {A B C : SepProp}, ((A -∗ B) ∗ A ∗ C) ⊢ (B ∗ C) := fun {A B C} =>
                      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left C (sepImp_mp A B))
                    refine Entails.trans (sepConj_mono_left _ (sepImp_elim_pure ⟨hTgtBh, hCompat'⟩)) ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    exact sepImp_mp _ _)
                  (fun fs' pc' hCompat' => by
                    have hStackBack : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                        StackBelow (rb.sp - 8#64) cap := by
                      have hRearr : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                          (StackBelow (hints.stackRemBase rb.sp) (cap - hints.frameSize) ∗
                            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) := by
                        dsimp only [StackRem, PadRes]; exact Entails.antisymm (by sep_perm) (by sep_perm)
                      rw [hRearr, hReclaim, hEntryBaseEq]
                    have hArm : ∀ (P : List Val → SepProp) (hInj : ∀ vs, P vs ⊢ (post vs ∨ₛ tailPost vs)),
                        (L1RetRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs'
                          (fun rets => |==> (allocaRes fn.allocas ab ∗ P rets)) pc' ∗
                         StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢ innerTarget pc' := by
                      intro P hInj
                      simp only [L1RetRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                        v4_tlsBase, v4_sepConj, v4_pure, v4_emp, v4_sepExistsT, hNoSlot, Bool.false_eq_true, ↓reduceIte]
                      simp only [sepExists_sepConj_left]
                      apply sepExists_elim; intro sRet
                      apply sepExists_elim; intro retVals
                      apply sepExists_elim; intro trRet
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun hEx => ?_
                      rcases hEx with ⟨hPcRet, hRetsRet, hPresRet, hSpRet, _hTlsRet⟩
                      let rb' := MachineRegs.ofState sRet
                      have hCs : CalleeSavedPreservedFor .goInternal rb rb' := by
                        refine calleeSavedPreservedFor_of_fsCompat hCompat' hPres ?_ ?_
                        · intro l hl hneSp
                          exact (Arm64Loc.readMachineRegs_ofState sRet l).trans (hPresRet l hl hneSp)
                        · exact hSpRet
                      have hRetsEq : retVals = readCallConvRets cc rb' := by
                        rw [← hRetsRet, readCallConvRets]
                        apply List.map_congr_left; intro l _
                        exact (Arm64Loc.readMachineRegs_ofState sRet l).symm
                      have hStateRet : arm64StateOwnOpt false sRet = regsOwn rb' := by
                        simp [arm64StateOwnOpt, arm64TpidrOwnOpt, rb']
                      rw [hStateRet, hRetsEq]
                      dsimp only [innerTarget, retTarget]
                      refine Entails.trans
                        (Q := (|==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                          ((regsOwn rb' ∗ StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ∗ tpidrOpt tpidrMode tp))
                        (by change ((regsOwn rb' ∗ emp ∗ emp ∗
                              |==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                              StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢ _; sep_perm)
                        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                      refine Entails.trans
                        (Q := (regsOwn rb' ∗ (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
                          allocaRes fn.allocas ab) ∗ P (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
                        (by sep_perm) (sepConj_mono_left _ ?_)
                      rw [hStackBack]
                      refine pure_sepConj_intro_left (hPcRet.trans (fsCompatOpt_retAddr hCompat')) ?_
                      refine Entails.trans ?_ (sepExists_intro _ rb')
                      refine pure_sepConj_intro_left hCs ?_
                      exact sepConj_mono_right _ (sepConj_mono_right _ (hInj (readCallConvRets cc rb')))
                    simp only [L1ExitRel, L1TailRel, v4_sepOr]
                    refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) ?_
                    exact sepOr_elim
                      (hArm post (fun _ => sepOr_intro_left _ _))
                      (Entails.trans (sepConj_mono_left _ (l1RetRel_false_elim (useTpidr := false) (Q := ⌜False⌝)))
                        (pure_sepConj_elim_left False.elim)))
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ _ => Entails.refl _)
                  (fun hNe => absurd (cpuProfile_eq_of_beq hReqBase) hNe)
                  bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs
                have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                  cc (effErased ∗ ctx) (envCtx ab)
                  { tlsBase := tp } fs (fun out _ => onExit out)
                  (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) b Φ
                    (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                    (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) blk.term env')
                  FrameBlk
                  (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget)
                  bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                  (fun env1 => Entails.trans (by dsimp only [FrameBlk, StackRem, PadRes]; sep_perm)
                    (hBlockSim env1 tr s hCompat (fun h => by cases h) hOps1Sub hLiveBlk (fun h => by cases h) hBlkOk hBlkNoTp hBlkNoSvc))
                rw [hAbFs] at hUndefSound
                refine Entails.trans (by dsimp only [FrameBlk, StackRem, PadRes, stInit]; sep_perm) hUndefSound
      have hWpInd := wpBlockTerm_ind (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) Φ hIndStep fn.entry (readCallConvArgs cc rb)
      let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
      let fs0 : FrameState Arm64Loc :=
        { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
          savedPreserved := Arm64Loc.readMachineRegs rb }
      have hRb0Eq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
      have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
        intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
      have hS0Sp : s0.sp = rb.sp := by
        have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
      have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
      have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          eh.entryLocs (readCallConvArgs cc rb).reverse s0 := by
        rw [hEhLocs]
        have hNodup' : cc.argLocs.Nodup := arm64LocsNodup_sound cc.argLocs hNodup
        have hMapEq : cc.argLocs.map (Arm64Loc.readLoc s0) = readCallConvArgs cc rb := by
          apply List.map_congr_left; intro l _; exact hS0Read l
        exact @LocMap.envMatches_ofParams _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          cc.argLocs (readCallConvArgs cc rb) s0 hNodup' hMapEq
      have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp (arm64L0MachineOpt false) fs0 eh.saved s0 := by
        rw [hEhSaved]
        exact PreservedMap.of_preservedMatch (arm64L0MachineOpt false) cc fs0 s0 (fun l _ _ => hS0Read l)
      have hEntryRet : (emp : SepProp) ⊢ retAddrRes (arm64L0MachineOpt false) cc fs0 eh.retState s0 := by
        rw [hEhRet]
        simp only [retAddrRes, l0_readLoc, l0_lrLoc, v4_pure, hNoSlot, Bool.false_eq_true, ↓reduceIte]
        have hX30 : Arm64Loc.readLoc s0 .x30 = .int .w64 rb.x30 := by rw [hS0Read]; rfl
        exact pure_intro hX30
      have hEntryStepRel : regsOwn rb ⊢
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 := by
        have hFs0Eq : fs0.withSpOffset eh.spOff = fs0 := by simp [FrameState.withSpOffset, hEhSp0, fs0]
        rw [hFs0Eq]
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, v4_sepConj, v4_pure]
        refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
        · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
        · have hState0 : arm64StateOwnOpt false s0 = regsOwn rb := by
            simp [arm64StateOwnOpt, arm64TpidrOwnOpt, hRb0Eq]
          rw [hState0]
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
              (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (sepConj_mono hEntrySaved hEntryRet)))))
      have hPerm0 : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
        (permSlots_sound rb.sp hEhFsPerm).symm
      have hD640 : d64SpillsRes fs0 eh.d64Spills = emp := by rw [hEhD64Nil]; rfl
      have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) := by
        simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased, v4_sepConj, v4_pers]
        exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx)) (Entails.of_eq (sepConj_emp _).symm)
      have hAddr0 : pl.atomAddr atom.id + BitVec.ofNat 64 eh.off = pl.atomAddr atom.id := by
        rw [hEhOff0, BitVec.add_zero]
      refine Entails.trans ?_ wpAtEff_bupd_post
      refine Entails.trans
        (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 ∗
          StackRem ∗
          freeSlotsRes rb.sp eh.freeSlots ∗
          d64SpillsRes fs0 eh.d64Spills ∗
          tpidrOpt tpidrMode tp) ∗
          uninitBupd arm64V4Arch.logic (Φ fn.entry (readCallConvArgs cc rb)))
        ?_ ?_
      · refine Entails.trans
          (Q := ((effErased ∗ ctx) ∗ regsOwn rb ∗
            StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ emp ∗ tpidrOpt tpidrMode tp) ∗
            ((allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             allocaRes fn.allocas ab))
          (by dsimp only [StackRem, PadRes, initFreeSlots, ab]; rw [hRemBaseEq]; sep_perm) ?_
        rw [hD640]
        refine sepConj_mono
          (sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
            (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hPerm0)
              (sepConj_mono Entails.rfl Entails.rfl)))))
          (Entails.trans (sepImp_mp _ _) (uninitBupd_mono arm64V4Arch.logic hWpInd))
      · rw [← hAddr0]
        refine wpAtEff_uninitBupd_elim ?_
        let W := ⌜hints.blocks[fn.entry]? = some eh ∧ FsCompatOpt false rb ab fs0⌝ -∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 -∗
          StackRem -∗
          freeSlotsRes rb.sp eh.freeSlots -∗
          d64SpillsRes fs0 eh.d64Spills -∗
          tpidrOpt tpidrMode tp -∗
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 eh.off) innerTarget
        have hElim : Φ fn.entry (readCallConvArgs cc rb) ⊢ W :=
          Entails.trans (sepForall_elim _ eh)
            (Entails.trans (sepForall_elim _ fs0)
              (Entails.trans (sepForall_elim _ []) (sepForall_elim _ s0)))
        refine Entails.trans (sepConj_mono_right _ hElim) ?_
        refine Entails.trans (Q := W ∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 ∗
          StackRem ∗ freeSlotsRes rb.sp eh.freeSlots ∗
          d64SpillsRes fs0 eh.d64Spills ∗ tpidrOpt tpidrMode tp)
          (by sep_perm) ?_
        dsimp only [W]
        have hMP : ∀ {A B C : SepProp}, ((A -∗ B) ∗ A ∗ C) ⊢ (B ∗ C) := fun {A B C} =>
          Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left C (sepImp_mp A B))
        refine Entails.trans (sepConj_mono_left _ (sepImp_elim_pure ⟨hEntryH, fsCompatOpt_entry false rb ab⟩)) ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        exact sepImp_mp _ _

public section

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`NoTpidr`, `checkAtomNoTpidr`). -/
theorem arm64AtomBridge_goLowerSoundTermNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) none (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inr (Or.inl ⟨rfl, hNoTp⟩)))
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)
    hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, trivial,
    Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`Tpidr`). -/
theorem arm64AtomBridge_goLowerSoundTermTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc desc.stackNeed spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) (some .discarded) (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun h => by cases h) (Or.inr (Or.inl rfl))
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)
    hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, trivial,
    Reaches.conseq (by sep_perm) (fun pc' => by
      refine Entails.trans
        (Q := ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗ tpidrOwn .discarded tp)
        (by sep_perm) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`NoTpidrWith`, `checkAtomNoTpidr`). -/
theorem arm64AtomBridge_goLowerSoundTermNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (GoFrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) none (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inr (Or.inl ⟨rfl, hNoTp⟩)))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hGoTailZero hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, ⟨rb.sp, hSpAl, rfl⟩,
    Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`TpidrWith`). -/
theorem arm64AtomBridge_goLowerSoundTermTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (GoFrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) (some .discarded) (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun h => by cases h) (Or.inr (Or.inl rfl))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hGoTailZero hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, ⟨rb.sp, hSpAl, rfl⟩,
    Reaches.conseq (by sep_perm) (fun pc' => by
      refine Entails.trans
        (Q := ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗ tpidrOwn .discarded tp)
        (by sep_perm) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`NoTpidrWith_liveVeneers`). -/
theorem arm64AtomBridge_goLowerSoundTermNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase fn = false)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (GoFrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) none (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack
    hcc hPres hCode hVen hChk
    (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hGoTailZero hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, ⟨rb.sp, hSpAl, rfl⟩,
    Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone Cert 1 cyclic soundness theorem (`TpidrWith_liveVeneers`). -/
theorem arm64AtomBridge_goLowerSoundTermTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx (V4CallSpec.toAbiSpec calleeCc indStack spec) := by
      intro _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (GoFrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) (some .discarded) (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack
    hcc hPres hCode hVen hChk
    (fun h => by cases h) (Or.inr (Or.inl rfl))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hGoTailZero hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall =>
      let h := hCalls desc calleeCc spec hd hCc hFl hCall
      ⟨h.1, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec h.2⟩)
    (fun _ desc calleeCc spec _ _ hd hCc hFl hCall => hCalls desc calleeCc spec hd hCc hFl hCall)
    (fun _ desc calleeCc targetPc spec _ hd hCc hFl hCall =>
      let ⟨s, hs, hok⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hFl hCall
      ⟨s, hs, goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec hok⟩)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) (fun _ d _ => hGotRefs d)
    (fun _ d _ => hGotPairs d) (fun _ d _ => hTlsDescRefs d) (fun _ d _ => hJumpTablesExt d)
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, ⟨rb.sp, hSpAl, rfl⟩,
    Reaches.conseq (by sep_perm) (fun pc' => by
      refine Entails.trans
        (Q := ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗ tpidrOwn .discarded tp)
        (by sep_perm) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone entry-`sp`-pinned Cert 1 cyclic soundness theorem
    (`NoTpidrAtSp_liveVeneers`). -/
theorem arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc)
          (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec) := by
      exact fun _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack
            (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn := by
  have hGen := arm64AtomBridge_goLowerSoundTermOptGen (hNoStxr := hNoStxr) none (svcNoTpidr := false) onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack
    hcc hPres hCode hVen hChk
    (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls))))
    (fun d hd _ => hStackLe d hd) (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hGoTailZero hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd
    hCalls hTailCalls hIndCalls hDataRefs hSyms hGotRefs hGotPairs hTlsDescRefs hJumpTablesExt
  intro tp rb cap post tailPost hSpAl hSp8 hCap
  have hReach := hGen tp rb cap post tailPost hSpAl hSp8 hCap
  simp only [tpidrOpt] at hReach
  exact ⟨frameChunksAbAt rb.sp (-(hints.frameSize : Int) - 8) hints.chunks, ⟨hSpAl, rfl⟩,
    Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Go `ABIInternal` `-8(sp)` red-zone entry-`sp`-pinned Cert 1 cyclic soundness theorem
    (`NoTpidrAtSp`). -/
theorem arm64AtomBridge_goLowerSoundTermNoTpidrAtSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.goInternalPreserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomGo atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc)
          (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec))
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec) := by
      exact fun _ _ _ _ _ h => False.elim (no_tailCall_of_blocks_all (by decide) h))
    (hGoTailZero : frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0 := by
      first
      | (intro h; exact absurd (by decide : frameChunksNoLocalAllocas hints.chunks = true) (by rw [h]; decide))
      | (intro _ _ _ hJmp _; exact absurd hJmp (by decide))
      | (intro _ _ hMem _ _; cases hMem))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack
            (goFrameChunksCallerSp hints.frameSize hints.chunks ab) spec) := by
      intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
      intro _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hNoIndCallees : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      GoFrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack)
      (fun sp0 ab => GoFrameChunksAbLayoutAt sp0 hints.frameSize hints.chunks ab) fn :=
  arm64AtomBridge_goLowerSoundTermNoTpidrAtSp_liveVeneers (hNoStxr := hNoStxr) onExit atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hNoTls hTailCalls hGoTailZero hDataRefs hIndCalls
    hGotRefs hSyms hGotPairs hTlsDescRefs
    hNoTailAlloc hNoIndCallees hNoIndExt hNoTailInd hJumpTablesExt

/-- Core placement-generic Cert 1 total-correctness lowering bridge with dual-exit non-local
    unwind support (`UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩`).
    Consumes the existing `checkArm64AtomAtOff = true` certificate unchanged and reclaims the
    function's own stack frame into `StackBelow rb.sp cap` on both normal return and unwind. -/
theorem arm64AtomBridge_abiLowerSoundTermUnwindOptCore
    (entryOff : Nat) (tpidrMode : Option Dfrac)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomAtOff entryOff atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTopLe :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           (match tpidrMode with | none => emp | some q => tpidrOwn q tp))
          (fun pc' =>
            ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗
              (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
             (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
           (match tpidrMode with | none => emp | some q => tpidrOwn q tp)) := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64AtomAtOff checkArm64AtomHeaderForAt at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  have hAt := arm64AtomBridge_abiLowerSoundTermOptGenAt (hNoStxr := hNoStxr) entryOff tpidrMode false (svcNoTpidr := false)
    (outerFlavor := .sysv) onExit onUnwind atom pl ctx ccTable cc hints fn envCtx
    (fun ab tailPost rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen) hChk hNoTp (Or.inr hNoSvc)
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndStackLe hTailIndStackLe hIndExtStackLe
    (fun d hd => Nat.le_trans (hIndExtStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => by simp [hNoTailInd] at hd)
    (fun ab tailPost rets _ hNoAlloc => by
      have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
      have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
      rw [hAlEmp]
      exact bupd_mono (Entails.of_eq (emp_sepConj _)))
    (fun _ _ _ _ hNe => absurd hNoTailInd hNe)
    hCalls
    (Or.inl ⟨hTailTopLe, hNoTailAlloc, hTailCalls, fun _ _ _ _ => Entails.rfl⟩)
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hAb hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls ab desc calleeCc targetPc spec hAb hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans hf UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    hCallsInd hCallsIndExt
    (fun _ _ _ _ _ _ _ hd => by simp [hNoTailInd] at hd)
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  by_cases hSpLt : rb.sp.toNat < hints.frameSize + maxCalleeStack
  · refine ⟨frameChunksAb 0xfffffffffffffff0#64 hints.frameSize hints.chunks,
      ⟨0xfffffffffffffff0#64, by decide, fun h => h, rfl⟩, ?_⟩
    rw [reaches_iff_reachesEff_erased]
    apply reachesEff_of_wpAtEff
    refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hCap)) ?_
    refine Entails.trans (Q := ⌜hints.frameSize + maxCalleeStack ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
      (pure_sepConj_elim_left fun hLe => by omega)
  · have hReach := hAt tp rb cap post tailPost hSpAl hCap
    refine ⟨frameChunksAb rb.sp hints.frameSize hints.chunks,
      ⟨rb.sp, hSpAl, fun _ => by omega, rfl⟩, ?_⟩
    cases tpidrMode <;> simpa [tpidrOpt, PresRel] using hReach

end -- public section

end ProofLib.Arm64.V4
