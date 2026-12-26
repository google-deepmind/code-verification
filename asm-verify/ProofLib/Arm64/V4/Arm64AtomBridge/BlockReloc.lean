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
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
public import ProofLib.Arm64.V4.Arm64AtomBridge.BlockHyps

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRetCore
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRet
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepJumpTable
import ProofLib.Arm64.V4.Arm64AtomBridge.StepLdstExt
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepPrefixGo
import ProofLib.Arm64.V4.Arm64AtomBridge.StepReloc
import ProofLib.Arm64.V4.Arm64AtomBridge.StepTailStandalone

/-!
# `Arm64AtomBridge.BlockReloc`

Internal relocation-step and branch/switch/term cases for `checkArm64AtomBlockInsns_sound`.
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

local macro "fwd_ih_u" x:ident : term =>
  `(fun m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 hOff =>
    $x m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 (hOff := by first | exact hOff | exact ⟨hOff.1, by omega⟩))

private theorem checkArm64AtomStandaloneReloc_step_full
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {off : Nat} {r : RelocSite}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hChk : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  cases hSimd : isStandaloneSimdLdst r.kind (word32OfBytesLE atom.bytes off) with
  | false =>
      exact checkArm64AtomStandaloneReloc_step (useTpidr := false) hAlignAtom hCode hRel hSimd
        hChk hDataRefs hCont
  | true =>
      have hExt := checkArm64AtomStandaloneReloc_simd_to_ext hRel hSimd hChk
      exact checkArm64AtomLdstLo12Ext_step (hints := { hints with syms := [], gotPairs := [] })
        hAlignAtom hCode hExt hDataRefs (by intro _ h; cases h) (by intro _ h; cases h)
        (fun s' env' tr' => by
          have hStepRelEq :
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' =
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' := by
            simp only [L1StepRel, arm64L0MachineOpt_leakRes_erased]
          rw [hStepRelEq]
          exact hCont s' env')

public section

theorem checkArm64AtomBlockInsns_sound_reloc_jmp
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hD64Empty : d64Spills.isEmpty = true)
    (hTailChk : checkArm64AtomTailJump26 atom ccTable cc hints
      (frameChunksInitSlots hints.frameBaseOff hints.chunks)
      curOff r st freeSlots remOps term = true) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hAlignAtom := H.hAlignAtom
  have hSp0Al := H.hSp0Al
  have hRedSp := H.hRedSp
  have hGoOuter := H.hGoOuter
  have hCap := H.hCap
  have hTailStackLe := H.hTailStackLe
  have hTailAllocStackLe := H.hTailAllocStackLe
  have hPres := H.hPres
  have hExact := H.hExact
  have hChunksAlloc := H.hChunksAlloc
  have hReclaim := H.hReclaim
  have hTopSplit := H.hTopSplit
  have hCode := H.hCode
  have hVen := H.hVen
  have hTailMode := H.hTailMode
  cases exactPres with
  | true =>
      have hCalNil := (hExact rfl).1
      have hTailAllocNil := (hExact rfl).2.2.2.1
      cases remOps <;> cases term <;>
        simp [checkArm64AtomTailJump26, checkArm64AtomTailJump26Alloc, hCalNil, hTailAllocNil] at hTailChk
  | false =>
      have hD64Nil : d64Spills = [] := List.isEmpty_iff.mp hD64Empty
      cases remOps with
      | cons _ _ => simp [checkArm64AtomTailJump26, checkArm64AtomTailJump26Alloc] at hTailChk
      | nil =>
          cases term with
          | tailCall sym ccId argVars =>
              have hStep :
                  (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState env tr s ∗
                    StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                    frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
                    freeSlotsRes rb0.sp freeSlots ∗
                    tpidrOpt tpidrMode tp ∗
                    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env) ⊢
                  WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
                rcases hTailMode rfl with ⟨hTailTopLe, hGoTailZero, hNoTailAlloc, hTailDirectCalls, hGoTailDirectCalls, hTailExit⟩ | ⟨hNotGo, hTailReclaimCalls, hTailAllocCalls, hTailReclaimPost⟩
                · exact checkArm64AtomTailJump26_step (useTpidr := false) (outerFlavor := outerFlavor)
                    (atom := atom) (pl := pl) (ctx := ctx)
                    (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
                    (off := curOff) (r := r) (st := st) (freeSlots := freeSlots)
                    (sym := sym) (ccId := ccId) (argVars := argVars)
                    (onExit := onExit) (callUnwind := v4CallUnwind fn.allocas ab onUnwind)
                    (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                    (maxCalleeStack := maxCalleeStack) (calleeStack := calleeStack)
                    (ab := ab) (fs := fs) (blkId := blkId) (env := env) (tr := tr) (s := s)
                    (PadRes := frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks)
                    (frameRes := tpidrOpt tpidrMode tp)
                    (jump := jump) (post := post) (tailPost := tailPost) (cont := cont)
                    hAlignAtom hSp0Al hRedSp hCap hTailStackLe hTailTopLe hGoTailZero hGoOuter
                    (hPres rfl) hChunksAlloc hReclaim
                    hTopSplit hCompat hRel hCode (hVen rfl) (by simpa using hLive 0 (Nat.zero_lt_succ n)) hTailChk
                    hNoTailAlloc
                    (fun hNG desc calleeCc sig spec hd hSym hCcId hcc hsig hcall =>
                      hTailDirectCalls hNG desc calleeCc sig spec
                        ⟨argVars, by rw [hSym, hCcId]⟩ hd hcc hsig hcall)
                    (fun hGo desc calleeCc spec hd hSym hCcId hcc hfl hcall =>
                      hGoTailDirectCalls hGo desc calleeCc spec
                        ⟨argVars, by rw [hSym, hCcId]⟩ hd hcc hfl hcall)
                    (fun pc' rb' hPc' hCs =>
                      Entails.trans (by simp [arm64TpidrOwnOpt]; sep_perm) (hTailExit pc' rb' hPc' hCs))
                    (fun _ pc' => by
                      rw [v4CallUnwind_eq]
                      cases trackSlots with
                      | false =>
                          refine Entails.trans (Q := onUnwind pc' ∗ _) (by sep_perm) ?_
                          exact Entails.trans (sepConj_mono_left _ (H.hUnwindFalse rfl pc'))
                            (pure_sepConj_elim_left False.elim)
                      | true =>
                          refine Entails.trans ?_ (H.hUnwindExit rfl pc')
                          rw [← hReclaim]; simp only [arm64TpidrOwnOpt]; sep_perm)
                · have hRec' : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                      allocaRes fn.allocas ab ∗
                      frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                      freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
                      StackBelow rb0.sp cap := by
                    simpa [Arm64AtomHints.stackRemBase, Arm64AtomHints.frameBaseOff,
                      Arm64AtomHints.stackEntryBase, hNotGo] using hReclaim
                  have hChk' : checkArm64AtomTailJump26 atom ccTable cc hints
                      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
                      curOff r st freeSlots [] (.tailCall sym ccId argVars) = true := by
                    simpa [Arm64AtomHints.frameBaseOff, hNotGo] using hTailChk
                  simpa [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, Arm64AtomHints.frameBaseOff, hNotGo] using
                    checkArm64AtomTailJump26_step_reclaim (useTpidr := false) (outerFlavor := outerFlavor)
                      (atom := atom) (pl := pl) (ctx := ctx)
                      (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
                      (off := curOff) (r := r) (st := st) (freeSlots := freeSlots)
                      (sym := sym) (ccId := ccId) (argVars := argVars)
                      (onExit := onExit) (tailUnwind := onUnwind)
                      (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                      (maxCalleeStack := maxCalleeStack) (calleeStack := calleeStack)
                      (tailAllocStack := tailAllocStack)
                      (ab := ab) (fs := fs) (blkId := blkId) (env := env) (tr := tr) (s := s)
                      (PadRes := frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks)
                      (frameRes := tpidrOpt tpidrMode tp)
                      (jump := jump) (post := post) (tailPost := tailPost) (cont := cont)
                      hNotGo hAlignAtom hSp0Al hCap hTailStackLe hTailAllocStackLe (hPres rfl) hRec'
                      hCompat hRel hCode (hVen rfl) (by simpa using hLive 0 (Nat.zero_lt_succ n)) hChk'
                      (fun desc calleeCc sig spec hEmp hd hSym hCcId hcc hsig hcall =>
                        hTailReclaimCalls desc calleeCc sig spec hEmp
                          ⟨argVars, by rw [hSym, hCcId]⟩ hd hcc hsig hcall)
                      (fun desc calleeCc sig spec hd hSym hCcId hcc hsig hcall =>
                        hTailAllocCalls desc calleeCc sig spec
                          ⟨argVars, by rw [hSym, hCcId]⟩ hd hcc hsig hcall)
                      (fun pc' rb' hPc' hCs =>
                        Entails.trans (by simp [arm64TpidrOwnOpt]; sep_perm) (hTailReclaimPost pc' rb' hPc' hCs))
                      (fun pc' => by
                        cases trackSlots with
                        | false =>
                            refine Entails.trans (Q := onUnwind pc' ∗ _) (by sep_perm) ?_
                            exact Entails.trans (sepConj_mono_left _ (H.hUnwindFalse rfl pc'))
                              (pure_sepConj_elim_left False.elim)
                        | true =>
                            have hExitU := H.hUnwindExit rfl pc'
                            simp only [Arm64AtomHints.stackEntryBase, hNotGo] at hExitU
                            exact Entails.trans (by simp only [arm64TpidrOwnOpt]; sep_perm) hExitU)
              refine Entails.trans ?_ hStep
              rw [hD64Nil]; simp only [wpOps, d64SpillsRes, wpTerm_arm64V4ArchOpt_eq]; sep_perm
          | _ => simp [checkArm64AtomTailJump26, checkArm64AtomTailJump26Alloc] at hTailChk

theorem checkArm64AtomBlockInsns_sound_reloc_adrp
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hJmpF : (r.kind == .jump26) = false)
    (hAdrp : (r.kind == .adrpHi21) = true)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (hJump : (∃ scrut arms, term = .switch scrut arms none) →
      ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bh →
      FsCompatOpt exactPres rb0 ab fs →
      SlotPermInv trackSlots hints bh.saved bh.retState bh.freeSlots bh.d64Spills →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        d64SpillsRes fs bh.d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hAlignAtom := H.hAlignAtom
  have hCode := H.hCode
  have hDataRefs := H.hDataRefs
  have hSyms := H.hSyms
  have hGotPairs := H.hGotPairs
  have hJumpTablesExt := H.hJumpTablesExt
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hNextPc8 : (base + BitVec.ofNat 64 curOff) + 8#64 = base + BitVec.ofNat 64 (curOff + 8) := blockInsns_nextPc base curOff 8
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hLive8 : ∀ {n'}, n = n' + 1 → ∀ i < n', isLiveAtomOffset hints (curOff + 8 + i * 4) := fun {n'} hn => blockInsns_liveShift (m := n') (k := 2) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hNoD64_8 : ∀ {n'}, n = n' + 1 → exactPres = true → ∀ i < n', (relocSiteAt atom.relocs (curOff + 8 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 8 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := fun {n'} hn => blockInsns_noD64Shift (m := n') (k := 2) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  unfold checkArm64AtomBlockInsnsSlow at hChk
  simp only [hRel, hJmpF, hAdrp, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases hJt : ((n == 5) && remOps.isEmpty &&
      checkArm64AtomJumpTable atom cc hints (mcfgOfBase 0#64 fn.entry hints.blocks) curOff st term) = true
  · simp only [hJt, ↓reduceIte, Bool.and_eq_true] at hChk
    rcases hChk with ⟨hTermFs, hTermD64⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hJt
    rcases hJt with ⟨⟨_, hOpsNil⟩, hJtChk⟩
    subst hOpsNil
    cases term with
    | switch scrut arms defOpt =>
        cases defOpt with
        | some _ => simp [checkArm64AtomJumpTable] at hJtChk
        | none =>
            let R := d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
            have hFrameTerm := wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost
              R (.switch scrut arms none) env
            have hStep := checkArm64AtomJumpTable_step (useTpidr := false) (exactPres := exactPres)
              (atom := atom) (pl := pl) (ctx := ctx) (cc := cc) (hints := hints) (fn := fn)
              (off := curOff) (st := st) (scrut := scrut) (arms := arms)
              (onExit := onExit) (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
              (ab := ab) (fs := fs) (blkId := blkId)
              (jump := fun b vs => R ∗ jump b vs)
              (post := fun vs => R ∗ post vs)
              (tailPost := fun vs => R ∗ tailPost vs)
              (freeSlots := freeSlots) (env := env) (tr := tr) (s := s) (cont := cont)
              hAlignAtom hCompat hCode hDataRefs hJumpTablesExt hJtChk hTermFs
              (fun tgt tgtArgs bh tr' s' hMem hBh hComp => by
                have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
                have hEdgeSr := checkArm64AtomJumpTable_edge_saved_ret hJtChk hMem hBh
                have hSlots' := slotPerm_of_edge hSlots hEdgeSr.1 hEdgeSr.2 hTermFs hTermD64 hMem hBh
                refine Entails.trans ?_ (hJump ⟨scrut, arms, rfl⟩ tgt tgtArgs bh fs tr' s' hMem hBh hComp hSlots')
                dsimp only [R]; rw [hPermD]; sep_perm)
            refine Entails.trans ?_ hStep
            simp only [wpOps, wpTerm_arm64V4ArchOpt_eq]
            refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                  st.locMap st.savedMap st.retState env tr s ∗
                (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                  frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
                freeSlotsRes rb0.sp freeSlots ∗
                (R ∗ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.switch scrut arms none) env))
              (by dsimp only [R, StackRem]; sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ hFrameTerm)))
    | _ => simp [checkArm64AtomJumpTable] at hJtChk
  · have hJtF : ((n == 5) && remOps.isEmpty &&
        checkArm64AtomJumpTable atom cc hints (mcfgOfBase 0#64 fn.entry hints.blocks) curOff st term) = false :=
      Bool.eq_false_iff.mpr hJt
    simp only [hJtF, Bool.false_eq_true, ↓reduceIte] at hChk
    cases hSingleChk : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
    | some p =>
        rcases p with ⟨st', opsRest⟩
        simp only [hSingleChk] at hChk
        have hSubR : ∀ o ∈ opsRest, o ∈ remOps := checkArm64AtomSingleAdrp_ops_sub hSingleChk
        have hPair : relaxableAdrpAddAt atom curOff = none := by
          have hS := hSingleChk
          unfold checkArm64AtomSingleAdrp at hS
          rw [hRel] at hS; dsimp only at hS
          split at hS
          · rename_i hCond
            simp only [Bool.and_eq_true, isStandaloneRelocOffset, Option.isNone_iff_eq_none] at hCond
            exact hCond.1.1.1.1
          · cases hS
        have hNoTpRest : tpidrMode = none →
            checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
            opsRest.all (fun op => !opUsesTlsBase op) = true := fun hF =>
          (hNoTp hF).imp
            (fun h => by unfold checkAtomNoMrsTpidrBlockInsnsSlow at h; simpa only [hRel, hJmpF, hAdrp, hPair, Bool.false_eq_true, ↓reduceIte] using h)
            (hSubAll hSubR)
        have hNoSvcRest : svcNoTpidr = true ∨
            tpidrMode = some .discarded ∨
            (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
            opsRest.all (fun op => !opUsesSyscall op) = true := by
          rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
          · exact Or.inl hS0
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩))
            unfold checkAtomNoTpidrBlockInsnsSlow at hT
            simpa only [hRel, hJmpF, hAdrp, hPair, Bool.false_eq_true, ↓reduceIte] using hT
          · exact Or.inr (Or.inr (Or.inr (hSubAll hSubR hS)))
        rcases checkArm64AtomSingleAdrp_prefix hSingleChk with ⟨pfx, hRemEq, hSinglePfx⟩
        let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        dsimp only [BlockInsnsGoal]
        rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) pfx env _))))))) ?_
        refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
          (checkArm64AtomSingleAdrp_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
            (cc := cc) (hints := hints) (off := curOff)
            (st := st) (st' := st') (remOps := pfx) (opsRest := [])
            (onExit := onExit) (envCtx := envCtx) (tp := tp)
            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
            (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            (cont := cont) hAlignAtom hCode hSinglePfx hDataRefs hSyms hGotPairs
            (fun s' env' => by
              rw [hNextPc]
              simp only [wpOps]
              exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSingleAdrp_saved_ret hSingleChk))
                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk hNoTpRest hNoSvcRest)))
    | none =>
        simp only [hSingleChk] at hChk
        cases n with
        | zero => simp at hChk
        | succ n' =>
            cases remOps with
            | nil => simp at hChk
            | cons op opsRest =>
                cases hAdrpChk : checkArm64AtomAdrpAdd atom cc hints curOff r st op with
                | none => simp only [hAdrpChk] at hChk; simp at hChk
                | some st' =>
                    simp only [hAdrpChk] at hChk
                    have hSubR : ∀ o ∈ opsRest, o ∈ (op :: opsRest) := fun _ ho => List.mem_cons_of_mem _ ho
                    have hRel2Pair : relaxableAdrpAddAt atom curOff = none →
                        ∃ r2, relocSiteAt atom.relocs (curOff + 4) = some r2 ∧ r2.kind = .addLo12 := fun hPair => by
                      have hA := hAdrpChk
                      unfold checkArm64AtomAdrpAdd at hA
                      split at hA
                      · cases hA
                      · cases hR2 : relocSiteAt atom.relocs (curOff + 4) with
                        | none => rw [hR2] at hA; cases hA
                        | some r2 =>
                            rw [hR2] at hA; dsimp only at hA
                            split at hA
                            · rename_i hHdrs
                              simp only [Bool.and_eq_true, beq_iff_eq] at hHdrs
                              exact ⟨r2, rfl, hHdrs.1.1.1.1.2⟩
                            · cases hA
                    have hNoMrsTpStep : checkAtomNoMrsTpidrBlockInsnsSlow atom (n' + 2) curOff = true →
                        checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 8) = true := by
                      intro h
                      unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
                      simp only [hRel, hJmpF, hAdrp, Bool.false_eq_true, ↓reduceIte] at h
                      cases hPair : relaxableAdrpAddAt atom curOff with
                      | some _ => simpa only [hPair] using h
                      | none =>
                          rw [hPair] at h
                          rcases hRel2Pair hPair with ⟨r2, hR2, hK2⟩
                          unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
                          have hOff8 : curOff + 4 + 4 = curOff + 8 := by omega
                          simpa [hR2, hK2, hOff8] using h
                    have hNoTpStep : checkAtomNoTpidrBlockInsnsSlow atom (n' + 2) curOff = true →
                        checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 8) = true := by
                      intro h
                      unfold checkAtomNoTpidrBlockInsnsSlow at h
                      simp only [hRel, hJmpF, hAdrp, Bool.false_eq_true, ↓reduceIte] at h
                      cases hPair : relaxableAdrpAddAt atom curOff with
                      | some _ => simpa only [hPair] using h
                      | none =>
                          rw [hPair] at h
                          rcases hRel2Pair hPair with ⟨r2, hR2, hK2⟩
                          unfold checkAtomNoTpidrBlockInsnsSlow at h
                          have hOff8 : curOff + 4 + 4 = curOff + 8 := by omega
                          simpa [hR2, hK2, hOff8] using h
                    have hNoTpRest : tpidrMode = none →
                        checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 8) = true ∨
                        opsRest.all (fun o => !opUsesTlsBase o) = true :=
                      fun hF => (hNoTp hF).imp hNoMrsTpStep (hSubAll hSubR)
                    have hNoSvcRest : svcNoTpidr = true ∨
                        tpidrMode = some .discarded ∨
                        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 8) = true) ∨
                        opsRest.all (fun o => !opUsesSyscall o) = true := by
                      rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                      · exact Or.inl hS0
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr (Or.inl ⟨hN, hNoTpStep hT⟩))
                      · exact Or.inr (Or.inr (Or.inr (hSubAll hSubR hS)))
                    let FrameAdrp := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                    have hStep := checkArm64AtomAdrpAdd_step (useTpidr := false)
                      (atom := atom) (pl := pl) (ctx := ctx)
                      (cc := cc) (hints := hints) (off := curOff) (r1 := r)
                      (st := st) (st' := st') (op := op)
                      (onExit := onExit) (envCtx := envCtx) (tp := tp)
                      (fs := fs) (env := env) (tr := tr) (s := s)
                      (k := fun env' => FrameAdrp ∗
                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) opsRest env' (fun env'' =>
                            wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                      (cont := cont)
                      hAlignAtom hRel hCode hDataRefs hSyms hAdrpChk
                      (fun s' env' tr' => by
                        rw [hNextPc8]
                        refine Entails.trans (by dsimp only [FrameAdrp, StackRem]; sep_perm)
                          (ih n' (by omega) (curOff + 8) st' freeSlots d64Spills opsRest fs env' tr' s'
                            hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomAdrpAdd_saved_ret hAdrpChk))
                            (fun o ho => hOpsSub o (hSubR o ho)) (hLive8 rfl) (hNoD64_8 rfl)
                            hChk hNoTpRest hNoSvcRest))
                    have hFrameOp :
                        (FrameAdrp ∗
                          wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                            (fun out _ => onExit out) op env (fun env' =>
                              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                (fun out _ => onExit out) opsRest env' (fun env'' =>
                                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ⊢
                        wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) op env (fun env' =>
                            FrameAdrp ∗
                            wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) opsRest env' (fun env'' =>
                                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) :=
                      Entails.trans (sepConj_mono_right _
                        (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) op env _))
                        (wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          (fun R0 nr0 args0 k0 =>
                            arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                          FrameAdrp op env _)
                    refine Entails.trans ?_ hStep
                    simp only [wpOps]
                    refine Entails.trans (by dsimp only [FrameAdrp, StackRem]; sep_perm)
                      (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))

end -- public section

private theorem checkArm64AtomBlockInsns_sound_reloc_standFallback
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hJmpF : (r.kind == .jump26) = false)
    (hAdrpF : (r.kind == .adrpHi21) = false)
    (st' : Arm64StepState) (opsRest : List Op)
    (hStandChk : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps = some (st', opsRest))
    (hChkRest : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n (curOff + 4) st' freeSlots d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hAlignAtom := H.hAlignAtom
  have hCode := H.hCode
  have hDataRefs := H.hDataRefs
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hNoMrsTpStep4 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hNoTpStep4 : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp hNoMrsTpStep4 (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨
        tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, hNoTpStep4 hT⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  have hSubR := checkArm64AtomStandaloneReloc_ops_sub hStandChk
  rcases checkArm64AtomStandaloneReloc_prefix hStandChk with ⟨pfx, hRemEq, hStandPfx⟩
  let kRest := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
    (fun out _ => onExit out) opsRest env' (fun env'' =>
      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
  let FrameStand :=
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
  have hStep :
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
          (fun out _ => onExit out) pfx env kRest) ⊢
      (arm64L0MachineOpt false).wpAtEffAt (fun out _ => onExit out)
        (base + BitVec.ofNat 64 curOff)
        ((base + BitVec.ofNat 64 curOff) + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
          kRest env') := by
    exact checkArm64AtomStandaloneReloc_step_full (atom := atom) (pl := pl)
      (ctx := ctx) (cc := cc) (hints := hints) (off := curOff) (r := r)
      (st := st) (st' := st') (remOps := pfx) (opsRest := [])
      (onExit := onExit) (envCtx := envCtx) (tp := tp) (fs := fs)
      (env := env) (tr := tr) (s := s)
      (k := kRest)
      (cont := fun pc' =>
        ⌜pc' = (base + BitVec.ofNat 64 curOff) + 4#64⌝ ∗
        ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
          kRest env')
      hAlignAtom hCode hRel hStandPfx hDataRefs
      (fun s' env' => by
        simp only [wpOps]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine Entails.trans ?_ (wpAtEff_of_reachesEff
          (reachesEffG_refl (A := arm64EffHoareArch)
            (onExit := fun out _ => onExit out)
            (pc := (base + BitVec.ofNat 64 curOff) + 4#64)
            (P := ∃ₛ s'' : _root_.Arm64.State, ∃ₛ env'' : List Val,
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr s'' ∗
              kRest env'')))
        refine Entails.trans ?_
          (sepExists_intro (fun s'' : _root_.Arm64.State => ∃ₛ env'' : List Val,
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
              (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr s'' ∗
            kRest env'') s')
        exact sepExists_intro (fun env'' : List Val =>
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr s' ∗
          kRest env'') env')
  have hDupL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
    haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
      l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
    exact Entails.of_eq (pers_dup _)
  dsimp only [BlockInsnsGoal]
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
        (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
      kRest env') ∗
      FrameStand) ?_ ?_
  · rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
    refine Entails.trans (sepConj_mono_left _ hDupL1) ?_
    refine Entails.trans (Q :=
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
         (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
       wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
         (fun out _ => onExit out) pfx env kRest) ∗
      FrameStand)
      (by dsimp only [FrameStand, StackRem, kRest]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left FrameStand (sepConj_mono_right _ (sepConj_mono_right _
      (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
        (fun out _ => onExit out) pfx env kRest)))) ?_
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStand hStep
  · rw [hNextPc]
    simp only [sepExists_sepConj_left]
    apply sepExists_elim; intro s'
    apply sepExists_elim; intro env'
    refine Entails.trans ?_
      (by
        rw [arm64L0MachineOpt_wpAtEff_eq]
        exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
          hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomStandaloneReloc_saved_ret hStandChk))
          (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkRest
          (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
    dsimp only [FrameStand, StackRem, kRest]; sep_perm

public section

theorem checkArm64AtomBlockInsns_sound_reloc_lo12
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hJmpF : (r.kind == .jump26) = false)
    (hAdrpF : (r.kind == .adrpHi21) = false)
    (hLo : (r.kind == .addLo12) = true ∨ (lo12RelocScale? r.kind).isSome = true)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hAlignAtom := H.hAlignAtom
  have hCode := H.hCode
  have hDataRefs := H.hDataRefs
  have hSyms := H.hSyms
  have hGotPairs := H.hGotPairs
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hNoMrsTpStep4 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hNoTpStep4 : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp hNoMrsTpStep4 (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨
        tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, hNoTpStep4 hT⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  have hStandFallback : ∀ (st' : Arm64StepState) (opsRest : List Op),
      checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps = some (st', opsRest) →
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots hints.frameBaseOff hints.chunks) term n (curOff + 4)
        st' freeSlots d64Spills opsRest = true →
      BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := fun st' opsRest hStandChk hChkRest =>
    checkArm64AtomBlockInsns_sound_reloc_standFallback H n curOff st freeSlots d64Spills remOps fs env tr s r
      hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hRel hJmpF hAdrpF st' opsRest hStandChk hChkRest (fwd_ih_u ih)
  unfold checkArm64AtomBlockInsnsSlow at hChk
  simp only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases hAddLo : (r.kind == .addLo12) = true
  · simp only [hAddLo, ↓reduceIte] at hChk
    cases hAddChk : checkArm64AtomSingleAddLo12 atom cc hints curOff st remOps with
    | none =>
        simp only [hAddChk] at hChk
        cases hStandChk : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
        | none => simp only [hStandChk] at hChk; cases hChk
        | some p =>
            rcases p with ⟨st', opsRest⟩
            simp only [hStandChk] at hChk
            exact hStandFallback st' opsRest hStandChk hChk
    | some p =>
        rcases p with ⟨st', opsRest⟩
        simp only [hAddChk] at hChk
        have hSubR := checkArm64AtomSingleAddLo12_ops_sub hAddChk
        rcases checkArm64AtomSingleAddLo12_prefix hAddChk with ⟨pfx, hRemEq, hAddPfx⟩
        let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        dsimp only [BlockInsnsGoal]
        rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) pfx env _))))))) ?_
        refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
          (checkArm64AtomSingleAddLo12_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
            (cc := cc) (hints := hints) (off := curOff)
            (st := st) (st' := st') (remOps := pfx) (opsRest := [])
            (onExit := onExit) (envCtx := envCtx) (tp := tp)
            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
            (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            (cont := cont) hAlignAtom hCode hAddPfx hDataRefs hSyms
            (fun s' env' => by
              rw [hNextPc]; simp only [wpOps]
              exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSingleAddLo12_saved_ret hAddChk))
                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                  (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
  · have hAddLoF : (r.kind == .addLo12) = false := Bool.eq_false_iff.mpr hAddLo
    simp only [hAddLoF, Bool.false_eq_true, ↓reduceIte] at hChk
    have hLdst : (lo12RelocScale? r.kind).isSome = true := hLo.resolve_left hAddLo
    simp only [hLdst, ↓reduceIte] at hChk
    cases hLdstChk : checkArm64AtomLdstLo12 atom cc hints curOff st remOps with
    | some p =>
        rcases p with ⟨st', opsRest⟩
        simp only [hLdstChk] at hChk
        have hSubR := checkArm64AtomLdstLo12_ops_sub hLdstChk
        rcases checkArm64AtomLdstLo12_prefix hLdstChk with ⟨pfx, hRemEq, hLdstPfx⟩
        let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        dsimp only [BlockInsnsGoal]
        rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) pfx env _))))))) ?_
        refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
          (checkArm64AtomLdstLo12_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
            (cc := cc) (hints := hints) (off := curOff)
            (st := st) (st' := st') (remOps := pfx) (opsRest := [])
            (onExit := onExit) (envCtx := envCtx) (tp := tp)
            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
            (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            (cont := cont) hAlignAtom hCode hLdstPfx hDataRefs hSyms
            (fun s' env' tr' => by
              rw [hNextPc]; simp only [wpOps]
              exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomLdstLo12_saved_ret hLdstChk))
                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                  (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
    | none =>
        simp only [hLdstChk] at hChk
        cases hExtChk : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
        | some p =>
            rcases p with ⟨st', opsRest⟩
            simp only [hExtChk] at hChk
            have hSubR := checkArm64AtomLdstLo12Ext_ops_sub hExtChk
            rcases checkArm64AtomLdstLo12Ext_prefix hExtChk with ⟨pfx, hRemEq, hExtPfx⟩
            let kRest := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
            let FrameL := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
            let FrameOut := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ FrameL
            have hDupL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
              haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
              exact Entails.of_eq (pers_dup _)
            have hStep2 := checkArm64AtomLdstLo12Ext_step (atom := atom) (pl := pl) (ctx := ctx)
              (cc := cc) (hints := hints) (off := curOff) (st := st) (st' := st')
              (remOps := pfx) (opsRest := [])
              (onExit := onExit) (envCtx := envCtx) (tp := tp)
              (fs := fs) (env := env) (tr := tr) (s := s)
              (k := kRest)
              (cont := fun pc' => ⌜pc' = (base + BitVec.ofNat 64 curOff) + 4#64⌝ ∗
                ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                  kRest env')
              hAlignAtom hCode hExtPfx hDataRefs hSyms hGotPairs
              (fun s' env' tr' => by
                simp only [wpOps]
                refine Entails.trans (sepConj_elim_right _ _) ?_
                refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
                refine Entails.trans ?_
                  (sepExists_intro (fun s'' : _root_.Arm64.State => ∃ₛ env'' : List Val, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr'' s'' ∗
                    kRest env'') s')
                refine Entails.trans ?_
                  (sepExists_intro (fun env'' : List Val => ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr'' s' ∗
                    kRest env'') env')
                exact sepExists_intro (fun tr'' : List (AsmCore.Effect RegWidth) =>
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr'' s' ∗
                  kRest env') tr')
            dsimp only [BlockInsnsGoal]
            rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
            refine Entails.trans (sepConj_mono_left _ hDupL1) ?_
            refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                  st.locMap st.savedMap st.retState env tr s ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  pfx env kRest) ∗ FrameOut)
              (by dsimp only [FrameOut, FrameL, StackRem, kRest]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left FrameOut (sepConj_mono_right _ (sepConj_mono_right _
              (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) pfx env kRest)))) ?_
            refine Entails.trans (sepConj_mono_left FrameOut hStep2) ?_
            refine Entails.trans (wpAtEff_frame FrameOut) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'; rw [hNextPc]
            simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
            exact Entails.trans (by dsimp only [FrameOut, FrameL, StackRem, kRest]; sep_perm)
              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomLdstLo12Ext_saved_ret hExtChk))
                (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
        | none =>
            simp only [hExtChk] at hChk
            cases hStandChk : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
            | none => simp only [hStandChk] at hChk; cases hChk
            | some p =>
                rcases p with ⟨st', opsRest⟩
                simp only [hStandChk] at hChk
                exact hStandFallback st' opsRest hStandChk hChk

theorem checkArm64AtomBlockInsns_sound_reloc_got
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hJmpF : (r.kind == .jump26) = false)
    (hAdrpF : (r.kind == .adrpHi21) = false)
    (hAddLoF : (r.kind == .addLo12) = false)
    (hLdstF : (lo12RelocScale? r.kind).isSome = false)
    (hGot : (r.kind == .adrGotPage) = true ∨ (r.kind == .ld64GotLo12Nc) = true)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hAlignAtom := H.hAlignAtom
  have hCode := H.hCode
  have hDataRefs := H.hDataRefs
  have hSyms := H.hSyms
  have hGotRefs := H.hGotRefs
  have hGotPairs := H.hGotPairs
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hNextPc8 : (base + BitVec.ofNat 64 curOff) + 8#64 = base + BitVec.ofNat 64 (curOff + 8) := blockInsns_nextPc base curOff 8
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hLive8 : ∀ {n'}, n = n' + 1 → ∀ i < n', isLiveAtomOffset hints (curOff + 8 + i * 4) := fun {n'} hn => blockInsns_liveShift (m := n') (k := 2) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hNoD64_8 : ∀ {n'}, n = n' + 1 → exactPres = true → ∀ i < n', (relocSiteAt atom.relocs (curOff + 8 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 8 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := fun {n'} hn => blockInsns_noD64Shift (m := n') (k := 2) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hNoMrsTpStep4 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hNoTpStep4 : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp hNoMrsTpStep4 (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨
        tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, hNoTpStep4 hT⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  unfold checkArm64AtomBlockInsnsSlow at hChk
  simp only [hRel, hJmpF, hAdrpF, hAddLoF, hLdstF, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases hGotP : (r.kind == .adrGotPage) = true
  · simp only [hGotP, ↓reduceIte] at hChk
    cases hGotPChk : checkArm64AtomAdrpGot atom cc hints curOff st remOps with
    | some p =>
        rcases p with ⟨st', opsRest⟩
        simp only [hGotPChk] at hChk
        have hSubR := checkArm64AtomAdrpGot_ops_sub hGotPChk
        rcases checkArm64AtomAdrpGot_prefix hGotPChk with ⟨pfx, hRemEq, hGotPPfx⟩
        let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        dsimp only [BlockInsnsGoal]
        rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) pfx env _))))))) ?_
        refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
          (checkArm64AtomAdrpGot_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
            (cc := cc) (hints := hints) (off := curOff)
            (st := st) (st' := st') (remOps := pfx) (opsRest := [])
            (onExit := onExit) (envCtx := envCtx) (tp := tp)
            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
            (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            (cont := cont) hAlignAtom hCode hGotPPfx hGotRefs
            (fun s' env' => by
              rw [hNextPc]; simp only [wpOps]
              exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomAdrpGot_saved_ret hGotPChk))
                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                  (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
    | none =>
        simp only [hGotPChk] at hChk
        cases hSingleChk : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
        | some p =>
            rcases p with ⟨st', opsRest⟩
            simp only [hSingleChk] at hChk
            have hSubR := checkArm64AtomSingleAdrp_ops_sub hSingleChk
            rcases checkArm64AtomSingleAdrp_prefix hSingleChk with ⟨pfx, hRemEq, hSinglePfx⟩
            let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
            dsimp only [BlockInsnsGoal]
            rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) pfx env _))))))) ?_
            refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
              (checkArm64AtomSingleAdrp_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
                (cc := cc) (hints := hints) (off := curOff)
                (st := st) (st' := st') (remOps := pfx) (opsRest := [])
                (onExit := onExit) (envCtx := envCtx) (tp := tp)
                (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
                (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) opsRest env' (fun env'' =>
                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                (cont := cont) hAlignAtom hCode hSinglePfx hDataRefs hSyms hGotPairs
                (fun s' env' => by
                  rw [hNextPc]; simp only [wpOps]
                  exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                    (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                      hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSingleAdrp_saved_ret hSingleChk))
                      (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                      (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
        | none =>
            simp only [hSingleChk] at hChk
            cases n with
            | zero => simp at hChk
            | succ n' =>
                cases hGpChk : checkArm64AtomGotPair atom cc hints curOff st remOps with
                | none => simp only [hGpChk] at hChk; cases hChk
                | some p =>
                    rcases p with ⟨st', opsRest⟩
                    simp only [hGpChk] at hChk
                    have hSubR := checkArm64AtomGotPair_ops_sub hGpChk
                    rcases checkArm64AtomGotPair_prefix hGpChk with ⟨pfx, hRemEq, hGpPfx⟩
                    have hPairEx : ∃ rdBits r1, relaxableGotPairAt atom curOff = some (rdBits, r1) := by
                      have hG := hGpChk
                      unfold checkArm64AtomGotPair at hG
                      cases remOps with
                      | nil => cases hG
                      | cons op0 r0 =>
                        cases op0 <;> try cases hG
                        next pop args =>
                        cases pop <;> try cases hG
                        cases args <;> try cases hG
                        cases r0 <;> try cases hG
                        next op1 r1 =>
                        cases op1 <;> try cases hG
                        next w1 a1 =>
                        cases w1 <;> try cases hG
                        cases a1 <;> try cases hG
                        cases hP : relaxableGotPairAt atom curOff with
                        | none => simp [hP] at hG
                        | some pr => exact ⟨pr.1, pr.2, rfl⟩
                    rcases hPairEx with ⟨rdBits, r1, hPair⟩
                    have hNoTpRest : tpidrMode = none →
                        checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 8) = true ∨
                        opsRest.all (fun o => !opUsesTlsBase o) = true :=
                      fun hF => (hNoTp hF).imp (checkAtomNoMrsTpidrBlockInsns_gotPair hPair) (hSubAll hSubR)
                    have hNoSvcRest : svcNoTpidr = true ∨
                        tpidrMode = some .discarded ∨
                        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 8) = true) ∨
                        opsRest.all (fun o => !opUsesSyscall o) = true := by
                      rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                      · exact Or.inl hS0
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr (Or.inl ⟨hN, checkAtomNoTpidrBlockInsns_gotPair hPair hT⟩))
                      · exact Or.inr (Or.inr (Or.inr (hSubAll hSubR hS)))
                    let kRest := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest env' (fun env'' =>
                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                    let FrameOut := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                    have hDupL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                         l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
                      haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                        l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
                      exact Entails.of_eq (pers_dup _)
                    have hStep2 := checkArm64AtomGotPair_step (atom := atom) (pl := pl) (ctx := ctx)
                      (cc := cc) (hints := hints) (off := curOff) (st := st) (st' := st')
                      (remOps := pfx) (opsRest := [])
                      (onExit := onExit) (envCtx := envCtx) (tp := tp)
                      (fs := fs) (env := env) (tr := tr) (s := s)
                      (k := kRest)
                      (cont := fun pc' => ⌜pc' = (base + BitVec.ofNat 64 curOff) + 8#64⌝ ∗
                        ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
                          kRest env')
                      hAlignAtom hCode hGpPfx hGotPairs
                      (fun s' env' => by
                        simp only [wpOps]
                        refine Entails.trans (sepConj_elim_right _ _) ?_
                        refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
                        refine Entails.trans ?_
                          (sepExists_intro (fun s'' : _root_.Arm64.State => ∃ₛ env'' : List Val,
                            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                              (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr s'' ∗
                            kRest env'') s')
                        exact sepExists_intro (fun env'' : List Val =>
                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                            (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr s' ∗
                          kRest env'') env')
                    dsimp only [BlockInsnsGoal]
                    rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
                    refine Entails.trans (sepConj_mono_left _ hDupL1) ?_
                    refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          pfx env kRest) ∗ FrameOut)
                      (by dsimp only [FrameOut, StackRem, kRest]; sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left FrameOut (sepConj_mono_right _ (sepConj_mono_right _
                      (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) pfx env kRest)))) ?_
                    refine Entails.trans (sepConj_mono_left FrameOut hStep2) ?_
                    refine Entails.trans (wpAtEff_frame FrameOut) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                    refine Entails.trans (sepConj_elim_right _ _) ?_
                    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'; rw [hNextPc8]
                    simp only [sepExists_sepConj_left]
                    apply sepExists_elim; intro s'; apply sepExists_elim; intro env'
                    exact Entails.trans (by dsimp only [FrameOut, StackRem, kRest]; sep_perm)
                      (ih n' (by omega) (curOff + 8) st' freeSlots d64Spills opsRest fs env' tr s'
                        hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomGotPair_saved_ret hGpChk))
                        (fun o ho => hOpsSub o (hSubR o ho)) (hLive8 rfl) (hNoD64_8 rfl)
                        hChk hNoTpRest hNoSvcRest)
  · have hGotPF : (r.kind == .adrGotPage) = false := Bool.eq_false_iff.mpr hGotP
    simp only [hGotPF, Bool.false_eq_true, ↓reduceIte] at hChk
    have hGotL : (r.kind == .ld64GotLo12Nc) = true := hGot.resolve_left hGotP
    simp only [hGotL, ↓reduceIte] at hChk
    cases hGotLChk : checkArm64AtomGotLdr atom cc hints curOff st remOps with
    | some p =>
        rcases p with ⟨st', opsRest⟩
        simp only [hGotLChk] at hChk
        have hSubR := checkArm64AtomGotLdr_ops_sub hGotLChk
        rcases checkArm64AtomGotLdr_prefix hGotLChk with ⟨pfx, hRemEq, hGotLPfx⟩
        let FrameStep := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        dsimp only [BlockInsnsGoal]
        rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) pfx env _))))))) ?_
        refine Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
          (checkArm64AtomGotLdr_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
            (cc := cc) (hints := hints) (off := curOff)
            (st := st) (st' := st') (remOps := pfx) (opsRest := [])
            (onExit := onExit) (envCtx := envCtx) (tp := tp)
            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
            (k := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            (cont := cont) hAlignAtom hCode hGotLPfx hGotRefs
            (fun s' env' => by
              rw [hNextPc]; simp only [wpOps]
              exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomGotLdr_saved_ret hGotLChk))
                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                  (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
    | none =>
        simp only [hGotLChk] at hChk
        cases hExtChk : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
        | none => simp only [hExtChk] at hChk; cases hChk
        | some p =>
            rcases p with ⟨st', opsRest⟩
            simp only [hExtChk] at hChk
            have hSubR := checkArm64AtomLdstLo12Ext_ops_sub hExtChk
            rcases checkArm64AtomLdstLo12Ext_prefix hExtChk with ⟨pfx, hRemEq, hExtPfx⟩
            let kRest := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
            let FrameOut := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
            have hDupL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) := by
              haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
              exact Entails.of_eq (pers_dup _)
            have hStep2 := checkArm64AtomLdstLo12Ext_step (atom := atom) (pl := pl) (ctx := ctx)
              (cc := cc) (hints := hints) (off := curOff) (st := st) (st' := st')
              (remOps := pfx) (opsRest := [])
              (onExit := onExit) (envCtx := envCtx) (tp := tp)
              (fs := fs) (env := env) (tr := tr) (s := s)
              (k := kRest)
              (cont := fun pc' => ⌜pc' = (base + BitVec.ofNat 64 curOff) + 4#64⌝ ∗
                ∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                  kRest env')
              hAlignAtom hCode hExtPfx hDataRefs hSyms hGotPairs
              (fun s' env' tr' => by
                simp only [wpOps]
                refine Entails.trans (sepConj_elim_right _ _) ?_
                refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
                refine Entails.trans ?_
                  (sepExists_intro (fun s'' : _root_.Arm64.State => ∃ₛ env'' : List Val, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr'' s'' ∗
                    kRest env'') s')
                refine Entails.trans ?_
                  (sepExists_intro (fun env'' : List Val => ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env'' tr'' s' ∗
                    kRest env'') env')
                exact sepExists_intro (fun tr'' : List (AsmCore.Effect RegWidth) =>
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr'' s' ∗
                  kRest env') tr')
            dsimp only [BlockInsnsGoal]
            rw [hRemEq, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) pfx opsRest env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
            refine Entails.trans (sepConj_mono_left _ hDupL1) ?_
            refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                  st.locMap st.savedMap st.retState env tr s ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  pfx env kRest) ∗ FrameOut)
              (by dsimp only [FrameOut, StackRem, kRest]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left FrameOut (sepConj_mono_right _ (sepConj_mono_right _
              (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) pfx env kRest)))) ?_
            refine Entails.trans (sepConj_mono_left FrameOut hStep2) ?_
            refine Entails.trans (wpAtEff_frame FrameOut) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'; rw [hNextPc]
            simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
            exact Entails.trans (by dsimp only [FrameOut, StackRem, kRest]; sep_perm)
              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomLdstLo12Ext_saved_ret hExtChk))
                (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))

theorem checkArm64AtomBlockInsns_sound_reloc_tlsCall
    {tpidrMode : Option Dfrac} {svcNoTpidr : Bool} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (r : RelocSite)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hRel : relocSiteAt atom.relocs curOff = some r)
    (hJmpF : (r.kind == .jump26) = false)
    (hAdrpF : (r.kind == .adrpHi21) = false)
    (hAddLoF : (r.kind == .addLo12) = false)
    (hLdstF : (lo12RelocScale? r.kind).isSome = false)
    (hGotPF : (r.kind == .adrGotPage) = false)
    (hGotLF : (r.kind == .ld64GotLo12Nc) = false)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hBlkMem := H.hBlkMem
  have hAlignAtom := H.hAlignAtom
  have hFrameMod := H.hFrameMod
  have hSp0Al := H.hSp0Al
  have hRedSp := H.hRedSp
  have hCap := H.hCap
  have hStackLe := H.hStackLe
  have hExact := H.hExact
  have hCode := H.hCode
  have hVen := H.hVen
  have hTlsDescRefs := H.hTlsDescRefs
  have hCalls := H.hCalls
  have hGoCalls := H.hGoCalls
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hNextPc16 : (base + BitVec.ofNat 64 curOff) + 16#64 = base + BitVec.ofNat 64 (curOff + 16) := blockInsns_nextPc base curOff 16
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hLive16 : ∀ {n'}, n = n' + 3 → ∀ i < n', isLiveAtomOffset hints (curOff + 16 + i * 4) := fun {n'} hn => blockInsns_liveShift (m := n') (k := 4) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hNoD64_16 : ∀ {n'}, n = n' + 3 → exactPres = true → ∀ i < n', (relocSiteAt atom.relocs (curOff + 16 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 16 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := fun {n'} hn => blockInsns_noD64Shift (m := n') (k := 4) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hNoMrsTpStep4 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hNoTpStep4 : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
    intro h; unfold checkAtomNoTpidrBlockInsnsSlow at h
    simpa only [hRel, hJmpF, hAdrpF, Bool.false_eq_true, ↓reduceIte] using h
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp hNoMrsTpStep4 (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨
        tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, hNoTpStep4 hT⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  unfold checkArm64AtomBlockInsnsSlow at hChk
  simp only [hRel, hJmpF, hAdrpF, hAddLoF, hLdstF, hGotPF, hGotLF, Bool.false_eq_true, ↓reduceIte] at hChk
  by_cases hTlsD : (r.kind == .tlsdescAdrPage21) = true
  · simp only [hTlsD, ↓reduceIte] at hChk
    cases n with
    | zero => simp at hChk
    | succ n1 =>
      cases n1 with
      | zero => simp at hChk
      | succ n2 =>
        cases n2 with
        | zero => simp at hChk
        | succ n' =>
          cases remOps with
          | nil => simp at hChk
          | cons op opsRest =>
            cases hTdChk : checkArm64AtomTlsDesc atom cc hints curOff st op with
            | none => simp only [hTdChk] at hChk; cases hChk
            | some st' =>
              simp only [hTdChk] at hChk
              cases op with
              | pure pop args =>
                cases pop with
                | symAddr sym symAddend =>
                  cases args with
                  | cons _ _ => simp [checkArm64AtomTlsDesc] at hTdChk
                  | nil =>
                    have hSubR : ∀ o ∈ opsRest, o ∈ (Op.pure (.symAddr sym symAddend) [] :: opsRest) :=
                      fun _ ho => List.mem_cons_of_mem _ ho
                    have hSeqEx : ∃ r0, tlsDescSeqAt atom curOff = some r0 := by
                      have hT := hTdChk
                      unfold checkArm64AtomTlsDesc at hT
                      cases hS : tlsDescSeqAt atom curOff with
                      | none => simp [hS] at hT
                      | some r0 => exact ⟨r0, rfl⟩
                    rcases hSeqEx with ⟨r0, hSeq⟩
                    have hNoTpRest : tpidrMode = none →
                        checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 16) = true ∨
                        opsRest.all (fun o => !opUsesTlsBase o) = true :=
                      fun hF => (hNoTp hF).imp (checkAtomNoMrsTpidrBlockInsns_tlsDesc hSeq) (hSubAll hSubR)
                    have hNoSvcRest : svcNoTpidr = true ∨
                        tpidrMode = some .discarded ∨
                        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 16) = true) ∨
                        opsRest.all (fun o => !opUsesSyscall o) = true := by
                      rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                      · exact Or.inl hS0
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr (Or.inl ⟨hN, checkAtomNoTpidrBlockInsns_tlsDesc hSeq hT⟩))
                      · exact Or.inr (Or.inr (Or.inr (hSubAll hSubR hS)))
                    let FrameTls := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                    have hStep := checkArm64AtomTlsDesc_step (atom := atom) (pl := pl) (ctx := ctx)
                      (cc := cc) (hints := hints) (off := curOff) (st := st) (st' := st')
                      (sym := sym) (symAddend := symAddend)
                      (onExit := onExit) (envCtx := envCtx) (tp := tp)
                      (fs := fs) (env := env) (tr := tr) (s := s)
                      (k := fun env' => FrameTls ∗
                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          opsRest env' (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                      (cont := cont) hAlignAtom hCode hTdChk hTlsDescRefs
                      (fun s' env' => by
                        rw [hNextPc16]
                        exact Entails.trans (by dsimp only [FrameTls, StackRem]; sep_perm)
                          (ih n' (by omega) (curOff + 16) st' freeSlots d64Spills opsRest fs env' tr s'
                            hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomTlsDesc_saved_ret hTdChk))
                            (fun o ho => hOpsSub o (hSubR o ho)) (hLive16 rfl) (hNoD64_16 rfl)
                            hChk hNoTpRest hNoSvcRest))
                    have hFrameOp :
                        (FrameTls ∗
                          wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                            (.pure (.symAddr sym symAddend) []) env (fun env' =>
                              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                opsRest env' (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ⊢
                        wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          (.pure (.symAddr sym symAddend) []) env (fun env' => FrameTls ∗
                            wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              opsRest env' (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) :=
                      Entails.trans (sepConj_mono_right _
                        (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env _))
                        (wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          (fun R0 nr0 args0 k0 =>
                            arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                          FrameTls (.pure (.symAddr sym symAddend) []) env _)
                    refine Entails.trans ?_ hStep
                    simp only [wpOps]
                    refine Entails.trans (by dsimp only [FrameTls, StackRem]; sep_perm)
                      (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))
                | _ => simp [checkArm64AtomTlsDesc] at hTdChk
              | _ => simp [checkArm64AtomTlsDesc] at hTdChk
  · have hTlsDF : (r.kind == .tlsdescAdrPage21) = false := Bool.eq_false_iff.mpr hTlsD
    simp only [hTlsDF, Bool.false_eq_true, ↓reduceIte] at hChk
    cases hCallOps : checkArm64AtomCall26Ops atom ccTable cc hints curOff st remOps with
    | none => simp only [hCallOps] at hChk; simp at hChk
    | some callRes =>
        rcases callRes with ⟨st', opsAfter⟩
        simp only [hCallOps] at hChk
        cases exactPres with
        | true =>
            have hCalNil := (hExact rfl).1
            cases remOps with
            | nil => simp [checkArm64AtomCall26Ops] at hCallOps
            | cons op _ => cases op <;> simp [checkArm64AtomCall26Ops, checkArm64AtomCall26D64, hRel, hCalNil] at hCallOps
        | false =>
        cases remOps with
        | nil => simp [checkArm64AtomCall26Ops] at hCallOps
        | cons op opsRest =>
            cases op with
            | call sym ccId argVars =>
                simp only [checkArm64AtomCall26Ops] at hCallOps
                cases hCallChk : checkArm64AtomCall26D64 atom ccTable cc hints curOff st
                    (.call sym ccId argVars) with
                | none => simp only [hCallChk] at hCallOps; simp at hCallOps
                | some stMid =>
                    simp only [hCallChk, hRel] at hCallOps
                    cases hFind : hints.callees.find? (fun c =>
                        (c.sym == sym) && (c.ccId == ccId) &&
                        (c.target == r.target) && (c.addend == r.addend)) with
                    | none => simp only [hFind] at hCallOps; simp at hCallOps
                    | some desc =>
                        simp only [hFind] at hCallOps
                        cases hCc : ccTable.lookup ccId with
                        | none => simp only [hCc] at hCallOps; simp at hCallOps
                        | some calleeCc =>
                            simp only [hCc] at hCallOps
                            cases hPresD : checkPreserveLow64Ops st.locMap
                                calleeCc.retLocs.length stMid.locMap
                                desc.preserveDRegs opsRest with
                            | none => simp only [hPresD] at hCallOps; simp at hCallOps
                            | some presRes =>
                                rcases presRes with ⟨locMap', opsAfter'⟩
                                simp only [hPresD, Option.some.injEq, Prod.mk.injEq] at hCallOps
                                rcases hCallOps with ⟨hSt'Eq, hOpsAfterEq⟩
                                subst hSt'Eq; subst hOpsAfterEq
                                let FrameCall := frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
                                  freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                                let kTerm := fun env'' =>
                                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''
                                have hOpsAfterSub : ∀ o ∈ opsAfter', o ∈ (Op.call sym ccId argVars :: opsRest) :=
                                  fun o ho => List.mem_cons_of_mem _ (checkPreserveLow64Ops_ops_suffix hPresD o ho)
                                have hGoEmptyD : desc.flavor = .goInternal → desc.preserveDRegs = [] := by
                                  intro hFl
                                  have hC := hCallChk
                                  unfold checkArm64AtomCall26D64 at hC
                                  simp only [hRel, hFind, hCc, hFl] at hC
                                  cases hGoC : hints.goFpRedZone <;>
                                    simp only [hGoC, ↓reduceIte, Bool.false_eq_true] at hC <;>
                                    split at hC
                                  · rename_i hCond
                                    simp only [Bool.and_eq_true] at hCond
                                    have hOr := hCond.1.1.1.2
                                    simp only [Bool.or_eq_true, List.isEmpty_iff] at hOr
                                    exact hOr.resolve_left (by decide)
                                  · cases hC
                                  · rename_i hCond
                                    simp only [Bool.and_eq_true] at hCond
                                    have hOr := hCond.1.1.1.2
                                    simp only [Bool.or_eq_true, List.isEmpty_iff] at hOr
                                    exact hOr.resolve_left (by decide)
                                  · cases hC
                                have hStep := checkArm64AtomCall26D64_step (useTpidr := false) (atom := atom) (pl := pl) (ctx := ctx)
                                  (ccTable := ccTable) (cc := cc) (hints := hints) (off := curOff)
                                  (st := st) (st' := stMid) (sym := sym) (ccId := ccId) (argVars := argVars)
                                  (onExit := onExit) (callUnwind := v4CallUnwind fn.allocas ab onUnwind)
                                  (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                                  (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                                  (frameRes := FrameCall)
                                  (k := fun envMid =>
                                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) opsRest envMid kTerm)
                                  (cont := cont)
                                  hAlignAtom hFrameMod hSp0Al hRedSp hCap hStackLe hCompat hCode (hVen rfl)
                                  (by simpa using hLive 0 (Nat.zero_lt_succ n)) hCallChk
                                  (fun hNG desc' calleeCc' sig spec hd hSym hCcId hcc hsig hcall => by
                                    rcases hBlkMem with ⟨b, hbMem, hbOps, _⟩
                                    exact hCalls hNG desc' calleeCc' sig spec
                                      ⟨b, hbMem, argVars, by
                                        rw [hSym, hCcId, hbOps]
                                        exact hOpsSub _ (List.mem_cons_self ..)⟩
                                      hd hcc hsig hcall)
                                  (fun hGo desc' calleeCc' spec hd hSym hCcId hcc hfl hcall => by
                                    rcases hBlkMem with ⟨b, hbMem, hbOps, _⟩
                                    exact hGoCalls hGo desc' calleeCc' spec
                                      ⟨b, hbMem, argVars, by
                                        rw [hSym, hCcId, hbOps]
                                        exact hOpsSub _ (List.mem_cons_self ..)⟩
                                      hd hcc hfl hcall)
                                  (fun fs' s' envMid tr' hCompat' hD64Eq hPreMatch hEnvLen hD815 => by
                                    rw [hNextPc]
                                    have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                                    have hSlotsMid := slotPerm_of_savedRetEq hSlots (checkArm64AtomCall26D64_saved_ret hCallChk)
                                    rcases hEnvLen calleeCc hCc with ⟨pref, hEnvMidEq, hPrefLen⟩
                                    subst hEnvMidEq
                                    rw [← hPrefLen] at hPresD
                                    by_cases hFl : desc.flavor = .goInternal
                                    · have hEmptyD := hGoEmptyD hFl
                                      rw [hEmptyD] at hPresD
                                      simp only [checkPreserveLow64Ops, Option.some.injEq, Prod.mk.injEq] at hPresD
                                      rcases hPresD with ⟨hLmEq, hOpsEq⟩
                                      subst hLmEq; subst hOpsEq
                                      rw [← hAbEq]
                                      refine Entails.trans (by dsimp only [FrameCall, kTerm]; rw [← hD64Eq d64Spills]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) stMid
                                          freeSlots d64Spills opsRest fs' (pref ++ env) tr' s' hCompat' hSlotsMid
                                          (fun o ho => hOpsSub o (hOpsAfterSub o ho)) hLive4 hNoD64_4 hChk
                                          (hMkNoTp4 hOpsAfterSub) (hMkNoSvc4 hOpsAfterSub))
                                    · have hStepPres := l1StepRel_stepPreserveLow64Ops
                                        (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                                        (envCtx := envCtx) (tp := tp) (cc := cc)
                                        (fs := fs'.withSpOffset stMid.spOffset)
                                        (ab := fs'.ab) (onExit := fun out _ => onExit out)
                                        (savedMap := stMid.savedMap) (retState := stMid.retState)
                                        (tr := tr') (k := kTerm)
                                        hPreMatch (hD815 r desc hRel hFind hFl) hPresD
                                      rw [← hAbEq]
                                      refine Entails.trans
                                        (Q := (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                                            (fs'.withSpOffset stMid.spOffset) stMid.locMap stMid.savedMap
                                            stMid.retState (pref ++ env) tr' s' ∗
                                          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs'.ab
                                            (fun out _ => onExit out) opsRest (pref ++ env) kTerm) ∗
                                          (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                           StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                           FrameCall))
                                        (by sep_perm) ?_
                                      refine Entails.trans (sepConj_mono_left _ hStepPres) ?_
                                      rw [sepExists_sepConj_left]
                                      apply sepExists_elim; intro env'
                                      refine Entails.trans (by dsimp only [FrameCall, kTerm]; rw [← hD64Eq d64Spills]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) { stMid with locMap := locMap' }
                                          freeSlots d64Spills opsAfter' fs' env' tr' s' hCompat' hSlotsMid
                                          (fun o ho => hOpsSub o (hOpsAfterSub o ho)) hLive4 hNoD64_4 hChk
                                          (hMkNoTp4 hOpsAfterSub) (hMkNoSvc4 hOpsAfterSub)))
                                  (blockInsns_callUnwind_reclaim H hCompat hSlots)
                                refine Entails.trans ?_ hStep
                                simp only [wpOps]
                                refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                      st.locMap st.savedMap st.retState env tr s ∗
                                    StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                    FrameCall ∗
                                    wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) (.call sym ccId argVars) env (fun envMid =>
                                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsRest envMid kTerm))
                                  (by dsimp only [FrameCall, kTerm]; sep_perm)
                                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                    (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) (.call sym ccId argVars) env _)))))
            | _ => simp [checkArm64AtomCall26Ops] at hCallOps

theorem checkArm64AtomBlockInsns_sound_nonReloc_tailBr
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (curOff : Nat) (insn : _root_.Arm64.Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hPermChk : permSlots freeSlots (frameChunksInitSlots hints.frameBaseOff hints.chunks) = true)
    (hD64Empty : d64Spills.isEmpty = true)
    (hTailBrChk : checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term = true) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hSp0Al := H.hSp0Al
  have hCap := H.hCap
  have hTailIndStackLe := H.hTailIndStackLe
  have hIndExtTailStackLe := H.hIndExtTailStackLe
  have hTailAllocIndStackLe := H.hTailAllocIndStackLe
  have hPres := H.hPres
  have hExact := H.hExact
  have hReclaim := H.hReclaim
  have hIndCalls := H.hIndCalls
  have hCallsInd := H.hCallsInd
  have hCallsIndExt := H.hCallsIndExt
  have hTailAllocIndCalls := H.hTailAllocIndCalls
  have hTailStackNoAlloc := H.hTailStackNoAlloc
  have hTailPostNoAlloc := H.hTailPostNoAlloc
  have hTailPostAlloc := H.hTailPostAlloc
  cases hGoRed : hints.goFpRedZone with
  | true => simp [checkArm64AtomTailBr, hGoRed] at hTailBrChk
  | false =>
  have hReclaim' : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      allocaRes fn.allocas ab ∗
      frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
      freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap := by
    simpa [Arm64AtomHints.stackRemBase, Arm64AtomHints.frameBaseOff,
      Arm64AtomHints.stackEntryBase, hGoRed] using hReclaim
  have hPermChk' : permSlots freeSlots (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) = true := by
    simpa [Arm64AtomHints.frameBaseOff, hGoRed] using hPermChk
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  let StackRem := StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks
  cases exactPres with
  | true =>
      have hInd1 := (hExact rfl).2.1
      have hInd2 := (hExact rfl).2.2.1
      have hIndExt := (hExact rfl).2.2.2.2.1
      have hTailInd := (hExact rfl).2.2.2.2.2.1
      cases insn <;> cases remOps <;> cases term <;>
        simp [checkArm64AtomTailBr, hGoRed, hInd1, hInd2, hIndExt, hTailInd] at hTailBrChk
      split at hTailBrChk <;> simp at hTailBrChk
  | false =>
  have hD64Nil : d64Spills = [] := List.isEmpty_iff.mp hD64Empty
  cases insn with
  | br rn =>
      cases remOps with
      | cons _ _ => simp [checkArm64AtomTailBr, hGoRed] at hTailBrChk
      | nil =>
          cases term with
          | tailCallInd fnPtrVar ccId argVars =>
              have hPerm := permSlots_sound rb0.sp hPermChk'
              have hStep := checkArm64AtomTailBr_step (useTpidr := false) (outerFlavor := outerFlavor)
                (atom := atom) (pl := pl) (ctx := ctx)
                (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn) (off := curOff)
                (rn := rn) (st := st) (fnPtrVar := fnPtrVar) (ccId := ccId) (argVars := argVars)
                (onExit := onExit) (callUnwind := v4CallUnwind fn.allocas ab onUnwind) (tailUnwind := onUnwind)
                (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                (indCalleeStack := indCalleeStack)
                (indCalleeExtStack := indCalleeExtStack) (tailAllocIndStack := tailAllocIndStack)
                (ab := ab) (blkId := blkId) (fs := fs) (env := env) (tr := tr) (s := s)
                (frameRes := tpidrOpt tpidrMode tp)
                (jump := jump) (post := post) (tailPost := tailPost) (cont := cont)
                hSp0Al hCap hTailIndStackLe hIndExtTailStackLe hTailAllocIndStackLe
                (hPres rfl) hCompat hCodeAt hTailBrChk (hIndCalls hGoRed) (hCallsInd hGoRed) (hCallsIndExt hGoRed)
                (hTailAllocIndCalls hGoRed) hReclaim' (hTailStackNoAlloc hGoRed)
                (fun pc' rb2 hNoAl hPc' hCs =>
                  Entails.trans (by simp [arm64TpidrOwnOpt]; sep_perm)
                    (hTailPostNoAlloc rfl hGoRed pc' rb2 hNoAl hPc' hCs))
                (fun pc' rb2 hNe hPc' hCs =>
                  Entails.trans (by simp [arm64TpidrOwnOpt]; sep_perm)
                    (hTailPostAlloc rfl hGoRed pc' rb2 hNe hPc' hCs))
                (fun pc' hNoAl => by
                  have hAlNil := allocas_nil_of_noLocalAlloca H.hChunksAlloc hNoAl
                  rw [hAlNil]; dsimp only [v4CallUnwind]
                  cases trackSlots with
                  | false =>
                      refine Entails.trans (Q := onUnwind pc' ∗ _) (by sep_perm) ?_
                      exact Entails.trans (sepConj_mono_left _ (H.hUnwindFalse rfl pc'))
                        (pure_sepConj_elim_left False.elim)
                  | true =>
                      have hExitU := H.hUnwindExit rfl pc'
                      simp only [Arm64AtomHints.stackEntryBase, hGoRed] at hExitU
                      exact Entails.trans (by simp only [arm64TpidrOwnOpt]; sep_perm) hExitU)
                (fun pc' => by
                  cases trackSlots with
                  | false =>
                      refine Entails.trans (Q := onUnwind pc' ∗ _) (by sep_perm) ?_
                      exact Entails.trans (sepConj_mono_left _ (H.hUnwindFalse rfl pc'))
                        (pure_sepConj_elim_left False.elim)
                  | true =>
                      have hExitU := H.hUnwindExit rfl pc'
                      simp only [Arm64AtomHints.stackEntryBase, hGoRed] at hExitU
                      exact Entails.trans (by simp only [arm64TpidrOwnOpt]; sep_perm) hExitU)
              refine Entails.trans ?_ hStep
              rw [hD64Nil, hPerm]; simp only [wpOps, d64SpillsRes, wpTerm_arm64V4ArchOpt_eq,
                Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, Arm64AtomHints.frameBaseOff,
                hGoRed, Bool.false_eq_true, ↓reduceIte]
              sep_perm
          | _ => simp [checkArm64AtomTailBr, hGoRed] at hTailBrChk
  | _ => simp [checkArm64AtomTailBr, hGoRed] at hTailBrChk

theorem checkArm64AtomBlockInsns_sound_nonReloc_switch
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (curOff : Nat) (insn : _root_.Arm64.Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hTermFs : checkTermFreeSlots hints.blocks
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) freeSlots term = true)
    (hTermD64 : checkTermD64Spills hints.blocks d64Spills term = true)
    (hSwChk : checkArm64AtomSwitch atom hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      curOff insn st remOps term = true)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bh →
      FsCompatOpt exactPres rb0 ab fs →
      SlotPermInv trackSlots hints bh.saved bh.retState bh.freeSlots bh.d64Spills →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        d64SpillsRes fs bh.d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hDataRefs := H.hDataRefs
  let base := pl.atomAddr atom.id
  let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
  let mcfg := mcfgOfBase base fn.entry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  cases insn with
  | br rn =>
      cases term with
      | switch scrut arms defTgt =>
          simp only [checkArm64AtomSwitch] at hSwChk
          cases hFindJt : hints.jumpTables.find? (fun jt => jt.off == curOff) with
          | none => simp only [hFindJt] at hSwChk; simp at hSwChk
          | some jt =>
              simp only [hFindJt, Bool.and_eq_true] at hSwChk
              rcases hSwChk with ⟨⟨⟨hDataAny, hAllSym⟩, hReloc⟩, hSw0⟩
              have hSelfSym : envCtx.symAddr jt.selfSym = base :=
                selfAtomSym_eq_atomAddr hDataAny hDataRefs
              have hSymEq : ∀ sym, arm64SwitchUsesSym remOps sym = true →
                  envCtx.symAddr sym = base := fun sym hUse => by
                rw [arm64SwitchAllSymsEq_usesSym hAllSym hUse]; exact hSelfSym
              have hBlocksShift : ∀ b : BlockId, mcfg.blocks[b]? =
                  mcfg0.blocks[b]?.map fun (mb : MachBlock Instr) =>
                    { mb with addr := base + mb.addr } := by
                intro b
                rw [mcfgOfBase_getElem?, mcfgOfBase_getElem?, Option.map_map]
                cases hints.blocks[b]? with
                | none => rfl
                | some bh => simp only [Option.map_some, Function.comp, BitVec.zero_add]
              have hSwBase := checkArm64SwitchTerm_shiftBase base mcfg0 mcfg
                entryLocs blkSpOff blkSaved blkRetState (.br rn) st remOps
                (.switch scrut arms defTgt) hBlocksShift hReloc hSw0
              let R := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
              have hFrameWp :
                  (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) remOps env (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
                        (.switch scrut arms defTgt) env')) ⊢
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) remOps env (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx blkId
                        (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs)
                        (fun vs => R ∗ tailPost vs)
                        (.switch scrut arms defTgt) env') :=
                Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                    arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                  R remOps env _)
                  (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
                    remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R
                      (.switch scrut arms defTgt) env'))
              have hSim := checkArm64SwitchTerm_soundOpt false .erased (effErased ∗ ctx) cc mcfg
                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                base (.br rn) st remOps (.switch scrut arms defTgt) hSwBase
                envCtx { tlsBase := tp } fs
                (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
                (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
                hSymEq
                (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
                  rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
                  rcases hMb with ⟨bh, hBh, rfl⟩
                  have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_jump hTermFs hMem hBh)
                  have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
                  have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
                  have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
                  have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
                  have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
                  rw [hEntryEq, hSpEq, hSavEq, hRetEq]
                  simp only []
                  have hEdgeSr := checkArm64SwitchTerm_edge_saved_ret hSw0 hMem
                  have hSlots' := slotPerm_of_edge hSlots (by simpa [blkSaved, hBh] using hEdgeSr.1)
                    (by simpa [blkRetState, hBh] using hEdgeSr.2) hTermFs hTermD64 hMem hBh
                  refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat hSlots')
                  dsimp only [R, StackRem]; rw [hPerm, hPermD]; sep_perm)
              have hCtx3 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                   arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.br rn)) := by
                ipm enter as [hC]
                ipm have [hC, hM] consuming hC by l1Ctx_dup_mode_erased (useTpidr := false) (ctx := ctx)
                ipm have [hC, hD] consuming hC by l1Ctx_dup_extract_erased (useTpidr := false) (ctx := ctx) hCodeAt
                ipm frame!
              refine Entails.trans (sepConj_mono_left _ hCtx3) ?_
              refine Entails.trans
                (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.br rn) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                  (R ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    remOps env (fun env' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env')))
                (by dsimp only [R, StackRem]; sep_perm) ?_
              have hDowngrade := wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx
                { tlsBase := tp } fs.ab (fun out _ => onExit out) remOps env
                (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env')
              simp only [wpTerm_arm64V4ArchOpt_eq]
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ hDowngrade) hFrameWp))))) ?_
              rw [← arm64L0MachineOpt_wpAtEff_eq false]; exact hSim
      | _ => simp [checkArm64AtomSwitch] at hSwChk
  | _ => simp [checkArm64AtomSwitch] at hSwChk

theorem checkArm64AtomBlockInsns_sound_nonReloc_term
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (insn : _root_.Arm64.Instr) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hTermFs : checkTermFreeSlots hints.blocks
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) freeSlots term = true)
    (hTermD64 : checkTermD64Spills hints.blocks d64Spills term = true)
    (hTerm0 : checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      (BitVec.ofNat 64 curOff) insn st remOps term = true)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bh →
      FsCompatOpt exactPres rb0 ab fs →
      SlotPermInv trackSlots hints bh.saved bh.retState bh.freeSlots bh.d64Spills →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        d64SpillsRes fs bh.d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hExit := H.hExit
  let base := pl.atomAddr atom.id
  let mcfg := mcfgOfBase base fn.entry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hTerm := checkArm64Term_shiftBase base fn.entry hints.blocks cc
    entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
    insn st remOps term hTerm0
  let R := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
  have hFrameWp :
      (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
            term env') :=
    Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
      (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
        arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
      R remOps env _)
      (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
        remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R term env'))
  have hDowngradeWp :
      (R ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
            term env') := by
    simp only [wpTerm_arm64V4ArchOpt_eq]
    exact Entails.trans (sepConj_mono_right _
      (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
        (fun out _ => onExit out) remOps env _)) hFrameWp
  have hSim :
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        arm64ModeCtx .erased ∗
        arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        (R ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'))) ⊢
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
    have hJump' : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
        tgt ∈ termTargets term → mcfg.blocks[tgt]? = some tgtMb →
        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
            (fs.withSpOffset (blkSpOff tgt)) (entryLocs tgt) (blkSaved tgt)
            (blkRetState tgt) tgtArgs.reverse tr' s' ∗
          (R ∗ jump tgt tgtArgs)) ⊢
        (arm64L0MachineOpt false).wpAtEff (fun out _ => onExit out) tgtMb.addr cont := by
      intro tgt tgtArgs tgtMb tr' s' hMem hMb
      rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
      rcases hMb with ⟨bh, hBh, rfl⟩
      have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_jump hTermFs hMem hBh)
      have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
      have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
      have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
      have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
      have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
      rw [hEntryEq, hSpEq, hSavEq, hRetEq]
      simp only []
      have hEdgeSr := checkArm64Term_edge_saved_ret hTerm0 hMem
      have hSlots' := slotPerm_of_edge hSlots (by simpa [blkSaved, hBh] using hEdgeSr.1)
        (by simpa [blkRetState, hBh] using hEdgeSr.2) hTermFs hTermD64 hMem hBh
      refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat hSlots')
      dsimp only [R, StackRem]; rw [hPerm, hPermD]; sep_perm
    cases term with
    | ret retVars =>
        have hTermNoTp := insnUsesTpidr_false_of_checkArm64Term (by simp) hTerm0
        have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_ret hTermFs)
        have hD64Nil : d64Spills = [] := checkTermD64Spills_ret hTermD64
        have hS := checkArm64Term_soundOpt false .erased (effErased ∗ ctx) cc mcfg
          entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
          insn st remOps (.ret retVars) hTerm (fun _ => hTermNoTp) envCtx { tlsBase := tp } fs
          (fun vs => R ∗ post vs) (fun _ => ⌜False⌝)
          (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
          hJump' (fun pc' => by
            have hExt : L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs
                (fun vs => R ∗ post vs) (fun _ => ⌜False⌝) pc' ⊢
                (R ∗ L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs
                  post (fun _ => ⌜False⌝) pc') := by
              simp only [L1ExitRel, L1TailRel, v4_sepOr]
              exact sepOr_elim
                (Entails.trans (l1RetRel_extract_frame (useTpidr := false))
                  (sepConj_mono_right _ (sepOr_intro_left _ _)))
                (l1RetRel_false_elim (useTpidr := false))
            refine Entails.trans hExt ?_
            refine Entails.trans ?_ (hExit fs pc' hCompat)
            dsimp only [R, StackRem]; rw [hPerm, hD64Nil]; simp only [d64SpillsRes]; sep_perm)
        rw [← arm64L0MachineOpt_wpAtEff_eq false]
        have hEqWp :
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
              (.ret retVars) env') =
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun _ => ⌜False⌝)
              (.ret retVars) env') := rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ hDowngradeWp)))) ?_
        rw [hEqWp]; exact hS
    | br tgt args =>
        have hTermNoTp := insnUsesTpidr_false_of_checkArm64Term (by simp) hTerm0
        have hS := checkArm64Term_soundOpt false .erased (effErased ∗ ctx) cc mcfg
          entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
          insn st remOps (.br tgt args) hTerm (fun _ => hTermNoTp) envCtx { tlsBase := tp } fs
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
          (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
          hJump' (fun _ => l1ExitRel_false_elim (useTpidr := false))
        rw [← arm64L0MachineOpt_wpAtEff_eq false]
        have hEqWp :
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
              (.br tgt args) env') =
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
              (.br tgt args) env') := rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ hDowngradeWp)))) ?_
        rw [hEqWp]; exact hS
    | condBr c t ta e ea =>
        have hTermNoTp := insnUsesTpidr_false_of_checkArm64Term (by simp) hTerm0
        have hS := checkArm64Term_soundOpt false .erased (effErased ∗ ctx) cc mcfg
          entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
          insn st remOps (.condBr c t ta e ea) hTerm (fun _ => hTermNoTp) envCtx { tlsBase := tp } fs
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
          (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
          hJump' (fun _ => l1ExitRel_false_elim (useTpidr := false))
        rw [← arm64L0MachineOpt_wpAtEff_eq false]
        have hEqWp :
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
              (.condBr c t ta e ea) env') =
            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
              (fun b vs => R ∗ jump b vs) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
              (.condBr c t ta e ea) env') := rfl
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ hDowngradeWp)))) ?_
        rw [hEqWp]; exact hS
    | unreachable =>
        cases remOps with
        | nil =>
            simp only [wpOps]
            rw [wpTerm_arm64V4ArchOpt_eq]
            simp only [wpTerm, v4_pure]
            refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm)
              (pure_sepConj_elim_left False.elim)
        | cons op0 opsR =>
            have hIsSvc : insn = .system false 0#16 := by
              cases insn with
              | system isHvc imm =>
                  cases isHvc with
                  | true => simp [checkArm64Term] at hTerm0
                  | false =>
                      by_cases hi : imm = 0#16
                      · exact congrArg (Instr.system false) hi
                      · simp [checkArm64Term, hi] at hTerm0
              | _ => simp [checkArm64Term] at hTerm0
            subst hIsSvc
            cases svcNoTpidr with
            | true =>
              simp only [arm64V4ArchOpt_true]
              have hChkSvc : checkArm64SvcExitingTerm (.system false 0#16) st (op0 :: opsR) .unreachable = true := hTerm
              have hS := checkArm64SvcExitingTerm_noTpidr_sound .erased (effErased ∗ ctx) cc blkId
                (base + BitVec.ofNat 64 curOff) (.system false 0#16) st (op0 :: opsR) .unreachable hChkSvc
                envCtx { tlsBase := tp } fs post tailPost (fun out _ => onExit out) jump cont env tr s
              rw [← arm64L0MachineOpt_wpAtEff_eq false]
              refine Entails.trans ?_ hS
              refine Entails.trans (Q :=
                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.system false 0#16) ∗
                 L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                   (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                 wpOps arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                   (op0 :: opsR) env (fun env' =>
                     wpTerm arm64V4ArchNoTpidr .erased envCtx blkId jump post tailPost .unreachable env')) ∗ R)
                (by sep_perm) (sepConj_elim_left _ _)
            | false =>
            simp only [arm64V4ArchOpt_false]
            rcases hNoSvc with hSvcTrue | hDisc | ⟨_, hNoTpC⟩ | hNoSysc
            · cases hSvcTrue
            · subst hDisc
              have hS := checkArm64Term_soundOpt true .erased (effErased ∗ ctx) cc mcfg
                entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                (.system false 0#16) st (op0 :: opsR) .unreachable hTerm (fun h => by cases h)
                envCtx { tlsBase := tp } fs
                (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                (fun out _ => onExit out) (fun _ _ => ⌜False⌝) cont env tr s
                (fun _ _ _ _ _ hMem _ => by simp [termTargets] at hMem)
                (fun _ => l1ExitRel_false_elim (useTpidr := true))
              have hUnframe :
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    (op0 :: opsR) env (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost .unreachable env') ⊢
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    (op0 :: opsR) env (fun env' =>
                      wpTerm arm64V4Arch .erased envCtx blkId
                        (fun _ _ => ⌜False⌝) (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                        .unreachable env') :=
                wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
                  (op0 :: opsR) env (fun _ => Entails.rfl)
              rw [← arm64L0MachineOpt_wpAtEff_eq true]
              refine Entails.trans ?_ hS
              refine Entails.trans (Q :=
                (l1Ctx (arm64L0MachineOpt true) .erased (effErased ∗ ctx) ∗
                 arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.system false 0#16) ∗
                 (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                   (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                   tpidrOwn .discarded tp) ∗
                 wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                   (op0 :: opsR) env (fun env' =>
                     wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost .unreachable env')) ∗
                (StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills))
                (by dsimp only [R, tpidrOpt, l1Ctx, arm64L0MachineOpt]; sep_perm) ?_
              refine Entails.trans (sepConj_elim_left _ _) ?_
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono (l1StepRelFalse_to_true (tp := tp)) hUnframe)))
            · exfalso; have := (hNoTpSplit hNoTpC).1; simp [insnUsesTpidr] at this
            · exfalso
              simp only [checkArm64Term, checkArm64SvcExitingTerm] at hTerm0
              cases hM : matchArm64SvcExitingOps (op0 :: opsR) with
              | none => simp [hM] at hTerm0
              | some quad =>
                  rcases quad with ⟨nrC, nrCmp, nrCall, sArgs⟩
                  exact matchArm64SvcExitingOps_not_noSyscall hM hNoSysc
    | tailCall _ _ _ | tailCallInd _ _ _ | switch _ _ _ =>
        simp [checkArm64Term] at hTerm0
  refine Entails.trans ?_ hSim
  have hCtx3 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗
       arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn) := by
    ipm enter as [hC]
    ipm have [hC, hM] consuming hC by l1Ctx_dup_mode_erased (useTpidr := false) (ctx := ctx)
    ipm have [hC, hD] consuming hC by l1Ctx_dup_extract_erased (useTpidr := false) (ctx := ctx) hCodeAt
    ipm frame!
  refine Entails.trans (sepConj_mono_left _ hCtx3) ?_
  dsimp only [R, StackRem]; sep_perm

end -- public section

end ProofLib.Arm64.V4
