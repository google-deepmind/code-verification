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
import ProofLib.Arm64.V4.Arm64AtomBridge.FastBlockEq
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRetCore
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRet
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepReloc
import ProofLib.Arm64.V4.Arm64AtomBridge.BlockNonReloc
import ProofLib.Arm64.V4.Arm64AtomBridge.StepTailStandalone
import ProofLib.Arm64.V4.Arm64AtomBridge.BlockReloc

/-!
# `Arm64AtomBridge.BlockSound`

Whole-block induction, `FrameChunksAbLayout*`, `OptGenAt`/`OptGen`/`OptCore`, and segment reachability bridges.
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

public section

theorem checkArm64AtomBlockInsns_sound_step
    {tpidrMode : Option Dfrac} {exactPres : Bool} {svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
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
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap
      maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack
      ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hJump : (n = 0 ∨ ∃ scrut arms, term = .switch scrut arms none) →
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
    (ihStep : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 20)
      tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit
      envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term
      post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  let base := pl.atomAddr atom.id
  let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  have hAlignAtom := H.hAlignAtom
  have hCode := H.hCode
  have hChkOrig := hChk
  cases hRel : relocSiteAt atom.relocs curOff with
  | some r =>
      by_cases hJmp : (r.kind == .jump26) = true
      · unfold checkArm64AtomBlockInsnsSlow at hChk
        simp only [hRel, hJmp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
        exact checkArm64AtomBlockInsns_sound_reloc_jmp H n curOff st freeSlots d64Spills remOps fs env tr s r
          hCompat hLive hRel hChk.1.2 hChk.2
      · have hJmpF : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hJmp
        by_cases hAdrp : (r.kind == .adrpHi21) = true
        · exact checkArm64AtomBlockInsns_sound_reloc_adrp H n curOff st freeSlots d64Spills remOps fs env tr s r
            hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hRel hJmpF hAdrp hChkOrig
            (fun hSw => hJump (Or.inr hSw)) (fwd_ih_u ihStep)
        · have hAdrpF : (r.kind == .adrpHi21) = false := Bool.eq_false_iff.mpr hAdrp
          by_cases hLo : (r.kind == .addLo12) = true ∨ (lo12RelocScale? r.kind).isSome = true
          · exact checkArm64AtomBlockInsns_sound_reloc_lo12 H n curOff st freeSlots d64Spills remOps fs env tr s r
              hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hRel hJmpF hAdrpF hLo hChkOrig (fwd_ih_u ihStep)
          · have hAddLoF : (r.kind == .addLo12) = false := Bool.eq_false_iff.mpr (fun h => hLo (Or.inl h))
            have hLdstF : (lo12RelocScale? r.kind).isSome = false := Bool.eq_false_iff.mpr (fun h => hLo (Or.inr h))
            by_cases hGot : (r.kind == .adrGotPage) = true ∨ (r.kind == .ld64GotLo12Nc) = true
            · exact checkArm64AtomBlockInsns_sound_reloc_got H n curOff st freeSlots d64Spills remOps fs env tr s r
                hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hRel hJmpF hAdrpF hAddLoF hLdstF hGot hChkOrig (fwd_ih_u ihStep)
            · have hGotPF : (r.kind == .adrGotPage) = false := Bool.eq_false_iff.mpr (fun h => hGot (Or.inl h))
              have hGotLF : (r.kind == .ld64GotLo12Nc) = false := Bool.eq_false_iff.mpr (fun h => hGot (Or.inr h))
              exact checkArm64AtomBlockInsns_sound_reloc_tlsCall H n curOff st freeSlots d64Spills remOps fs env tr s r
                hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hRel hJmpF hAdrpF hAddLoF hLdstF hGotPF hGotLF hChkOrig (fwd_ih_u ihStep)
  | none =>
      unfold checkArm64AtomBlockInsnsSlow at hChk
      simp only [hRel] at hChk
      by_cases hBounds : curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length
      · rcases hBounds with ⟨hOffAl, hOffBound⟩
        have hBoundsT : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true :=
          decide_eq_true ⟨hOffAl, hOffBound⟩
        simp only [hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
        | none => simp only [hDec] at hChk; simp at hChk
        | some insn =>
            simp only [hDec] at hChk
            by_cases hSvcBad : ((insn == .system false 0#16) &&
                (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = true
            · simp only [hSvcBad, ↓reduceIte] at hChk; cases hChk
            · have hSvcBadF : ((insn == .system false 0#16) &&
                  (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = false :=
                Bool.eq_false_iff.mpr hSvcBad
              simp only [hSvcBadF, Bool.false_eq_true, ↓reduceIte] at hChk
              have hSvc : insn = .system false 0#16 →
                  word32OfBytesLE atom.bytes curOff = AtomSep.svc0InstrWord := by
                intro hSys
                exact Classical.byContradiction fun hNe => by
                  have h1 : (insn == .system false 0#16) = true := beq_iff_eq.mpr hSys
                  have h2 : (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord) = true :=
                    bne_iff_ne.mpr hNe
                  exact hSvcBad (by simp [h1, h2])
              have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn :=
                Entails.trans hCode
                  (codeAtomLoaded_decoded_noReloc hOffAl hOffBound hRel hAlignAtom hDec hSvc)
              have hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
                  insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
                intro h
                unfold checkAtomNoTpidrBlockInsnsSlow at h
                simp only [hRel, hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hDec, Bool.and_eq_true, Bool.not_eq_true'] at h
                exact h
              have hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
                  insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
                intro h
                unfold checkAtomNoMrsTpidrBlockInsnsSlow at h
                simp only [hRel, hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hDec, Bool.and_eq_true, Bool.not_eq_true'] at h
                exact h
              have hNoD64Cur : exactPres = true →
                  match (generalizing := false) insn with
                  | .ldrSimd .D64 vt _ => !arm64IsD8To15 vt = true
                  | .ldpSimd .D64 vt1 vt2 _ => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
                  | _ => True := fun hEx => by
                have h := hNoD64 hEx 0 (Nat.zero_lt_succ n) (by simp [hRel])
                simp only [Nat.zero_mul, Nat.add_zero, hDec] at h
                cases insn with
                | ldrSimd sz _ _ => cases sz <;> exact h
                | ldpSimd sz _ _ _ => cases sz <;> exact h
                | _ => exact h
              by_cases hIsTailBr : ((n == 0) &&
                  checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = true
              · simp only [hIsTailBr, ↓reduceIte, Bool.and_eq_true] at hChk
                simp only [Bool.and_eq_true, beq_iff_eq] at hIsTailBr
                exact checkArm64AtomBlockInsns_sound_nonReloc_tailBr H curOff insn st freeSlots d64Spills remOps fs env tr s
                  hCompat hCodeAt hChk.1 hChk.2 hIsTailBr.2
              · have hIsTailBrF : ((n == 0) &&
                    checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = false :=
                  Bool.eq_false_iff.mpr hIsTailBr
                simp only [hIsTailBrF, Bool.false_eq_true, ↓reduceIte] at hChk
                by_cases hIsSwitch : ((n == 0) &&
                    checkArm64AtomSwitch atom hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                      curOff insn st remOps term) = true
                · have hIsSwitch' : ((n == 0) &&
                      checkArm64AtomSwitch atom hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                        (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                        (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                        (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                        (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                        curOff insn st remOps term) = true := hIsSwitch
                  simp only [hIsSwitch', ↓reduceIte, Bool.and_eq_true] at hChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hIsSwitch
                  exact checkArm64AtomBlockInsns_sound_nonReloc_switch H curOff insn st freeSlots d64Spills remOps fs env tr s
                    hCompat hSlots hCodeAt hChk.1 hChk.2 hIsSwitch.2 (hJump (Or.inl hIsSwitch.1))
                · have hIsSwitchF : ((n == 0) &&
                      checkArm64AtomSwitch atom hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                        (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                        (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                        (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                        (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                        curOff insn st remOps term) = false :=
                    Bool.eq_false_iff.mpr hIsSwitch
                  simp only [hIsSwitchF, Bool.false_eq_true, ↓reduceIte] at hChk
                  by_cases hIsTerm : ((n == 0) &&
                      checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                        (BitVec.ofNat 64 curOff) insn st remOps term) = true
                  · have hIsTerm' : ((n == 0) &&
                        checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                          (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                          (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                          (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                          (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                          (BitVec.ofNat 64 curOff) insn st remOps term) = true := hIsTerm
                    simp only [hIsTerm', ↓reduceIte, Bool.and_eq_true] at hChk
                    simp only [Bool.and_eq_true, beq_iff_eq] at hIsTerm
                    exact checkArm64AtomBlockInsns_sound_nonReloc_term H n curOff insn st freeSlots d64Spills remOps fs env tr s
                      hCompat hSlots hNoSvc hCodeAt hNoTpSplit hChk.1 hChk.2 hIsTerm.2 (hJump (Or.inl hIsTerm.1))
                  · have hIsTermF : ((n == 0) &&
                        checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                          (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                          (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                          (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                          (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                          (BitVec.ofNat 64 curOff) insn st remOps term) = false :=
                      Bool.eq_false_iff.mpr hIsTerm
                    simp only [hIsTermF, Bool.false_eq_true, ↓reduceIte] at hChk
                    cases hSelfOpt : checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                    | some selfRes =>
                        rcases selfRes with ⟨st', opsRest⟩
                        simp only [hSelfOpt] at hChk
                        exact checkArm64AtomBlockInsns_sound_nonReloc_selfCall H n curOff st freeSlots d64Spills remOps fs env tr s
                          insn st' opsRest hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit hSelfOpt hChk (fwd_ih_u ihStep)
                    | none =>
                        simp only [hSelfOpt] at hChk
                        cases hBlrAdr : checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps with
                        | some baRes =>
                            rcases baRes with ⟨st', opsRest⟩
                            simp only [hBlrAdr] at hChk
                            exact checkArm64AtomBlockInsns_sound_nonReloc_blrAdr H n curOff st freeSlots d64Spills remOps fs env tr s
                              insn st' opsRest hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit hBlrAdr hChk (fwd_ih_u ihStep)
                        | none =>
                            simp only [hBlrAdr] at hChk
                            cases hProbe : checkArm64AtomStackProbeSlow atom cc
                                (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) curOff insn st remOps with
                            | some res =>
                                rcases res with ⟨st', opsRest⟩
                                simp only [hProbe] at hChk
                                cases n with
                                | zero => cases hChk
                                | succ n1 =>
                                cases n1 with
                                | zero => cases hChk
                                | succ n2 =>
                                cases n2 with
                                | zero => cases hChk
                                | succ n3 =>
                                cases n3 with
                                | zero => cases hChk
                                | succ n' =>
                                    exact checkArm64AtomBlockInsns_sound_nonReloc_stackProbe H (n' + 4) curOff st freeSlots d64Spills remOps fs env tr s
                                      insn n' st' opsRest hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hRel hOffAl rfl hProbe hChk (fwd_ih_u ihStep)
                            | none =>
                                exact checkArm64AtomBlockInsns_sound_nonReloc_d64 H n curOff st freeSlots d64Spills remOps fs env tr s
                                  insn hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit hNoD64Cur
                                  hRel hBoundsT hDec hSvcBadF hIsTailBrF hIsSwitchF hIsTermF hSelfOpt hBlrAdr hProbe hChkOrig (fwd_ih_u ihStep)
      · have hBoundsF : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false :=
          decide_eq_false hBounds
        simp only [hBoundsF, Bool.not_false, ↓reduceIte] at hChk; cases hChk

theorem checkArm64AtomBlockInsnsSlow_sound
    {tpidrMode : Option Dfrac} {exactPres : Bool} {svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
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
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap
      maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack
      ab blkId blkOps term post tailPost jump cont)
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
    ∀ count, BlockInsnsSlowProp tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit
      envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont count := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  cases count with
  | zero =>
      intro curOff st freeSlots d64Spills remOps fs env tr s hCompat hSlots _hOpsSub _hLive _hNoD64 hChk _hNoTp _hNoSvc _
      change (checkArm64Fallthrough _ _ _ _ _ _ _ _ _ && _ && _) = true at hChk
      simp only [Bool.and_eq_true] at hChk
      exact checkArm64AtomBlockInsns_sound_zero hJump curOff st freeSlots d64Spills remOps fs env tr s
        hCompat hSlots ⟨hChk.1.1, hChk.1.2, hChk.2⟩
  | succ n =>
      intro curOff st freeSlots d64Spills remOps fs env tr s hCompat hSlots hOpsSub hLive hNoD64 hChk hNoTp hNoSvc _
      exact checkArm64AtomBlockInsns_sound_step H n curOff st freeSlots d64Spills remOps fs env tr s
        hCompat hSlots hOpsSub hLive hNoD64 hChk hNoTp hNoSvc (fun _ => hJump)
        (fun m hm curOff' st' fs' d64' ops' frame' env' tr' s' h1 hSl h2 h3 h4 h5 h6 h7 _ =>
          ih m hm curOff' st' fs' d64' ops' frame' env' tr' s' h1 hSl h2 h3 h4 h5 h6 h7 trivial)

theorem checkArm64AtomBlockInsns_sound
    {tpidrMode : Option Dfrac} {exactPres : Bool} {svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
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
    (hBlkMem : ∃ b ∈ fn.blocks, b.ops = blkOps ∧ b.term = term)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat)
    (hGoOuter : hints.goFpRedZone = true → outerFlavor = .goInternal)
    (hAb0 : ab 0 = rb0.sp + intToBv64 (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : exactPres = false → PreservedSubFor outerFlavor cc)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true)
    (hReclaim : (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗
        frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
      StackBelow (hints.stackEntryBase rb0.sp) cap)
    (hTopSplit : hints.goFpRedZone = false →
      let topBytes := frameChunksTopNonAllocaBytes hints.chunks
      topBytes ≤ rb0.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
      ∃ R : SepProp,
        (frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
          freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
        (R ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) topBytes))
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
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
    (hCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)))
    (hGoCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hIndCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)))
    (hGoIndCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCallsInd : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec))
    (hGoCallsInd : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCallsIndExt : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec))
    (hGoCallsIndExt : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeExtStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hTailAllocIndCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig realSpec)))
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hTailStackNoAlloc : hints.goFpRedZone = false →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailPostNoAlloc : exactPres = false → hints.goFpRedZone = false → ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc')
    (hTailPostAlloc : exactPres = false → hints.goFpRedZone = false → ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.tailAllocIndCallees ≠ [] →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc')
    (hTailMode : exactPres = false →
      ((hints.goFpRedZone = false →
        (frameChunksNoLocalAllocas hints.chunks = true ∨
         atom.relocs.all (fun r => r.kind != .jump26) = true ∨
         (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
         d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
           calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))) ∧
       (hints.goFpRedZone = true → frameChunksNoLocalAllocas hints.chunks = false →
        ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
          d.stackNeed = 0 → calleeStack d = 0) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (hints.goFpRedZone = false →
        ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) ∧
       (hints.goFpRedZone = true →
        ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        desc.flavor = .goInternal →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
          (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec)) ∧
       (∀ (pc' : BitVec 64) (rb' : MachineRegs),
        pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb' →
        (regsOwn rb' ∗
          StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
          freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
          tailPost (readCallConvRets cc rb') ∗
          tpidrOpt tpidrMode tp) ⊢ cont pc')) ∨
      (hints.goFpRedZone = false ∧
       (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        hints.tailAllocCallees.isEmpty = true →
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (pc' : BitVec 64) (rb2 : MachineRegs),
        pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
        (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
          tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc')))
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
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont)
    (hExit : ∀ (fs : FrameState Arm64Loc) (pc' : BitVec 64),
      FsCompatOpt exactPres rb0 ab fs →
      (L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs post (fun _ => ⌜False⌝) pc' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
        tpidrOpt tpidrMode tp) ⊢
      cont pc')
    (hNoSlot : trackSlots = true → cc.callerReturnSlot = false)
    (hContBupd : trackSlots = true → ∀ pc', (|==> cont pc') ⊢ cont pc')
    (hUnwindExit : trackSlots = true → ∀ pc',
      (StackBelow (hints.stackEntryBase rb0.sp) cap ∗ onUnwind pc' ∗ tpidrOpt tpidrMode tp) ⊢ cont pc')
    (hUnwindFalse : trackSlots = false → ∀ pc', onUnwind pc' ⊢ ⌜False⌝)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true) :=
      by exact fun h => absurd rfl h) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      FsCompatOpt exactPres rb0 ab fs →
      SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills →
      (∀ o ∈ remOps, o ∈ blkOps) →
      (∀ i < count, isLiveAtomOffset hints (curOff + i * 4)) →
      (exactPres = true → ∀ i < count, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
        match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
        | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
        | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
        | _ => True) →
      checkArm64AtomBlockInsns atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
        count curOff st freeSlots d64Spills remOps = true →
      (tpidrMode = none →
        checkAtomNoMrsTpidrBlockInsns atom count curOff = true ∨
        remOps.all (fun op => !opUsesTlsBase op) = true) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsns atom count curOff = true) ∨
        remOps.all (fun op => !opUsesSyscall op) = true) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp freeSlots ∗
        d64SpillsRes fs d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
  have H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont := ⟨hBlkMem, hAlignAtom, hFrameMod, hSp0Al, hRedSp, hGoOuter, hAb0, hCap, hStackLe, hTailStackLe, hTailAllocStackLe, hIndStackLe, hTailIndStackLe, hIndExtStackLe, hIndExtTailStackLe, hTailAllocIndStackLe, hPres, hExact, hChunksAlloc, hReclaim, hTopSplit, hCode, hVen, hDataRefs, hSyms, hGotRefs, hGotPairs, hTlsDescRefs, hCalls, hGoCalls, hIndCalls, hGoIndCalls, hCallsInd, hGoCallsInd, hCallsIndExt, hGoCallsIndExt, hTailAllocIndCalls, hJumpTablesExt, hTailStackNoAlloc, hTailPostNoAlloc, hTailPostAlloc, hTailMode, hExit, hNoSlot, hContBupd, hUnwindExit, hUnwindFalse, hCpu⟩
  intro count0 curOff0 st0 freeSlots0 d64Spills0 remOps0 fs0 env0 tr0 s0
    hCompat0 hSlots0 hOpsSub0 hLive0 hNoD640 hChk0 hNoTp0 hNoSvc0
  rw [checkArm64AtomBlockInsns_eq_true_iff] at hChk0
  have hNoTp0' : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom count0 curOff0 = true ∨
      remOps0.all (fun op => !opUsesTlsBase op) = true := fun h =>
    (hNoTp0 h).imp (fun ht => ((checkAtomNoMrsTpidrBlockInsns_eq_true_iff atom count0 curOff0).mp ht).2) id
  have hNoSvc0' : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom count0 curOff0 = true) ∨
      remOps0.all (fun op => !opUsesSyscall op) = true :=
    hNoSvc0.imp id fun h0 =>
      h0.imp id fun h =>
        h.imp (fun ⟨hm, ht⟩ => ⟨hm, ((checkAtomNoTpidrBlockInsns_eq_true_iff atom count0 curOff0).mp ht).2⟩) id
  exact checkArm64AtomBlockInsnsSlow_sound H hJump count0 curOff0 st0 freeSlots0 d64Spills0 remOps0
    fs0 env0 tr0 s0 hCompat0 hSlots0 hOpsSub0 hLive0 hNoD640 hChk0.2 hNoTp0' hNoSvc0' trivial

theorem wpAtEff_bupd_post
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → SepProp} :
    WpAtEff onExit pc (fun pc' => |==> Q pc') ⊢ WpAtEff onExit pc Q := by
  refine Entails.trans ?_ (wpAtEff_bind (mid := fun pc' => |==> Q pc') (Q := Q))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ ?_)
  apply sepForall_intro; intro pc'
  refine sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj _)) ?_)
  exact wpAtEff_of_reachesEff (reachesEffG_bupd_left (A := arm64EffHoareArch) (Entails.refl _)
    (reachesEffG_conseq (A := arm64EffHoareArch) (Entails.refl _)
      (reachesEffG_refl (A := arm64EffHoareArch) (onExit := onExit) (pc := pc') (P := Q pc'))
      (fun pc'' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))

theorem add_intToBv64_toNat_mod16 (sp : BitVec 64) (off : Int)
    (hsp : sp.toNat % 16 = 0) :
    (sp + intToBv64 off).toNat % 16 = (Int.emod off 16).toNat := by
  simp only [intToBv64, BitVec.toNat_add, BitVec.toNat_ofInt]
  change (sp.toNat + (off % (2 ^ 64 : Int)).toNat) % 2 ^ 64 % 16 = (off % (16 : Int)).toNat
  omega

/-- Pure stack-layout invariant exposed by `arm64AtomBridge_abiLowerSoundTermTpidrWith`:
    `ab` is `frameChunksAb sp0 frameSize chunks` for some 16-byte-aligned entry stack pointer
    `sp0`, giving exact alignment and inter-alloca offset arithmetic. -/
@[expose] def FrameChunksAbLayout (frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : Prop :=
  ∃ sp0 : BitVec 64, sp0.toNat % 16 = 0 ∧ ab = frameChunksAb sp0 frameSize chunks

theorem FrameChunksAbLayout.ab_eq_callerSp_of_off {frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} {slot : AllocaId}
    (hLay : FrameChunksAbLayout frameSize chunks ab)
    (hOff : frameChunkAllocaOff frameSize chunks slot = -(frameSize : Int)) :
    ab slot = frameChunksCallerSp frameSize chunks ab := by
  rcases hLay with ⟨sp0, _, rfl⟩
  rw [frameChunksCallerSp_frameChunksAb]
  simp only [frameChunksAb]
  have hAux : (frameChunkAllocaOffAux (-(frameSize : Int)) slot chunks).getD (-(frameSize : Int)) =
      -(frameSize : Int) := hOff
  rw [hAux, intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]

/-- Entry-`sp`-pinned layout predicate for `frameChunksAb`: preserves the exact identity
    `sp0 = rb.sp` (rather than hiding `sp0` existentially), so functions that read incoming
    caller stack arguments at `[rb.sp + off .. rb.sp + off + N)` can rewrite
    `ab 0 + BitVec.ofNat 64 frameSize = rb.sp` and
    `ab 0 + BitVec.ofNat 64 (frameSize + off) = rb.sp + BitVec.ofNat 64 off`. -/
@[expose] def FrameChunksAbLayoutAt (sp0 : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) (ab : AllocaId → BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ ab = frameChunksAb sp0 frameSize chunks

theorem FrameChunksAbLayoutAt.toLayout {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    FrameChunksAbLayout frameSize chunks ab :=
  ⟨sp0, h.1, h.2⟩

theorem FrameChunksAbLayoutAt.callerSp_eq {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    frameChunksCallerSp frameSize chunks ab = sp0 - BitVec.ofNat 64 frameSize := by
  rw [h.2, frameChunksCallerSp_frameChunksAb]

theorem FrameChunksAbLayoutAt.ab_eq_sp0_add_off {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64} (slot : AllocaId)
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    ab slot = sp0 + intToBv64 (frameChunkAllocaOff frameSize chunks slot) := by
  rw [h.2]; rfl

theorem FrameChunksAbLayoutAt.ab_add_frameSize_eq_sp0 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64} {slot : AllocaId}
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOff frameSize chunks slot = -(frameSize : Int) := by rfl) :
    ab slot + BitVec.ofNat 64 frameSize = sp0 := by
  rw [h.ab_eq_sp0_add_off slot, hOff, intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]
  bv_omega

theorem FrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOff frameSize chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 + BitVec.ofNat 64 frameSize = sp0 :=
  h.ab_add_frameSize_eq_sp0 hOff

theorem FrameChunksAbLayoutAt.ab0_add_eq_sp0_add {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayoutAt sp0 frameSize chunks ab) (off : Nat)
    (hOff : frameChunkAllocaOff frameSize chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 + BitVec.ofNat 64 (frameSize + off) = sp0 + BitVec.ofNat 64 off := by
  have h0 := h.ab0_add_frameSize_eq_sp0 hOff
  have hSplit : BitVec.ofNat 64 (frameSize + off) =
      BitVec.ofNat 64 frameSize + BitVec.ofNat 64 off := by
    bv_omega
  rw [hSplit, ← BitVec.add_assoc, h0]

/-- Pure stack-layout invariant for Go `-8(sp)` red-zone frames: `ab` is
    `frameChunksAbAt sp0 (-(frameSize : Int) - 8) chunks` for some 16-byte-aligned entry
    stack pointer `sp0`. -/
@[expose] def GoFrameChunksAbLayout (frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : Prop :=
  ∃ sp0 : BitVec 64, sp0.toNat % 16 = 0 ∧ ab = frameChunksAbAt sp0 (-(frameSize : Int) - 8) chunks

/-- Entry-`sp`-pinned layout predicate for Go `-8(sp)` red-zone frames (`sp0 = rb.sp`). -/
@[expose] def GoFrameChunksAbLayoutAt (sp0 : BitVec 64) (frameSize : Nat)
    (chunks : List FrameChunk) (ab : AllocaId → BitVec 64) : Prop :=
  sp0.toNat % 16 = 0 ∧ ab = frameChunksAbAt sp0 (-(frameSize : Int) - 8) chunks

theorem GoFrameChunksAbLayoutAt.toLayout {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    GoFrameChunksAbLayout frameSize chunks ab :=
  ⟨sp0, h.1, h.2⟩

theorem GoFrameChunksAbLayoutAt.callerSp_eq {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    goFrameChunksCallerSp frameSize chunks ab = sp0 - BitVec.ofNat 64 frameSize := by
  rw [h.2, goFrameChunksCallerSp_frameChunksAbAt]

theorem GoFrameChunksAbLayoutAt.ab_eq_sp0_add_off {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64} (slot : AllocaId)
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab) :
    ab slot = sp0 + intToBv64 (frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks slot) := by
  rw [h.2]; rfl

theorem GoFrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) := by rfl) :
    ab 0 + BitVec.ofNat 64 frameSize = sp0 := by
  rw [h.ab_eq_sp0_add_off 0, hOff, intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]
  bv_omega

theorem GoFrameChunksAbLayoutAt.ab0_add_eq_sp0_add {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab) {k : Nat} (off : Nat)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(k : Int) := by rfl) :
    ab 0 + BitVec.ofNat 64 (k + off) = sp0 + BitVec.ofNat 64 off := by
  rw [h.ab_eq_sp0_add_off 0, hOff, intToBv64, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    ← BitVec.sub_eq_add_neg]
  have hSplit : BitVec.ofNat 64 (k + off) = BitVec.ofNat 64 k + BitVec.ofNat 64 off := by
    bv_omega
  rw [hSplit, ← BitVec.add_assoc]
  bv_omega

theorem GoFrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0_add_8 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) + 8 := by rfl) :
    ab 0 + BitVec.ofNat 64 frameSize = sp0 + 8#64 := by
  rw [h.ab_eq_sp0_add_off 0, hOff, intToBv64]
  have hAdd : BitVec.ofInt 64 (-(frameSize : Int) + 8) + BitVec.ofNat 64 frameSize = 8#64 := by
    rw [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    bv_omega
  rw [BitVec.add_assoc, hAdd]

theorem GoFrameChunksAbLayoutAt.ab0_add_frameSize_add_8_eq_sp0 {sp0 : BitVec 64} {frameSize : Nat}
    {chunks : List FrameChunk} {ab : AllocaId → BitVec 64}
    (h : GoFrameChunksAbLayoutAt sp0 frameSize chunks ab)
    (hOff : frameChunkAllocaOffAt (-(frameSize : Int) - 8) chunks 0 = -(frameSize : Int) - 8 := by rfl) :
    ab 0 + BitVec.ofNat 64 (frameSize + 8) = sp0 := by
  rw [h.ab_eq_sp0_add_off 0, hOff, intToBv64]
  have hAdd : BitVec.ofInt 64 (-(frameSize : Int) - 8) + BitVec.ofNat 64 (frameSize + 8) = 0#64 := by
    rw [show (-(frameSize : Int) - 8) = -((frameSize + 8 : Nat) : Int) by omega,
      BitVec.ofInt_neg, BitVec.ofInt_natCast]
    bv_omega
  rw [BitVec.add_assoc, hAdd, BitVec.add_zero]

/-- Strengthened layout predicate for `frameChunksAb` that also exposes the stack-capacity lower
    bound `minSp ≤ sp0.toNat` (whenever `minSp ≤ 0xfffffffffffffff0`), allowing callers with
    headroom `frameSize < minSp` to prove stack-allocated pointers are non-null (`ab slot ≠ 0#64`). -/
@[expose] def FrameChunksAbLayoutMin (minSp frameSize : Nat) (chunks : List FrameChunk)
    (ab : AllocaId → BitVec 64) : Prop :=
  ∃ sp0 : BitVec 64, sp0.toNat % 16 = 0 ∧
    (minSp ≤ 0xfffffffffffffff0 → minSp ≤ sp0.toNat) ∧
    ab = frameChunksAb sp0 frameSize chunks

theorem FrameChunksAbLayoutMin.toLayout {minSp frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} (h : FrameChunksAbLayoutMin minSp frameSize chunks ab) :
    FrameChunksAbLayout frameSize chunks ab :=
  let ⟨sp0, hAl, _, hAb⟩ := h; ⟨sp0, hAl, hAb⟩

theorem FrameChunksAbLayoutMin.to_layout {minSp frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} (h : FrameChunksAbLayoutMin minSp frameSize chunks ab) :
    FrameChunksAbLayout frameSize chunks ab :=
  h.toLayout

theorem FrameChunksAbLayoutMin.nonempty (minSp frameSize : Nat) (chunks : List FrameChunk) :
    ∃ ab, FrameChunksAbLayoutMin minSp frameSize chunks ab :=
  ⟨frameChunksAb 0xfffffffffffffff0#64 frameSize chunks,
    0xfffffffffffffff0#64, by decide, fun h => h, rfl⟩

theorem FrameChunksAbLayoutMin.ab_ne_zero {minSp frameSize : Nat} {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} {slot : AllocaId}
    (h : FrameChunksAbLayoutMin minSp frameSize chunks ab)
    (hOff : frameChunkAllocaOff frameSize chunks slot = -(frameSize : Int))
    (hLt : frameSize < minSp) (hMax : minSp ≤ 0xfffffffffffffff0) :
    ab slot ≠ 0#64 := by
  obtain ⟨sp0, _, hMin, rfl⟩ := h
  have hGe : minSp ≤ sp0.toNat := hMin hMax
  have hSub : frameChunksAb sp0 frameSize chunks slot = sp0 - BitVec.ofNat 64 frameSize := by
    unfold frameChunksAb
    change sp0 + intToBv64 (frameChunkAllocaOff frameSize chunks slot) = sp0 - BitVec.ofNat 64 frameSize
    rw [hOff]
    apply BitVec.eq_of_toNat_eq
    have hNeg : (intToBv64 (-(frameSize : Int))).toNat = (2 ^ 64 - frameSize % 2 ^ 64) % 2 ^ 64 := by
      unfold intToBv64; simp only [BitVec.toNat_ofInt]; omega
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hNeg]
    omega
  rw [hSub]
  intro hEq
  have hToNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hToNat
  have hSpLt : sp0.toNat < 2 ^ 64 := sp0.isLt
  omega

end -- public section

private theorem tailCall_noAlloca_of_guard {chunks : List FrameChunk} {fn : V4Fn}
    (hChunksAlloc : checkFrameChunksAllocasAux 0 chunks fn.allocas = true)
    (hNoTailAlloca : (!(chunks.any fun | .localAlloca _ _ => true | _ => false) ||
      fn.blocks.all (fun b => match b.term with | .tailCall _ _ _ => false | _ => true)) = true)
    (hHasTail : ∃ b ∈ fn.blocks, ∃ sym ccId argVars, b.term = .tailCall sym ccId argVars) :
    fn.allocas = [] := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hNoTailAlloca
  rcases hNoTailAlloca with hNoAlloc | hAll
  · exact allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
  · rcases hHasTail with ⟨b, hbMem, sym, ccId, argVars, hbTerm⟩
    have hF := hAll b hbMem
    simp [hbTerm] at hF

public section

theorem arm64AtomBridge_abiLowerSoundTermOptGenAtCpu
    (entryOff : Nat)
    (tpidrMode : Option Dfrac) (exactPres : Bool) {svcNoTpidr : Bool} {outerFlavor : AbiFlavor}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (tailWrap : (AllocaId → BitVec 64) → (List Val → SepProp) → List Val → SepProp)
    (maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → PreservedSubFor outerFlavor cc)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomAtOffCpu entryOff atom ccTable hints fn = true)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailWrapNoAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hTailWrapAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.tailAllocIndCallees ≠ [] →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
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
    (hTailMode :
      ((frameChunksNoLocalAllocas hints.chunks = true ∨
        atom.relocs.all (fun r => r.kind != .jump26) = true ∨
        (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
          calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks)) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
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
          (V4CallSpec.toCallSpec sig spec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> (allocaRes fn.allocas ab ∗ tailPost rets))) ∨
      ((∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        hints.tailAllocCallees.isEmpty = true →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> tailPost rets)))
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
          targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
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
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig realSpec)))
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
      let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (tailWrap ab tailPost)
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
         tpidrOpt tpidrMode tp)
        (fun pc' =>
          ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb' outerFlavor⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
           (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
         tpidrOpt tpidrMode tp) := by
  let _ := hNoStxr
  -- Unpack whole-atom checker hypotheses
  unfold checkArm64AtomAtOffCpu checkArm64AtomHeaderForAtCpu at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNotGo, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, hFrameBound⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hNodup⟩, hLenEq⟩, hEntryChk⟩, hBlocksChk⟩
  have hBaseOffEq : hints.frameBaseOff = -(hints.frameSize : Int) := by
    simp [Arm64AtomHints.frameBaseOff, hNotGo]
  have hRedBytesEq : hints.redZoneBytes = 0 := by
    simp [Arm64AtomHints.redZoneBytes, hNotGo]
  have hEntryBaseEq : ∀ sp, hints.stackEntryBase sp = sp := fun sp => by
    simp [Arm64AtomHints.stackEntryBase, hNotGo]
  have hRemBaseEq : ∀ sp, hints.stackRemBase sp = sp - BitVec.ofNat 64 hints.frameSize := fun sp => by
    simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hNotGo]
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
      intro tp rb cap post tailPost hSpAl hCap
      dsimp only
      by_cases hSpLt : rb.sp.toNat < hints.frameSize + maxCalleeStack
      · rw [reaches_iff_reachesEff_erased]
        apply reachesEff_of_wpAtEff
        refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hCap)) ?_
        refine Entails.trans (Q := ⌜hints.frameSize + maxCalleeStack ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
          (pure_sepConj_elim_left fun hLe => by omega)
      let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
      have hAbLayout : FrameChunksAbLayout hints.frameSize hints.chunks ab := ⟨rb.sp, hSpAl, rfl⟩
      rw [reaches_iff_reachesEff_erased]
      apply reachesEff_of_wpAtEff
      have hFrameLeCap : hints.frameSize ≤ cap := by omega
      let PadRes := frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
      let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗ PadRes
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
      refine Entails.trans (Q := ⌜hints.frameSize ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hFrameLeSp => ?_)
      have hSubMod : (rb.sp - BitVec.ofNat 64 hints.frameSize).toNat % 16 = 0 := by
        have hSpLt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
        have hFrameLt : hints.frameSize < 2 ^ 64 := Nat.lt_of_le_of_lt hFrameLeSp hSpLt
        have hLe : (BitVec.ofNat 64 hints.frameSize).toNat ≤ rb.sp.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFrameLt]; exact hFrameLeSp
        rw [BitVec.toNat_sub_of_le hLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFrameLt]
        omega
      have hTopBytesLe : frameChunksTopNonAllocaBytes hints.chunks ≤ hints.frameSize :=
        hFrameBytes ▸ frameChunksTopNonAllocaBytes_le hints.chunks
      have hTopSplit :
          let topBytes := frameChunksTopNonAllocaBytes hints.chunks
          topBytes ≤ rb.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
          ∃ R : SepProp,
            (frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
              freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
            (R ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 topBytes) topBytes) :=
        ⟨by omega, by omega,
          frameChunks_split_topNonAlloca rb.sp hints.chunks (-(hints.frameSize : Int))
            (by omega) (by omega)⟩
      have hCarve : ptsToUninit (rb.sp - BitVec.ofNat 64 hints.frameSize) hints.frameSize =
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) :=
        carve_frameChunks_eq (entrySp := rb.sp) hFrameBytes hFrameBound hChunksAlloc hFrameLeSp
      have hReclaim : (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
          StackBelow rb.sp cap := by
        have hRearr : (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
            (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
              (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) :=
          Entails.antisymm (by sep_perm) (by sep_perm)
        rw [hRearr, ← hCarve]
        have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
        simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
      rw [hCarve]
      let retTarget : BitVec 64 → SepProp := fun pc' =>
        ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb' outerFlavor⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
         (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
        tpidrOpt tpidrMode tp
      let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
      let Φ : BlockId → List Val → SepProp := fun b vs =>
        ∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc,
        ∀ₛ tr : List (AsmCore.Effect RegWidth), ∀ₛ s : _root_.Arm64.State,
          ⌜hints.blocks[b]? = some bh ∧ FsCompatOpt exactPres rb ab fs ∧
           SlotPermInv true hints bh.saved bh.retState bh.freeSlots bh.d64Spills⌝ -∗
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
            (tailWrap ab tailPost)
            (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
        intro b vs
        refine sepForall_intro fun bh => sepForall_intro fun fs =>
          sepForall_intro fun tr => sepForall_intro fun s =>
          sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat, hSlots⟩ =>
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
                have hNoD64Blk : exactPres = true → ∀ i < bh.insnsLen,
                    (relocSiteAt atom.relocs (bh.off + i * 4)).isNone = true →
                    match _root_.Arm64.decode (word32OfBytesLE atom.bytes (bh.off + i * 4)) with
                    | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
                    | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
                    | _ => True := fun hEx i hi hRelN => by
                  have hAll := (hExact hEx).2.2.2.2.2.2
                  unfold atomHasNoD64Spill at hAll
                  have hB := List.all_eq_true.mp hAll bh hBhMem
                  simp only [hDead, Bool.false_or, Bool.and_eq_true] at hB
                  have hI := List.all_eq_true.mp hB.2 i (List.mem_range.mpr hi)
                  have hSomeF : (relocSiteAt atom.relocs (bh.off + i * 4)).isSome = false := by
                    cases hR : relocSiteAt atom.relocs (bh.off + i * 4) <;> simp [hR] at hRelN ⊢
                  simp only [hSomeF, Bool.false_eq_true, ↓reduceIte] at hI
                  cases hD : _root_.Arm64.decode (word32OfBytesLE atom.bytes (bh.off + i * 4)) with
                  | none => trivial
                  | some ins =>
                      rw [hD] at hI
                      cases ins with
                      | ldrSimd sz vt _ => cases sz <;> first | trivial | exact hI
                      | ldpSimd sz vt1 vt2 _ => cases sz <;> first | trivial | exact hI
                      | _ => trivial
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
                have hBlockSim := checkArm64AtomBlockInsns_sound (tpidrMode := tpidrMode) (exactPres := exactPres) (svcNoTpidr := svcNoTpidr) (outerFlavor := outerFlavor) (trackSlots := true)
                  (atom := atom) (pl := pl) (ctx := ctx) (ccTable := ccTable) (cc := cc)
                  (hints := hints) (fn := fn) (onExit := onExit) (onUnwind := onUnwind) (envCtx := envCtx ab) (tp := tp)
                  (rb0 := rb) (cap := cap) (maxCalleeStack := maxCalleeStack)
                  (calleeStack := calleeStack) (tailAllocStack := tailAllocStack)
                  (indCalleeStack := indCalleeStack)
                  (indCalleeExtStack := indCalleeExtStack) (tailAllocIndStack := tailAllocIndStack)
                  (ab := ab) (blkId := b) (blkOps := blk.ops) (term := blk.term)
                  (post := fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (tailPost := tailWrap ab tailPost)
                  (jump := Φ) (cont := innerTarget)
                  ⟨blk, hBlkMem, rfl, rfl⟩
                  hAlignAtom hFrameMod hSpAl (by rw [hRedBytesEq]; omega)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (by rw [hBaseOffEq]; rfl) hCap hStackLe hTailStackLe hTailAllocStackLe
                  hIndStackLe hTailIndStackLe hIndExtStackLe hIndExtTailStackLe hTailAllocIndStackLe
                  hPres hExact hChunksAlloc
                  (by rw [hRemBaseEq, hBaseOffEq, hEntryBaseEq]; exact hReclaim)
                  (fun _ => by rw [hBaseOffEq]; exact hTopSplit) hCode hVen
                  (fun desc hd => hDataRefs ab desc hAbLayout hd)
                  (fun desc hd => hSyms ab desc hAbLayout hd)
                  (fun desc hd => hGotRefs ab desc hAbLayout hd)
                  (fun desc hd => hGotPairs ab desc hAbLayout hd)
                  (fun desc hd => hTlsDescRefs ab desc hAbLayout hd)
                  (fun _ desc calleeCc sig spec hHasCall => by
                    rw [← frameChunksCallerSp_frameChunksAb rb.sp hints.frameSize hints.chunks]
                    exact hCalls ab desc calleeCc sig spec hAbLayout hHasCall)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc targetPc spec => by
                    rw [← frameChunksCallerSp_frameChunksAb rb.sp hints.frameSize hints.chunks]
                    exact hIndCalls ab desc calleeCc targetPc spec hAbLayout)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc sig fnPtr spec => hCallsInd ab desc calleeCc sig fnPtr spec hAbLayout)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc sig fnPtr spec => hCallsIndExt ab desc calleeCc sig fnPtr spec hAbLayout)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc sig fnPtr spec => hTailAllocIndCalls ab desc calleeCc sig fnPtr spec hAbLayout)
                  (fun d hd => hJumpTablesExt ab d hAbLayout hd)
                  (fun _ hNoAlloc => by
                    have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                    have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                    have hRecl := hReclaim
                    rw [hAlEmp] at hRecl
                    calc ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                            frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                            freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks))
                        = (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                            emp ∗ frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                            freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) :=
                          Entails.antisymm (by sep_perm) (by sep_perm)
                      _ = StackBelow rb.sp cap := hRecl)
                  (fun hNotEx _ pc' rb2 hNoAlloc hPc' hCs => by
                    subst hNotEx
                    dsimp only [innerTarget, retTarget]
                    have hPres2 : PresRel false cc rb rb2 outerFlavor := hCs
                    refine Entails.trans
                      (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
                        (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp))
                      (by sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left _ (hTailWrapNoAlloc ab tailPost (readCallConvRets cc rb2) hAbLayout hNoAlloc)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    refine Entails.trans
                      (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
                      (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                    refine pure_sepConj_intro_left hPc' ?_
                    refine Entails.trans ?_ (sepExists_intro _ rb2)
                    refine pure_sepConj_intro_left hPres2 ?_
                    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
                  (fun hNotEx _ pc' rb2 hNonEmpty hPc' hCs => by
                    subst hNotEx
                    dsimp only [innerTarget, retTarget]
                    have hPres2 : PresRel false cc rb rb2 outerFlavor := hCs
                    refine Entails.trans
                      (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
                        (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp))
                      (by sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left _ (hTailWrapAlloc ab tailPost (readCallConvRets cc rb2) hAbLayout hNonEmpty)) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                    refine Entails.trans
                      (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
                      (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                    refine pure_sepConj_intro_left hPc' ?_
                    refine Entails.trans ?_ (sepExists_intro _ rb2)
                    refine pure_sepConj_intro_left hPres2 ?_
                    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
                  (fun hNotEx => by
                    subst hNotEx
                    rcases hTailMode with ⟨hTopLe, hNoTailAlloc, hTailDirect, hTailWrapAlloc'⟩ | ⟨hTailReclaimCalls, hTailAllocCalls, hTailWrapPure⟩
                    · left
                      refine ⟨fun _ => hTopLe, fun h => Bool.noConfusion (hNotGo.symm.trans h), hNoTailAlloc,
                        fun _ desc calleeCc sig spec ⟨argVars, hTermEq⟩ =>
                          hTailDirect ab desc calleeCc sig spec hAbLayout ⟨blk, hBlkMem, argVars, hTermEq⟩,
                        fun h => Bool.noConfusion (hNotGo.symm.trans h),
                        fun pc' rb' hPc' hCs => by
                          rw [hRemBaseEq, hBaseOffEq]
                          dsimp only [innerTarget, retTarget]
                          refine Entails.trans
                            (Q := tailWrap ab tailPost (readCallConvRets cc rb') ∗
                              (regsOwn rb' ∗
                                StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
                                tpidrOpt tpidrMode tp))
                            (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ (hTailWrapAlloc' ab tailPost (readCallConvRets cc rb') hAbLayout)) ?_
                          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                          refine Entails.trans
                            (Q := (regsOwn rb' ∗
                                (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                  allocaRes fn.allocas ab ∗
                                  frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                  freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
                                tailPost (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
                            (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                          rw [hReclaim]
                          refine pure_sepConj_intro_left hPc' ?_
                          refine Entails.trans ?_ (sepExists_intro _ rb')
                          refine pure_sepConj_intro_left hCs ?_
                          exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩
                    · right
                      refine ⟨hNotGo,
                        fun desc calleeCc sig spec hEmp ⟨argVars, hTermEq⟩ =>
                          hTailReclaimCalls ab desc calleeCc sig spec hAbLayout hEmp ⟨blk, hBlkMem, argVars, hTermEq⟩,
                        fun desc calleeCc sig spec ⟨argVars, hTermEq⟩ =>
                          hTailAllocCalls ab desc calleeCc sig spec hAbLayout ⟨blk, hBlkMem, argVars, hTermEq⟩,
                        fun pc' rb2 hPc' hCs => by
                          dsimp only [innerTarget, retTarget]
                          refine Entails.trans
                            (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
                              (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp))
                            (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ (hTailWrapPure ab tailPost (readCallConvRets cc rb2) hAbLayout)) ?_
                          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                          refine Entails.trans
                            (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
                            (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                          refine pure_sepConj_intro_left hPc' ?_
                          refine Entails.trans ?_ (sepExists_intro _ rb2)
                          refine pure_sepConj_intro_left hCs ?_
                          exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩)
                  (fun tgt tgtArgs tgtBh fs' tr' s' _ hTgtBh hCompat' hSlots' => by
                    rw [hRemBaseEq, hBaseOffEq]
                    let W := ⌜hints.blocks[tgt]? = some tgtBh ∧ FsCompatOpt exactPres rb ab fs' ∧
                      SlotPermInv true hints tgtBh.saved tgtBh.retState tgtBh.freeSlots tgtBh.d64Spills⌝ -∗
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
                      (by dsimp only [StackRem]; sep_perm) ?_
                    dsimp only [W]
                    have hMP : ∀ {A B C : SepProp}, ((A -∗ B) ∗ A ∗ C) ⊢ (B ∗ C) := fun {A B C} =>
                      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left C (sepImp_mp A B))
                    refine Entails.trans (sepConj_mono_left _ (sepImp_elim_pure ⟨hTgtBh, hCompat', hSlots'⟩)) ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    refine Entails.trans hMP ?_
                    exact sepImp_mp _ _)
                  (fun fs' pc' hCompat' => by
                    rw [hRemBaseEq, hBaseOffEq]
                    have hStackBack : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                        StackBelow rb.sp cap := by
                      have hRearr : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                          (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                            (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) := by
                        dsimp only [StackRem, PadRes]; exact Entails.antisymm (by sep_perm) (by sep_perm)
                      rw [hRearr, ← hCarve]
                      have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
                      simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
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
                      have hPresRel : PresRel exactPres cc rb rb' outerFlavor := by
                        cases exactPres with
                        | true =>
                            dsimp only [PresRel, ite_true]
                            intro l hl
                            by_cases hSpL : l = .sp
                            · subst hSpL
                              have hSpEq : rb'.sp = rb.sp := by
                                change sRet.sp = rb.sp; rw [hSpRet, hCompat'.1]
                              simpa [Arm64Loc.readMachineRegs] using hSpEq
                            · rw [Arm64Loc.readMachineRegs_ofState sRet l, hPresRet l hl hSpL, hCompat'.2.2.2]
                        | false =>
                            dsimp only [PresRel, Bool.false_eq_true, ite_false]
                            refine calleeSavedPreservedFor_of_fsCompat hCompat' (hPres rfl) ?_ ?_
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
                        (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                      rw [hStackBack]
                      refine pure_sepConj_intro_left (hPcRet.trans (fsCompatOpt_retAddr hCompat')) ?_
                      refine Entails.trans ?_ (sepExists_intro _ rb')
                      refine pure_sepConj_intro_left hPresRel ?_
                      exact sepConj_mono_right _ (sepConj_mono_right _ (hInj (readCallConvRets cc rb')))
                    simp only [L1ExitRel, L1TailRel, v4_sepOr]
                    refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) ?_
                    exact sepOr_elim
                      (hArm post (fun _ => sepOr_intro_left _ _))
                      (Entails.trans (sepConj_mono_left _ (l1RetRel_false_elim (useTpidr := false) (Q := ⌜False⌝)))
                        (pure_sepConj_elim_left False.elim)))
                  (fun _ => hNoSlot)
                  (fun _ pc' => Entails.of_eq (bupd_trans _))
                  (fun _ pc' => by
                    rw [hEntryBaseEq]
                    dsimp only [innerTarget, retTarget]
                    refine Entails.trans ?_ (bupd_intro _)
                    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepOr_intro_right _ _)))
                  (fun h => by cases h)
                  hCpu
                  bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs
                have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                  cc (effErased ∗ ctx) (envCtx ab)
                  { tlsBase := tp } fs (fun out _ => onExit out)
                  (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) b Φ
                    (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                    (tailWrap ab tailPost) blk.term env')
                  FrameBlk
                  (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget)
                  bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                  (fun env1 => by
                    have hSlots1 : SlotPermInv true hints st1.savedMap st1.retState bh.freeSlots bh.d64Spills :=
                      slotPerm_of_savedRetEq hSlots (checkArm64AtomUndefLocs_saved_ret hUndef)
                    have hBS := hBlockSim env1 tr s hCompat hSlots1 hOps1Sub hLiveBlk hNoD64Blk
                      (by rw [hBaseOffEq]; exact hBlkOk) hBlkNoTp hBlkNoSvc
                    rw [hRemBaseEq, hBaseOffEq] at hBS
                    exact Entails.trans (by dsimp only [FrameBlk, StackRem]; sep_perm) hBS)
                rw [hAbFs] at hUndefSound
                refine Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
      -- Instantiate `wpBlockTerm_ind` at `fn.entry`
      have hWpInd := wpBlockTerm_ind (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (tailWrap ab tailPost)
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
      have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) := by
        simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased, v4_sepConj, v4_pers]
        exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
          (Entails.of_eq (sepConj_emp _).symm)
      have hEhFsEq : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
        (permSlots_sound rb.sp hEhFsPerm).symm
      have hEhD64Eq : d64SpillsRes fs0 eh.d64Spills = emp := by rw [hEhD64Nil]; rfl
      have hAddr0 : pl.atomAddr atom.id + BitVec.ofNat 64 eh.off =
          pl.atomAddr atom.id + BitVec.ofNat 64 entryOff := by
        rw [hEhOff0]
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
                  (tailWrap ab tailPost)
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             allocaRes fn.allocas ab))
          (by dsimp only [StackRem, PadRes, initFreeSlots, ab]; sep_perm) ?_
        rw [hEhD64Eq]
        refine sepConj_mono
          (sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
            (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hEhFsEq)
              (sepConj_mono Entails.rfl Entails.rfl)))))
          (Entails.trans (sepImp_mp _ _) (uninitBupd_mono arm64V4Arch.logic hWpInd))
      · rw [← hAddr0]
        refine wpAtEff_uninitBupd_elim ?_
        have hEntrySlots : SlotPermInv true hints eh.saved eh.retState eh.freeSlots eh.d64Spills := fun _ => by
          rw [hEhSaved, hEhRet, hEhD64Nil, hBaseOffEq]
          simp only [occupiedSlots, preservedMapSlots_allInReg, savedLocSlots, List.map_nil, List.nil_append]
          exact permSlots_to_perm hEhFsPerm
        let W := ⌜hints.blocks[fn.entry]? = some eh ∧ FsCompatOpt exactPres rb ab fs0 ∧
          SlotPermInv true hints eh.saved eh.retState eh.freeSlots eh.d64Spills⌝ -∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 -∗
          StackRem -∗
          freeSlotsRes rb.sp eh.freeSlots -∗
          d64SpillsRes fs0 eh.d64Spills -∗
          tpidrOpt tpidrMode tp -∗
          WpAtEff (fun out _ => onExit out)
            (pl.atomAddr atom.id + BitVec.ofNat 64 eh.off) innerTarget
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
        refine Entails.trans (sepConj_mono_left _ (sepImp_elim_pure ⟨hEntryH, fsCompatOpt_entry exactPres rb ab, hEntrySlots⟩)) ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        refine Entails.trans hMP ?_
        exact sepImp_mp _ _

theorem arm64AtomBridge_abiLowerSoundTermOptGenAt
    (entryOff : Nat)
    (tpidrMode : Option Dfrac) (exactPres : Bool) {svcNoTpidr : Bool} {outerFlavor : AbiFlavor}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (tailWrap : (AllocaId → BitVec 64) → (List Val → SepProp) → List Val → SepProp)
    (maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → PreservedSubFor outerFlavor cc)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomAtOff entryOff atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailWrapNoAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hTailWrapAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.tailAllocIndCallees ≠ [] →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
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
    (hTailMode :
      ((frameChunksNoLocalAllocas hints.chunks = true ∨
        atom.relocs.all (fun r => r.kind != .jump26) = true ∨
        (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
          d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
          calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks)) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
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
          (V4CallSpec.toCallSpec sig spec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> (allocaRes fn.allocas ab ∗ tailPost rets))) ∨
      ((∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        hints.tailAllocCallees.isEmpty = true →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩
            (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩
            (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> tailPost rets)))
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
          targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp hints.frameSize hints.chunks ab) spec)))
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
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig realSpec)))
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
      let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (tailWrap ab tailPost)
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
         tpidrOpt tpidrMode tp)
        (fun pc' =>
          ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb' outerFlavor⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
           (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
         tpidrOpt tpidrMode tp) := by
  have hSplit : hints.reqCpu = .baseline ∧ checkArm64AtomAtOffCpu entryOff atom ccTable hints fn = true := by
    unfold checkArm64AtomAtOff at hChk
    unfold checkArm64AtomAtOffCpu
    rw [hcc] at hChk ⊢
    simp only [Bool.and_eq_true, checkArm64AtomHeaderForAt_iff_cpu] at hChk ⊢
    exact ⟨cpuProfile_eq_of_beq hChk.1.1, hChk.1.2, hChk.2⟩
  exact arm64AtomBridge_abiLowerSoundTermOptGenAtCpu (hNoStxr := hNoStxr)
    entryOff tpidrMode exactPres (svcNoTpidr := svcNoTpidr) (outerFlavor := outerFlavor)
    onExit onUnwind atom pl ctx ccTable cc hints fn envCtx tailWrap
    maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack
    hcc hPres hExact hCode hVen hSplit.2 (fun hNe => absurd hSplit.1 hNe)
    hNoTp hNoSvc hStackLe hTailStackLe hTailAllocStackLe hIndStackLe hTailIndStackLe
    hIndExtStackLe hIndExtTailStackLe hTailAllocIndStackLe hTailWrapNoAlloc hTailWrapAlloc
    hCalls hTailMode hDataRefs hSyms hIndCalls hCallsInd hCallsIndExt hTailAllocIndCalls
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs

theorem arm64AtomBridge_abiLowerSoundTermOptGenCpu
    (tpidrMode : Option Dfrac) (exactPres : Bool) {svcNoTpidr : Bool}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (tailWrap : (AllocaId → BitVec 64) → (List Val → SepProp) → List Val → SepProp)
    (maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailWrapNoAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hTailWrapAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.tailAllocIndCallees ≠ [] →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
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
    (hTailMode :
      ((frameChunksNoLocalAllocas hints.chunks = true ∨
        atom.relocs.all (fun r => r.kind != .jump26) = true ∨
        (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
          calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks)) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> (allocaRes fn.allocas ab ∗ tailPost rets))) ∨
      ((∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        hints.tailAllocCallees.isEmpty = true →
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
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> tailPost rets)))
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
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig realSpec)))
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
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (tailWrap ab tailPost)
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hAt := arm64AtomBridge_abiLowerSoundTermOptGenAtCpu 0 tpidrMode exactPres (svcNoTpidr := svcNoTpidr) (outerFlavor := .sysv) onExit (fun _ => ⌜False⌝) atom pl ctx
    ccTable cc hints fn envCtx tailWrap maxCalleeStack calleeStack
    tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack hcc hPres hExact hCode hVen
    hChk hCpu hNoTp hNoSvc hStackLe hTailStackLe hTailAllocStackLe
    hIndStackLe hTailIndStackLe hIndExtStackLe hIndExtTailStackLe hTailAllocIndStackLe
    hTailWrapNoAlloc hTailWrapAlloc
    (fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (hTailMode.imp
      (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2,
        fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
          let h := h3 ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
          ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩, h4⟩)
      (fun ⟨h1, h2, h3⟩ => ⟨
        fun ab desc calleeCc sig spec hLay hEmp hHas hd hCc hSig hCall =>
          let ⟨rs, hp, hq, hw, hf⟩ := h1 ab desc calleeCc sig spec hLay hEmp hHas hd hCc hSig hCall
          ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
        fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
          let ⟨rs, hp, hq, hw, hf⟩ := h2 ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
          ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩, h3⟩))
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hLay hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls ab desc calleeCc targetPc spec hLay hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
        UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      Entails.trans (hCallsInd ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      Entails.trans (hCallsIndExt ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      let ⟨rs, hp, hq, hf⟩ := hTailAllocIndCalls ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall
      ⟨rs, hp, hq, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs hNoStxr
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
  · have hReach := Reaches.mono_post (fun pc' =>
      sepConj_mono_left _ (sepOr_elim (Entails.refl _)
        (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
      (hAt tp rb cap post tailPost hSpAl hCap)
    exact ⟨frameChunksAb rb.sp hints.frameSize hints.chunks,
      ⟨rb.sp, hSpAl, fun _ => by omega, rfl⟩, by simpa using hReach⟩

theorem arm64AtomBridge_abiLowerSoundTermOptGen
    (tpidrMode : Option Dfrac) (exactPres : Bool) {svcNoTpidr : Bool}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (tailWrap : (AllocaId → BitVec 64) → (List Val → SepProp) → List Val → SepProp)
    (maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailWrapNoAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hTailWrapAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.tailAllocIndCallees ≠ [] →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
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
    (hTailMode :
      ((frameChunksNoLocalAllocas hints.chunks = true ∨
        atom.relocs.all (fun r => r.kind != .jump26) = true ∨
        (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
          calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks)) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> (allocaRes fn.allocas ab ∗ tailPost rets))) ∨
      ((∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        hints.tailAllocCallees.isEmpty = true →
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
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> tailPost rets)))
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
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig realSpec)))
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
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (tailWrap ab tailPost)
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hAt := arm64AtomBridge_abiLowerSoundTermOptGenAt 0 tpidrMode exactPres (svcNoTpidr := svcNoTpidr) (outerFlavor := .sysv) onExit (fun _ => ⌜False⌝) atom pl ctx
    ccTable cc hints fn envCtx tailWrap maxCalleeStack calleeStack
    tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack hcc hPres hExact hCode hVen
    hChk hNoTp hNoSvc hStackLe hTailStackLe hTailAllocStackLe
    hIndStackLe hTailIndStackLe hIndExtStackLe hIndExtTailStackLe hTailAllocIndStackLe
    hTailWrapNoAlloc hTailWrapAlloc
    (fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
      let h := hCalls ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (hTailMode.imp
      (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2,
        fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
          let h := h3 ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
          ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩, h4⟩)
      (fun ⟨h1, h2, h3⟩ => ⟨
        fun ab desc calleeCc sig spec hLay hEmp hHas hd hCc hSig hCall =>
          let ⟨rs, hp, hq, hw, hf⟩ := h1 ab desc calleeCc sig spec hLay hEmp hHas hd hCc hSig hCall
          ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
        fun ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall =>
          let ⟨rs, hp, hq, hw, hf⟩ := h2 ab desc calleeCc sig spec hLay hHas hd hCc hSig hCall
          ⟨rs, hp, hq, hw, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩, h3⟩))
    hDataRefs hSyms
    (fun ab desc calleeCc targetPc spec hLay hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls ab desc calleeCc targetPc spec hLay hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
        UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      Entails.trans (hCallsInd ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      Entails.trans (hCallsIndExt ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall =>
      let ⟨rs, hp, hq, hf⟩ := hTailAllocIndCalls ab desc calleeCc sig fnPtr spec hLay hd hCc hSig hCall
      ⟨rs, hp, hq, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs hNoStxr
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
  · have hReach := Reaches.mono_post (fun pc' =>
      sepConj_mono_left _ (sepOr_elim (Entails.refl _)
        (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))))
      (hAt tp rb cap post tailPost hSpAl hCap)
    exact ⟨frameChunksAb rb.sp hints.frameSize hints.chunks,
      ⟨rb.sp, hSpAl, fun _ => by omega, rfl⟩, by simpa using hReach⟩

theorem arm64PreservedMap_of_regs_eq {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc}
    {s1 s2 : _root_.Arm64.State} (hEq : MachineRegs.ofState s1 = MachineRegs.ofState s2) :
    PreservedMap.interp arm64L0Machine fs pm s1 = PreservedMap.interp arm64L0Machine fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, sl⟩
      simp only [PreservedMap.interp, ih]
      cases sl with
      | spilled _ _ => rfl
      | inReg =>
          have hR : Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l := by
            rw [← Arm64Loc.readMachineRegs_ofState s1, ← Arm64Loc.readMachineRegs_ofState s2, hEq]
          simp only [PreservedMap.entryRes, arm64L0Machine_eq_opt, l0_readLoc, hR]

/-- `retAddrRes` depends only on `MachineRegs.ofState s`, not on `s.tpidrEl0`. -/
theorem arm64RetAddrRes_of_regs_eq {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc}
    {rs : SavedLocState} {s1 s2 : _root_.Arm64.State}
    (hEq : MachineRegs.ofState s1 = MachineRegs.ofState s2) :
    retAddrRes arm64L0Machine cc fs rs s1 = retAddrRes arm64L0Machine cc fs rs s2 := by
  cases rs with
  | spilled _ _ => simp [retAddrRes]
  | inReg =>
      cases hSl : cc.callerReturnSlot with
      | true => simp [retAddrRes, hSl]
      | false =>
          have hR : Arm64Loc.readLoc s1 .x30 = Arm64Loc.readLoc s2 .x30 := by
            rw [← Arm64Loc.readMachineRegs_ofState s1, ← Arm64Loc.readMachineRegs_ofState s2, hEq]
          simp only [retAddrRes, hSl, Bool.false_eq_true, ↓reduceIte, arm64L0Machine_eq_opt, l0_readLoc, l0_lrLoc, hR]

/-- Mid-atom segment soundness (entry-to-stop): starting from atom entry (`eh.off = 0`, entry
    frame state), carves `StackBelow rb.sp cap` into `(StackRem, freeSlotsRes, allocaRes)` and
    executes the segment up to any `stop = true` boundary block `bh`, returning the live register
    bank, `PreservedMap.interp`, `retAddrRes`, `StackRem`, `freeSlotsRes`, and `post` outside
    `tpidrOwn .discarded tp` so the caller can strip/frame `tpidr` across a `tpidr`-mutating
    call and resume via `arm64AtomBridge_resume_to_ret_reaches`. -/
theorem arm64AtomBridge_entry_to_stop_reaches
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (tp : BitVec 64) (rb : MachineRegs) (cap : Nat)
    (post : List Val → SepProp)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNodup : arm64LocsNodup cc.argLocs = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomSegment atom ccTable hints fn = true)
    (hNoNonStopExit : checkArm64SegmentNoNonStopExitAux hints.blocks fn.blocks = true)
    (hEntry : ∃ eh eb,
      hints.blocks[fn.entry]? = some eh ∧ fn.blocks[fn.entry]? = some eb ∧
      eh.off = 0 ∧
      arm64LocMapEq eh.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs) = true ∧
      eh.spOff = 0 ∧
      arm64SavedMapEq eh.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) = true ∧
      eh.retState = .inReg ∧
      permSlots eh.freeSlots (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) = true)
    (hSpAl : rb.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + hints.maxCalleeStack ≤ cap)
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
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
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
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoD64 : hints.blocks.all (fun b => b.d64Spills.isEmpty) = true := by first | rfl | decide)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
    let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
    Reaches onExit (pl.atomAddr atom.id)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes fn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            post (fun _ => ⌜False⌝) (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
       tpidrOwn .discarded tp)
      (fun pc' =>
        (∃ₛ (b : BlockId) (bh : Arm64AtomBlockHint) (blk : V4Block) (retVars : List VarId)
            (fs : FrameState Arm64Loc) (rb' : MachineRegs) (vs : List Val),
          ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 bh.off ∧
           hints.blocks[b]? = some bh ∧ fn.blocks[b]? = some blk ∧
           bh.stop = true ∧ blk.term = .ret retVars ∧
           hints.frameSize ≤ rb.sp.toNat ∧
           FsCompat rb ab fs ∧
           rb'.sp = (fs.withSpOffset bh.spOff).currentSp ∧
           @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
             bh.entryLocs vs.reverse (arm64StateOfRegs rb' 0#64)⌝ ∗
          regsOwn rb' ∗
          PreservedMap.interp arm64L0Machine (fs.withSpOffset bh.spOff) bh.saved (arm64StateOfRegs rb' 0#64) ∗
          retAddrRes arm64L0Machine cc (fs.withSpOffset bh.spOff) bh.retState (arm64StateOfRegs rb' 0#64) ∗
          StackRem ∗
          freeSlotsRes rb.sp bh.freeSlots ∗
          post (envGetList vs.reverse retVars)) ∗
        tpidrOwn .discarded tp) := by
  let _ := hNoStxr
  intro ab StackRem
  unfold checkArm64AtomSegment at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
    List.isEmpty_iff] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hReqBase, hNotGo⟩, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, hFrameBound⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hLenEq⟩, hNoTailAlloc⟩, hNoIndExt⟩, hNoTailInd⟩, hNoJtExt⟩,
    _hEntryChk⟩, hBlocksChk⟩
  have hBaseOffEq : hints.frameBaseOff = -(hints.frameSize : Int) := by
    simp [Arm64AtomHints.frameBaseOff, hNotGo]
  have hRedBytesEq : hints.redZoneBytes = 0 := by
    simp [Arm64AtomHints.redZoneBytes, hNotGo]
  have hEntryBaseEq : ∀ sp, hints.stackEntryBase sp = sp := fun sp => by
    simp [Arm64AtomHints.stackEntryBase, hNotGo]
  have hRemBaseEq : ∀ sp, hints.stackRemBase sp = sp - BitVec.ofNat 64 hints.frameSize := fun sp => by
    simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hNotGo]
  rcases hEntry with ⟨eh, eb, hEntryH, hEntryB, hEhOff0, hEhLocsEq, hEhSp0, hEhSavedEq, hEhRet, hEhFsPerm⟩
  have hEhLocs : eh.entryLocs = @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs :=
    arm64LocMapEq_sound' hEhLocsEq
  have hEhSaved : eh.saved = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
    arm64SavedMapEq_sound' hEhSavedEq
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  have hFrameLeCap : hints.frameSize ≤ cap := by omega
  let PadRes := frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  refine Entails.trans
    (Q := StackBelow rb.sp cap ∗
      (effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
       (allocaRes fn.allocas ab -∗
         wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
           post (fun _ => ⌜False⌝) (fun out _ => onExit out) (readCallConvArgs cc rb))))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
  refine Entails.trans
    (Q := ⌜hints.frameSize ≤ rb.sp.toNat⌝ ∗
      (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
       ptsToUninit (rb.sp - BitVec.ofNat 64 hints.frameSize) hints.frameSize ∗
       effErased ∗ ctx ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
       (allocaRes fn.allocas ab -∗
         wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
           post (fun _ => ⌜False⌝) (fun out _ => onExit out) (readCallConvArgs cc rb))))
    (by sep_perm) (pure_sepConj_elim_left fun hFrameLeSp => ?_)
  have hCarve := carve_frameChunks_eq (entrySp := rb.sp) hFrameBytes hFrameBound hChunksAlloc hFrameLeSp
  have hReclaim :
      (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
      StackBelow rb.sp cap := by
    have hRearr : (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
        (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) :=
      Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hRearr, ← hCarve]
    have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
    simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
  have hTopSplit :
      let topBytes := frameChunksTopNonAllocaBytes hints.chunks
      topBytes ≤ rb.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
      ∃ R : SepProp,
        (PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
        (R ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 topBytes) topBytes) := by
    have hLeBytes := frameChunksTopNonAllocaBytes_le hints.chunks
    refine ⟨by omega, by omega,
      frameChunks_split_topNonAlloca rb.sp hints.chunks (-(hints.frameSize : Int))
        (by omega) (by omega)⟩
  rw [hCarve]
  let stopTarget : BitVec 64 → SepProp := fun pc' =>
    (∃ₛ (b : BlockId) (bh : Arm64AtomBlockHint) (blk : V4Block) (retVars : List VarId)
        (fs : FrameState Arm64Loc) (rb' : MachineRegs) (vs : List Val),
      ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 bh.off ∧
       hints.blocks[b]? = some bh ∧ fn.blocks[b]? = some blk ∧
       bh.stop = true ∧ blk.term = .ret retVars ∧
       hints.frameSize ≤ rb.sp.toNat ∧
       FsCompat rb ab fs ∧
       rb'.sp = (fs.withSpOffset bh.spOff).currentSp ∧
       @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
         bh.entryLocs vs.reverse (arm64StateOfRegs rb' 0#64)⌝ ∗
      regsOwn rb' ∗
      PreservedMap.interp arm64L0Machine (fs.withSpOffset bh.spOff) bh.saved (arm64StateOfRegs rb' 0#64) ∗
      retAddrRes arm64L0Machine cc (fs.withSpOffset bh.spOff) bh.retState (arm64StateOfRegs rb' 0#64) ∗
      StackRem ∗
      freeSlotsRes rb.sp bh.freeSlots ∗
      post (envGetList vs.reverse retVars)) ∗
    tpidrOwn .discarded tp
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    ∀ₛ (bh : Arm64AtomBlockHint), ∀ₛ (fs : FrameState Arm64Loc),
    ∀ₛ (s : _root_.Arm64.State), ∀ₛ (tr : List (AsmCore.Effect RegWidth)),
      ⌜hints.blocks[b]? = some bh ∧ FsCompat rb ab fs⌝ -∗
      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
        bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
      StackRem -∗
      freeSlotsRes rb.sp bh.freeSlots -∗
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) stopTarget
  have hIndStep : ∀ (b : BlockId) (vs : List Val),
      wpBlockStep arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        post (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
    intro b vs
    dsimp only [Φ]
    apply sepForall_intro; intro bh
    apply sepForall_intro; intro fs
    apply sepForall_intro; intro s
    apply sepForall_intro; intro tr
    refine sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat⟩ => ?_)
    refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_
    simp only [wpBlockStep, v4_sepConj, v4_pure]
    cases hBlk : fn.blocks[b]? with
    | none =>
        simp only []
        refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
    | some blk =>
        simp only [arm64V4Arch_emitLeak_erased, emp_sepConj]
        have hBlkOk := checkArm64AtomSegmentBlocksAux_getElem? atom ccTable cc hints
          (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
          hBlocksChk b bh blk hBh hBlk
        unfold checkArm64AtomSegmentBlock at hBlkOk
        cases hDead : bh.dead with
        | true =>
            rw [hDead] at hBlkOk
            simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
            rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermUnr⟩
            cases hT : blk.term <;> simp [hT] at hTermUnr
            rw [hOpsNil]
            simp only [wpOps, wpTerm, v4_pure]
            exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | false =>
            rw [hDead] at hBlkOk
            simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
            cases hStop : bh.stop with
            | true =>
                rw [hStop] at hBlkOk
                simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hBlkOk
                rcases hBlkOk with ⟨⟨⟨_, hOpsNil⟩, _⟩, hTermStop⟩
                cases hT : blk.term with
                | ret retVars =>
                    rw [hOpsNil]
                    simp only [wpOps, wpTerm, L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls,
                      l0_stateOwn, v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                      arm64StateOwnOpt, arm64TpidrOwnOpt, ↓reduceIte]
                    refine Entails.trans
                      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc bh.entryLocs vs.reverse s ∧
                          s.sp = (fs.withSpOffset bh.spOff).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                        (regsOwn (MachineRegs.ofState s) ∗
                         tpidrOwn .discarded s.tpidrEl0 ∗
                         PreservedMap.interp arm64L0Machine (fs.withSpOffset bh.spOff) bh.saved s ∗
                         retAddrRes arm64L0Machine cc (fs.withSpOffset bh.spOff) bh.retState s ∗
                         StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗
                         post (envGetList vs.reverse retVars)))
                      (by simp only [arm64L0Machine_eq_opt]; sep_perm)
                      (pure_sepConj_elim_left fun ⟨hMatchS, hSpS, hTlsS⟩ => ?_)
                    let rb' := MachineRegs.ofState s
                    have hRegsEq : MachineRegs.ofState s = MachineRegs.ofState (arm64StateOfRegs rb' 0#64) := by
                      simp [arm64StateOfRegs, rb', arm64ApplyRegs_ofState]
                    have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                        bh.entryLocs vs.reverse (arm64StateOfRegs rb' 0#64) := by
                      intro l v hlu
                      have h1 : Arm64Loc.readLoc (arm64StateOfRegs rb' 0#64) l = Arm64Loc.readLoc s l := by
                        rw [← Arm64Loc.readMachineRegs_ofState, ← hRegsEq, Arm64Loc.readMachineRegs_ofState]
                      rw [h1]; exact hMatchS l v hlu
                    have hPresEq := arm64PreservedMap_of_regs_eq (fs := fs.withSpOffset bh.spOff) (pm := bh.saved) hRegsEq
                    have hRetEq := arm64RetAddrRes_of_regs_eq (cc := cc) (fs := fs.withSpOffset bh.spOff) (rs := bh.retState) hRegsEq
                    rw [hTlsS, hPresEq, hRetEq]
                    have hRefl : stopTarget (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) ⊢
                        WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) stopTarget :=
                      wpAtEff_of_reachesEff (reachesEffG_conseq (A := arm64EffHoareArch) (Entails.refl _)
                        (reachesEffG_refl (A := arm64EffHoareArch))
                        (fun _ => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _))
                    refine Entails.trans ?_ hRefl
                    dsimp only [stopTarget]
                    refine Entails.trans
                      (Q := (regsOwn rb' ∗
                        PreservedMap.interp arm64L0Machine (fs.withSpOffset bh.spOff) bh.saved (arm64StateOfRegs rb' 0#64) ∗
                        retAddrRes arm64L0Machine cc (fs.withSpOffset bh.spOff) bh.retState (arm64StateOfRegs rb' 0#64) ∗
                        StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗
                        post (envGetList vs.reverse retVars)) ∗ tpidrOwn .discarded tp)
                      (by dsimp only [rb']; sep_perm) (sepConj_mono_left _ ?_)
                    refine Entails.trans ?_ (sepExists_intro _ b)
                    refine Entails.trans ?_ (sepExists_intro _ bh)
                    refine Entails.trans ?_ (sepExists_intro _ blk)
                    refine Entails.trans ?_ (sepExists_intro _ retVars)
                    refine Entails.trans ?_ (sepExists_intro _ fs)
                    refine Entails.trans ?_ (sepExists_intro _ rb')
                    refine Entails.trans ?_ (sepExists_intro _ vs)
                    exact pure_sepConj_intro_left ⟨rfl, hBh, hBlk, hStop, hT, hFrameLeSp, hCompat, hSpS, hMatch'⟩ Entails.rfl
                | _ => simp [hT] at hTermStop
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
                rw [hUndef] at hBlkOk
                simp only [] at hBlkOk
                have hTermNoExit := checkArm64SegmentNoNonStopExitAux_getElem? hints.blocks fn.blocks
                  hNoNonStopExit b bh blk hBh hBlk hDead hStop
                have hWpTermEq :
                    (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ post (fun _ => ⌜False⌝) blk.term env') =
                    (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) blk.term env') := by
                  funext env'
                  cases hT : blk.term <;> simp [hT, wpTerm] at hTermNoExit ⊢
                have hAbFs : fs.ab = ab := hCompat.2.2.1
                let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots
                have hBlkMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
                have hStackBack :
                    ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                      frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                      freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                    StackBelow rb.sp cap := by
                  have hRearr : ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                          frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                          freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
                      (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) := by
                    dsimp only [PadRes]; exact Entails.antisymm (by sep_perm) (by sep_perm)
                  rw [hRearr, ← hCarve]
                  have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
                  simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
                have hBhMem : bh ∈ hints.blocks := List.mem_of_getElem? hBh
                have hBhD64Nil : bh.d64Spills = [] :=
                  List.isEmpty_iff.mp (List.all_eq_true.mp hNoD64 bh hBhMem)
                have hLiveBlk : ∀ i < bh.insnsLen, isLiveAtomOffset hints (bh.off + i * 4) := fun i hi =>
                  isLiveAtomOffset_of_block hBhMem hDead (Nat.le_add_right _ _) (by omega)
                have hBlockSim := checkArm64AtomBlockInsns_sound (tpidrMode := some .discarded) (exactPres := false) (svcNoTpidr := false) (outerFlavor := .sysv) (trackSlots := false)
                  (atom := atom) (pl := pl)
                  (ctx := ctx) (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
                  (onExit := onExit) (onUnwind := fun _ => ⌜False⌝) (envCtx := envCtx) (tp := tp) (rb0 := rb) (cap := cap)
                  (maxCalleeStack := hints.maxCalleeStack) (calleeStack := Arm64AtomCalleeDesc.stackNeed)
                  (tailAllocStack := Arm64AtomCalleeDesc.stackNeed)
                  (indCalleeStack := Arm64IndCallDesc.stackNeed)
                  (indCalleeExtStack := Arm64IndCalleeDesc.stackNeed)
                  (tailAllocIndStack := Arm64IndCalleeDesc.stackNeed)
                  (ab := ab) (blkId := b) (blkOps := blk.ops) (term := blk.term)
                  (post := fun _ => ⌜False⌝) (tailPost := fun _ => ⌜False⌝)
                  (jump := Φ) (cont := stopTarget)
                  ⟨blk, hBlkMem, rfl, rfl⟩
                  hAlignAtom hFrameMod hSpAl (by rw [hRedBytesEq]; omega)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (by rw [hBaseOffEq]; rfl) hCap
                  (fun _ _ h => h) (fun _ _ h => h)
                  (by intro _ h; simp [hNoTailAlloc] at h)
                  (fun _ _ h => h) (fun _ _ h => h)
                  (by intro _ h; simp [hNoIndExt] at h)
                  (by intro _ h; simp [hNoIndExt] at h)
                  (by intro _ h; simp [hNoTailInd] at h)
                  (fun _ => hPres) (fun h => by cases h)
                  hChunksAlloc
                  (by rw [hRemBaseEq, hBaseOffEq, hEntryBaseEq]; exact hReclaim)
                  (fun _ => by rw [hBaseOffEq]; exact hTopSplit) hCode
                  (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
                  hDataRefs hSyms hGotRefs hGotPairs hTlsDescRefs
                  (fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                    let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                    ⟨h.1, Entails.trans h.2 (Entails.trans FnSpecAt.toCallSpecAtSp_of_toCallSpec (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))⟩)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc targetPc spec hd hCc hCall =>
                    let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
                    ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
                      UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (fun _ desc calleeCc sig fnPtr spec hd hCc hSig hCall =>
                    Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
                      (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (by intro _ _ _ _ _ _ h; simp [hNoIndExt] at h)
                  (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                  (by intro _ _ _ _ _ _ h; simp [hNoTailInd] at h)
                  (by intro _ h; simp [hNoJtExt] at h)
                  (fun _ hNoAlloc => by
                    have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                    have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                    calc ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                            frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                            freeSlotsRes rb.sp initFreeSlots)
                        = ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                            frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                            freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) := by
                            rw [hAlEmp]; exact Entails.antisymm (by sep_perm) (by sep_perm)
                      _ = StackBelow rb.sp cap := hStackBack)
                  (fun _ _ _ rb' _ _ _ =>
                    Entails.trans (Q := ⌜False⌝ ∗ (regsOwn rb' ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp))
                      (by simp only [tpidrOpt]; sep_perm) (pure_sepConj_elim_left False.elim))
                  (fun _ _ _ _ hNe => absurd hNoTailInd hNe)
                  (fun _ => Or.inl ⟨fun _ => Or.inr (Or.inr (fun _ _ _ h => h)),
                    fun h => Bool.noConfusion (hNotGo.symm.trans h),
                    (by intro _ h; simp [hNoTailAlloc] at h),
                    fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
                    fun h => Bool.noConfusion (hNotGo.symm.trans h),
                    fun _ rb' _ _ => by
                      rw [hRemBaseEq, hBaseOffEq]
                      exact Entails.trans
                        (Q := ⌜False⌝ ∗ (regsOwn rb' ∗
                          StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                          frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                          freeSlotsRes rb.sp initFreeSlots ∗ tpidrOwn .discarded tp))
                        (by simp only [tpidrOpt]; sep_perm) (pure_sepConj_elim_left False.elim)⟩)
                  (fun tgt tgtArgs tgtBh fs' tr' s' _hMem hTgtBh hCompat' _ => by
                    rw [hRemBaseEq, hBaseOffEq]
                    have hTgtD64Nil : tgtBh.d64Spills = [] :=
                      List.isEmpty_iff.mp (List.all_eq_true.mp hNoD64 tgtBh (List.mem_of_getElem? hTgtBh))
                    have hElim : Φ tgt tgtArgs ⊢ _ :=
                      Entails.trans (sepForall_elim _ tgtBh)
                        (Entails.trans (sepForall_elim _ fs')
                          (Entails.trans (sepForall_elim _ s') (sepForall_elim _ tr')))
                    refine Entails.trans
                      (Q := ((((Φ tgt tgtArgs ∗ l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
                        (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                          (fs'.withSpOffset tgtBh.spOff) tgtBh.entryLocs tgtBh.saved
                          tgtBh.retState tgtArgs.reverse tr' s' ∗ tpidrOwn .discarded tp)) ∗
                        StackRem) ∗
                        freeSlotsRes rb.sp tgtBh.freeSlots))
                      (by rw [hTgtD64Nil, l1Ctx_true_iff_false]; simp only [d64SpillsRes, tpidrOpt]; dsimp only [StackRem]; sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ l1StepRelFalse_to_true))) ?_
                    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
                      (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hTgtBh, hCompat'⟩)))))) ?_
                    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
                    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
                    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                    exact sepImp_mp _ _)
                  (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (l1ExitRel_false_elim (useTpidr := false)))
                  (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ _ => Entails.refl _)
                  (fun hNe => absurd (cpuProfile_eq_of_beq hReqBase) hNe)
                  bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs
                have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := false)
                  cc (effErased ∗ ctx) envCtx
                  { tlsBase := tp } fs (fun out _ => onExit out)
                  (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) blk.term env')
                  (FrameBlk ∗ tpidrOwn .discarded tp)
                  (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) stopTarget)
                  bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                  (fun env1 => by
                    have hBS := hBlockSim env1 tr s hCompat (fun h => by cases h)
                      (checkArm64AtomUndefLocs_ops_sub cc bh.undefLocs stInit st1 blk.ops ops1 hUndef)
                      hLiveBlk (fun h => by cases h) (by rw [hBaseOffEq]; exact hBlkOk)
                      (by intro h; cases h) (Or.inr (Or.inl rfl))
                    rw [hRemBaseEq, hBaseOffEq] at hBS
                    exact Entails.trans (by rw [hBhD64Nil]; simp only [d64SpillsRes, tpidrOpt]; dsimp only [FrameBlk, StackRem]; sep_perm) hBS)
                rw [hAbFs] at hUndefSound
                rw [hWpTermEq]
                refine Entails.trans
                  (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset stInit.spOffset)
                      stInit.locMap stInit.savedMap stInit.retState vs.reverse tr s) ∗
                    FrameBlk ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out) blk.ops vs.reverse
                      (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) blk.term env'))
                  (by rw [← l1Ctx_true_iff_false]; dsimp only [FrameBlk, StackRem, stInit]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ l1StepRelTrue_to_false)) ?_
                exact Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
  have hWpInd := wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
    post (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ hIndStep fn.entry (readCallConvArgs cc rb)
  let s0 : _root_.Arm64.State := arm64StateOfRegs rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
      savedPreserved := Arm64Loc.readMachineRegs rb }
  have hRb0Eq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
  have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
    intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
  have hS0Sp : s0.sp = rb.sp := by
    have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
  have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64StateOfRegs, arm64ApplyRegs_tpidr]
  have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      eh.entryLocs (readCallConvArgs cc rb).reverse s0 := by
    rw [hEhLocs]
    have hNodup' : cc.argLocs.Nodup := arm64LocsNodup_sound cc.argLocs hNodup
    have hMapEq : cc.argLocs.map (Arm64Loc.readLoc s0) = readCallConvArgs cc rb := by
      apply List.map_congr_left; intro l _; exact hS0Read l
    exact @LocMap.envMatches_ofParams _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      cc.argLocs (readCallConvArgs cc rb) s0 hNodup' hMapEq
  have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp arm64L0Machine fs0 eh.saved s0 := by
    rw [hEhSaved]
    exact PreservedMap.of_preservedMatch arm64L0Machine cc fs0 s0 (fun l _ _ => hS0Read l)
  have hEntryRet : (emp : SepProp) ⊢ retAddrRes arm64L0Machine cc fs0 eh.retState s0 := by
    rw [hEhRet]
    simp only [retAddrRes, arm64L0Machine_eq_opt, l0_readLoc, l0_lrLoc, v4_pure, hNoSlot, Bool.false_eq_true, ↓reduceIte]
    exact pure_intro (by rw [hS0Read]; rfl)
  have hEntryStepRel : (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
        eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 := by
    have hFs0Eq : fs0.withSpOffset eh.spOff = fs0 := by simp [FrameState.withSpOffset, hEhSp0, fs0]
    rw [hFs0Eq]
    simp only [L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, v4_sepConj, v4_pure, arm64StateOwnOpt_true]
    refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
    · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
    · have hState0 : arm64StateOwn s0 = (regsOwn rb ∗ tpidrOwn .discarded tp) := by
        simp [arm64StateOwn, hRb0Eq, hS0Tls]
      rw [hState0]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (sepConj_mono (by simpa only [arm64L0Machine_eq_opt] using hEntrySaved)
              (by simpa only [arm64L0Machine_eq_opt] using hEntryRet))))))
  have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
    exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
      (Entails.of_eq (sepConj_emp _).symm)
  have hEhFsEq : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
    (permSlots_sound rb.sp hEhFsPerm).symm
  have hAddr0 : pl.atomAddr atom.id + BitVec.ofNat 64 eh.off = pl.atomAddr atom.id := by
    rw [hEhOff0]; simp
  refine Entails.trans
    (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
        eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 ∗
      StackRem ∗ freeSlotsRes rb.sp eh.freeSlots ∗
      Φ fn.entry (readCallConvArgs cc rb)) ?_ ?_
  · refine Entails.trans
      (Q := (effErased ∗ ctx) ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
        ((allocaRes fn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            post (fun _ => ⌜False⌝) (fun out _ => onExit out) (readCallConvArgs cc rb)) ∗
         allocaRes fn.allocas ab))
      (by dsimp only [StackRem, PadRes, initFreeSlots, ab]; sep_perm) ?_
    refine sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
      (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hEhFsEq) ?_)))
    exact Entails.trans (sepImp_mp _ _) hWpInd
  · have hElim : Φ fn.entry (readCallConvArgs cc rb) ⊢ _ :=
      Entails.trans (sepForall_elim _ eh)
        (Entails.trans (sepForall_elim _ fs0)
          (Entails.trans (sepForall_elim _ s0) (sepForall_elim _ [])))
    rw [hAddr0] at hElim
    refine Entails.trans
      (Q := ((((Φ fn.entry (readCallConvArgs cc rb) ∗
        l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
          eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0) ∗
        StackRem) ∗
        freeSlotsRes rb.sp eh.freeSlots))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hEntryH, fsCompat_entry rb ab⟩)))))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    exact sepImp_mp _ _

/-- Mid-atom segment soundness (resume-to-return): starting from any mid-atom entry block `eh`
    with carved frame resources `(StackRem, freeSlotsRes, PreservedMap.interp, retAddrRes)` and
    `tpidrOwn .discarded tp`, executes to function exit (`pc' = rb0.x30`), reclaiming the full
    stack frame into `StackBelow rb0.sp cap` with `CalleeSavedPreservedFor .sysv rb0 rb'`. -/
theorem arm64AtomBridge_resume_to_ret_reaches
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (tp : BitVec 64) (rb0 rbCur : MachineRegs) (cap : Nat)
    (fs : FrameState Arm64Loc) (eh : Arm64AtomBlockHint)
    (entryArgs : List Val) (post tailPost : List Val → SepProp)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomSegment atom ccTable hints fn = true)
    (hNoStop : checkArm64SegmentNoStop hints = true)
    (hEntryH : hints.blocks[fn.entry]? = some eh)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + hints.maxCalleeStack ≤ cap)
    (hFrameLeSp : hints.frameSize ≤ rb0.sp.toNat)
    (hCompat : FsCompat rb0 (frameChunksAb rb0.sp hints.frameSize hints.chunks) fs)
    (hSpCur : rbCur.sp = (fs.withSpOffset eh.spOff).currentSp)
    (hMatchCur : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      eh.entryLocs entryArgs.reverse (arm64StateOfRegs rbCur 0#64))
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
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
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
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hNoD64 : hints.blocks.all (fun b => b.d64Spills.isEmpty) = true := by first | rfl | decide)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    let ab : AllocaId → BitVec 64 := frameChunksAb rb0.sp hints.frameSize hints.chunks
    let StackRem := StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 eh.off)
      ((ctx ∗ regsOwn rbCur ∗
        PreservedMap.interp arm64L0Machine (fs.withSpOffset eh.spOff) eh.saved (arm64StateOfRegs rbCur 0#64) ∗
        retAddrRes arm64L0Machine cc (fs.withSpOffset eh.spOff) eh.retState (arm64StateOfRegs rbCur 0#64) ∗
        StackRem ∗ freeSlotsRes rb0.sp eh.freeSlots ∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) entryArgs) ∗
       tpidrOwn .discarded tp)
      (fun pc' =>
        (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
        tpidrOwn .discarded tp) := by
  let _ := hNoStxr
  intro ab StackRem
  unfold checkArm64AtomSegment at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
    List.isEmpty_iff] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hReqBase, hNotGo⟩, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, hFrameBound⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hLenEq⟩, hNoTailAlloc⟩, hNoIndExt⟩, hNoTailInd⟩, hNoJtExt⟩,
    _hEntryChk⟩, hBlocksChk⟩
  have hBaseOffEq : hints.frameBaseOff = -(hints.frameSize : Int) := by
    simp [Arm64AtomHints.frameBaseOff, hNotGo]
  have hRedBytesEq : hints.redZoneBytes = 0 := by
    simp [Arm64AtomHints.redZoneBytes, hNotGo]
  have hEntryBaseEq : ∀ sp, hints.stackEntryBase sp = sp := fun sp => by
    simp [Arm64AtomHints.stackEntryBase, hNotGo]
  have hRemBaseEq : ∀ sp, hints.stackRemBase sp = sp - BitVec.ofNat 64 hints.frameSize := fun sp => by
    simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hNotGo]
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let PadRes := frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  have hCarve := carve_frameChunks_eq (entrySp := rb0.sp) hFrameBytes hFrameBound hChunksAlloc hFrameLeSp
  have hStackBack :
      (StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
      StackBelow rb0.sp cap := by
    have hRearr : (StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots)) := by
      dsimp only [StackRem]; exact Entails.antisymm (by sep_perm) (by sep_perm)
    rw [hRearr, ← hCarve]
    have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
    simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
  have hReclaim :
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) =
      StackBelow rb0.sp cap := by
    calc (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots)
        = (StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ allocaRes fn.allocas ab) := by
            dsimp only [StackRem]; exact Entails.antisymm (by sep_perm) (by sep_perm)
      _ = StackBelow rb0.sp cap := hStackBack
  have hTopSplit :
      let topBytes := frameChunksTopNonAllocaBytes hints.chunks
      topBytes ≤ rb0.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
      ∃ R : SepProp,
        (PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) =
        (R ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) topBytes) := by
    have hLeBytes := frameChunksTopNonAllocaBytes_le hints.chunks
    refine ⟨by omega, by omega,
      frameChunks_split_topNonAlloca rb0.sp hints.chunks (-(hints.frameSize : Int))
        (by omega) (by omega)⟩
  let retTarget : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap ∗
      (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
    tpidrOwn .discarded tp
  let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    ∀ₛ (bh : Arm64AtomBlockHint), ∀ₛ (fs' : FrameState Arm64Loc),
    ∀ₛ (s : _root_.Arm64.State), ∀ₛ (tr : List (AsmCore.Effect RegWidth)),
      ⌜hints.blocks[b]? = some bh ∧ FsCompat rb0 ab fs'⌝ -∗
      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) -∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset bh.spOff)
        bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
      StackRem -∗
      freeSlotsRes rb0.sp bh.freeSlots -∗
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget
  have hIndStep : ∀ (b : BlockId) (vs : List Val),
      wpBlockStep arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
    intro b vs
    dsimp only [Φ]
    apply sepForall_intro; intro bh
    apply sepForall_intro; intro fs'
    apply sepForall_intro; intro s
    apply sepForall_intro; intro tr
    refine sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat'⟩ => ?_)
    refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_; refine sepImp_intro ?_
    simp only [wpBlockStep, v4_sepConj, v4_pure]
    cases hBlk : fn.blocks[b]? with
    | none =>
        simp only []
        refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
    | some blk =>
        simp only [arm64V4Arch_emitLeak_erased, emp_sepConj]
        have hBlkOk := checkArm64AtomSegmentBlocksAux_getElem? atom ccTable cc hints
          (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
          hBlocksChk b bh blk hBh hBlk
        have hBhNotStop : bh.stop = false := by
          simp only [checkArm64SegmentNoStop, List.all_eq_true, Bool.not_eq_true'] at hNoStop
          exact hNoStop bh (List.mem_of_getElem? hBh)
        unfold checkArm64AtomSegmentBlock at hBlkOk
        cases hDead : bh.dead with
        | true =>
            rw [hDead] at hBlkOk
            simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
            rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermUnr⟩
            cases hT : blk.term <;> simp [hT] at hTermUnr
            rw [hOpsNil]
            simp only [wpOps, wpTerm, v4_pure]
            exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | false =>
            rw [hDead, hBhNotStop] at hBlkOk
            simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
            let stInit : Arm64StepState :=
              { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                retState := bh.retState, spills := hints.spills }
            cases hUndef : checkArm64AtomUndefLocs cc bh.undefLocs stInit blk.ops with
            | none => rw [hUndef] at hBlkOk; simp at hBlkOk
            | some uRes =>
            rcases uRes with ⟨st1, ops1⟩
            rw [hUndef] at hBlkOk
            simp only [] at hBlkOk
            have hAbFs : fs'.ab = ab := hCompat'.2.2.1
            let FrameBlk := StackRem ∗ freeSlotsRes rb0.sp bh.freeSlots
            have hBlkMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
            have hBhMem : bh ∈ hints.blocks := List.mem_of_getElem? hBh
            have hBhD64Nil : bh.d64Spills = [] :=
              List.isEmpty_iff.mp (List.all_eq_true.mp hNoD64 bh hBhMem)
            have hLiveBlk : ∀ i < bh.insnsLen, isLiveAtomOffset hints (bh.off + i * 4) := fun i hi =>
              isLiveAtomOffset_of_block hBhMem hDead (Nat.le_add_right _ _) (by omega)
            have hBlockSim := checkArm64AtomBlockInsns_sound (tpidrMode := some .discarded) (exactPres := false) (svcNoTpidr := false) (outerFlavor := .sysv) (trackSlots := false)
              (atom := atom) (pl := pl)
              (ctx := ctx) (ccTable := ccTable) (cc := cc) (hints := hints) (fn := fn)
              (onExit := onExit) (onUnwind := fun _ => ⌜False⌝) (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
              (maxCalleeStack := hints.maxCalleeStack) (calleeStack := Arm64AtomCalleeDesc.stackNeed)
              (tailAllocStack := Arm64AtomCalleeDesc.stackNeed)
              (indCalleeStack := Arm64IndCallDesc.stackNeed)
              (indCalleeExtStack := Arm64IndCalleeDesc.stackNeed)
              (tailAllocIndStack := Arm64IndCalleeDesc.stackNeed)
              (ab := ab) (blkId := b) (blkOps := blk.ops) (term := blk.term)
              (post := fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (tailPost := fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (jump := Φ) (cont := innerTarget)
              ⟨blk, hBlkMem, rfl, rfl⟩
              hAlignAtom hFrameMod hSp0Al (by rw [hRedBytesEq]; omega)
              (fun h => Bool.noConfusion (hNotGo.symm.trans h))
              (by rw [hBaseOffEq]; rfl) hCap
              (fun _ _ h => h) (fun _ _ h => h)
              (by intro _ h; simp [hNoTailAlloc] at h)
              (fun _ _ h => h) (fun _ _ h => h)
              (by intro _ h; simp [hNoIndExt] at h)
              (by intro _ h; simp [hNoIndExt] at h)
              (by intro _ h; simp [hNoTailInd] at h)
              (fun _ => hPres) (fun h => by cases h)
              hChunksAlloc
              (by rw [hRemBaseEq, hBaseOffEq, hEntryBaseEq]; exact hReclaim)
              (fun _ => by rw [hBaseOffEq]; exact hTopSplit) hCode
              (fun _ => Entails.trans hVen (atomLiveVeneersLoaded_of_atomVeneersLoaded))
              hDataRefs hSyms hGotRefs hGotPairs hTlsDescRefs
              (fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                ⟨h.1, Entails.trans h.2 (Entails.trans FnSpecAt.toCallSpecAtSp_of_toCallSpec (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))⟩)
              (fun h => Bool.noConfusion (hNotGo.symm.trans h))
              (fun _ desc calleeCc targetPc spec hd hCc hCall =>
                let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
                ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
                  UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
              (fun h => Bool.noConfusion (hNotGo.symm.trans h))
              (fun _ desc calleeCc sig fnPtr spec hd hCc hSig hCall =>
                Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
                  (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
              (fun h => Bool.noConfusion (hNotGo.symm.trans h))
              (by intro _ _ _ _ _ _ h; simp [hNoIndExt] at h)
              (fun h => Bool.noConfusion (hNotGo.symm.trans h))
              (by intro _ _ _ _ _ _ h; simp [hNoTailInd] at h)
              (by intro _ h; simp [hNoJtExt] at h)
              (fun _ hNoAlloc => by
                have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                calc ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                        freeSlotsRes rb0.sp initFreeSlots)
                    = (StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ allocaRes fn.allocas ab) := by
                        rw [hAlEmp]; dsimp only [StackRem, PadRes]
                        exact Entails.antisymm (by sep_perm) (by sep_perm)
                  _ = StackBelow rb0.sp cap := hStackBack)
              (fun _ _ pc' rb2 hNoAlloc hPc' hCs => by
                have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                dsimp only [innerTarget, retTarget]
                refine Entails.trans
                  (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb2))) ∗
                    ((regsOwn rb2 ∗ StackBelow rb0.sp cap) ∗ tpidrOwn .discarded tp))
                  (by simp only [tpidrOpt]; sep_perm)
                  (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                rw [hAlEmp]
                refine Entails.trans
                  (Q := (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗
                    tpidrOwn .discarded tp)
                  (by sep_perm) (sepConj_mono_left _ ?_)
                refine pure_sepConj_intro_left hPc' ?_
                refine Entails.trans ?_ (sepExists_intro _ rb2)
                refine pure_sepConj_intro_left hCs ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
              (fun _ _ _ _ hNe => absurd hNoTailInd hNe)
              (fun _ => Or.inl ⟨fun _ => Or.inr (Or.inr (fun _ _ _ h => h)),
                fun h => Bool.noConfusion (hNotGo.symm.trans h),
                (by intro _ h; simp [hNoTailAlloc] at h),
                fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                  let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                  ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
                fun h => Bool.noConfusion (hNotGo.symm.trans h),
                fun pc' rb2 hPc' hCs => by
                  rw [hRemBaseEq, hBaseOffEq]
                  dsimp only [innerTarget, retTarget]
                  refine Entails.trans
                    (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb2))) ∗
                      ((regsOwn rb2 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) ∗ tpidrOwn .discarded tp))
                    (by simp only [tpidrOpt]; sep_perm)
                    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                  refine Entails.trans
                    (Q := (regsOwn rb2 ∗
                      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) ∗
                      tailPost (readCallConvRets cc rb2)) ∗
                      tpidrOwn .discarded tp)
                    (by sep_perm) (sepConj_mono_left _ ?_)
                  rw [hReclaim]
                  refine pure_sepConj_intro_left hPc' ?_
                  refine Entails.trans ?_ (sepExists_intro _ rb2)
                  refine pure_sepConj_intro_left hCs ?_
                  exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩)
              (fun tgt tgtArgs tgtBh fs'' tr' s' _hMem hTgtBh hCompat'' _ => by
                rw [hRemBaseEq, hBaseOffEq]
                have hTgtD64Nil : tgtBh.d64Spills = [] :=
                  List.isEmpty_iff.mp (List.all_eq_true.mp hNoD64 tgtBh (List.mem_of_getElem? hTgtBh))
                have hElim : Φ tgt tgtArgs ⊢ _ :=
                  Entails.trans (sepForall_elim _ tgtBh)
                    (Entails.trans (sepForall_elim _ fs'')
                      (Entails.trans (sepForall_elim _ s') (sepForall_elim _ tr')))
                refine Entails.trans
                  (Q := ((((Φ tgt tgtArgs ∗ l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
                    (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs''.withSpOffset tgtBh.spOff) tgtBh.entryLocs tgtBh.saved
                      tgtBh.retState tgtArgs.reverse tr' s' ∗ tpidrOwn .discarded tp)) ∗
                    StackRem) ∗
                    freeSlotsRes rb0.sp tgtBh.freeSlots))
                  (by rw [hTgtD64Nil, l1Ctx_true_iff_false]; simp only [d64SpillsRes, tpidrOpt]; dsimp only [StackRem]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _ l1StepRelFalse_to_true))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
                  (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hTgtBh, hCompat''⟩)))))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
                refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
                exact sepImp_mp _ _)
              (fun fs'' pc' hCompat'' => by
                rw [hRemBaseEq, hBaseOffEq]
                have hArm : ∀ (P : List Val → SepProp)
                    (hInj : ∀ vs, P vs ⊢ (post vs ∨ₛ tailPost vs)),
                    (L1RetRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs''
                      (fun rets => |==> (allocaRes fn.allocas ab ∗ P rets)) pc' ∗
                     StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ tpidrOpt (some .discarded) tp) ⊢ innerTarget pc' := by
                  intro P hInj
                  simp only [L1RetRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                    v4_tlsBase, v4_sepConj, v4_pure, v4_emp,
                    v4_sepExistsT, hNoSlot, Bool.false_eq_true, ↓reduceIte]
                  simp only [sepExists_sepConj_left]
                  apply sepExists_elim; intro sRet
                  apply sepExists_elim; intro retVals
                  apply sepExists_elim; intro trRet
                  rw [sepConj_assoc]
                  refine pure_sepConj_elim_left fun hEx => ?_
                  rcases hEx with ⟨hPcRet, hRetsRet, hPresRet, hSpRet, _hTlsRet⟩
                  let rb' := MachineRegs.ofState sRet
                  have hCs : CalleeSavedPreserved rb0 rb' := by
                    refine calleeSavedPreserved_of_fsCompat hCompat'' hPres ?_ ?_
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
                  dsimp only [innerTarget, retTarget, tpidrOpt]
                  refine Entails.trans
                    (Q := (|==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                      ((regsOwn rb' ∗ StackRem ∗ freeSlotsRes rb0.sp initFreeSlots) ∗
                        tpidrOwn .discarded tp))
                    (by change ((regsOwn rb' ∗
                          emp ∗ emp ∗ |==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                          StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗ tpidrOwn .discarded tp) ⊢ _; sep_perm)
                    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                  refine Entails.trans
                    (Q := (regsOwn rb' ∗ (StackRem ∗ freeSlotsRes rb0.sp initFreeSlots ∗
                      allocaRes fn.allocas ab) ∗ P (readCallConvRets cc rb')) ∗
                      tpidrOwn .discarded tp)
                    (by sep_perm) (sepConj_mono_left _ ?_)
                  rw [hStackBack]
                  refine pure_sepConj_intro_left (hPcRet.trans hCompat''.2.1) ?_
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
              bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs'
            have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := false)
              cc (effErased ∗ ctx) envCtx
              { tlsBase := tp } fs' (fun out _ => onExit out)
              (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                blk.term env')
              (FrameBlk ∗ tpidrOwn .discarded tp)
              (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget)
              bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
              (fun env1 => by
                have hBS := hBlockSim env1 tr s hCompat' (fun h => by cases h)
                  (checkArm64AtomUndefLocs_ops_sub cc bh.undefLocs stInit st1 blk.ops ops1 hUndef)
                  hLiveBlk (fun h => by cases h) (by rw [hBaseOffEq]; exact hBlkOk)
                  (by intro h; cases h) (Or.inr (Or.inl rfl))
                rw [hRemBaseEq, hBaseOffEq] at hBS
                exact Entails.trans (by rw [hBhD64Nil]; simp only [d64SpillsRes, tpidrOpt]; dsimp only [FrameBlk, StackRem]; sep_perm) hBS)
            rw [hAbFs] at hUndefSound
            refine Entails.trans
              (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                (L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs'.withSpOffset stInit.spOffset)
                  stInit.locMap stInit.savedMap stInit.retState vs.reverse tr s) ∗
                FrameBlk ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out) blk.ops vs.reverse
                  (fun env' => wpTerm arm64V4Arch .erased envCtx b Φ
                    (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                    (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) blk.term env'))
              (by rw [← l1Ctx_true_iff_false]; dsimp only [FrameBlk, StackRem, stInit]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ l1StepRelTrue_to_false)) ?_
            exact Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
  have hWpInd := wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
    (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
    (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    (fun out _ => onExit out) Φ hIndStep fn.entry entryArgs
  let sCur : _root_.Arm64.State := arm64StateOfRegs rbCur tp
  have hRegsEq : MachineRegs.ofState (arm64StateOfRegs rbCur 0#64) = MachineRegs.ofState sCur := by
    simp [arm64StateOfRegs, sCur, arm64ApplyRegs_ofState]
  have hMatchS : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      eh.entryLocs entryArgs.reverse sCur := by
    intro l v hlu
    have h1 : Arm64Loc.readLoc sCur l = Arm64Loc.readLoc (arm64StateOfRegs rbCur 0#64) l := by
      rw [← Arm64Loc.readMachineRegs_ofState, ← hRegsEq, Arm64Loc.readMachineRegs_ofState]
    rw [h1]; exact hMatchCur l v hlu
  have hSpS : sCur.sp = (fs.withSpOffset eh.spOff).currentSp := by
    have h1 : sCur.sp = rbCur.sp := by
      have := congrArg MachineRegs.sp (arm64ApplyRegs_ofState rbCur { (default : _root_.Arm64.State) with tpidrEl0 := tp })
      simpa [MachineRegs.ofState, sCur, arm64StateOfRegs] using this
    rw [h1, hSpCur]
  have hTlsS : sCur.tpidrEl0 = tp := by simp [sCur, arm64StateOfRegs, arm64ApplyRegs_tpidr]
  have hPresEq := arm64PreservedMap_of_regs_eq (fs := fs.withSpOffset eh.spOff) (pm := eh.saved) hRegsEq
  have hRetEq := arm64RetAddrRes_of_regs_eq (cc := cc) (fs := fs.withSpOffset eh.spOff) (rs := eh.retState) hRegsEq
  have hStateCur : (regsOwn rbCur ∗ tpidrOwn .discarded tp) = arm64StateOwn sCur := by
    simp [arm64StateOwn, sCur, arm64StateOfRegs, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
  have hEntryStepRel :
      (regsOwn rbCur ∗ tpidrOwn .discarded tp ∗
        PreservedMap.interp arm64L0Machine (fs.withSpOffset eh.spOff) eh.saved (arm64StateOfRegs rbCur 0#64) ∗
        retAddrRes arm64L0Machine cc (fs.withSpOffset eh.spOff) eh.retState (arm64StateOfRegs rbCur 0#64)) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset eh.spOff)
        eh.entryLocs eh.saved eh.retState entryArgs.reverse [] sCur := by
    rw [hPresEq, hRetEq]
    simp only [L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      v4_sepConj, v4_pure, arm64StateOwnOpt_true]
    refine pure_sepConj_intro_left ⟨hMatchS, hSpS, hTlsS⟩ ?_
    have hLeakEmp : (arm64L0MachineOpt true).leakRes .erased ([] : List (AsmCore.Effect arm64V4Arch.DivW)) = emp := rfl
    rw [← hStateCur, hLeakEmp]; sep_perm
  have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
    exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
      (Entails.of_eq (sepConj_emp _).symm)
  refine Entails.trans ?_ wpAtEff_bupd_post
  refine Entails.trans
    (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset eh.spOff)
        eh.entryLocs eh.saved eh.retState entryArgs.reverse [] sCur ∗
      StackRem ∗ freeSlotsRes rb0.sp eh.freeSlots ∗ Φ fn.entry entryArgs) ?_ ?_
  · refine Entails.trans
      (Q := (effErased ∗ ctx) ∗
        (regsOwn rbCur ∗ tpidrOwn .discarded tp ∗
          PreservedMap.interp arm64L0Machine (fs.withSpOffset eh.spOff) eh.saved (arm64StateOfRegs rbCur 0#64) ∗
          retAddrRes arm64L0Machine cc (fs.withSpOffset eh.spOff) eh.retState (arm64StateOfRegs rbCur 0#64)) ∗
        StackRem ∗ freeSlotsRes rb0.sp eh.freeSlots ∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) entryArgs)
      (by dsimp only [StackRem]; sep_perm) ?_
    exact sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hWpInd)))
  · have hElim : Φ fn.entry entryArgs ⊢ _ :=
      Entails.trans (sepForall_elim _ eh)
        (Entails.trans (sepForall_elim _ fs)
          (Entails.trans (sepForall_elim _ sCur) (sepForall_elim _ [])))
    refine Entails.trans
      (Q := ((((Φ fn.entry entryArgs ∗
        l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc (fs.withSpOffset eh.spOff)
          eh.entryLocs eh.saved eh.retState entryArgs.reverse [] sCur) ∗
        StackRem) ∗
        freeSlotsRes rb0.sp eh.freeSlots))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (sepConj_mono_left _ (Entails.trans hElim (sepImp_elim_pure ⟨hEntryH, hCompat⟩)))))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepImp_mp _ _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) ?_
    exact sepImp_mp _ _

theorem arm64AtomBridge_abiLowerSoundTermOptCoreCpu
    (tpidrMode : Option Dfrac) (exactPres : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomCpu atom ccTable hints fn = true)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : tpidrMode = none → checkAtomNoTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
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
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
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
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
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
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64AtomCpu checkArm64AtomHeaderForCpu at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  exact arm64AtomBridge_abiLowerSoundTermOptGenCpu (hNoStxr := hNoStxr) tpidrMode exactPres (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) (fun ab tailPost rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc hPres hExact hCode hVen hChk hCpu
    (fun h => (hNoTp h).imp (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints) id) (Or.inr hNoSvc)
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
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inl ⟨hTailTopLe, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ => hCalls desc calleeCc sig spec,
      fun _ _ _ _ => Entails.rfl⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ => hIndCalls desc calleeCc targetPc spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsInd desc calleeCc sig fnPtr spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsIndExt desc calleeCc sig fnPtr spec)
    (fun _ _ _ _ _ _ _ hd => by simp [hNoTailInd] at hd)
    (fun _ d _ => hJumpTablesExt d)
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)

theorem arm64AtomBridge_abiLowerSoundTermOptCore
    (tpidrMode : Option Dfrac) (exactPres : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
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
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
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
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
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
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64Atom checkArm64AtomHeaderFor at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  exact arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) tpidrMode exactPres (svcNoTpidr := false) onExit atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) (fun ab tailPost rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc hPres hExact hCode hVen hChk
    (fun h => (hNoTp h).imp (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints) id) (Or.inr hNoSvc)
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
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inl ⟨hTailTopLe, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ => hCalls desc calleeCc sig spec,
      fun _ _ _ _ => Entails.rfl⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ => hIndCalls desc calleeCc targetPc spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsInd desc calleeCc sig fnPtr spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsIndExt desc calleeCc sig fnPtr spec)
    (fun _ _ _ _ _ _ _ hd => by simp [hNoTailInd] at hd)
    (fun _ d _ => hJumpTablesExt d)
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)

theorem arm64AtomBridge_abiLowerSoundTermOptCoreNoTpidrSvc
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoMrsTp : checkAtomNoMrsTpidr atom hints = true)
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
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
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
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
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
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
           emp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel false cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           emp) := by
  have hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true := by
    unfold checkArm64Atom checkArm64AtomHeaderFor at hChk
    rw [hcc] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hCA⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hCA
  have hGen := arm64AtomBridge_abiLowerSoundTermOptGen (hNoStxr := hNoStxr) none false (svcNoTpidr := true) onExit atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) (fun ab tailPost rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen) hChk
    (fun _ => Or.inl hNoMrsTp) (Or.inl rfl)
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
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 FnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (Or.inl ⟨hTailTopLe, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ => hCalls desc calleeCc sig spec,
      fun _ _ _ _ => Entails.rfl⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ => hIndCalls desc calleeCc targetPc spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsInd desc calleeCc sig fnPtr spec)
    (fun _ desc calleeCc sig fnPtr spec _ => hCallsIndExt desc calleeCc sig fnPtr spec)
    (fun _ _ _ _ _ _ _ hd => by simp [hNoTailInd] at hd)
    (fun _ d _ => hJumpTablesExt d)
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hGen tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hLay, Reaches.mono_pre
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (wand_uninitBupd_intro _ _)))))
    hReach⟩

theorem fnUsesSyscall_of_noTls {fn : V4Fn} (h : fnUsesTlsBase fn = false) :
    fnUsesSyscall fn = false := by
  unfold fnUsesTlsBase at h
  unfold fnUsesSyscall
  cases hS : fn.blocks.any (fun b => b.ops.any opUsesSyscall) with
  | false => rfl
  | true =>
      rcases List.any_eq_true.mp hS with ⟨b, hb, hOps⟩
      rcases List.any_eq_true.mp hOps with ⟨op, hop, hOpS⟩
      have hOpT : opUsesTlsBase op = true := by
        cases hT : opUsesTlsBase op with
        | true => rfl
        | false => have := arm64_noSyscall_of_noTls op hT; rw [this] at hOpS; cases hOpS
      have hAnyT : fn.blocks.any (fun b => b.ops.any opUsesTlsBase) = true :=
        List.any_eq_true.mpr ⟨b, hb, List.any_eq_true.mpr ⟨op, hop, hOpT⟩⟩
      rw [hAnyT] at h; cases h

theorem no_tailCall_of_blocks_all {fn : V4Fn}
    (h : fn.blocks.all (fun b => match b.term with | .tailCall _ _ _ => false | _ => true) = true)
    {sym : SymId} {ccId : CallConvId}
    (hEx : ∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall sym ccId argVars) : False := by
  rcases hEx with ⟨b, hb, _, ht⟩
  have h1 := List.all_eq_true.mp h b hb
  rw [ht] at h1; cases h1

/-- Boolean CFG progress check for partial-correctness lowering: every non-dead block executes at
    least one instruction (`1 ≤ bh.insnsLen`), and any 1-instruction or `.switch` block only jumps
    to block offsets strictly distinct modulo `2^64` from its own entry offset. Multi-instruction
    non-`.switch` blocks (including 1-block self-loops such as `BL/BLR; CBZ loop`) strictly advance
    PC on their first instruction (`+4`/`+8`/`+16`) and are accepted unconditionally. -/
@[expose] def checkArm64AtomPartialProgress (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  (hints.blocks.zip fn.blocks).all fun (bh, blk) =>
    if bh.dead then true
    else
      decide (1 ≤ bh.insnsLen) &&
      (if bh.insnsLen == 1 || (match blk.term with | .switch _ _ _ => true | _ => false) then
        (termTargets blk.term).all fun tgt =>
          match hints.blocks[tgt]? with
          | some tgtBh => BitVec.ofNat 64 tgtBh.off != BitVec.ofNat 64 bh.off
          | none => true
       else true)

theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds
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
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCore (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen) hChk (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls)))
    hStackLe hTailStackLe hNoTailAlloc hIndStackLe hTailIndStackLe
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, hLay.toLayout, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds_cpu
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
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermOptCoreCpu (hNoStxr := hNoStxr) none false onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen) hChk (fun _ => hCpu) (fun _ => Or.inr hNoTls) (Or.inr (Or.inr (fnUsesSyscall_of_noTls hNoTls)))
    hStackLe hTailStackLe hNoTailAlloc hIndStackLe hTailIndStackLe
    (fun d hd => False.elim (hNoIndExt d hd)) hNoTailInd hTailTop
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hNoIndExt d hd)) hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact ⟨ab, hLay.toLayout, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

end -- public section

end ProofLib.Arm64.V4
