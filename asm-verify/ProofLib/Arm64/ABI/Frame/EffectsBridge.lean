/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.Frame.SepBridge
public import ProofLib.Arm64.Effects.ABI
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
meta import ProofLib.Core.BV.Solve

/-!
# Constant-Time (`ReachesEff` / `FnSpecEffAt` / `CtFnSpecAt`) Frame-Stripping Metatheorems (`ProofLib.Arm64.ABI.Frame.EffectsBridge`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose**: Lifts a certified `AbiFrameCert` directly into constant-time effect-traced proofs
  (`ReachesEff`, `FnSpecEffAt`, `CtFnSpecAt` under `ctUnboundedCtx` and `PSTATE.DIT = 1`):
  1. Pure secret-independent trace functions `prologueCtTrace` and `epilogueCtTrace` depending
     exclusively on public `(base, sp0)`.
  2. `reachesEff_prologueSteps_ct` and `reachesEff_epilogueSteps_ct`: execute an entire AArch64
     prologue or epilogue + `RET` in CT mode in one theorem call, emitting the exact public CT
     trace delta and framing `saveAreaInit` completely out of the body.
  3. `reachesEff_of_frameCert_ct_bytes` / `reachesEff_of_frameCert_ct_atom` and
     `fnSpecEffAt_of_frameCert_ct`: one-call CT prologue/epilogue stripping for both raw ELF
     `codeAt` slices and `CodeAtomLoaded` atoms.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.ABI.Frame

open _root_.Arm64
open _root_.Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects

/-! ## 1. Pure Secret-Independent Prologue & Epilogue CT Traces -/

/-- Exact CT effect trace emitted by `ops : List PrologueOp` starting at `(base + off, sp0 - curSp)`.
    Depends strictly on public `(base, sp0)` — independent of all secret registers and memory. -/
@[expose] def prologueCtTraceAux (base sp0 : BitVec 64) :
    Nat → Nat → List PrologueOp → List Effect
  | _, _, [] => []
  | off, curSp, .subSp k :: rest =>
    .pc (base + BitVec.ofNat 64 off) ::
      prologueCtTraceAux base sp0 (off + 4) (curSp + k) rest
  | off, curSp, .stpPre r1 r2 k :: rest =>
    let ea := sp0 - BitVec.ofNat 64 (curSp + k)
    .pc (base + BitVec.ofNat 64 off) ::
      .memWrite ea r1.byteWidth ::
      .memWrite (ea + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth ::
      prologueCtTraceAux base sp0 (off + 4) (curSp + k) rest
  | off, curSp, .strPre r k :: rest =>
    let ea := sp0 - BitVec.ofNat 64 (curSp + k)
    .pc (base + BitVec.ofNat 64 off) ::
      .memWrite ea r.byteWidth ::
      prologueCtTraceAux base sp0 (off + 4) (curSp + k) rest
  | off, curSp, .stpOff r1 r2 so :: rest =>
    let ea := (sp0 - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so
    .pc (base + BitVec.ofNat 64 off) ::
      .memWrite ea r1.byteWidth ::
      .memWrite (ea + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth ::
      prologueCtTraceAux base sp0 (off + 4) curSp rest
  | off, curSp, .strOff r so :: rest =>
    let ea := (sp0 - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so
    .pc (base + BitVec.ofNat 64 off) ::
      .memWrite ea r.byteWidth ::
      prologueCtTraceAux base sp0 (off + 4) curSp rest
  | off, curSp, .pureInstr _ :: rest =>
    .pc (base + BitVec.ofNat 64 off) ::
      prologueCtTraceAux base sp0 (off + 4) curSp rest

/-- Exact CT effect trace emitted by `ops : List EpilogueOp` plus its terminating `RET` at `retOff`.
    Depends strictly on public `(base, sp0)`. -/
@[expose] def epilogueCtTraceAux (base sp0 : BitVec 64) :
    Nat → Nat → List EpilogueOp → List Effect
  | off, _, [] => [.pc (base + BitVec.ofNat 64 off)]
  | off, curSp, .addSp k :: rest =>
    .pc (base + BitVec.ofNat 64 off) ::
      epilogueCtTraceAux base sp0 (off + 4) (curSp - k) rest
  | off, curSp, .ldpPost r1 r2 k :: rest =>
    let ea := sp0 - BitVec.ofNat 64 curSp
    .pc (base + BitVec.ofNat 64 off) ::
      .memRead ea r1.byteWidth ::
      .memRead (ea + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth ::
      epilogueCtTraceAux base sp0 (off + 4) (curSp - k) rest
  | off, curSp, .ldrPost r k :: rest =>
    let ea := sp0 - BitVec.ofNat 64 curSp
    .pc (base + BitVec.ofNat 64 off) ::
      .memRead ea r.byteWidth ::
      epilogueCtTraceAux base sp0 (off + 4) (curSp - k) rest
  | off, curSp, .ldpOff r1 r2 so :: rest =>
    let ea := (sp0 - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so
    .pc (base + BitVec.ofNat 64 off) ::
      .memRead ea r1.byteWidth ::
      .memRead (ea + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth ::
      epilogueCtTraceAux base sp0 (off + 4) curSp rest
  | off, curSp, .ldrOff r so :: rest =>
    let ea := (sp0 - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so
    .pc (base + BitVec.ofNat 64 off) ::
      .memRead ea r.byteWidth ::
      epilogueCtTraceAux base sp0 (off + 4) curSp rest
  | off, curSp, .pureInstr _ :: rest =>
    .pc (base + BitVec.ofNat 64 off) ::
      epilogueCtTraceAux base sp0 (off + 4) curSp rest

/-- Public CT effect trace emitted by `cert`'s prologue. -/
@[expose] def AbiFrameCert.prologueCtTrace (cert : AbiFrameCert) (base sp0 : BitVec 64) :
    List Effect :=
  prologueCtTraceAux base sp0 0 0 cert.prologueOps

/-- Public CT effect trace emitted by epilogue `epi` of `cert` (including its terminating `RET`). -/
@[expose] def AbiFrameCert.epilogueCtTrace (cert : AbiFrameCert) (epi : EpiloguePlan)
    (base sp0 : BitVec 64) : List Effect :=
  epilogueCtTraceAux base sp0 epi.entryOff cert.frameSize epi.ops

/-! ## 2. Persistent-Context Single-Step CT Helpers -/

private theorem reachesEff_mono_pre {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P' ⊢ P) (hr : ReachesEff onExit pc P post) : ReachesEff onExit pc P' post :=
  ReachesEff.conseq hpre hr (fun _ => Entails.rfl)

private theorem reachesEff_mono_post {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hpost : ∀ pc', post pc' ⊢ post' pc') (hr : ReachesEff onExit pc P post) :
    ReachesEff onExit pc P post' :=
  ReachesEff.conseq Entails.rfl hr hpost

private theorem reachesEff_assert_pure {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (hφ : P ⊢ ⌜φ⌝) (h : φ → ReachesEff onExit pc P post) :
    ReachesEff onExit pc P post :=
  reachesEff_mono_pre (extract_pers hφ) (ReachesEff.pure_left h)

theorem step_pure_ct_in_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {dq : Dfrac} {ct0 : List Effect}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit)
    (hcont : ReachesEff onExit nextPc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true ∗ regsOwn rb' ∗ R)
      post)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEff onExit pc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb ∗ R)
      post := by
  have hstep := step_pure_ct (onExit := onExit) (dq := dq) (ct0 := ct0)
    halign hdec heval hpure hdit_pres (hcpu := hcpu)
  have hfr := ReachesEffAt.frame (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R) hstep
  have hpre : (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb) ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) := by
    unfold ctUnboundedCtx
    rw [pers_dup_left ctx]
    refine Entails.trans (sepConj_mono_left _ hcode) ?_
    sep_perm
  have hpost :
      (((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗ regsOwn rb') ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) ⊢
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true ∗ regsOwn rb' ∗ R) := by
    unfold ctUnboundedCtx; sep_perm
  exact reachesEff_mono_pre hpre
    (ReachesEff.bind_at (ReachesEffAt.conseq Entails.rfl hfr hpost) hcont)

private theorem step_mem_write_uninit_ct_in_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {dqDit : Dfrac} {newBs : List (BitVec 8)}
    {ct0 effs : List Effect} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? pc inst rb = some (ea, newBs, nextPc, rb'))
    (heff : evalMemWriteEff? inst rb = some effs)
    (hcont : ReachesEff onExit nextPc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
        regsOwn rb' ∗ ptsTo ea .full newBs ∗ R)
      post) :
    ReachesEff onExit pc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb ∗ ptsToUninit ea newBs.length ∗ R)
      post := by
  have hstep := step_mem_write_uninit_ct_spend (onExit := onExit) (dqDit := dqDit) (ct0 := ct0)
    halign hdec hsp heval heff
  have hfr := ReachesEffAt.frame (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R) hstep
  have hpre : (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
      regsOwn rb ∗ ptsToUninit ea newBs.length ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗
          (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits newBs.length) ∗
          (regsOwn rb ∗ ptsToUninit ea newBs.length)) ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) := by
    unfold ctUnboundedCtx
    rw [pers_dup_left ctx]
    refine Entails.trans (sepConj_mono_left _ hcode) ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ memCreditsUnbounded ∗
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
          regsOwn rb ∗ ptsToUninit ea newBs.length ∗ ctx ∗ syscallTraceIgnored ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memCreditsUnbounded_split newBs.length))) ?_
    sep_perm
  have hpost :
      (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
          memSpent newBs.length) ∗ (regsOwn rb' ∗ ptsTo ea .full newBs)) ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) ⊢
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
        regsOwn rb' ∗ ptsTo ea .full newBs ∗ R) := by
    unfold ctUnboundedCtx
    refine Entails.trans (by sep_perm : _ ⊢ memSpent newBs.length ∗ _) (sepConj_elim_right _ _)
  exact reachesEff_mono_pre hpre
    (ReachesEff.bind_at (ReachesEffAt.conseq Entails.rfl hfr hpost) hcont)

private theorem step_mem_read_ct_in_ctx {onExit : ProcessOutcome → List Effect → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {rb rb' : MachineRegs} {dq dqDit : Dfrac} {width : Nat} {bs : List (BitVec 8)}
    {ct0 effs : List Effect} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? pc inst rb = some (ea, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? pc inst rb bs = some (nextPc, rb'))
    (heff : evalMemReadEff? pc inst rb = some effs)
    (hditCov : isDitCovered inst = true)
    (hcont : ReachesEff onExit nextPc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
        regsOwn rb' ∗ ptsTo ea dq bs ∗ R)
      post) :
    ReachesEff onExit pc
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb ∗ ptsTo ea dq bs ∗ R)
      post := by
  have hstep := step_mem_read_ct_spend (onExit := onExit) (dq := dq) (dqDit := dqDit) (ct0 := ct0)
    halign hdec hsp had hlen hfin heff hditCov
  have hfr := ReachesEffAt.frame (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R) hstep
  have hpre : (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
      regsOwn rb ∗ ptsTo ea dq bs ∗ R) ⊢
      ((codeAt pc (leBytes32 word) ∗
          (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ memCredits width) ∗
          (regsOwn rb ∗ ptsTo ea dq bs)) ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) := by
    unfold ctUnboundedCtx
    rw [pers_dup_left ctx]
    refine Entails.trans (sepConj_mono_left _ hcode) ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ memCreditsUnbounded ∗
        (codeAt pc (leBytes32 word) ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
          regsOwn rb ∗ ptsTo ea dq bs ∗ ctx ∗ syscallTraceIgnored ∗ R)) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (memCreditsUnbounded_split width))) ?_
    sep_perm
  have hpost :
      (((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
          memSpent width) ∗ (regsOwn rb' ∗ ptsTo ea dq bs)) ∗
        (ctx ∗ syscallTraceIgnored ∗ memCreditsUnbounded ∗ R)) ⊢
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ (.pc pc :: effs)) ∗ ditOwn dqDit true ∗
        regsOwn rb' ∗ ptsTo ea dq bs ∗ R) := by
    unfold ctUnboundedCtx
    refine Entails.trans (by sep_perm : _ ⊢ memSpent width ∗ _) (sepConj_elim_right _ _)
  exact reachesEff_mono_pre hpre
    (ReachesEff.bind_at (ReachesEffAt.conseq Entails.rfl hfr hpost) hcont)

/-! ## 3. Certified CT Prologue & Epilogue Execution Metatheorems (`ReachesEff`) -/

private theorem decodeAtBytes_eq' {bytes : List (BitVec 8)} {off : Nat} {inst : Instr}
    (h : decodeAtBytes bytes off = some inst) :
    off % 4 = 0 ∧ off + 4 ≤ bytes.length ∧ Arm64.decode (word32OfBytesLE bytes off) = some inst := by
  unfold decodeAtBytes at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1, hc.2, AtomSep.FastDecode.decodeFastBytes4_sound _ _ _ _ _ h⟩
  · cases h

private theorem savedReg_mask_disjoint_sp' (r : SavedReg) : (r.mask &&& spMask) = 0#24 := by
  unfold SavedReg.mask
  cases hb : r.bitIdx? with
  | none => rfl
  | some b =>
    have hbProps : b < 22 ∧ b ≠ 12 := by
      cases r with
      | gpr idx =>
        unfold SavedReg.bitIdx? at hb; dsimp only at hb
        split at hb
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          injection hb with h; omega
        · split at hb
          · injection hb with h; omega
          · cases hb
      | dreg idx | qreg idx =>
        unfold SavedReg.bitIdx? at hb; dsimp only at hb
        split at hb
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          injection hb with h; omega
        · cases hb
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, spMask]
    rw [bitMask_getLsbD 12 i (by omega) hi]
    by_cases hi12 : i = 12
    · subst hi12
      change ((bitMask b).getLsbD 12 && decide (12 = 12)) = false
      rw [bitMask_getLsbD b 12 (by omega) (by omega)]
      simp [Ne.symm hbProps.2]
    · simp [hi12]

private theorem regsMatchMask_with_sp' {m : AbiRegMask} {rb0 rb : MachineRegs} (v : BitVec 64)
    (hspDisj : (m &&& spMask) = 0#24) (h : RegsMatchMask m rb0 rb) :
    RegsMatchMask m rb0 { rb with sp := v } := by
  intro b hb hm
  have hne12 : b ≠ 12 := by
    intro heq; subst heq
    have hz := congrArg (fun x => x.getLsbD 12) hspDisj
    rw [BitVec.getLsbD_and, hm] at hz
    exact absurd hz (by decide)
  have hprev := h b hb hm
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact hprev
  | 12 => exact absurd rfl hne12
  | _ + 22 => omega

/-- Execute a verified prologue sequence in unbounded CT mode (`ctUnboundedCtx`, `PSTATE.DIT = 1`),
    appending `prologueCtTraceAux base rb0.sp off curSp ops` to `ctTraceOwn` and framing
    `saveAreaInit` out of the body. -/
theorem reachesEff_prologueSteps_ct {onExit : ProcessOutcome → List Effect → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {flavor : AbiFlavor} {frameSize : Nat} {chunks : List FrameChunk}
    {rb0 : MachineRegs} {dqDit : Dfrac} {post : BitVec 64 → SepProp}
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (ops : List PrologueOp) (off curSp : Nat) (saved clobbered : AbiRegMask)
      (rb : MachineRegs) (ct0 : List Effect),
      checkPrologueSteps bytes noReloc frameSize chunks off curSp saved clobbered ops = true →
      curSp ≤ frameSize →
      curSp % 16 = 0 →
      rb.sp = rb0.sp - BitVec.ofNat 64 curSp →
      RegsMatchMask (~~~(clobbered ||| spMask)) rb0 rb →
      rb.simd = rb0.simd →
      ReachesEff onExit (base + BitVec.ofNat 64 (off + 4 * ops.length))
        (ctx ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ prologueCtTraceAux base rb0.sp off curSp ops) ∗
          ditOwn dqDit true ∗
          regsOwn (applyPrologueOpsRegs ops rb) ∗
          saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R)
        post →
      ReachesEff onExit (base + BitVec.ofNat 64 off)
        (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗
          saveAreaStateOwn chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved ∗ R)
        post
  | [], off, curSp, saved, _, rb, ct0, hchk, _, _, _, _, _, hcont => by
    unfold checkPrologueSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    simpa [applyPrologueOpsRegs, prologueCtTraceAux, saveAreaInit, hchk.2] using hcont
  | op :: rest, off, curSp, saved, clobbered, rb, ct0, hchk, hle, hmod, hspEq, hmatch, hsimd, hcont => by
    unfold checkPrologueSteps at hchk
    split at hchk; · cases hchk
    rename_i hnr_f
    have hnr : noReloc off = true := by cases hn : noReloc off <;> simp [hn] at hnr_f ⊢
    cases hdec : decodeAtBytes bytes off with
    | none => simp [hdec] at hchk
    | some inst =>
      simp only [hdec] at hchk
      split at hchk; · cases hchk
      rename_i hcls_f
      have hcls : classifyPrologueInstr inst = some op := by
        cases hc : classifyPrologueInstr inst <;> simp [hc] at hcls_f ⊢
        simpa [hc] using hcls_f
      obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq' hdec
      have hcw := hcode.2 off hoff4 hoffBnd hnr
      have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
        have hk : off = 4 * (off / 4) := by omega
        rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
      have hpcNext : (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hpcEnd : off + 4 * (op :: rest).length = (off + 4) + 4 * rest.length := by
        simp [List.length_cons]; omega
      rw [hpcEnd] at hcont
      have hrbSpMod : rb.sp.toNat % 16 = 0 := by
        rw [hspEq]; exact mod16_sub_ofNat hsp0 hmod
      have hspDisjClob : (~~~(clobbered ||| spMask) &&& spMask) = 0#24 := by bv_solve
      have hreadEq : ∀ (r : SavedReg), r.mask ≠ 0#24 → (clobbered &&& r.mask) = 0#24 →
          r.readBytes rb = r.readBytes rb0 := by
        intro r hnz hcl
        refine savedReg_readBytes_eq_of_regsMatchMask hnz ?_ hsimd
        refine regsMatchMask_mono ?_ hmatch
        have hds := savedReg_mask_disjoint_sp' r
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hc := congrArg (fun x => x.getLsbD i) hcl
        have hd := congrArg (fun x => x.getLsbD i) hds
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
          BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hc hd ⊢
        cases hr : r.mask.getLsbD i <;> simp [hr] at hc hd ⊢
        exact ⟨hc, hd⟩
      cases op with
      | subSp k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hle', hk16⟩, hrest⟩ := hchk
        obtain ⟨heval, hctPure, halu⟩ := classifyPrologue_subSp_sound hcls (base + BitVec.ofNat 64 off) rb
        refine step_pure_ct_in_ctx hcw hpcAlign hwordDec heval hctPure
          (execInstPure_dit_of_isPureAluBranch halu) ?_
          (hcpu := instrSupportedBy_of_classifyPrologue hcls)
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp - BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          simp only [hspEq, BitVec.ofNat_add]; bv_solve
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.subSp k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off)]) ++
              prologueCtTraceAux base rb0.sp (off + 4) (curSp + k) rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        exact reachesEff_prologueSteps_ct hcode hwf hsp0 rest (off + 4) (curSp + k) saved clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } (ct0 ++ [.pc (base + BitVec.ofNat 64 off)])
          hrest hle' (by omega) hsp' (regsMatchMask_with_sp' _ hspDisjClob hmatch) hsimd hcont
      | stpPre r1 r2 k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle', hk16⟩, _⟩, hnz1⟩, hnz2⟩, _⟩, hu1⟩, hu2⟩, hcl1⟩, hcl2⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, heff⟩ := classifyPrologue_stpPre_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r1 hnz1 hcl1, hreadEq r2 hnz2 hcl2] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwn_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs1 hs2 hu1 hu2
        have hea0 : rb.sp - BitVec.ofNat 64 k = rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          rw [hspEq, BitVec.ofNat_add]; bv_solve
        have hea : rb.sp - BitVec.ofNat 64 k =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - (curSp + k)) := by
          rw [hea0]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp + k) (frame := frameSize) (off := 0) hle'
        rw [hea] at hwrite
        rw [hea0] at heff
        have hlen : (r1.readBytes rb0 ++ r2.readBytes rb0).length = r1.byteWidth + r2.byteWidth := by simp
        rw [hPre]
        refine reachesEff_mono_pre (by sep_perm) ?_
        rw [← hlen]
        refine step_mem_write_uninit_ct_in_ctx hcw hpcAlign hwordDec hspAl hwrite heff ?_
        rw [hpcNext]
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.stpPre r1 r2 k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memWrite (rb0.sp - BitVec.ofNat 64 (curSp + k)) r1.byteWidth,
              .memWrite ((rb0.sp - BitVec.ofNat 64 (curSp + k)) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth]) ++
            prologueCtTraceAux base rb0.sp (off + 4) (curSp + k) rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        have hnext := reachesEff_prologueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp + k)
          (saved ||| r1.mask ||| r2.mask) clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } _ hrest hle' (by omega) hea0
          (regsMatchMask_with_sp' _ hspDisjClob hmatch) hsimd hcont
        exact reachesEff_mono_pre (by rw [hPost, ← hea]; sep_perm) hnext
      | strPre r k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨hle', hk16⟩, hnz⟩, hu⟩, hcl⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, heff⟩ := classifyPrologue_strPre_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r hnz hcl] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwnAux_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs
        have hub : ((saved &&& r.mask) != 0#24) = false := by simp [hu]
        simp only [hub, Bool.false_eq_true, ↓reduceIte] at hPre
        have hea0 : rb.sp - BitVec.ofNat 64 k = rb0.sp - BitVec.ofNat 64 (curSp + k) := by
          rw [hspEq, BitVec.ofNat_add]; bv_solve
        have hea : rb.sp - BitVec.ofNat 64 k =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - (curSp + k)) := by
          rw [hea0]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp + k) (frame := frameSize) (off := 0) hle'
        rw [hea] at hwrite; rw [hea0] at heff
        change ReachesEff _ _ (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗
          saveAreaStateOwnAux _ _ _ 0 _ ∗ R) _
        rw [hPre]
        refine reachesEff_mono_pre (by sep_perm) ?_
        rw [← SavedReg.length_readBytes rb0 r]
        refine step_mem_write_uninit_ct_in_ctx hcw hpcAlign hwordDec hspAl hwrite heff ?_
        rw [hpcNext]
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.strPre r k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memWrite (rb0.sp - BitVec.ofNat 64 (curSp + k)) r.byteWidth]) ++
            prologueCtTraceAux base rb0.sp (off + 4) (curSp + k) rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        have hnext := reachesEff_prologueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp + k)
          (saved ||| r.mask) clobbered
          { rb with sp := rb.sp - BitVec.ofNat 64 k } _ hrest hle' (by omega) hea0
          (regsMatchMask_with_sp' _ hspDisjClob hmatch) hsimd hcont
        exact reachesEff_mono_pre (by simp only [saveAreaStateOwn]; rw [hPost, ← hea]; sep_perm) hnext
      | stpOff r1 r2 so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle', _⟩, hnz1⟩, hnz2⟩, _⟩, hu1⟩, hu2⟩, hcl1⟩, hcl2⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, heff⟩ := classifyPrologue_stpOff_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r1 hnz1 hcl1, hreadEq r2 hnz2 hcl2] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwn_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs1 hs2 hu1 hu2
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle'
        rw [hea] at hwrite; rw [hspEq] at heff
        have hlen : (r1.readBytes rb0 ++ r2.readBytes rb0).length = r1.byteWidth + r2.byteWidth := by simp
        rw [hPre]
        refine reachesEff_mono_pre (by sep_perm) ?_
        rw [← hlen]
        refine step_mem_write_uninit_ct_in_ctx hcw hpcAlign hwordDec hspAl hwrite heff ?_
        rw [hpcNext]
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.stpOff r1 r2 so :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memWrite ((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) r1.byteWidth,
              .memWrite (((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth]) ++
            prologueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        have hnext := reachesEff_prologueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (saved ||| r1.mask ||| r2.mask) clobbered rb _ hrest hle hmod hspEq hmatch hsimd hcont
        exact reachesEff_mono_pre (by rw [hPost]; sep_perm) hnext
      | strOff r so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨hle', hnz⟩, hu⟩, hcl⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hwrite, heff⟩ := classifyPrologue_strOff_sound hcls (base + BitVec.ofNat 64 off) hrbSpMod
        rw [hreadEq r hnz hcl] at hwrite
        obtain ⟨Hole, hPre, hPost⟩ := saveAreaStateOwnAux_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 saved hwf hs
        have hub : ((saved &&& r.mask) != 0#24) = false := by simp [hu]
        simp only [hub, Bool.false_eq_true, ↓reduceIte] at hPre
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle'
        rw [hea] at hwrite; rw [hspEq] at heff
        change ReachesEff _ _ (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗
          saveAreaStateOwnAux _ _ _ 0 _ ∗ R) _
        rw [hPre]
        refine reachesEff_mono_pre (by sep_perm) ?_
        rw [← SavedReg.length_readBytes rb0 r]
        refine step_mem_write_uninit_ct_in_ctx hcw hpcAlign hwordDec hspAl hwrite heff ?_
        rw [hpcNext]
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.strOff r so :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memWrite ((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) r.byteWidth]) ++
            prologueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        have hnext := reachesEff_prologueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (saved ||| r.mask) clobbered rb _ hrest hle hmod hspEq hmatch hsimd hcont
        exact reachesEff_mono_pre (by simp only [saveAreaStateOwn]; rw [hPost]; sep_perm) hnext
      | pureInstr pinst =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨_, _⟩, hrest⟩ := hchk
        obtain ⟨rfl, hpure⟩ := classifyPrologue_pure_sound hcls
        obtain ⟨rb', heval0, hevalAll, hpres, hsp', hsimd'⟩ := evalPureInstr?_of_isPcIndepPureNoSp hpure rb
        refine step_pure_ct_in_ctx hcw hpcAlign hwordDec (hevalAll (base + BitVec.ofNat 64 off))
          (isCtPureNoEff_of_isPcIndepPureNoSp hpure)
          (execInstPure_dit_of_isPureAluBranch (isPureAluBranch_of_isPcIndepPureNoSp hpure)) ?_
          (hcpu := instrSupportedBy_of_isPcIndepPureNoSp hpure)
        rw [hpcNext]
        have happly : applyPrologueOpsRegs (.pureInstr inst :: rest) rb =
            applyPrologueOpsRegs rest rb' := by
          simp [applyPrologueOpsRegs, applyPrologueOpRegs, heval0]
        rw [happly] at hcont
        have htr : ct0 ++ prologueCtTraceAux base rb0.sp off curSp (.pureInstr inst :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off)]) ++
              prologueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [prologueCtTraceAux, List.append_assoc]
        rw [htr] at hcont
        have hmatch' : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb0 rb' := by
          have h1 : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb0 rb :=
            regsMatchMask_mono (by bv_solve) hmatch
          have h2 : RegsMatchMask (~~~((clobbered ||| instrWriteMask inst) ||| spMask)) rb rb' :=
            regsMatchMask_mono (by bv_solve) hpres
          exact regsMatchMask_trans h1 h2
        exact reachesEff_prologueSteps_ct hcode hwf hsp0 rest (off + 4) curSp saved
          (clobbered ||| instrWriteMask inst) rb' _ hrest hle hmod (hsp'.trans hspEq)
          hmatch' (hsimd'.trans hsimd) hcont

/-- Execute a verified epilogue sequence + terminating `RET x30` in unbounded CT mode
    (`ctUnboundedCtx`, `PSTATE.DIT = 1`), appending `epilogueCtTraceAux base rb0.sp off curSp ops`
    to `ctTraceOwn`, jumping to `rb0.x30`, and certifying `CalleeSavedPreservedFor flavor rb0 rb'`. -/
theorem reachesEff_epilogueSteps_ct {onExit : ProcessOutcome → List Effect → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {flavor : AbiFlavor} {frameSize : Nat} {chunks : List FrameChunk} {retOff : Nat}
    {rb0 : MachineRegs} {dqDit : Dfrac} {post : BitVec 64 → SepProp}
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hwf : FrameChunk.wellFormedAux flavor 0#24 chunks = true)
    (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (ops : List EpilogueOp) (off curSp : Nat) (restored : AbiRegMask)
      (rb : MachineRegs) (ct0 : List Effect),
      checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff off curSp restored ops = true →
      curSp ≤ frameSize →
      curSp % 16 = 0 →
      (restored &&& spMask) = 0#24 →
      rb.sp = rb0.sp - BitVec.ofNat 64 curSp →
      RegsMatchMask restored rb0 rb →
      (∀ rbFinal,
        rbFinal = applyEpilogueOpsRegs rb0 ops rb →
        CalleeSavedPreservedFor flavor rb0 rbFinal →
        (ctx ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ epilogueCtTraceAux base rb0.sp off curSp ops) ∗
          ditOwn dqDit true ∗ regsOwn rbFinal ∗
          saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R) ⊢
          |==> post rb0.x30) →
      ReachesEff onExit (base + BitVec.ofNat 64 off)
        (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb ∗
          saveAreaInit chunks (rb0.sp - BitVec.ofNat 64 frameSize) rb0 ∗ R)
        post
  | [], off, curSp, restored, rb, ct0, hchk, _, _, _, hspEq, hmatch, hfin => by
    unfold checkEpilogueSteps at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨_, hspZero⟩, hreq⟩, hnr⟩, hdec⟩ := hchk
    obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq' hdec
    have hcw := hcode.2 off hoff4 hoffBnd hnr
    have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
      have hk : off = 4 * (off / 4) := by omega
      rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
    have hspRestored : rb.sp = rb0.sp := by simpa [hspZero] using hspEq
    have hfull : RegsMatchMask (flavorRetMask flavor) rb0 rb := by
      intro b hb hbit
      by_cases hb12 : b = 12
      · subst hb12; exact hspRestored
      · have hrb : restored.getLsbD b = true := by
          have h1 := congrArg (fun x => x.getLsbD b) hreq
          have hreqBit : (flavorRetMask flavor &&& (~~~spMask)).getLsbD b = true := by
            rw [BitVec.getLsbD_and, hbit, BitVec.getLsbD_not, spMask, bitMask_getLsbD 12 b (by omega) (by omega)]
            simp [hb12, show b < 24 by omega]
          rw [BitVec.getLsbD_and, hreqBit] at h1
          cases hr : restored.getLsbD b <;> simp [hr] at h1 ⊢
        exact hmatch b hb hrb
    have hx30 : rb.x30 = rb0.x30 := hfull 11 (by omega) (by cases flavor <;> decide)
    have hcs : CalleeSavedPreservedFor flavor rb0 rb :=
      calleeSavedPreservedFor_of_regsMatchMask
        (regsMatchMask_mono (by cases flavor <;> decide) hfull)
    have heval : evalPureInstr? (base + BitVec.ofNat 64 off) (.ret (.gpr 30#5)) rb = some (rb.x30, rb) := rfl
    refine step_pure_ct_in_ctx hcw hpcAlign hwordDec heval
      (by simp [isCtPureNoEff, isDitCovered])
      (execInstPure_dit_of_isPureAluBranch rfl) ?_
    rw [hx30]
    exact ReachesEff.bupd_left (hfin rb rfl hcs)
      (reachesEff_mono_post (fun pc' => pure_sepConj_elim_left fun hpc => hpc ▸ Entails.rfl)
        ReachesEff.refl)
  | op :: rest, off, curSp, restored, rb, ct0, hchk, hle, hmod, hspDisj, hspEq, hmatch, hfin => by
    unfold checkEpilogueSteps at hchk
    split at hchk; · cases hchk
    rename_i hnr_f
    have hnr : noReloc off = true := by cases hn : noReloc off <;> simp [hn] at hnr_f ⊢
    cases hdec : decodeAtBytes bytes off with
    | none => simp [hdec] at hchk
    | some inst =>
      simp only [hdec] at hchk
      split at hchk; · cases hchk
      rename_i hcls_f
      have hcls : classifyEpilogueInstr inst = some op := by
        cases hc : classifyEpilogueInstr inst <;> simp [hc] at hcls_f ⊢
        simpa [hc] using hcls_f
      obtain ⟨hoff4, hoffBnd, hwordDec⟩ := decodeAtBytes_eq' hdec
      have hcw := hcode.2 off hoff4 hoffBnd hnr
      have hpcAlign : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
        have hk : off = 4 * (off / 4) := by omega
        rw [hk]; exact align4_add_mul4 hcode.1 (off / 4)
      have hpcNext : (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hrbSpMod : rb.sp.toNat % 16 = 0 := by
        rw [hspEq]; exact mod16_sub_ofNat hsp0 hmod
      cases op with
      | addSp k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨hkLe, hk16⟩, hrest⟩ := hchk
        obtain ⟨heval, hctPure, halu⟩ := classifyEpilogue_addSp_sound hcls (base + BitVec.ofNat 64 off) rb
        refine step_pure_ct_in_ctx hcw hpcAlign hwordDec heval hctPure
          (execInstPure_dit_of_isPureAluBranch halu) ?_
          (hcpu := instrSupportedBy_of_classifyEpilogue hcls)
        rw [hpcNext]
        have hsp' : { rb with sp := rb.sp + BitVec.ofNat 64 k }.sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [hspEq]; exact sp_sub_add_eq rb0.sp hkLe
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.addSp k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off)]) ++
              epilogueCtTraceAux base rb0.sp (off + 4) (curSp - k) rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        exact reachesEff_epilogueSteps_ct hcode hwf hsp0 rest (off + 4) (curSp - k) restored
          { rb with sp := rb.sp + BitVec.ofNat 64 k } _ hrest (by omega) (by omega) hspDisj hsp'
          (regsMatchMask_with_sp' _ hspDisj hmatch) (fun rf hrf hcs => by rw [← htr]; exact hfin rf hrf hcs)
      | ldpPost r1 r2 k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hkLe⟩, hk16⟩, _⟩, _⟩, _⟩, _⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hditCov, haddr, hfinRead, heff⟩ :=
          classifyEpilogue_ldpPost_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs1 hs2
        have hea : rb.sp = (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp) := by
          rw [hspEq]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp) (frame := frameSize) (off := 0) hle
        rw [hea] at haddr; rw [hspEq] at heff
        rw [hFocus]
        refine reachesEff_mono_pre (by sep_perm) ?_
        refine step_mem_read_ct_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead heff hditCov ?_
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb).sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
          exact sp_sub_add_eq rb0.sp hkLe
        have hdisj' : ((restored ||| r1.mask ||| r2.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, hspDisj,
            savedReg_mask_disjoint_sp' r1, savedReg_mask_disjoint_sp' r2]; rfl
        have hmatch' : RegsMatchMask (restored ||| r1.mask ||| r2.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r2
            (savedReg_restoreFrom_preserves _ rb0 r1 (regsMatchMask_with_sp' _ hspDisj hmatch))
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.ldpPost r1 r2 k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memRead (rb0.sp - BitVec.ofNat 64 curSp) r1.byteWidth,
              .memRead ((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth]) ++
            epilogueCtTraceAux base rb0.sp (off + 4) (curSp - k) rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        have hnext := reachesEff_epilogueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp - k)
          (restored ||| r1.mask ||| r2.mask) (applyEpilogueOpRegs rb0 (.ldpPost r1 r2 k) rb) _
          hrest (by omega) (by omega) hdisj' hsp' hmatch'
          (fun rf hrf hcs => by rw [← htr]; exact hfin rf hrf hcs)
        exact reachesEff_mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldrPost r k =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨_, hkLe⟩, hk16⟩, _⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hditCov, haddr, hfinRead, heff⟩ :=
          classifyEpilogue_ldrPost_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs
        have hea : rb.sp = (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp) := by
          rw [hspEq]
          simpa using sp_sub_add_frame_eq rb0.sp (cur := curSp) (frame := frameSize) (off := 0) hle
        rw [hea] at haddr; rw [hspEq] at heff
        rw [hFocus]
        refine reachesEff_mono_pre (by sep_perm) ?_
        refine step_mem_read_ct_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead heff hditCov ?_
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldrPost r k) rb).sp =
            rb0.sp - BitVec.ofNat 64 (curSp - k) := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
          exact sp_sub_add_eq rb0.sp hkLe
        have hdisj' : ((restored ||| r.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, hspDisj, savedReg_mask_disjoint_sp' r]; rfl
        have hmatch' : RegsMatchMask (restored ||| r.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldrPost r k) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r (regsMatchMask_with_sp' _ hspDisj hmatch)
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.ldrPost r k :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memRead (rb0.sp - BitVec.ofNat 64 curSp) r.byteWidth]) ++
            epilogueCtTraceAux base rb0.sp (off + 4) (curSp - k) rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        have hnext := reachesEff_epilogueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) (curSp - k)
          (restored ||| r.mask) (applyEpilogueOpRegs rb0 (.ldrPost r k) rb) _
          hrest (by omega) (by omega) hdisj' hsp' hmatch'
          (fun rf hrf hcs => by rw [← htr]; exact hfin rf hrf hcs)
        exact reachesEff_mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldpOff r1 r2 so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hs1⟩, hs2⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hditCov, haddr, hfinRead, heff⟩ :=
          classifyEpilogue_ldpOff_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_pair
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs1 hs2
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle
        rw [hea] at haddr; rw [hspEq] at heff
        rw [hFocus]
        refine reachesEff_mono_pre (by sep_perm) ?_
        refine step_mem_read_ct_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead heff hditCov ?_
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb).sp =
            rb0.sp - BitVec.ofNat 64 curSp := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
        have hdisj' : ((restored ||| r1.mask ||| r2.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, hspDisj,
            savedReg_mask_disjoint_sp' r1, savedReg_mask_disjoint_sp' r2]; rfl
        have hmatch' : RegsMatchMask (restored ||| r1.mask ||| r2.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r2
            (savedReg_restoreFrom_preserves _ rb0 r1 hmatch)
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.ldpOff r1 r2 so :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memRead ((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) r1.byteWidth,
              .memRead (((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) + BitVec.ofNat 64 r1.byteWidth) r2.byteWidth]) ++
            epilogueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        have hnext := reachesEff_epilogueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (restored ||| r1.mask ||| r2.mask) (applyEpilogueOpRegs rb0 (.ldpOff r1 r2 so) rb) _
          hrest hle hmod hdisj' hsp' hmatch'
          (fun rf hrf hcs => by rw [← htr]; exact hfin rf hrf hcs)
        exact reachesEff_mono_pre (by rw [hFocus]; sep_perm) hnext
      | ldrOff r so =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
        obtain ⟨⟨⟨_, _⟩, hs⟩, hrest⟩ := hchk
        obtain ⟨hspAl, hditCov, haddr, hfinRead, heff⟩ :=
          classifyEpilogue_ldrOff_sound hcls (base + BitVec.ofNat 64 off) (rb0 := rb0) hrbSpMod
        obtain ⟨Hole, hFocus⟩ := saveAreaInit_focus_one
          (rb0.sp - BitVec.ofNat 64 frameSize) rb0 hwf hs
        have hea : rb.sp + BitVec.ofNat 64 so =
            (rb0.sp - BitVec.ofNat 64 frameSize) + BitVec.ofNat 64 (frameSize - curSp + so) := by
          rw [hspEq]; exact sp_sub_add_frame_eq rb0.sp hle
        rw [hea] at haddr; rw [hspEq] at heff
        rw [hFocus]
        refine reachesEff_mono_pre (by sep_perm) ?_
        refine step_mem_read_ct_in_ctx hcw hpcAlign hwordDec hspAl haddr (by simp) hfinRead heff hditCov ?_
        rw [hpcNext]
        have hsp' : (applyEpilogueOpRegs rb0 (.ldrOff r so) rb).sp =
            rb0.sp - BitVec.ofNat 64 curSp := by
          simp only [applyEpilogueOpRegs, savedReg_restoreFrom_sp, hspEq]
        have hdisj' : ((restored ||| r.mask) &&& spMask) = 0#24 := by
          rw [BitVec.and_or_distrib_right, hspDisj, savedReg_mask_disjoint_sp' r]; rfl
        have hmatch' : RegsMatchMask (restored ||| r.mask) rb0
            (applyEpilogueOpRegs rb0 (.ldrOff r so) rb) :=
          savedReg_restoreFrom_preserves _ rb0 r hmatch
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.ldrOff r so :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off),
              .memRead ((rb0.sp - BitVec.ofNat 64 curSp) + BitVec.ofNat 64 so) r.byteWidth]) ++
            epilogueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        have hnext := reachesEff_epilogueSteps_ct (onExit := onExit) hcode hwf hsp0 rest (off + 4) curSp
          (restored ||| r.mask) (applyEpilogueOpRegs rb0 (.ldrOff r so) rb) _
          hrest hle hmod hdisj' hsp' hmatch'
          (fun rf hrf hcs => by rw [← htr]; exact hfin rf hrf hcs)
        exact reachesEff_mono_pre (by rw [hFocus]; sep_perm) hnext
      | pureInstr pinst =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨_, hdisjRest⟩, hrest⟩ := hchk
        obtain ⟨rfl, hpure⟩ := classifyEpilogue_pure_sound hcls
        obtain ⟨rb', heval0, hevalAll, hpres, hsp', _⟩ := evalPureInstr?_of_isPcIndepPureNoSp hpure rb
        refine step_pure_ct_in_ctx hcw hpcAlign hwordDec (hevalAll (base + BitVec.ofNat 64 off))
          (isCtPureNoEff_of_isPcIndepPureNoSp hpure)
          (execInstPure_dit_of_isPureAluBranch (isPureAluBranch_of_isPcIndepPureNoSp hpure)) ?_
          (hcpu := instrSupportedBy_of_isPcIndepPureNoSp hpure)
        rw [hpcNext]
        have happly : applyEpilogueOpsRegs rb0 (.pureInstr inst :: rest) rb =
            applyEpilogueOpsRegs rb0 rest rb' := by
          simp [applyEpilogueOpsRegs, applyEpilogueOpRegs, heval0]
        have htr : ct0 ++ epilogueCtTraceAux base rb0.sp off curSp (.pureInstr inst :: rest) =
            (ct0 ++ [.pc (base + BitVec.ofNat 64 off)]) ++
              epilogueCtTraceAux base rb0.sp (off + 4) curSp rest := by
          simp [epilogueCtTraceAux, List.append_assoc]
        have hmatch' : RegsMatchMask restored rb0 rb' := by
          refine regsMatchMask_trans hmatch (regsMatchMask_mono ?_ hpres)
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hd := congrArg (fun x => x.getLsbD i) hdisjRest
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
            hi, decide_true, Bool.true_and] at hd ⊢
          cases hr : restored.getLsbD i <;> simp [hr] at hd ⊢
          exact hd
        exact reachesEff_epilogueSteps_ct hcode hwf hsp0 rest (off + 4) curSp restored rb' _
          hrest hle hmod hspDisj (hsp'.trans hspEq) hmatch'
          (fun rf hrf hcs => by rw [← htr]; exact hfin rf (hrf.trans happly.symm) hcs)

/-! ## 4. One-Call `ReachesEff` & `FnSpecEffAt` CT Frame-Stripping Metatheorems -/

/-- Canonical CT body-exit postcondition for `reachesEff_of_frameCert_ct_bytes`. -/
@[expose] def frameBodyPostCt (base : BitVec 64) (cert : AbiFrameCert) (flavor : AbiFlavor)
    (subStack : Nat) (rb0 : MachineRegs) (dqDit : Dfrac) (ct0 : List Effect)
    (ctBodyDelta : EpiloguePlan → List Effect)
    (post : MachineRegs → MachineRegs → SepProp) (pc' : BitVec 64) : SepProp :=
  ∃ₛ (idx : Nat) (epi : EpiloguePlan),
    ⌜cert.epilogues[idx]? = some epi ∧ pc' = base + BitVec.ofNat 64 epi.entryOff⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜cert.BodyExitRegsOk flavor rb0 rb1⌝ ∗
      ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi) ∗
      ditOwn dqDit true ∗
      regsOwn rb1 ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
      (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
      post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1)

/-- One-call `ReachesEff` CT frame-stripping metatheorem over `CodeBytesInCtx`:
    automatically executes the prologue and any certified epilogue + `RET` under `ctUnboundedCtx`
    and `ditOwn dqDit true`, emitting exact public `prologueCtTrace ++ ctBodyDelta ++ epilogueCtTrace`
    and discharging `CalleeSavedPreservedFor flavor` and `StackBelow` restoration! -/
theorem reachesEff_of_frameCert_ct_bytes {onExit : ProcessOutcome → List Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)} {noReloc : Nat → Bool}
    {flavor : AbiFlavor} {cert : AbiFrameCert} {subStack cap : Nat}
    {rb0 : MachineRegs} {dqDit : Dfrac} {ct0 : List Effect}
    {ctBodyDelta : EpiloguePlan → List Effect}
    {pre : SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hcert : checkAbiFrameBytes bytes noReloc flavor cert = true)
    (hcode : CodeBytesInCtx ctx base bytes noReloc)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : cert.frameSize + subStack ≤ cap)
    (hbody : cert.frameSize ≤ rb0.sp.toNat →
      ReachesEff onExit (base + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp) ∗
          ditOwn dqDit true ∗
          regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          pre)
        (frameBodyPostCt base cert flavor subStack rb0 dqDit ct0 ctBodyDelta post)) :
    ReachesEff onExit base
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ (idx : Nat) (epi : EpiloguePlan) (rb' : MachineRegs),
          ⌜cert.epilogues[idx]? = some epi ∧ CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi ++
            cert.epilogueCtTrace epi base rb0.sp) ∗
          ditOwn dqDit true ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗ post rb0 rb') := by
  have hcert' := hcert
  unfold checkAbiFrameBytes at hcert'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcert'
  obtain ⟨⟨⟨⟨⟨⟨hmod16, hlt48⟩, htot⟩, hwf⟩, hbodyOff⟩, hpro⟩, hepis⟩ := hcert'
  -- Split off excess stack `[sp - cap, sp - (frameSize + subStack))` and frame it out!
  let lower := ⌜cap ≤ rb0.sp.toNat⌝ ∗
    ptsToUninit (rb0.sp - BitVec.ofNat 64 cap) (cap - (cert.frameSize + subStack))
  have hsbSplit := stackBelow_split_bottom (sp := rb0.sp) hcap
  have hleCap : cert.frameSize ≤ cert.frameSize + subStack := Nat.le_add_right _ _
  have halloc : (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
      regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre) ⊢
      (⌜cert.frameSize ≤ rb0.sp.toNat⌝ ∗
        ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb0 ∗
        saveAreaStateOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 0#24 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
         localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
         pre ∗ lower)) := by
    rw [hsbSplit]
    dsimp only [lower]
    refine Entails.trans (by sep_perm : _ ⊢ StackBelow rb0.sp (cert.frameSize + subStack) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hleCap)) ?_
    have hsubEq : cert.frameSize + subStack - cert.frameSize = subStack := by omega
    rw [hsubEq, ptsToUninit_eq_localFrame_sep_saveUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 htot (by omega)]
    sep_perm
  refine reachesEff_mono_pre halloc (ReachesEff.pure_left fun hspBnd => ?_)
  suffices hproRun :
      ReachesEff onExit (base + BitVec.ofNat 64 0)
        (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ regsOwn rb0 ∗
          saveAreaStateOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 0#24 ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
           localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
           pre ∗ lower))
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ (idx : Nat) (epi : EpiloguePlan) (rb' : MachineRegs),
            ⌜cert.epilogues[idx]? = some epi ∧ CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
            ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi ++
              cert.epilogueCtTrace epi base rb0.sp) ∗
            ditOwn dqDit true ∗
            regsOwn rb' ∗
            StackBelow rb0.sp cap ∗
            post rb0 rb') by
    simpa [BitVec.add_zero] using hproRun
  refine reachesEff_prologueSteps_ct hcode hwf hsp0 cert.prologueOps 0 0 0#24 0#24 rb0 ct0 hpro
    (Nat.zero_le _) (by decide) (by simp) (regsMatchMask_refl _ rb0) rfl ?_
  rw [Nat.zero_add, ← hbodyOff]
  have hbodyFr := ReachesEff.frame
    (ctx ∗ ctUnboundedCtx ∗ saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 ∗ lower)
    (hbody hspBnd)
  have hdup : (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp) ∗
      ditOwn dqDit true ∗ regsOwn (cert.prologueRegs rb0) ∗
      saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
       localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
       pre ∗ lower)) ⊢
      ((ctx ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp) ∗
        ditOwn dqDit true ∗ regsOwn (cert.prologueRegs rb0) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗ pre) ∗
       (ctx ∗ ctUnboundedCtx ∗ saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 ∗ lower)) := by
    rw [pers_dup_left ctx]
    refine Entails.trans (by sep_perm : _ ⊢ ctUnboundedCtx ∗ _) ?_
    rw [pers_dup_left ctUnboundedCtx]
    sep_perm
  refine reachesEff_mono_pre hdup ?_
  refine ReachesEff.bind hbodyFr fun pc' => ?_
  unfold frameBodyPostCt
  rw [sepExists_sepConj_left]; refine ReachesEff.exists_left fun idx => ?_
  rw [sepExists_sepConj_left]; refine ReachesEff.exists_left fun epi => ?_
  rw [sepConj_assoc]
  refine ReachesEff.pure_left fun hEpi => ?_
  rcases hEpi with ⟨hepiGet, hpcEq⟩
  rw [hpcEq]
  rw [sepExists_sepConj_left]; refine ReachesEff.exists_left fun rb1 => ?_
  rw [sepConj_assoc]
  refine ReachesEff.pure_left fun hBodyOk => ?_
  rcases hBodyOk with ⟨hsp1, hmatch1⟩
  refine ReachesEff.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗ _)
      (bupd_frame_r _ _)) ?_
  have hepiMem : epi ∈ cert.epilogues := List.mem_of_getElem? hepiGet
  have hepiChk := hepis epi hepiMem
  obtain ⟨⟨_, _⟩, hepiSteps⟩ := hepiChk
  have hspDisj : (cert.bodyPreservedMask flavor &&& spMask) = 0#24 := by
    unfold AbiFrameCert.bodyPreservedMask; bv_solve
  refine reachesEff_mono_pre (by sep_perm)
    (reachesEff_epilogueSteps_ct (dqDit := dqDit)
      (R := localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
            post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1) ∗ lower)
      hcode hwf hsp0 epi.ops epi.entryOff cert.frameSize
      (cert.bodyPreservedMask flavor) rb1
      (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi)
      hepiSteps (Nat.le_refl _) hmod16 hspDisj hsp1 hmatch1 ?_)
  intro rbFinal hrbFinal hcs
  subst hrbFinal
  have hrecl : (localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
      saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0) ⊢
      |==> ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize :=
    reclaim_frame_to_ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0 htot (by omega)
  have hstk : (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
      ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize) =
      StackBelow rb0.sp (cert.frameSize + subStack) := by
    have h1 := stackBelow_free_uninit (sp := rb0.sp) (rem := subStack) (frame := cert.frameSize) hspBnd
    simpa [Nat.add_comm] using h1
  let ctFinal := ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi ++
    cert.epilogueCtTrace epi base rb0.sp
  let rbEnd := AbiFrameCert.epilogueRegs epi rb0 rb1
  refine Entails.trans (by sep_perm : _ ⊢
      (localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
        saveAreaInit cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) rb0) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗ lower ∗
        ctTraceOwn ctFinal ∗ ditOwn dqDit true ∗ regsOwn rbEnd ∗ post rb0 rbEnd ∗ (ctx ∗ ctUnboundedCtx))) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
      ((StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 cert.frameSize) cert.frameSize) ∗ lower) ∗
      ctTraceOwn ctFinal ∗ ditOwn dqDit true ∗ regsOwn rbEnd ∗ post rb0 rbEnd ∗ (ctx ∗ ctUnboundedCtx)) ?_
  rw [hstk]
  have hfullStk : (StackBelow rb0.sp (cert.frameSize + subStack) ∗ lower) = StackBelow rb0.sp cap :=
    hsbSplit.symm
  rw [hfullStk]
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ epi)
  refine Entails.trans ?_ (sepExists_intro _ rbEnd)
  refine pure_sepConj_intro_left ⟨hepiGet, hcs⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
      (ctTraceOwn ctFinal ∗ ditOwn dqDit true ∗ regsOwn rbEnd ∗ StackBelow rb0.sp cap ∗ post rb0 rbEnd) ∗
      (ctx ∗ ctUnboundedCtx)) ?_
  exact sepConj_elim_left _ _

/-- One-call `FnSpecEffAt` CT frame-stripping metatheorem for single-epilogue (or uniform-trace)
    functions over `CodeAtomLoaded atom pl` under `ctUnboundedCtx` and `PSTATE.DIT = 1`. -/
theorem fnSpecEffAt_of_frameCert_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {spec : CallSpec} {cert : AbiFrameCert} {subStack : Nat}
    {dqDit : Dfrac} {ct0 : List Effect} {epi : EpiloguePlan} {ctBody : List Effect}
    (hcert : checkAbiFrameAtom atom spec.sig.flavor cert = true := by decide)
    (hepi : cert.epilogues = [epi] := by decide)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hneed : cert.frameSize + subStack ≤ spec.sig.stackNeed := by omega)
    (hbody : ∀ rb0 : MachineRegs,
      rb0.sp.toNat % 16 = 0 →
      cert.frameSize ≤ rb0.sp.toNat →
      ReachesEff onExit (pl.atomAddr atom.id + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ cert.prologueCtTrace (pl.atomAddr atom.id) rb0.sp) ∗
          ditOwn dqDit true ∗
          regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          spec.pre (spec.sig.readArgs rb0))
        (fun pc' =>
          ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 epi.entryOff⌝ ∗
          ∃ₛ rb1 : MachineRegs,
            ⌜cert.BodyExitRegsOk spec.sig.flavor rb0 rb1⌝ ∗
            ctTraceOwn (ct0 ++ cert.prologueCtTrace (pl.atomAddr atom.id) rb0.sp ++ ctBody) ∗
            ditOwn dqDit true ∗
            regsOwn rb1 ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
            (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
            spec.post (spec.sig.readArgs rb0) (spec.sig.readRets (AbiFrameCert.epilogueRegs epi rb0 rb1)))) :
    (ctx ∗ ctUnboundedCtx) ⊢
      FnSpecEffAt onExit (pl.atomAddr atom.id)
        { sig := spec.sig
          pre := fun args => ctTraceOwn ct0 ∗ ditOwn dqDit true ∗ spec.pre args
          post := fun args rets =>
            ∃ₛ sp0 : BitVec 64,
              ctTraceOwn (ct0 ++ cert.prologueCtTrace (pl.atomAddr atom.id) sp0 ++ ctBody ++
                cert.epilogueCtTrace epi (pl.atomAddr atom.id) sp0) ∗
              ditOwn dqDit true ∗ spec.post args rets } := by
  unfold checkAbiFrameAtom at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨halign_atom, hbytes⟩ := hcert
  refine fnSpecEffAt_intro fun rb0 cap hsp0 hcap => ?_
  have hbnd : ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % 4 = 0⌝ := by
    refine Entails.trans hcode (Entails.trans (codeAtomLoaded_bounds atom pl) ?_)
    exact pure_elim fun ⟨_, hbase_al, _⟩ =>
      pure_intro (Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign_atom)
        (Nat.dvd_iff_mod_eq_zero.mpr hbase_al)))
  refine reachesEff_assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_elim_left _ _) hbnd)) fun hbase4 => ?_
  have hrun := reachesEff_of_frameCert_ct_bytes (onExit := onExit)
    (ctx := ctx) (base := pl.atomAddr atom.id) (bytes := atom.bytes)
    (noReloc := fun off => (relocSiteAt atom.relocs off).isNone)
    (flavor := spec.sig.flavor) (cert := cert) (subStack := subStack) (cap := cap)
    (rb0 := rb0) (dqDit := dqDit) (ct0 := ct0) (ctBodyDelta := fun _ => ctBody)
    (pre := spec.pre (spec.sig.readArgs rb0))
    (post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    hbytes (codeBytesInCtx_of_codeAtom hcode halign_atom hbase4) hsp0 (Nat.le_trans hneed hcap)
    (fun hspBnd => reachesEff_mono_post (fun pc' => by
      refine pure_sepConj_elim_left fun hpc => ?_
      unfold frameBodyPostCt
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ epi)
      refine pure_sepConj_intro_left ⟨by simp [hepi], hpc⟩ Entails.rfl) (hbody rb0 hsp0 hspBnd))
  refine reachesEff_mono_pre (by dsimp only; sep_perm) (reachesEff_mono_post (fun pc' => ?_) hrun)
  refine sepConj_mono_right _ (sepExists_elim fun idx => sepExists_elim fun epi' => sepExists_elim fun rb' => ?_)
  refine pure_sepConj_elim_left fun ⟨hepiGet, hcs⟩ => ?_
  have hepiEq : epi' = epi := by
    have hmem : epi' ∈ cert.epilogues := List.mem_of_getElem? hepiGet
    rw [hepi] at hmem; simpa using hmem
  subst hepiEq
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
      (regsOwn rb' ∗ StackBelow rb0.sp cap) ∗
      (ctTraceOwn (ct0 ++ cert.prologueCtTrace (pl.atomAddr atom.id) rb0.sp ++ ctBody ++
          cert.epilogueCtTrace epi' (pl.atomAddr atom.id) rb0.sp) ∗
       ditOwn dqDit true ∗ spec.post (spec.sig.readArgs rb0) (spec.sig.readRets rb'))) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right _ (sepConj_mono_right _
    (sepExists_intro (fun sp0 =>
      ctTraceOwn (ct0 ++ cert.prologueCtTrace (pl.atomAddr atom.id) sp0 ++ ctBody ++
          cert.epilogueCtTrace epi' (pl.atomAddr atom.id) sp0) ∗
      ditOwn dqDit true ∗ spec.post (spec.sig.readArgs rb0) (spec.sig.readRets rb')) rb0.sp))

/-- Close a CT `ReachesEff` branch at epilogue `idx` of `cert` in one call. -/
theorem reachesEff_frameExit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {base : BitVec 64} {cert : AbiFrameCert} {flavor : AbiFlavor}
    {subStack : Nat} {rb0 rb1 : MachineRegs} {dqDit : Dfrac} {ct0 : List Effect}
    {ctBodyDelta : EpiloguePlan → List Effect}
    {post : MachineRegs → MachineRegs → SepProp}
    {P : SepProp} {idx : Nat} {epi : EpiloguePlan}
    (hepi : cert.epilogues[idx]? = some epi := by decide)
    (hok : cert.BodyExitRegsOk flavor rb0 rb1)
    (hframe : P ⊢
      |==> (ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi) ∗
            ditOwn dqDit true ∗
            regsOwn rb1 ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
            (|==> localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize)) ∗
            post rb0 (AbiFrameCert.epilogueRegs epi rb0 rb1))) :
    ReachesEff onExit (base + BitVec.ofNat 64 epi.entryOff) P
      (frameBodyPostCt base cert flavor subStack rb0 dqDit ct0 ctBodyDelta post) := by
  refine ReachesEff.bupd_left hframe ?_
  refine reachesEff_mono_post (fun pc' => ?_) ReachesEff.refl
  refine pure_sepConj_elim_left fun hpc => ?_
  unfold frameBodyPostCt
  refine Entails.trans ?_ (sepExists_intro _ idx)
  refine Entails.trans ?_ (sepExists_intro _ epi)
  refine pure_sepConj_intro_left ⟨hepi, hpc⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  exact pure_sepConj_intro_left hok Entails.rfl

/-- Direct CT frame-stripping metatheorem over raw `codeAt base bytes` (without `CodeAtomLoaded`). -/
theorem reachesEff_of_frameCert_ct_codeAt {onExit : ProcessOutcome → List Effect → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {base : BitVec 64} {bytes : List (BitVec 8)}
    {flavor : AbiFlavor} {cert : AbiFrameCert}
    {subStack cap : Nat} {rb0 : MachineRegs} {dqDit : Dfrac} {ct0 : List Effect}
    {ctBodyDelta : EpiloguePlan → List Effect}
    {pre : SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (hcert : checkAbiFrameBytes bytes (fun _ => true) flavor cert = true := by decide)
    (hcode : ctx ⊢ codeAt base bytes)
    (hlen : bytes.length ≤ 2 ^ 64 := by decide)
    (hbase4 : base.toNat % 4 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hcap : cert.frameSize + subStack ≤ cap)
    (hbody : cert.frameSize ≤ rb0.sp.toNat →
      ReachesEff onExit (base + BitVec.ofNat 64 cert.bodyEntry)
        (ctx ∗ ctUnboundedCtx ∗
          ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp) ∗
          ditOwn dqDit true ∗
          regsOwn (cert.prologueRegs rb0) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 cert.frameSize) subStack ∗
          localFrameOwn cert.chunks (rb0.sp - BitVec.ofNat 64 cert.frameSize) ∗
          pre)
        (frameBodyPostCt base cert flavor subStack rb0 dqDit ct0 ctBodyDelta post)) :
    ReachesEff onExit base
      (ctx ∗ ctUnboundedCtx ∗ ctTraceOwn ct0 ∗ ditOwn dqDit true ∗
        regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ pre)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ (idx : Nat) (epi : EpiloguePlan) (rb' : MachineRegs),
          ⌜cert.epilogues[idx]? = some epi ∧ CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          ctTraceOwn (ct0 ++ cert.prologueCtTrace base rb0.sp ++ ctBodyDelta epi ++
            cert.epilogueCtTrace epi base rb0.sp) ∗
          ditOwn dqDit true ∗
          regsOwn rb' ∗
          StackBelow rb0.sp cap ∗
          post rb0 rb') :=
  reachesEff_of_frameCert_ct_bytes hcert (codeBytesInCtx_of_codeAt hbase4 hlen hcode) hsp0 hcap hbody

end ProofLib.Arm64.ABI.Frame
