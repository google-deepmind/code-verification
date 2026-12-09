/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.Lift.FnCore
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import

/-!
# Shared VDec Frame & Register Bridges for `PreKeySignalMessage::try_from` (`Protocol.CodecsPksmVDecBase`)

Provides layout- and slot-level bridges between `ProofLib.VDec.Lift` (`framePrivateOwn`,
`SimdCalleePreservedMask`) and the `CodecsPksm2a` predicates (`PksmCalleeSavedArea`,
`Simd9To15Eq`) at the `B10` (`+0x0f8`) and `B83` (`+0x474`) seams of `P028`
(`PreKeySignalMessage::try_from`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase

open Arm64 (leBytes64)
open AtomSep (
  SepProp Dfrac Entails MachineRegs ptsTo ptsToU64 ptsToUninit
  ptsTo_append sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmCalleeSavedArea)
open VDec.IR (Val)
open VDec.Lift (
  FrameLayout FrameRegion SymVal SimdCalleeReg SimdCalleePreservedMask
  framePrivateOwn framePrivateOwnAux slotOwn symValDenotes64
)

/-! ## 1. Canonical Frame Regions & Callee-Saved Slots for `P028` -/

@[expose] def pksmLayoutRegions : List FrameRegion :=
  [.pad 0 12, .alloca 0 12 484,
   .slot 0 496 8, .slot 1 504 8, .slot 2 512 8, .slot 3 520 8,
   .slot 4 528 8, .slot 5 536 8, .slot 6 544 8, .slot 7 552 8,
   .slot 8 560 8, .slot 9 568 8, .slot 10 576 8, .slot 11 584 8,
   .slot 12 592 8, .slot 13 600 8]

@[expose] def pksmCalleeSlots : List (Option SymVal) :=
  [some (.savedD .d8), none,
   some (.savedCallee .x29), some (.savedCallee .x30),
   some (.savedCallee .x28), some (.savedCallee .x27),
   some (.savedCallee .x26), some (.savedCallee .x25),
   some (.savedCallee .x24), some (.savedCallee .x23),
   some (.savedCallee .x22), some (.savedCallee .x21),
   some (.savedCallee .x20), some (.savedCallee .x19)]

private theorem slotOwn_saved_intro {pl : LinkPlacement} {rb0 : MachineRegs}
    {env : List Val} {nextId : Nat} {addr atomBase : BitVec 64}
    {sv : SymVal} {v : BitVec 64}
    (hnot32 : ∀ id, sv ≠ .ssa id .i32)
    (hden : symValDenotes64 pl rb0 env nextId sv v atomBase) :
    ptsToU64 addr .full v ⊢ slotOwn pl rb0 env nextId addr 8 (some sv) atomBase := by
  cases sv with
  | ssa id ty =>
    cases ty with
    | i32 => exact False.elim (hnot32 id rfl)
    | i64 | v128 | flags =>
      dsimp only [slotOwn]; simp only [↓reduceIte]
      exact Entails.trans (pure_sepConj_intro_left hden Entails.rfl)
        (sepExists_intro (fun w => ⌜symValDenotes64 pl rb0 env nextId _ w atomBase⌝ ∗ ptsToU64 addr .full w) v)
  | savedCallee _ | savedD _ | entrySp _ | symPage _ | gotPage _ | codeAnchor _ | codeTarget _ =>
    dsimp only [slotOwn]; simp only [↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left hden Entails.rfl)
      (sepExists_intro (fun w => ⌜symValDenotes64 pl rb0 env nextId _ w atomBase⌝ ∗ ptsToU64 addr .full w) v)

private theorem slotOwn_saved_elim {pl : LinkPlacement} {rb0 : MachineRegs}
    {env : List Val} {nextId : Nat} {addr atomBase : BitVec 64}
    {sv : SymVal} {v : BitVec 64}
    (hnot32 : ∀ id, sv ≠ .ssa id .i32)
    (hden : ∀ w, symValDenotes64 pl rb0 env nextId sv w atomBase → w = v) :
    slotOwn pl rb0 env nextId addr 8 (some sv) atomBase ⊢ ptsToU64 addr .full v := by
  cases sv with
  | ssa id ty =>
    cases ty with
    | i32 => exact False.elim (hnot32 id rfl)
    | i64 | v128 | flags =>
      dsimp only [slotOwn]; simp only [↓reduceIte]
      refine sepExists_elim fun w => pure_sepConj_elim_left fun hw => ?_
      rw [hden w hw]; exact Entails.rfl
  | savedCallee _ | savedD _ | entrySp _ | symPage _ | gotPage _ | codeAnchor _ | codeTarget _ =>
    dsimp only [slotOwn]; simp only [↓reduceIte]
    refine sepExists_elim fun w => pure_sepConj_elim_left fun hw => ?_
    rw [hden w hw]; exact Entails.rfl

private theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  dsimp only [ptsToU64]
  rw [ptsTo_append (addr := p) (by simp [AtomSep.Pure.leBytes64_length])]
  simp [AtomSep.Pure.leBytes64_length]

theorem pksm_framePrivateOwn_of_callee {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {nextId : Nat} {slots : List (Option SymVal)}
    {spF atomBase : BitVec 64}
    (hfs : lay.frameSize = 608) (hregs : lay.regions = pksmLayoutRegions)
    (hslots : slots = pksmCalleeSlots)
    (hspF : rb0.sp - 608#64 = spF) :
    (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ PksmCalleeSavedArea spF rb0) ⊢
      framePrivateOwn pl lay rb0 env nextId slots atomBase := by
  dsimp only [framePrivateOwn, PksmCalleeSavedArea]
  rw [hfs, hregs, hslots, show BitVec.ofNat 64 608 = 608#64 from rfl, hspF]
  dsimp only [pksmLayoutRegions, pksmCalleeSlots, framePrivateOwnAux]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join, Option.bind_some, id_eq,
    VDec.Lift.slotOwn_none, BitVec.add_zero]
  rw [ptsToU64_pair_eq (spF + 0x200#64), ptsToU64_pair_eq (spF + 0x210#64),
      ptsToU64_pair_eq (spF + 0x220#64), ptsToU64_pair_eq (spF + 0x230#64),
      ptsToU64_pair_eq (spF + 0x240#64), ptsToU64_pair_eq (spF + 0x250#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let mk (off : BitVec 64) (sv : SymVal) (v : BitVec 64)
      (hnot32 : ∀ id, sv ≠ .ssa id .i32) (hden : symValDenotes64 pl rb0 env nextId sv v atomBase) :=
    slotOwn_saved_intro (pl := pl) (rb0 := rb0) (env := env) (nextId := nextId)
      (addr := spF + off) (atomBase := atomBase) (sv := sv) (v := v) hnot32 hden
  sep_rw [
    mk 496#64 (.savedD .d8) (rb0.simd.v8.truncate 64) (fun _ h => by cases h) rfl,
    mk 512#64 (.savedCallee .x29) rb0.x29 (fun _ h => by cases h) rfl,
    mk 520#64 (.savedCallee .x30) rb0.x30 (fun _ h => by cases h) rfl,
    mk 528#64 (.savedCallee .x28) rb0.x28 (fun _ h => by cases h) rfl,
    mk 536#64 (.savedCallee .x27) rb0.x27 (fun _ h => by cases h) rfl,
    mk 544#64 (.savedCallee .x26) rb0.x26 (fun _ h => by cases h) rfl,
    mk 552#64 (.savedCallee .x25) rb0.x25 (fun _ h => by cases h) rfl,
    mk 560#64 (.savedCallee .x24) rb0.x24 (fun _ h => by cases h) rfl,
    mk 568#64 (.savedCallee .x23) rb0.x23 (fun _ h => by cases h) rfl,
    mk 576#64 (.savedCallee .x22) rb0.x22 (fun _ h => by cases h) rfl,
    mk 584#64 (.savedCallee .x21) rb0.x21 (fun _ h => by cases h) rfl,
    mk 592#64 (.savedCallee .x20) rb0.x20 (fun _ h => by cases h) rfl,
    mk 600#64 (.savedCallee .x19) rb0.x19 (fun _ h => by cases h) rfl]
  sep_perm

theorem pksm_callee_of_framePrivateOwn {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {nextId : Nat} {slots : List (Option SymVal)}
    {spF atomBase : BitVec 64}
    (hfs : lay.frameSize = 608) (hregs : lay.regions = pksmLayoutRegions)
    (hslots : slots = pksmCalleeSlots)
    (hspF : rb0.sp - 608#64 = spF) :
    framePrivateOwn pl lay rb0 env nextId slots atomBase ⊢
      (ptsToUninit spF 12 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ PksmCalleeSavedArea spF rb0) := by
  dsimp only [framePrivateOwn, PksmCalleeSavedArea]
  rw [hfs, hregs, hslots, show BitVec.ofNat 64 608 = 608#64 from rfl, hspF]
  dsimp only [pksmLayoutRegions, pksmCalleeSlots, framePrivateOwnAux]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join, Option.bind_some, id_eq,
    VDec.Lift.slotOwn_none, BitVec.add_zero]
  rw [ptsToU64_pair_eq (spF + 0x200#64), ptsToU64_pair_eq (spF + 0x210#64),
      ptsToU64_pair_eq (spF + 0x220#64), ptsToU64_pair_eq (spF + 0x230#64),
      ptsToU64_pair_eq (spF + 0x240#64), ptsToU64_pair_eq (spF + 0x250#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let mk (off : BitVec 64) (sv : SymVal) (v : BitVec 64)
      (hnot32 : ∀ id, sv ≠ .ssa id .i32) (hden : ∀ w, symValDenotes64 pl rb0 env nextId sv w atomBase → w = v) :=
    slotOwn_saved_elim (pl := pl) (rb0 := rb0) (env := env) (nextId := nextId)
      (addr := spF + off) (atomBase := atomBase) (sv := sv) (v := v) hnot32 hden
  sep_rw [
    mk 496#64 (.savedD .d8) (rb0.simd.v8.truncate 64) (fun _ h => by cases h) (fun _ hw => hw),
    mk 512#64 (.savedCallee .x29) rb0.x29 (fun _ h => by cases h) (fun _ hw => hw),
    mk 520#64 (.savedCallee .x30) rb0.x30 (fun _ h => by cases h) (fun _ hw => hw),
    mk 528#64 (.savedCallee .x28) rb0.x28 (fun _ h => by cases h) (fun _ hw => hw),
    mk 536#64 (.savedCallee .x27) rb0.x27 (fun _ h => by cases h) (fun _ hw => hw),
    mk 544#64 (.savedCallee .x26) rb0.x26 (fun _ h => by cases h) (fun _ hw => hw),
    mk 552#64 (.savedCallee .x25) rb0.x25 (fun _ h => by cases h) (fun _ hw => hw),
    mk 560#64 (.savedCallee .x24) rb0.x24 (fun _ h => by cases h) (fun _ hw => hw),
    mk 568#64 (.savedCallee .x23) rb0.x23 (fun _ h => by cases h) (fun _ hw => hw),
    mk 576#64 (.savedCallee .x22) rb0.x22 (fun _ h => by cases h) (fun _ hw => hw),
    mk 584#64 (.savedCallee .x21) rb0.x21 (fun _ h => by cases h) (fun _ hw => hw),
    mk 592#64 (.savedCallee .x20) rb0.x20 (fun _ h => by cases h) (fun _ hw => hw),
    mk 600#64 (.savedCallee .x19) rb0.x19 (fun _ h => by cases h) (fun _ hw => hw)]
  sep_perm

/-! ## 2. SIMD Callee-Saved Mask Equivalence (`0xfe#8` ↔ `Simd9To15Eq`) -/

theorem simdMask_fe_of_simd9To15 {rb0 rb : MachineRegs} (h : Simd9To15Eq rb0 rb) :
    SimdCalleePreservedMask 0xfe#8 rb0 rb := by
  rcases h with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  intro c hc
  cases c with
  | d8 => simp [SimdCalleeReg.bitIdx] at hc
  | d9 => exact d9
  | d10 => exact d10
  | d11 => exact d11
  | d12 => exact d12
  | d13 => exact d13
  | d14 => exact d14
  | d15 => exact d15

theorem simd9To15_of_simdMask_fe {rb0 rb : MachineRegs}
    (h : SimdCalleePreservedMask 0xfe#8 rb0 rb) : Simd9To15Eq rb0 rb :=
  ⟨h .d9 (by decide), h .d10 (by decide), h .d11 (by decide), h .d12 (by decide),
   h .d13 (by decide), h .d14 (by decide), h .d15 (by decide)⟩

/-! ## 3. Single-Alloca `allocaBase` Congruence for `IRReachesExit` -/

@[expose] def irOpAlloca0 : VDec.IR.Op → Bool
  | .pure (.allocaAddr id _) _ => id == 0
  | _ => true

@[expose] def irFnAlloca0 (fn : VDec.IR.IRFn) : Bool :=
  (fn.allocas.length ≤ 1) && fn.blocks.all (fun b => b.ops.all irOpAlloca0)

private theorem evalPureOp_alloca0_congr (symAddr : VDec.IR.SymId → BitVec 64)
    {ab1 ab2 : VDec.IR.AllocaId → BitVec 64} {pop : VDec.IR.PureOp} {vs : List Val}
    (hab0 : ab1 0 = ab2 0) (hpop : irOpAlloca0 (.pure pop []) = true) :
    VDec.IR.evalPureOp symAddr ab1 pop vs = VDec.IR.evalPureOp symAddr ab2 pop vs := by
  cases pop with
  | allocaAddr id off =>
    have hid : id = 0 := by simpa [irOpAlloca0] using hpop
    subst hid; simp [VDec.IR.evalPureOp, hab0]
  | _ =>
    rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rfl

private theorem wpOpStep_alloca0_congr {callees : VDec.IR.CalleeEnv}
    {ab1 ab2 : VDec.IR.AllocaId → BitVec 64} {op : VDec.IR.Op}
    {env : List Val} {P : SepProp} {K : List Val → SepProp → Prop}
    (hab0 : ab1 0 = ab2 0) (hop : irOpAlloca0 op = true)
    (h : VDec.IR.wpOpStep callees ab1 op env P K) :
    VDec.IR.wpOpStep callees ab2 op env P K := by
  cases op with
  | pure pop args =>
    have hpop : irOpAlloca0 (.pure pop []) = true := by cases pop <;> exact hop
    dsimp only [VDec.IR.wpOpStep] at h ⊢
    rwa [← evalPureOp_alloca0_congr callees.symAddr hab0 hpop]
  | _ => exact h

private theorem wpOps_alloca0_congr {callees : VDec.IR.CalleeEnv}
    {ab1 ab2 : VDec.IR.AllocaId → BitVec 64} {ops : List VDec.IR.Op}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (hab0 : ab1 0 = ab2 0) (hops : ops.all irOpAlloca0 = true)
    (h : VDec.IR.wpOps callees ab1 ops env P k) :
    VDec.IR.wpOps callees ab2 ops env P k := by
  induction h with
  | nil hk => exact .nil hk
  | step hstep _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hops
    exact .step (wpOpStep_alloca0_congr hab0 hops.1 hstep) fun env' P' hK => ih env' P' hK hops.2
  | conseq hp _ ih => exact .conseq hp (ih hops)
  | bupd _ ih => exact .bupd (ih hops)
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ hops
  | exists_left _ ih => exact .exists_left fun x => ih x hops
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len fun bs hlen => ih bs hlen hops

private theorem allocasUninit_alloca0_eq {ab1 ab2 : VDec.IR.AllocaId → BitVec 64}
    {allocas : List Nat} (hab0 : ab1 0 = ab2 0) (hlen : allocas.length ≤ 1) :
    VDec.IR.allocasUninit ab1 allocas 0 = VDec.IR.allocasUninit ab2 allocas 0 := by
  cases allocas with
  | nil => rfl
  | cons sz rest =>
    cases rest with
    | nil => dsimp only [VDec.IR.allocasUninit]; rw [hab0]
    | cons _ _ => simp at hlen

private theorem wpTerm_alloca0_congr {callees : VDec.IR.CalleeEnv}
    {ab1 ab2 : VDec.IR.AllocaId → BitVec 64}
    {onJump : VDec.IR.BlockId → List Val → SepProp → Prop}
    {onRet onTail : List Val → SepProp → Prop}
    {allocas : List Nat} {term : VDec.IR.Term} {env : List Val} {P : SepProp}
    (hab0 : ab1 0 = ab2 0) (hlen : allocas.length ≤ 1)
    (h : VDec.IR.wpTerm callees onJump onRet term env P allocas ab1 onTail) :
    VDec.IR.wpTerm callees onJump onRet term env P allocas ab2 onTail := by
  have hau := allocasUninit_alloca0_eq hab0 hlen
  cases term with
  | tailCall _ _ | tailCallIndirect _ _ =>
    dsimp only [VDec.IR.wpTerm] at h ⊢; rwa [← hau]
  | _ => exact h

theorem irReachesExit_alloca0_congr {fn : VDec.IR.IRFn} {callees : VDec.IR.CalleeEnv}
    {ab1 ab2 : VDec.IR.AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {exitHook : VDec.IR.BlockId → List Val → SepProp → Prop}
    {bid : VDec.IR.BlockId} {args : List Val} {P : SepProp}
    (hab0 : ab1 0 = ab2 0) (hfn : irFnAlloca0 fn = true)
    (h : VDec.IR.IRReachesExit fn callees ab1 post tailPost exitHook bid args P) :
    VDec.IR.IRReachesExit fn callees ab2 post tailPost exitHook bid args P := by
  simp only [irFnAlloca0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfn
  obtain ⟨hlen, hblks⟩ := hfn
  induction h with
  | exit_hook hex => exact .exit_hook hex
  | conseq hp _ ih => exact .conseq hp ih
  | bupd hp _ ih => exact .bupd hp ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hget hblk _ ih =>
    have hb_ops : _ := List.all_eq_true.mpr (hblks _ (List.mem_of_getElem? hget))
    refine .step_block hget ?_ ih
    dsimp only [VDec.IR.wpBlock] at hblk ⊢
    refine wpOps_alloca0_congr hab0 hb_ops ?_
    exact VDec.IR.wpOps_mono (fun _ _ ht => wpTerm_alloca0_congr hab0 hlen ht) hblk

end LibsignalBinary.Proofs.Protocol.CodecsPksmVDecBase
