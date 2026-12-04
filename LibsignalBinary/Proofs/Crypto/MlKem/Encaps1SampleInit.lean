/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples -- proof-setup: allow-public-import
meta import Lean
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase

/-!
# `SampleNTT` Initial Rate Unpacking, 3-Column `rej_uniform`, & Clamping (`Encaps1SampleInit`)

Proves the initial 9-block (`3 × 504` B) `SHAKE-128` rate unpacking (`+0x1be8 .. +0x21cc`),
3-column initial `rej_uniform` pass (`+0x21cc .. +0x2500`), and clamping bifurcation
(`+0x2500 .. +0x2580` -> `+0x026c` or `+0x2580`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit

meta partial def normUninitSpine (e : Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    return Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj)
      (← normUninitSpine (ec.getArg! 0)) (← normUninitSpine (ec.getArg! 1))
  else if ec.isAppOfArity ``Carbon.ptsToUninit 2 then
    let bvE := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (ec.getArg! 1)
    if let some bv ← Carbon.SymExecImpl.evalClosedBitVecNat? 64 bvE then
      return Lean.mkApp2 (Lean.mkConst ``Carbon.ptsToUninit) (ec.getArg! 0) (Lean.mkRawNatLit bv.toNat)
  return e

elab "sponge_norm_uninit_lits" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let pre' ← normUninitSpine (tgt.getArg! 2)
    let tgt' := Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3)
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq tgt']

elab "sponge_perm" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta.proveDirectPermI (tgt.getArg! 0) (tgt.getArg! 1))
    Lean.Elab.Tactic.replaceMainGoal []

meta def isRejSubLoaded (e : Lean.Expr) : Bool :=
  let ec := e.cleanupAnnotations
  ec.isAppOfArity ``Carbon.ObjLink.CodeAtomLoaded 2 &&
    (ec.getArg! 0).cleanupAnnotations.isConstOf
      ``LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples.rejEncDecSubAtom

meta partial def dropRejSubInTree (e : Lean.Expr) : Lean.Meta.MetaM (Lean.Expr × Lean.Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl) ← dropRejSubInTree l; let (r', hr) ← dropRejSubInTree r
    let mid := Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj) l' r'
    let hMono := Lean.mkAppN (Lean.mkConst ``Carbon.sepConj_mono) #[l, l', r, r', hl, hr]
    if isRejSubLoaded l' then
      return (r', Lean.mkAppN (Lean.mkConst ``Carbon.Entails.trans)
        #[e, mid, r', hMono, Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj_elim_right) l' r'])
    if isRejSubLoaded r' then
      return (l', Lean.mkAppN (Lean.mkConst ``Carbon.Entails.trans)
        #[e, mid, l', hMono, Lean.mkApp2 (Lean.mkConst ``Carbon.sepConj_elim_left) l' r'])
    return (mid, hMono)
  return (e, Lean.mkApp (Lean.mkConst ``Carbon.Entails.refl) e)

elab "sponge_drop_rej_sub" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let (pre', hEnt) ← dropRejSubInTree pre
    let mCont ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
      (Lean.mkApp4 (Lean.mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (Lean.mkAppN (Lean.mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mCont])
    Lean.Elab.Tactic.replaceMainGoal [mCont.mvarId!]

open Arm64 (PState leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp Reaches StackBelow regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (sampleNttConstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs sampleNttConstKeep
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge (sponge6ExitRegs sponge6ExitStack)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleUnpack (
  unpackInitRegs unpackInitStack step_unpack_init
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  sampleRefillRegs
  csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo
  clamp_eq256_of_bhs clamp_lt256_of_not_bhs clamp_eq256_of_bhi clamp_lt256_of_not_bhi
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (
  rejEncDecSubAtom codeAtomLoaded_rejE1_init rejEncDecRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (step_rej_chunks_ed)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (
  shake128FirstBlocks parseRej12Candidates
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv
  rejSlotClampedInv_init shake128FirstBlocks_length
)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x21cc .. +0x2580`) -/

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private theorem add_eq_hadd (a b : BitVec 64) : Add.add a b = a + b := rfl
private theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl
private theorem readReg64_gpr10 (r : MachineRegs) : r.readReg64 (.gpr 10#5) = r.x10 := rfl
private theorem readReg64_gpr11 (r : MachineRegs) : r.readReg64 (.gpr 11#5) = r.x11 := rfl
private theorem hx26_norm1 (sp : BitVec 64) : sp + BitVec.ofNat 64 14027 = (sp + 0x36c0#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private def rejInitHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x21cc 0x30
private def clampInitBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2500 0x80

private theorem cal_rej_hdr (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 256 rejInitHdrBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 256) (start := 0x21cc) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))
private theorem cal_clamp_init (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 257 clampInitBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 257) (start := 0x2500) (len := 0x80) rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

/-! ## 2. Shared `+0x2578` Tail Branch & Full `step_sample_init` (`+0x1be8 -> +0x026c ∨ +0x2580`) -/

/-- Shared 2-instruction tail (`+0x2578: cmp x9, #0xff; +0x257c: b.hi 0x026c`) used by both `ClampInit` and `ClampRefill`. -/
theorem step_clamp_c0_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {raw0 : Nat} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hraw0 : raw0 ≤ 271) (hx9 : rb.x9 = BitVec.ofNat 64 raw0)
    (hall256 : ∀ pst' : PState, clampSampled raw0 = 256 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post)
    (hlt256 : ∀ pst' : PState, clampSampled raw0 < 256 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
        (Encaps1LoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2578#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ Q) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, ⟨⟩⟩
  dsimp only at hx9 ⊢; subst hx9
  sponge_with_sub (cal_clamp_init pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2578#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id + 0x78#64 by
      change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) + 0x78#64; rw [BitVec.add_assoc]; rfl]
  sponge_focus_offs_ext sp []
  intro R_bg hR_bg
  ntt768_chunk_steps (latch := false) to 0x7c
  sym_branch hbr <;> try simp only [readReg64_gpr9] at hbr
  · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_bg
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id - 0x2294#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) - 0x2294#64 = _
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    grab_regs_own rbP
    refine Reaches.mono_pre (by subst rbP; sep_perm) (hall256 rbP.pstate (clamp_eq256_of_bhi hraw0 hbr))
  · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_bg
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id + 0x80#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
    grab_regs_own rbP
    refine Reaches.mono_pre (by subst rbP; sep_perm) (hlt256 rbP.pstate (clamp_lt256_of_not_bhi hraw0 hbr))

private theorem step_rej_chunks_ed_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {dq : Carbon.Dfrac} {slotPtr bufPtr : BitVec 64}
    (rem : Nat) {sampled : Nat} {hws : List (BitVec 16)} {buf : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx12 : rb.x12 = BitVec.ofNat 64 sampled) (hx13 : rb.x13 = slotPtr)
    (hx14 : rb.x14 = bufPtr + 11#64) (hx15 : rb.x15 = BitVec.ofNat 64 (rem + 1))
    (hs_le : sampled ≤ 271) (hrem : rem < 21) (hhws : hws.length = 272)
    (hbuf : 24 * (rem + 1) ≤ buf.length) (hbuf64 : buf.length ≤ 2 ^ 64)
    (hnext : ∀ (wbase' acc' x0' x1' x18' : BitVec 64) (pst' : PState),
      let res := rejChunksFoldPure buf (rem + 1) sampled hws
      Reaches onExit (pl.atomAddr rejEncDecSubAtom.id - 0x2c#64)
        (CodeAtomLoaded rejEncDecSubAtom pl ∗
          regsOwn (rejEncDecRegs rb (BitVec.ofNat 64 res.1) slotPtr
            ((bufPtr + BitVec.ofNat 64 (24 * (rem + 1))) + 11#64)
            0#64 wbase' acc' x0' x1' x18' pst') ∗
          ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE res.2) ∗ R) post) :
    Reaches onExit (pl.atomAddr rejEncDecSubAtom.id + 0x10#64)
      (CodeAtomLoaded rejEncDecSubAtom pl ∗ regsOwn rb ∗
        ptsTo bufPtr dq buf ∗ ptsTo slotPtr .full (packHalfwordsLE hws) ∗ R) post := by
  have hrb : rb = rejEncDecRegs rb (BitVec.ofNat 64 sampled) slotPtr (bufPtr + 11#64)
      (BitVec.ofNat 64 (rem + 1)) rb.x16 rb.x17 rb.x0 rb.x1 rb.x18 rb.pstate := by
    cases rb; simp_all [rejEncDecRegs]
  refine Reaches.mono_pre ?_
    (step_rej_chunks_ed (x16 := rb.x16) (x17 := rb.x17) (x0 := rb.x0) (x1 := rb.x1)
      (x18 := rb.x18) (pst := rb.pstate) rb rem hs_le hrem hhws hbuf hbuf64 hnext)
  conv => lhs; rw [hrb]
  exact Carbon.Entails.refl _

/-- Refill-loop (`+0x2580`) stack invariant with `B6` spill slots `0x480, 0x4a0, 0x670, 0x680` as `scratchSlot`. -/
@[expose] def sampleRefillStack2 (sp : BitVec 64)
    (sA sB sC : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.KeccakState) : SepProp :=
  ptsTo (sp + 0x3f0#64) .full (Arm64.leBytes128 (dualLane sA sB 20)) ∗ ptsTo (sp + 0x400#64) .full (Arm64.leBytes128 (dualLane sA sB 0)) ∗
  ptsTo (sp + 0x410#64) .full (Arm64.leBytes128 (dualLane sA sB 10)) ∗ ptsTo (sp + 0x420#64) .full (Arm64.leBytes128 (dualLane sA sB 5)) ∗
  ptsTo (sp + 0x430#64) .full (Arm64.leBytes128 (dualLane sA sB 16)) ∗ ptsTo (sp + 0x440#64) .full (Arm64.leBytes128 (dualLane sA sB 11)) ∗
  ptsTo (sp + 0x450#64) .full (Arm64.leBytes128 (dualLane sA sB 12)) ∗ ptsTo (sp + 0x460#64) .full (Arm64.leBytes128 (dualLane sA sB 17)) ∗
  ptsTo (sp + 0x470#64) .full (Arm64.leBytes128 (dualLane sA sB 6)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x480#64) ∗
  ptsTo (sp + 0x490#64) .full (Arm64.leBytes128 (dualLane sA sB 21)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x4a0#64) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x4e0#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x4f0#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x500#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x510#64) ∗
  ptsTo (sp + 0x520#64) .full (Arm64.leBytes128 (dualLane sC sC 20)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x530#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x540#64) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x550#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x560#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x570#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x580#64) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x590#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x5a0#64) ∗ ptsTo (sp + 0x5b0#64) .full (Arm64.leBytes128 (dualLane sC sC 0)) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x5c0#64) ∗ ptsTo (sp + 0x5d0#64) .full (Arm64.leBytes128 (dualLane sC sC 15)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x5e0#64) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x5f0#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x600#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x610#64) ∗
  ptsTo (sp + 0x620#64) .full (Arm64.leBytes128 (dualLane sC sC 10)) ∗ ptsTo (sp + 0x630#64) .full (Arm64.leBytes128 (dualLane sC sC 5)) ∗
  ptsTo (sp + 0x640#64) .full (Arm64.leBytes128 (dualLane sC sC 6)) ∗ ptsTo (sp + 0x650#64) .full (Arm64.leBytes128 (dualLane sC sC 7)) ∗
  ptsTo (sp + 0x660#64) .full (Arm64.leBytes128 (dualLane sC sC 2)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x670#64) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x680#64) ∗ ptsTo (sp + 0x690#64) .full (Arm64.leBytes128 (dualLane sA sB 1)) ∗
  ptsTo (sp + 0x6a0#64) .full (Arm64.leBytes128 (dualLane sA sB 13)) ∗ ptsTo (sp + 0x6b0#64) .full (Arm64.leBytes128 (dualLane sC sC 16)) ∗
  ptsTo (sp + 0x6c0#64) .full (Arm64.leBytes128 (dualLane sC sC 11)) ∗ ptsTo (sp + 0x6d0#64) .full (Arm64.leBytes128 (dualLane sC sC 12)) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x6f0#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x710#64) ∗ ptsTo (sp + 0x720#64) .full (Arm64.leBytes128 (dualLane sA sB 15)) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x730#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x740#64) ∗ ptsTo (sp + 0x750#64) .full (Arm64.leBytes128 (dualLane sC sC 17)) ∗
  ptsTo (sp + 0x760#64) .full (Arm64.leBytes128 (dualLane sA sB 7)) ∗ ptsTo (sp + 0x770#64) .full (Arm64.leBytes128 (dualLane sA sB 23)) ∗
  ptsTo (sp + 0x780#64) .full (Arm64.leBytes128 (dualLane sC sC 8)) ∗ ptsTo (sp + 0x790#64) .full (Arm64.leBytes128 (dualLane sA sB 18)) ∗
  ptsTo (sp + 0x7a0#64) .full (Arm64.leBytes128 (dualLane sA sB 8)) ∗ ptsTo (sp + 0x7b0#64) .full (Arm64.leBytes128 (dualLane sA sB 9)) ∗
  SampleNttLoopKeccakBase.scratchSlot (sp + 0x7c0#64) ∗ ptsTo (sp + 0x7d0#64) .full (Arm64.leBytes128 (dualLane sC sC 1)) ∗
  ptsTo (sp + 0x7e0#64) .full (Arm64.leBytes128 (dualLane sA sB 2)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x7f0#64) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x800#64) ∗
  ptsTo (sp + 0x810#64) .full (Arm64.leBytes128 (dualLane sC sC 14)) ∗ ptsTo (sp + 0x820#64) .full (Arm64.leBytes128 (dualLane sC sC 9)) ∗
  ptsTo (sp + 0x830#64) .full (Arm64.leBytes128 (dualLane sA sB 19)) ∗ ptsTo (sp + 0x840#64) .full (Arm64.leBytes128 (dualLane sA sB 22)) ∗
  ptsTo (sp + 0x850#64) .full (Arm64.leBytes128 (dualLane sA sB 3)) ∗ ptsTo (sp + 0x860#64) .full (Arm64.leBytes128 (dualLane sA sB 14)) ∗
  ptsTo (sp + 0x870#64) .full (Arm64.leBytes128 (dualLane sA sB 24)) ∗ SampleNttLoopKeccakBase.scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (Arm64.leBytes128 (dualLane sA sB 4)) ∗ ptsTo (sp + 0x8a0#64) .full (Arm64.leBytes128 (dualLane sC sC 23))

attribute [local irreducible] dualLane keccakF1600 sAbs in
/-- Steps `UnpackInit` (`+0x1be8 .. +0x21cc`), 3-col initial `rej_uniform` (`+0x21cc .. +0x2500`),
    and `ClampInit` (`+0x2500 .. +0x2580`), branching to `+0x026c` (`c0 = c1 = c2 = 256`) or
    `+0x2580` (`sampleRefillRegs` + `sampleRefillStack2` at `extra = 0`, `c0 < 256 ∨ c1 < 256 ∨ c2 < 256`). -/
theorem step_sample_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {capSub r : Nat} {seed : List (BitVec 8)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hr : r < 3)
    (hdone : ∀ (rbDone : MachineRegs) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = pl.atomAddr keccakRcAtom.id → rbDone.x20 = sp + 0x10d0#64 →
      rbDone.x21 = sp + 0x30c0#64 → rbDone.x22 = BitVec.ofNat 64 r →
      rbDone.x23 = sp + 0x9b8#64 → rbDone.x24 = 544#64 →
      rbDone.x25 = sp + 0x37c8#64 → rbDone.x26 = (sp + 0x36c0#64) + 11#64 →
      rbDone.x27 = 256#64 → rbDone.x28 = sp + 0x36c0#64 → rbDone.x29 = sp + 0x4240#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3)) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3)) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3)) 256 hws2 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x26c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbDone ∗ StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          ptsToUninit (sp + 0x1a0#64) 0xf30 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 256#64) ∗ Q) post)
    (hrefill : ∀ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
      let sA3 := keccakF1600 (keccakF1600 sA1)
      let sB3 := keccakF1600 (keccakF1600 sB1)
      let sC3 := keccakF1600 (keccakF1600 sC1)
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3)) c0 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3)) c1 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3)) c2 hws2 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA3 sB3 sC3) ∗
          StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
          sampleRefillStack2 sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
          ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
          ptsToUninit (sp + 0x8b0#64) 0x820 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗ Q) post) :
    let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        StackBelow sp capSub ∗ sampleNttConstKeep sp seed ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0x8b0#64) 0x5e8 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_unpack_init (sp := sp) (r := r) (seed := seed)
      (R_rem := StackBelow sp capSub ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q)
      rbEnd hsp hsp_bnd hr fun rbU => ?_)
  dsimp only [unpackInitRegs, unpackInitStack]
  keccak_open_scratches
  -- 3-column initial `rej_uniform` (`+0x21cc .. +0x2500`)
  sponge_focus_with_ctx sp [0x8b0, 0xaa8, 0xca0, 0x10d0, 0x12f0, 0x1510, 0x30c0, 0x30c8, 0x30d0]
  intro R_rej hR_rej
  -- Col 0 header (`+0x21cc -> +0x21e0 -> +0x220c`)
  sponge_with_sub (cal_rej_hdr pl)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id from rfl]
  sponge_focus_offs_ext sp [0x30c0]
  intro R_rh0 hR_rh0
  ntt768_chunk_steps to 0x2c
  sym_step
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  subst hR_rh0
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x40#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x40#64 =
        (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) + 0x10#64
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  have hcal_rej : Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)) :=
    (ctx_ser pl).trans (codeAtomLoaded_rejE1_init pl)
  sponge_with_sub hcal_rej
  grab_regs_own rbRej0
  refine reaches_of_entails
    (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64))
      (dq := .full) (slotPtr := sp + 0x10d0#64) (bufPtr := sp + 0x8b0#64)
      (sampled := 0) (hws := List.replicate 272 0#16)
      (buf := shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3)
      rbRej0 20 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
      (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl)
      (by decide) (by decide) (by simp)
      (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
      fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
  dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]
  repeat rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  have hraw0_inv : RejSlotRawInv
      (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3))
      (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16)).1
      (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
    have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
      (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 (by rw [shake128FirstBlocks_length])
    rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
    exact hst
  generalize hres0 : rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16) = res0 at hraw0_inv ⊢
  rcases res0 with ⟨raw0, hws0⟩
  dsimp only at hraw0_inv ⊢
  have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  -- Col 0 -> Col 1 (`+0x21d0 .. +0x220c`)
  sponge_with_sub (cal_rej_hdr pl)
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x4#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) - 0x2c#64 =
        (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x4#64
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
  sponge_focus_offs_ext sp [0x30c0, 0x30c8]
  intro R_rh1 hR_rh1
  ntt768_chunk_steps to 0x10
  sym_branch hbr_c1
  · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
  · try rw [← show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
      change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
    ntt768_chunk_steps to 0x2c
    try rw [show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
      change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
    sym_step
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_rh1
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x40#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x40#64 =
          (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) + 0x10#64
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
    grab_regs_own rbRej1
    refine reaches_of_entails
      (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64))
        (dq := .full) (slotPtr := sp + 0x12f0#64) (bufPtr := sp + 0xaa8#64)
        (sampled := 0) (hws := List.replicate 272 0#16)
        (buf := shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3)
        rbRej1 20 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
        (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl)
        (by decide) (by decide) (by simp)
        (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
        fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
    dsimp only [rejEncDecRegs, rbRej1]
    repeat rw [BitVec.add_assoc]
    have hraw1_inv : RejSlotRawInv
        (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3))
        (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16)).1
        (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
      have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
        (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 (by rw [shake128FirstBlocks_length])
      rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
      exact hst
    generalize hres1 : rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16) = res1 at hraw1_inv ⊢
    rcases res1 with ⟨raw1, hws1⟩
    dsimp only at hraw1_inv ⊢
    have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    -- Col 1 -> Col 2 (`+0x21d0 .. +0x220c`)
    sponge_with_sub (cal_rej_hdr pl)
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x4#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) - 0x2c#64 =
          (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x4#64
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
    sponge_focus_offs_ext sp [0x30c8, 0x30d0]
    intro R_rh2 hR_rh2
    try rw [← show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
      change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
    ntt768_chunk_steps to 0x10
    try rw [show (sp + 0x30c0#64) + (1#64 <<< 3) = sp + 0x30c8#64 by
      change (sp + 0x30c0#64) + 8#64 = sp + 0x30c8#64; rw [BitVec.add_assoc]; rfl]
    sym_branch hbr_c2
    · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
    · try rw [← show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
        change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
      ntt768_chunk_steps to 0x2c
      try rw [show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
        change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
      sym_step
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      subst hR_rh2
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x40#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x40#64 =
            (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) + 0x10#64
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      grab_regs_own rbRej2
      refine reaches_of_entails
        (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64))
          (dq := .full) (slotPtr := sp + 0x1510#64) (bufPtr := sp + 0xca0#64)
          (sampled := 0) (hws := List.replicate 272 0#16)
          (buf := shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3)
          rbRej2 20 (by dsimp only [rbRej2]) (by dsimp only [rbRej2])
          (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl)
          (by decide) (by decide) (by simp)
          (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
          fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej2]
      repeat rw [BitVec.add_assoc]
      have hraw2_inv : RejSlotRawInv
          (parseRej12Candidates (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3))
          (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16)).1
          (rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
        have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
          (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 (by rw [shake128FirstBlocks_length])
        rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
        exact hst
      generalize hres2 : rejChunksFoldPure (shake128FirstBlocks (seed ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16) = res2 at hraw2_inv ⊢
      rcases res2 with ⟨raw2, hws2⟩
      dsimp only at hraw2_inv ⊢
      have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      -- Col 2 exit (`+0x21d0 -> +0x2500`)
      sponge_with_sub (cal_rej_hdr pl)
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x4#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21fc#64) - 0x2c#64 =
            (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x4#64
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
      sponge_focus_offs_ext sp [0x30d0]
      intro R_rh3 hR_rh3
      try rw [← show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
        change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
      ntt768_chunk_steps to 0x10
      try rw [show (sp + 0x30c0#64) + (2#64 <<< 3) = sp + 0x30d0#64 by
        change (sp + 0x30c0#64) + 16#64 = sp + 0x30d0#64; rw [BitVec.add_assoc]; rfl]
      sym_branch hbr_c3
      · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
        subst hR_rh3
        sponge_drop_rej_sub
        subst hR_rej
        rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64)).atomAddr (subAtom 256 rejInitHdrBytes).id + 0x334#64 =
          pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64 by
            change (pl.atomAddr encapsulate1SerializedAtom.id + 0x21cc#64) + 0x334#64 = _; rw [BitVec.add_assoc]; rfl]
        sponge_norm_uninit_lits; sponge_free_range sp 0x8b0 0x10d0
        have hcl0 := RejSlotRawInv.clamp hraw0_inv
        have hcl1 := RejSlotRawInv.clamp hraw1_inv
        have hcl2 := RejSlotRawInv.clamp hraw2_inv
        -- Step `ClampInit` (`+0x2500 .. +0x2580`)
        sponge_with_sub (cal_clamp_init pl)
        rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64 =
          (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id from rfl]
        sponge_focus_offs_ext sp [0x480, 0x490, 0x4a0, 0x770, 0x7c0, 0x840, 0x870, 0x30c0, 0x30c8, 0x30d0]
        intro R_cl hR_cl
        ntt768_chunk_steps (latch := false) to 0x18
        ntt768_chunk_steps (latch := false) to 0x30
        repeat rw [readReg64_gpr9]; repeat rw [readReg64_gpr10]
        rw [csel_clampSampled hraw0_le, csel_clampSampled hraw1_le]
        ntt768_chunk_steps (latch := false) to 0x38
        repeat rw [readReg64_gpr11]
        rw [csel_clampSampled hraw2_le]
        ntt768_chunk_steps (latch := false) to 0x44
        sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
        · -- `raw2 < 256` -> `+0x2564 .. +0x2574 -> +0x2580`
          ntt768_chunk_steps (latch := false) to 0x80
          refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
          subst hR_cl
          rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id + 0x80#64 =
            pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 by
              change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
          have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
          rw [hx26_norm1 sp]
          sponge_match_exit sp sampleRefillStack2 (fun rbE =>
            Encaps1LoadedCtx pl ∗
              regsOwn (sampleRefillRegs rbE pl sp r
                (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                (keccakF1600 (keccakF1600 (sAbs seed r 2)))) ∗
              StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
              sampleRefillStack2 sp
                (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                (keccakF1600 (keccakF1600 (sAbs seed r 2))) ∗
              ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
              ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
              ptsToUninit (sp + 0x8b0#64) 0x820 ∗
              ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
              ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
              ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
              ptsToUninit (sp + 0x1730#64) 0x360 ∗
              ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
              ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
              ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ Q)
          exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
        · -- `raw2 ≥ 256` -> `+0x2548 .. +0x255c`
          have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
          ntt768_chunk_steps (latch := false) to 0x5c
          sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
          · -- `raw1 ≥ 256` -> `+0x2578`
            have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
            refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_cl
            rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id + 0x78#64 =
              pl.atomAddr encapsulate1SerializedAtom.id + 0x2578#64 by
                change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) + 0x78#64 = _; rw [BitVec.add_assoc]; rfl]
            sponge_focus_with_ctx sp []
            intro R_tl hR_tl
            rw [hx26_norm1 sp]
            grab_regs_own rbTail
            refine reaches_of_entails
              (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl
                (fun pst' hc0_eq => ?_)
                (fun pst' hc0_lt => ?_)) (by sponge_perm)
            · subst hR_tl
              rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
              have hhws0 : hws0.length = 272 := hcl0.1.1
              have hhws1 : hws1.length = 272 := hcl1.1.1
              have hhws2 : hws2.length = 272 := hcl2.1.1
              sponge_norm_uninit_lits; sponge_free_range sp 0x1a0 0x10d0
              refine Reaches.mono_pre (by sponge_perm)
                (hdone { rbTail with pstate := pst' } hws0 hws1 hws2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
            · subst hR_tl
              dsimp only [rbTail]
              sponge_match_exit sp sampleRefillStack2 (fun rbE =>
                Encaps1LoadedCtx pl ∗
                  regsOwn (sampleRefillRegs rbE pl sp r
                    (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                    (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                    (keccakF1600 (keccakF1600 (sAbs seed r 2)))) ∗
                  StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
                  sampleRefillStack2 sp
                    (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                    (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                    (keccakF1600 (keccakF1600 (sAbs seed r 2))) ∗
                  ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
                  ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
                  ptsToUninit (sp + 0x8b0#64) 0x820 ∗
                  ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
                  ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
                  ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
                  ptsToUninit (sp + 0x1730#64) 0x360 ∗
                  ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                  ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                  ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ Q)
              exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inl hc0_lt) hcl0 hcl1 hcl2
          · -- `raw1 < 256` -> `+0x2560: b 0x2580`
            have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
            ntt768_chunk_steps (latch := false) to 0x80
            refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_cl
            rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64)).atomAddr (subAtom 257 clampInitBytes).id + 0x80#64 =
              pl.atomAddr encapsulate1SerializedAtom.id + 0x2580#64 by
                change (pl.atomAddr encapsulate1SerializedAtom.id + 0x2500#64) + 0x80#64 = _; rw [BitVec.add_assoc]; rfl]
            rw [hx26_norm1 sp]
            sponge_match_exit sp sampleRefillStack2 (fun rbE =>
              Encaps1LoadedCtx pl ∗
                regsOwn (sampleRefillRegs rbE pl sp r
                  (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                  (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                  (keccakF1600 (keccakF1600 (sAbs seed r 2)))) ∗
                StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗
                sampleRefillStack2 sp
                  (keccakF1600 (keccakF1600 (sAbs seed r 0)))
                  (keccakF1600 (keccakF1600 (sAbs seed r 1)))
                  (keccakF1600 (keccakF1600 (sAbs seed r 2))) ∗
                ptsToUninit (sp + 0x1a0#64) 0x250 ∗ ptsToUninit (sp + 0x4b0#64) 0x30 ∗
                ptsToUninit (sp + 0x6e0#64) 0x10 ∗ ptsToUninit (sp + 0x700#64) 0x10 ∗
                ptsToUninit (sp + 0x8b0#64) 0x820 ∗
                ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE hws0) ∗
                ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE hws1) ∗
                ptsTo (sp + 0x1510#64) .full (packHalfwordsLE hws2) ∗
                ptsToUninit (sp + 0x1730#64) 0x360 ∗
                ptsTo (sp + 0x30c0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                ptsTo (sp + 0x30c8#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                ptsTo (sp + 0x30d0#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗ Q)
            exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
      · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleInit
