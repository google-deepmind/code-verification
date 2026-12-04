/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples -- proof-setup: allow-public-import
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec

/-!
# `Decaps768` `SampleNTT` Initial 3-Column `rej_uniform` & Clamping (`Decaps768SampleNttInit`)

Proves `step_sample_init` (`+0x59e8 -> +0x4060 ∨ +0x6380`), chaining `step_unpack_init`,
the 3-column initial `rej_uniform` pass (`+0x5fe4 .. +0x6318`), and the clamping bifurcation
(`+0x6318 .. +0x6380`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit

section InitHelpersMeta
open Lean Meta Elab Tactic
open Carbon.ObjLink (CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (Decaps768LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta (
  collectAtomsI mkSepChainI proveDirectPermI parseSpAddOffExt?
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (rejEncDecSubAtom)

meta partial def normUninitSpine (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    return mkApp2 (mkConst ``Carbon.sepConj)
      (← normUninitSpine (ec.getArg! 0)) (← normUninitSpine (ec.getArg! 1))
  else if ec.isAppOfArity ``Carbon.ptsToUninit 2 then
    let bvE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (ec.getArg! 1)
    if let some bv ← Carbon.SymExecImpl.evalClosedBitVecNat? 64 bvE then
      return mkApp2 (mkConst ``Carbon.ptsToUninit) (ec.getArg! 0) (mkRawNatLit bv.toNat)
  return e

elab "sponge_norm_uninit_lits" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let pre' ← normUninitSpine (tgt.getArg! 2)
    let tgt' := mkApp4 (mkConst ``Carbon.Reaches) (tgt.getArg! 0) (tgt.getArg! 1) pre' (tgt.getArg! 3)
    replaceMainGoal [← g.replaceTargetDefEq tgt']

elab "sponge_perm" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← proveDirectPermI (tgt.getArg! 0) (tgt.getArg! 1))
    replaceMainGoal []

meta def isRejSubLoaded (e : Expr) : Bool :=
  let ec := e.cleanupAnnotations
  ec.isAppOfArity ``CodeAtomLoaded 2 && (ec.getArg! 0).cleanupAnnotations.isConstOf ``rejEncDecSubAtom

meta partial def dropRejSubInTree (e : Expr) : MetaM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``Carbon.sepConj 2 then
    let l := ec.getArg! 0; let r := ec.getArg! 1
    let (l', hl) ← dropRejSubInTree l; let (r', hr) ← dropRejSubInTree r
    let mid := mkApp2 (mkConst ``Carbon.sepConj) l' r'
    let hMono := mkAppN (mkConst ``Carbon.sepConj_mono) #[l, l', r, r', hl, hr]
    if isRejSubLoaded l' then
      return (r', mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, r', hMono, mkApp2 (mkConst ``Carbon.sepConj_elim_right) l' r'])
    if isRejSubLoaded r' then
      return (l', mkAppN (mkConst ``Carbon.Entails.trans) #[e, mid, l', hMono, mkApp2 (mkConst ``Carbon.sepConj_elim_left) l' r'])
    return (mid, hMono)
  return (e, mkApp (mkConst ``Carbon.Entails.refl) e)

elab "sponge_drop_rej_sub" : tactic => withMainContext do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let pre := tgt.getArg! 2; let post := tgt.getArg! 3
    let (pre', hEnt) ← dropRejSubInTree pre
    let mCont ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Carbon.Reaches) onExit pc pre' post)
    g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre) #[onExit, pc, pre, pre', post, hEnt, mCont])
    replaceMainGoal [mCont.mvarId!]

elab "decaps_focus_with_ctx" ppSpace spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic =>
  withMainContext do
    let g ← getMainGoal
    g.withContext do
      let sp ← elabTerm spStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let keepOffs : Array Nat := offsStx.getElems.map (·.getNat)
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1; let preActual := tgt.getArg! 2; let post := tgt.getArg! 3
      let mut keepAtoms : Array Expr := #[]; let mut frameAtoms : Array Expr := #[]
      for a in collectAtomsI preActual do
        let ac := a.cleanupAnnotations
        let keep ←
          if ac.isAppOfArity ``Decaps768LoadedCtx 1 || ac.isAppOfArity ``CodeAtomLoaded 2 || ac.isAppOfArity ``Carbon.regsOwn 1 then pure true
          else if ac.isAppOfArity ``Carbon.ptsTo 3 || ac.isAppOfArity ``Carbon.ptsToUninit 2 then
            match ← parseSpAddOffExt? sp (ac.getArg! 0) with
            | some offN => pure (keepOffs.contains offN)
            | none => pure true
          else pure false
        if keep then keepAtoms := keepAtoms.push a else frameAtoms := frameAtoms.push a
      let rChain := mkSepChainI frameAtoms; let targetPre := mkSepChainI (keepAtoms.push rChain)
      let hPerm ← proveDirectPermI preActual targetPre
      let subTy ← withLocalDeclD `R_bg (mkConst ``Carbon.SepProp) fun rVar => do
        withLocalDeclD `hR_bg (← mkEq rVar rChain) fun hEqVar =>
          mkForallFVars #[rVar, hEqVar] (mkApp4 (mkConst ``Carbon.Reaches) onExit pc (mkSepChainI (keepAtoms.push rVar)) post)
      let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
      g.assign (mkAppN (mkConst ``Carbon.Reaches.mono_pre)
        #[onExit, pc, preActual, targetPre, post, hPerm, mkApp2 mSub rChain (← mkEqRefl rChain)])
      replaceMainGoal [mSub.mvarId!]
end InitHelpersMeta

open Arm64 (PState leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768LoadedCtx decapsulateNeonAtom_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (
  decapsSampleConstKeep decapsSampleConstSlots sponge6ExitRegs sponge6ExitStack
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttUnpack (
  unpackInitRegs unpackInitStack sampleRefillRegs sampleRefillStack step_unpack_init
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (sAbs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleDefs (
  csel_clampSampled clamp_lt256_of_blo clamp_eq256_of_not_blo
  clamp_eq256_of_bhs clamp_lt256_of_not_bhs clamp_eq256_of_bhi clamp_lt256_of_not_bhi
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (step_rej_chunks_ed)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDecTriples (
  rejEncDecSubAtom codeAtomLoaded_rejDec_init rejEncDecRegs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE rejChunksFoldPure clampSampled RejSlotRawInv RejSlotClampedInv
  rejSlotClampedInv_init shake128FirstBlocks_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (keccakF1600)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (shake128FirstBlocks parseRej12Candidates)

/-! ## 1. Relocation-Free Sub-Atoms (`+0x5fe4 .. +0x6380`) & Shared Helpers -/

theorem add_eq_hadd (a b : BitVec 64) : Add.add a b = a + b := rfl
theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl
theorem readReg64_gpr10 (r : MachineRegs) : r.readReg64 (.gpr 10#5) = r.x10 := rfl
theorem readReg64_gpr11 (r : MachineRegs) : r.readReg64 (.gpr 11#5) = r.x11 := rfl
theorem hx23_norm1 (sp : BitVec 64) : sp + BitVec.ofNat 64 20843 = (sp + 0x5160#64) + 11#64 := by
  rw [BitVec.add_assoc]; rfl

theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

private def rejInitHdrBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x5fe4 0x30
private def clampInitBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6318 0x68

private theorem cal_rej_hdr (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 356 rejInitHdrBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 356) (start := 0x5fe4) (len := 0x30) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
private theorem cal_clamp_init (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 357 clampInitBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 357) (start := 0x6318) (len := 0x68) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

/-! ## 2. Shared `+0x6378` Tail Branch & Full `step_sample_init` (`+0x59e8 -> +0x4060 ∨ +0x6380`) -/

/-- Shared 2-instruction tail (`+0x6378: cmp x9, #0xff; +0x637c: b.hi +0x4060`) used by `ClampInit` and `ClampRefill`. -/
theorem step_clamp_c0_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {raw0 : Nat} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hraw0 : raw0 ≤ 271) (hx9 : rb.x9 = BitVec.ofNat 64 raw0)
    (hall256 : ∀ pst' : PState, clampSampled raw0 = 256 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
        (Decaps768LoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post)
    (hlt256 : ∀ pst' : PState, clampSampled raw0 < 256 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
        (Decaps768LoadedCtx pl ∗ regsOwn { rb with pstate := pst' } ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6378#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ Q) post := by
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, ⟨⟩⟩
  dsimp only at hx9 ⊢; subst hx9
  decaps_with_sub (cal_clamp_init pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6378#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id + 0x60#64 by
      change _ = (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) + 0x60#64; rw [BitVec.add_assoc]; rfl]
  sponge_focus_offs_ext sp []
  intro R_bg hR_bg
  ntt768_chunk_steps (latch := false) to 0x64
  sym_branch hbr <;> try simp only [readReg64_gpr9] at hbr
  · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_bg
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id - 0x22b8#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x4060#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) - 0x22b8#64 = _
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    grab_regs_own rbP
    refine Reaches.mono_pre (by subst rbP; sep_perm) (hall256 rbP.pstate (clamp_eq256_of_bhi hraw0 hbr))
  · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_bg
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id + 0x68#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) + 0x68#64 = _; rw [BitVec.add_assoc]; rfl]
    grab_regs_own rbP
    refine Reaches.mono_pre (by subst rbP; sep_perm) (hlt256 rbP.pstate (clamp_lt256_of_not_bhi hraw0 hbr))

theorem step_rej_chunks_ed_aligned {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

attribute [local irreducible] dualLane keccakF1600 sAbs in
/-- Steps `UnpackInit` (`+0x59e8 .. +0x5fe4`), 3-col initial `rej_uniform` (`+0x5fe4 .. +0x6318`),
    and `ClampInit` (`+0x6318 .. +0x6380`), branching to `+0x4060` (`c0 = c1 = c2 = 256`) or
    `+0x6380` (`sampleRefillRegs` + `sampleRefillStack` at `extra = 0`, `c0 < 256 ∨ c1 < 256 ∨ c2 < 256`). -/
theorem step_sample_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbEnd : MachineRegs) {sp : BitVec 64} {r : Nat} {rho : List (BitVec 8)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64) (hr : r < 3)
    (hdone : ∀ (rbDone : MachineRegs) (hws0 hws1 hws2 : List (BitVec 16)),
      rbDone.sp = sp → rbDone.x8 = BitVec.ofNat 64 (r + 1) →
      rbDone.x19 = 544#64 → rbDone.x20 = BitVec.ofNat 64 r →
      rbDone.x21 = pl.atomAddr keccakRcAtom.id → rbDone.x22 = pl.atomAddr zetasAtom.id →
      rbDone.x23 = (sp + 0x5160#64) + 11#64 → rbDone.x24 = sp + 0x16b0#64 →
      rbDone.x25 = sp + 0x5268#64 → rbDone.x26 = 256#64 →
      rbDone.x27 = sp + 0x4b60#64 → rbDone.x28 = sp + 0x5160#64 → rbDone.x29 = sp + 0x6500#64 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) 256 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) 256 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) 256 hws2 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
          ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post)
    (hrefill : ∀ (rbRef : MachineRegs) (c0 c1 c2 : Nat) (hws0 hws1 hws2 : List (BitVec 16)),
      let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
      let sA3 := keccakF1600 (keccakF1600 sA1)
      let sB3 := keccakF1600 (keccakF1600 sB1)
      let sC3 := keccakF1600 (keccakF1600 sC1)
      (c0 < 256 ∨ c1 < 256 ∨ c2 < 256) →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)) c0 hws0 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)) c1 hws1 →
      RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)) c2 hws2 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x6380#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (sampleRefillRegs rbRef pl sp r sA3 sB3 sC3) ∗
          decapsSampleConstSlots sp rho ∗ sampleRefillStack sp sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x260#64) 0x250 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
          ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
          ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
          ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
          ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
          ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 c1)) ∗
          ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 c2)) ∗
          ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post) :
    let sA1 := sAbs rho r 0; let sB1 := sAbs rho r 1; let sC1 := sAbs rho r 2
    let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
    let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        decapsSampleConstKeep sp rho ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗
        ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_unpack_init (sp := sp) (r := r) (rho := rho)
      (R_rem := ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x4b60#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x4b70#64) .full (leBytes64 0#64) ∗ Q)
      rbEnd hsp hsp_bnd hr fun rbU => ?_)
  dsimp only [unpackInitRegs, unpackInitStack]
  keccak_open_scratches
  -- 3-column initial `rej_uniform` (`+0x5fe4 .. +0x6318`)
  decaps_focus_with_ctx sp [0x16b0, 0x18d0, 0x1af0, 0x4b60, 0x4b68, 0x4b70, 0x5800, 0x59f8, 0x5bf0]
  intro R_rej hR_rej
  -- Col 0 header (`+0x5fe4 -> +0x5ff8 -> +0x6024`)
  decaps_with_sub (cal_rej_hdr pl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id from rfl]
  sponge_focus_offs_ext sp [0x4b60]
  intro R_rh0 hR_rh0
  ntt768_chunk_steps to 0x2c
  sym_step
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  subst hR_rh0
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x40#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x40#64 =
        (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) + 0x10#64
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  have hcal_rej : Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded rejEncDecSubAtom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)) :=
    (decapsCtx_neonCode pl).trans (codeAtomLoaded_rejDec_init pl)
  decaps_with_sub hcal_rej
  grab_regs_own rbRej0
  refine reaches_of_entails
    (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64))
      (dq := .full) (slotPtr := sp + 0x16b0#64) (bufPtr := sp + 0x5800#64)
      (sampled := 0) (hws := List.replicate 272 0#16)
      (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3)
      rbRej0 20 (by dsimp only [rbRej0]) (by dsimp only [rbRej0])
      (by dsimp only [rbRej0]; bv_omega) (by dsimp only [rbRej0]; rfl)
      (by decide) (by decide) (by simp)
      (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
      fun wb0 ac0 t00 t01 t02 pst0 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
  dsimp only [rejEncDecRegs, rbRej0]; repeat rw [add_eq_hadd]
  repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
  have hraw0_inv : RejSlotRawInv
      (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3))
      (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16)).1
      (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
    have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
      (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 (by rw [shake128FirstBlocks_length])
    rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
    exact hst
  generalize hres0 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) 3) 21 0 (List.replicate 272 0#16) = res0 at hraw0_inv ⊢
  rcases res0 with ⟨raw0, hws0⟩
  dsimp only at hraw0_inv ⊢
  have hraw0_le : raw0 ≤ 271 := by rcases hraw0_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
  -- Col 0 -> Col 1 (`+0x5fe8 .. +0x6024`)
  decaps_with_sub (cal_rej_hdr pl)
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
    (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x4#64 by
      change (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) - 0x2c#64 =
        (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x4#64
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
  sponge_focus_offs_ext sp [0x4b60, 0x4b68]
  intro R_rh1 hR_rh1
  ntt768_chunk_steps to 0x10
  sym_branch hbr_c1
  · exfalso; change (1#64 == 3#64) = true at hbr_c1; exact absurd hbr_c1 (by decide)
  · try rw [← show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
      change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
    ntt768_chunk_steps to 0x2c
    try rw [show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
      change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
    sym_step
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    subst hR_rh1
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x40#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x40#64 =
          (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) + 0x10#64
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
    grab_regs_own rbRej1
    refine reaches_of_entails
      (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64))
        (dq := .full) (slotPtr := sp + 0x18d0#64) (bufPtr := sp + 0x59f8#64)
        (sampled := 0) (hws := List.replicate 272 0#16)
        (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3)
        rbRej1 20 (by dsimp only [rbRej1]) (by dsimp only [rbRej1])
        (by dsimp only [rbRej1]; bv_omega) (by dsimp only [rbRej1]; rfl)
        (by decide) (by decide) (by simp)
        (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
        fun wb1 ac1 t10 t11 t12 pst1 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
    dsimp only [rejEncDecRegs, rbRej1]
    repeat rw [BitVec.add_assoc]
    have hraw1_inv : RejSlotRawInv
        (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3))
        (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16)).1
        (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
      have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
        (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 (by rw [shake128FirstBlocks_length])
      rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
      exact hst
    generalize hres1 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) 3) 21 0 (List.replicate 272 0#16) = res1 at hraw1_inv ⊢
    rcases res1 with ⟨raw1, hws1⟩
    dsimp only at hraw1_inv ⊢
    have hraw1_le : raw1 ≤ 271 := by rcases hraw1_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    -- Col 1 -> Col 2 (`+0x5fe8 .. +0x6024`)
    decaps_with_sub (cal_rej_hdr pl)
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x4#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) - 0x2c#64 =
          (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x4#64
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
    sponge_focus_offs_ext sp [0x4b68, 0x4b70]
    intro R_rh2 hR_rh2
    try rw [← show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
      change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
    ntt768_chunk_steps to 0x10
    try rw [show (sp + 0x4b60#64) + (1#64 <<< 3) = sp + 0x4b68#64 by
      change (sp + 0x4b60#64) + 8#64 = sp + 0x4b68#64; rw [BitVec.add_assoc]; rfl]
    sym_branch hbr_c2
    · exfalso; change (2#64 == 3#64) = true at hbr_c2; exact absurd hbr_c2 (by decide)
    · try rw [← show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
        change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
      ntt768_chunk_steps to 0x2c
      try rw [show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
        change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
      sym_step
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      subst hR_rh2
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x40#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id + 0x10#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x40#64 =
            (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) + 0x10#64
          rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
      repeat rw [add_eq_hadd]; repeat rw [BitVec.add_assoc]; try dsimp only [BitVec.reduceAdd]
      grab_regs_own rbRej2
      refine reaches_of_entails
        (step_rej_chunks_ed_aligned (pl := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64))
          (dq := .full) (slotPtr := sp + 0x1af0#64) (bufPtr := sp + 0x5bf0#64)
          (sampled := 0) (hws := List.replicate 272 0#16)
          (buf := shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3)
          rbRej2 20 (by dsimp only [rbRej2]) (by dsimp only [rbRej2])
          (by dsimp only [rbRej2]; bv_omega) (by dsimp only [rbRej2]; rfl)
          (by decide) (by decide) (by simp)
          (by rw [shake128FirstBlocks_length]) (by rw [shake128FirstBlocks_length]; decide)
          fun wb2 ac2 t20 t21 t22 pst2 => ?_) (by sep_cancel; exact Carbon.Entails.refl _)
      dsimp only [rejEncDecRegs, rbRej2]
      repeat rw [BitVec.add_assoc]
      have hraw2_inv : RejSlotRawInv
          (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3))
          (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16)).1
          (rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16)).2 := by
        have hst := RejSlotRawInv.step_chunks rejSlotClampedInv_init.1
          (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 (by rw [shake128FirstBlocks_length])
        rw [List.nil_append, List.take_of_length_le (by rw [shake128FirstBlocks_length])] at hst
        exact hst
      generalize hres2 : rejChunksFoldPure (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) 3) 21 0 (List.replicate 272 0#16) = res2 at hraw2_inv ⊢
      rcases res2 with ⟨raw2, hws2⟩
      dsimp only at hraw2_inv ⊢
      have hraw2_le : raw2 ≤ 271 := by rcases hraw2_inv.2.1 with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
      -- Col 2 exit (`+0x5fe8 -> +0x6318`)
      decaps_with_sub (cal_rej_hdr pl)
      rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64)).atomAddr rejEncDecSubAtom.id - 0x2c#64 =
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x4#64 by
          change (pl.atomAddr decapsulateNeonAtom.id + 0x6014#64) - 0x2c#64 =
            (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x4#64
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
      sponge_focus_offs_ext sp [0x4b70]
      intro R_rh3 hR_rh3
      try rw [← show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
        change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
      ntt768_chunk_steps to 0x10
      try rw [show (sp + 0x4b60#64) + (2#64 <<< 3) = sp + 0x4b70#64 by
        change (sp + 0x4b60#64) + 16#64 = sp + 0x4b70#64; rw [BitVec.add_assoc]; rfl]
      sym_branch hbr_c3
      · refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
        subst hR_rh3
        sponge_drop_rej_sub
        subst hR_rej
        rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64)).atomAddr (subAtom 356 rejInitHdrBytes).id + 0x334#64 =
          pl.atomAddr decapsulateNeonAtom.id + 0x6318#64 by
            change (pl.atomAddr decapsulateNeonAtom.id + 0x5fe4#64) + 0x334#64 = _; rw [BitVec.add_assoc]; rfl]
        sponge_norm_uninit_lits; sponge_free_range sp 0x5800 0x5de8
        have hcl0 := RejSlotRawInv.clamp hraw0_inv
        have hcl1 := RejSlotRawInv.clamp hraw1_inv
        have hcl2 := RejSlotRawInv.clamp hraw2_inv
        -- Step `ClampInit` (`+0x6318 .. +0x6380`)
        decaps_with_sub (cal_clamp_init pl)
        rw [show pl.atomAddr decapsulateNeonAtom.id + 0x6318#64 =
          (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id from rfl]
        sponge_focus_offs_ext sp [0x580, 0x7e0, 0x8f0, 0x900, 0x910, 0x4b60, 0x4b68, 0x4b70]
        intro R_cl hR_cl
        ntt768_chunk_steps (latch := false) to 0x24
        repeat rw [readReg64_gpr9]; rw [csel_clampSampled hraw0_le]
        ntt768_chunk_steps (latch := false) to 0x2c
        repeat rw [readReg64_gpr10]; rw [csel_clampSampled hraw1_le]
        ntt768_chunk_steps (latch := false) to 0x38
        repeat rw [readReg64_gpr11]; rw [csel_clampSampled hraw2_le]
        ntt768_chunk_steps (latch := false) to 0x44
        sym_branch hbr_cl2 <;> repeat rw [readReg64_gpr11] at hbr_cl2
        · -- `raw2 < 256` -> `+0x6370 .. +0x6374 -> +0x6380`
          ntt768_chunk_steps (latch := false) to 0x68
          refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
          subst hR_cl
          rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id + 0x68#64 =
            pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 by
              change (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) + 0x68#64 = _; rw [BitVec.add_assoc]; rfl]
          have hc2_lt := clamp_lt256_of_blo hraw2_le hbr_cl2
          rw [hx23_norm1 sp]
          sponge_match_exit sp sampleRefillStack (fun rbE =>
            Decaps768LoadedCtx pl ∗
              regsOwn (sampleRefillRegs rbE pl sp r
                (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                (keccakF1600 (keccakF1600 (sAbs rho r 2)))) ∗
              decapsSampleConstSlots sp rho ∗
              sampleRefillStack sp
                (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                (keccakF1600 (keccakF1600 (sAbs rho r 2))) ∗
              ptsToUninit (sp + 0x260#64) 0x250 ∗
              ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
              ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
              ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
              ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
              ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
              ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
              ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
              ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
          exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inr hc2_lt)) hcl0 hcl1 hcl2
        · -- `raw2 ≥ 256` -> `+0x6360 .. +0x6368`
          have hc2_eq := clamp_eq256_of_not_blo hraw2_le hbr_cl2
          ntt768_chunk_steps (latch := false) to 0x50
          sym_branch hbr_cl1 <;> repeat rw [readReg64_gpr10] at hbr_cl1
          · -- `raw1 ≥ 256` -> `+0x6378`
            have hc1_eq := clamp_eq256_of_bhs hraw1_le hbr_cl1
            refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_cl
            rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id + 0x60#64 =
              pl.atomAddr decapsulateNeonAtom.id + 0x6378#64 by
                change (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) + 0x60#64 = _; rw [BitVec.add_assoc]; rfl]
            decaps_focus_with_ctx sp []
            intro R_tl hR_tl
            rw [hx23_norm1 sp]
            grab_regs_own rbTail
            refine reaches_of_entails
              (step_clamp_c0_tail (Q := R_tl) rbTail hraw0_le rfl
                (fun pst' hc0_eq => ?_)
                (fun pst' hc0_lt => ?_)) (by sponge_perm)
            · subst hR_tl
              rw [hc0_eq] at hcl0 ⊢; rw [hc1_eq] at hcl1 ⊢; rw [hc2_eq] at hcl2 ⊢
              sponge_norm_uninit_lits; sponge_free_range sp 0x260 0x950
              refine Reaches.mono_pre (by sponge_perm)
                (hdone { rbTail with pstate := pst' } hws0 hws1 hws2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcl0 hcl1 hcl2)
            · subst hR_tl
              dsimp +zetaDelta only []
              sponge_match_exit sp sampleRefillStack (fun rbE =>
                Decaps768LoadedCtx pl ∗
                  regsOwn (sampleRefillRegs rbE pl sp r
                    (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                    (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                    (keccakF1600 (keccakF1600 (sAbs rho r 2)))) ∗
                  decapsSampleConstSlots sp rho ∗
                  sampleRefillStack sp
                    (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                    (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                    (keccakF1600 (keccakF1600 (sAbs rho r 2))) ∗
                  ptsToUninit (sp + 0x260#64) 0x250 ∗
                  ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
                  ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
                  ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
                  ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
                  ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                  ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                  ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                  ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
              exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inl hc0_lt) hcl0 hcl1 hcl2
          · -- `raw1 < 256` -> `+0x636c: b +0x6380`
            have hc1_lt := clamp_lt256_of_not_bhs hraw1_le hbr_cl1
            ntt768_chunk_steps (latch := false) to 0x68
            refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
            subst hR_cl
            rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64)).atomAddr (subAtom 357 clampInitBytes).id + 0x68#64 =
              pl.atomAddr decapsulateNeonAtom.id + 0x6380#64 by
                change (pl.atomAddr decapsulateNeonAtom.id + 0x6318#64) + 0x68#64 = _; rw [BitVec.add_assoc]; rfl]
            rw [hx23_norm1 sp]
            sponge_match_exit sp sampleRefillStack (fun rbE =>
              Decaps768LoadedCtx pl ∗
                regsOwn (sampleRefillRegs rbE pl sp r
                  (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                  (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                  (keccakF1600 (keccakF1600 (sAbs rho r 2)))) ∗
                decapsSampleConstSlots sp rho ∗
                sampleRefillStack sp
                  (keccakF1600 (keccakF1600 (sAbs rho r 0)))
                  (keccakF1600 (keccakF1600 (sAbs rho r 1)))
                  (keccakF1600 (keccakF1600 (sAbs rho r 2))) ∗
                ptsToUninit (sp + 0x260#64) 0x250 ∗
                ptsToUninit (sp + 0x770#64) 0x10 ∗ ptsToUninit (sp + 0x790#64) 0x10 ∗ ptsToUninit (sp + 0x7b0#64) 0x10 ∗
                ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
                ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
                ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
                ptsTo (sp + 0x4b60#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw0))) ∗
                ptsTo (sp + 0x4b68#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw1))) ∗
                ptsTo (sp + 0x4b70#64) .full (leBytes64 (BitVec.ofNat 64 (clampSampled raw2))) ∗
                ptsToUninit (sp + 0x5800#64) 0x5e8 ∗ Q)
            exact hrefill _ _ _ _ hws0 hws1 hws2 (Or.inr (Or.inl hc1_lt)) hcl0 hcl1 hcl2
      · exfalso; change (3#64 == 3#64) = false at hbr_c3; exact absurd hbr_c3 (by decide)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
