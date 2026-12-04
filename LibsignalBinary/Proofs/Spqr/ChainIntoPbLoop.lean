/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainIntoPbPure -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib.SymExec.Stepper

/-!
# SPQR v1.6.0 `Chain::into_pb` Loop & Epilogue Lemmas (`LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop`)

Proves the `0x12c..0x1c8` and `0x200..0x29c` element-conversion loops and the `0x334..0x3c0`
shared cleanup/output epilogue for `Chain::into_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches ReachesAt
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  sepExists_sepConj_left sepConj_mono sepConj_mono_left bupd_frame_r
  ptsTo_append ptsToUninit_zero
)
open Carbon.Pure (readSlice leBytes64_word64OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch Chain)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn ChainEpochSliceOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainIntoPbAtom SpqrChainPlacement SpqrChainCodeCtx
  optAllocPhysCost optAllocSlotsCost add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (relocatable_spqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok CsAboveX20 reachesAt_done reaches_bind_framed
  reaches_forget_ptsTo reaches_merge_uninit lsl7_sub_lsl4 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropChain (
  drop_slice_chain_epoch_empty_atom_ok
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (
  reaches_materialize_uninit reaches_split_uninit
)
open LibsignalBinary.Proofs.Spqr.ChainIntoPbPure (
  ofNat64_sub leBytes128_w128_slice leBytes64_w64_slice intoPb_elem_shuffle_eq
  intoPbMapFn reaches_detach_epoch_intoPb
)

/-! ## 1. Loop 1 (`0x12c..0x1c8`) and Loop 2 (`0x200..0x29c`) Element Copy Invariants -/

/-- Exact postcondition predicate matching `AbiCallOk.of_exact_stack`. -/
abbrev exactAbiPost (rb : Carbon.MachineRegs) (spec : AbiSpec) (pc' : BitVec 64) :
    SepProp :=
  ⌜pc' = rb.x30⌝ ∗
    ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗
      Carbon.regsOwn rb' ∗ Carbon.StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb'

private theorem writeSlice_len_of_eq {bs patch : List (BitVec 8)} {off n : Nat}
    (hprev : bs.length = n) (hw : off + patch.length ≤ n) :
    (Carbon.Pure.writeSlice bs off patch).length = n := by
  rw [Carbon.Pure.writeSlice_length (hprev ▸ hw), hprev]

private theorem truncate32_zeroExtend64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by simp

private theorem ofNat64_bne_112_true {k : Nat} (hlt : (k + 1 + 1) * 112 < 2 ^ 64) :
    (BitVec.ofNat 64 ((k + 1 + 1) * 112) != 112#64) = true := by
  rw [bne_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  clear heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change (k + 1 + 1) * 112 = 112 at ht
  omega

syntax (name := noteHeadWsLenTac) "note_head_ws_len" ppSpace colGt num : tactic

@[tactic noteHeadWsLenTac]
meta def evalNoteHeadWsLen : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let `(tactic| note_head_ws_len $nStx:num) := stx
      | Lean.Elab.throwUnsupportedSyntax
    let nExpr := Lean.mkNatLit nStx.getNat
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let pre := tgt.getArg! 2
    let pts := ((pre.getArg! 1).getArg! 1).getArg! 0
    let ws := pts.getArg! 2
    let bs := ws.getArg! 0
    let off := ws.getArg! 1
    let patch := ws.getArg! 2
    let expectedPrevTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[bs]) nExpr
    let mut hprev? : Option Lean.Expr := none
    let mut prevFVar? : Option Lean.FVarId := none
    for decl in (← Lean.getLCtx) do
      if !decl.isImplementationDetail then
        if (← Lean.instantiateMVars decl.type) == expectedPrevTy then
          hprev? := some decl.toExpr
          if decl.userName.eraseMacroScopes == `hws_len then
            prevFVar? := some decl.fvarId
    let some hprev := hprev?
      | Lean.Meta.throwTacticEx `note_head_ws_len g m!"missing length hyp for `{bs}`"
    let hwGoalTy ← Lean.Meta.mkAppM ``LE.le
      #[← Lean.Meta.mkAppM ``HAdd.hAdd #[off, ← Lean.Meta.mkAppM ``List.length #[patch]], nExpr]
    let hwMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar hwGoalTy
    let _ ← Lean.Elab.Tactic.run hwMVar.mvarId! do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        simp (config := { failIfUnchanged := false }) only [
          Carbon.Pure.leBytes128_length, Carbon.Pure.leBytes64_length,
          Carbon.Pure.leBytes32_length, List.length_append] <;> decide))
    let prf := Lean.mkApp6 (Lean.mkConst ``writeSlice_len_of_eq)
      bs patch off nExpr hprev (← Lean.instantiateMVars hwMVar)
    let newTy ← Lean.Meta.mkEq (← Lean.Meta.mkAppM ``List.length #[ws]) nExpr
    let (_, g') ← (← g.assert `hws_len newTy prf).intro1P
    let gFinal ← match prevFVar? with
      | some fid => g'.tryClear fid
      | none => Pure.pure g'
    Lean.Elab.Tactic.replaceMainGoal [gFinal]

syntax (name := clearWsLensTac) "clear_ws_lens" : tactic

@[tactic clearWsLensTac]
meta def evalClearWsLens : Lean.Elab.Tactic.Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext do
    let mut g ← Lean.Elab.Tactic.getMainGoal
    let mut fids : Array Lean.FVarId := #[]
    for decl in (← Lean.getLCtx) do
      if !decl.isImplementationDetail && decl.userName.eraseMacroScopes == `hws_len then
        fids := fids.push decl.fvarId
    g ← g.tryClearMany fids
    Lean.Elab.Tactic.replaceMainGoal [g]

syntax (name := byCsPreservedTac) "by_cs_preserved" : tactic

@[tactic byCsPreservedTac]
meta def evalByCsPreserved : Lean.Elab.Tactic.Tactic := fun _ =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
    g.assign (← Carbon.SymExecImpl.proveCalleeSavedPreserved (tgt.getArg! 0) (tgt.getArg! 1))
    Lean.Elab.Tactic.replaceMainGoal []

private theorem reaches_pull_exists_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {α : Type _} {C R1 R2 : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (C ∗ R1 ∗ Φ x ∗ R2) post) :
    Reaches onExit pc (C ∗ R1 ∗ (∃ₛ x, Φ x) ∗ R2) post := by
  rw [sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right]
  exact Reaches.exists_left hk

private theorem reaches_pure_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : Prop} {C R1 Q R2 : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (C ∗ R1 ∗ Q ∗ R2) post) :
    Reaches onExit pc (C ∗ R1 ∗ (⌜P⌝ ∗ Q) ∗ R2) post := by
  refine Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_apply_ent {onExit : ProcessOutcome → Prop} {s : BitVec 64}
    {P P1 P2 R : SepProp} {post : BitVec 64 → SepProp} (h12 : P1 ⊢ P2) (hp : P ⊢ P1 ∗ R)
    (hk : Reaches onExit s (P2 ∗ R) post) :
    Reaches onExit s P post :=
  Reaches.mono_pre (Entails.trans hp (sepConj_mono_left R h12)) hk

local macro "intoPb_loop_body"
    loopFn:ident onExit:ident e:ident rest:ident src:ident dst:ident stkBs:ident rb:ident
    hlen63:ident hsrc_bnd:ident hdst_bnd:ident hstk:ident hcs0:ident
    block:ident hcode:ident spF:ident rbRef:ident hsp_al:ident hsp_bnd:ident
    hrb:ident rbFinal:ident stkFinal:ident
    exitOff:num loopOff:num "(" stepsTac:tacticSeq ")" "(" openTac:tacticSeq ")" : tactic => `(tactic| (
  dsimp only [ChainEpochSliceOwn, List.map]
  have hsplit_u : ($e :: $rest).length * 112 = 112 + ($rest).length * 112 := by
    simp [List.length_cons, Nat.add_mul, Nat.add_comm]
  rw [hsplit_u]
  refine reaches_split_uninit $dst 112 (($rest).length * 112) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit $dst 112 (by sep_frame; exact Entails.rfl)
    fun dstInit hdstI => ?_
  refine reaches_detach_epoch_intoPb $block $src $e (by omega)
    (by sep_frame; exact Entails.rfl)
    fun bsS padS bsR padR Hpb hbsS hps hbsR hpr hrecPb => ?_
  have hsrc_len : (bsS ++ padS ++ bsR ++ padR).length = 112 := by simp [hbsS, hps, hbsR, hpr]
  have hstk_bnd : ($spF + 0x1c#64).toNat + 148 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 28) (n2 := 148) (by omega)
  conv in regsOwn $rb => rw [$hrb:term]
  rw [← hsplit_u]
  generalize hsrc_def : bsS ++ padS ++ bsR ++ padR = srcBs at hsrc_len ⊢
  ($stepsTac:tacticSeq)
  subst hsrc_def
  obtain ⟨hstk'_len, hdst_out⟩ :=
    intoPb_elem_shuffle_eq bsS padS bsR padR $stkBs dstInit hbsS hps hbsR hpr $hstk hdstI
  simp (config := { failIfUnchanged := false }) only [truncate32_zeroExtend64] at hdst_out
  rw [hdst_out]; clear hdst_out; clear_ws_lens
  revert hstk'_len; generalize Carbon.Pure.writeSlice _ 4 _ = stkBsMid; intro hstk'_len
  refine reaches_forget_ptsTo $src 112 (by sep_frame; exact Entails.rfl) hsrc_len ?_
  have hpb_one := hrecPb $dst (($stkBs).take 4) (dstInit.drop 108) (by omega)
    (List.length_take_of_le (by omega)) (by simp [hdstI])
  refine reaches_apply_ent hpb_one (by sep_frame; exact Entails.rfl) ?_
  clear hpb_one hrecPb hbsS hps hbsR hpr
  cases $rest:term with
  | nil =>
    simp only [List.length_singleton, Nat.one_mul]
    sym_steps to $exitOff; sym_bind_regs rbCur; apply reachesAt_done rfl
    simp only [List.length_nil, ChainEpochSliceOwn, ChainEpochPBSliceOwn, List.map,
      Nat.zero_mul, ptsToUninit_zero, Carbon.sepConj_emp]
    sym_pack_post [rbCur, stkBsMid]; exact ($hcs0).of_step rbCur
  | cons e2 rest2 =>
    have hcnt' : BitVec.ofNat 64 (($e :: e2 :: rest2).length * 112) - 112#64 =
        BitVec.ofNat 64 ((e2 :: rest2).length * 112) :=
      (ofNat64_sub (b := 112) (by simp only [List.length_cons]; omega) (by omega)).trans
        (congrArg (BitVec.ofNat 64) (by simp only [List.length_cons]; omega))
    have hne112 : (BitVec.ofNat 64 ((rest2.length + 1 + 1) * 112) != 112#64) = true :=
      ofNat64_bne_112_true (Nat.lt_trans (by simpa only [List.length_cons] using $hlen63) (by decide))
    sym_steps to $loopOff; clear hne112; sym_bind_regs rbNext
    have hih := $loopFn (onExit := $onExit) $block $hcode $spF $rbRef $hsp_al $hsp_bnd e2 rest2
      ($src + 0x70#64) ($dst + 0x70#64) _ rbNext
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 112 (Nat.le_succ _)) $hlen63)
      (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
        (by have := $hsrc_bnd; simp only [List.length_cons] at this; omega))
      (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
        (by have := $hdst_bnd; simp only [List.length_cons] at this; omega))
      hstk'_len rfl rfl rfl rfl rfl rfl
      (by dsimp only [rbNext]; rw [BitVec.add_assoc]; rfl)
      (by dsimp only [rbNext]; rw [BitVec.add_assoc]; rfl)
      hcnt' (($hcs0).of_step rbNext)
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
    ($openTac:tacticSeq)
    refine reaches_merge_uninit $src 112 ((e2 :: rest2).length * 112)
      (by have := $hlen63; simp [List.length_cons] at this; omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show 112 + (e2 :: rest2).length * 112 = ($e :: e2 :: rest2).length * 112 by
      simp [List.length_cons, Nat.add_mul, Nat.add_comm]]
    apply reachesAt_done rfl; dsimp only [ChainEpochPBSliceOwn]
    sym_pack_post [$rbFinal, $stkFinal]))

theorem intoPb_loop1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl)
    (spF : BitVec 64) (rbRef : Carbon.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 288 ≤ 2 ^ 64) :
    ∀ (e : ChainEpoch) (rest : List ChainEpoch) (src dst : BitVec 64)
      (stkBs : List (BitVec 8)) (rb : Carbon.MachineRegs),
      (e :: rest).length * 112 < 2 ^ 63 →
      src.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      dst.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      stkBs.length = 148 →
      rb.sp = spF → rb.x29 = spF + 0xc0#64 → rb.x10 = spF + 0x80#64 →
      rb.x13 = spF + 0x80#64 → rb.x14 = spF + 0x50#64 → rb.x15 = spF + 0x1c#64 →
      rb.x17 = src + 0x38#64 → rb.x16 = dst + 0x34#64 →
      rb.x12 = BitVec.ofNat 64 ((e :: rest).length * 112) →
      CsAboveX20 rbRef rb →
      ReachesAt onExit (pl.atomAddr chainIntoPbAtom.id + 0x12c#64)
        (pl.atomAddr chainIntoPbAtom.id + 0x1cc#64)
        (ctx ∗ regsOwn rb ∗
          ChainEpochSliceOwn block src .full (e :: rest) ∗
          ptsToUninit dst ((e :: rest).length * 112) ∗
          ptsTo (spF + 0x1c#64) .full stkBs)
        (ctx ∗
          ∃ₛ (rb' : Carbon.MachineRegs) (stkBs' : List (BitVec 8)),
            ⌜rb'.sp = spF ∧ rb'.x29 = spF + 0xc0#64 ∧
              rb'.x0 = rb.x0 ∧ rb'.x3 = rb.x3 ∧ rb'.x8 = rb.x8 ∧
              rb'.x9 = rb.x9 ∧ rb'.x10 = spF + 0x80#64 ∧ rb'.x11 = rb.x11 ∧
              rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧
              CsAboveX20 rbRef rb' ∧ stkBs'.length = 148⌝ ∗
            regsOwn rb' ∗
            ptsToUninit src ((e :: rest).length * 112) ∗
            ChainEpochPBSliceOwn block dst .full ((e :: rest).map intoPbMapFn) ∗
            ptsTo (spF + 0x1c#64) .full stkBs')
  | e, rest, src, dst, stkBs, rb, hlen63, hsrc_bnd, hdst_bnd, hstk,
      hsp, hx29, hx10, hx13, hx14, hx15, hx17, hx16, hx12, hcs0 => by
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0xc0#64, x10 := spF + 0x80#64, x13 := spF + 0x80#64,
        x14 := spF + 0x50#64, x15 := spF + 0x1c#64, x17 := src + 0x38#64,
        x16 := dst + 0x34#64, x12 := BitVec.ofNat 64 ((e :: rest).length * 112) } := by
      cases rb; dsimp only at *; simp only [hsp, hx29, hx10, hx13, hx14, hx15, hx17, hx16, hx12]
    intoPb_loop_body intoPb_loop1 onExit e rest src dst stkBs rb hlen63 hsrc_bnd hdst_bnd hstk hcs0
      block hcode spF rbRef hsp_al hsp_bnd hrb rbFinal stkFinal 0x1cc 0x12c
      (sym_steps to 0x144; note_head_ws_len 148; sym_steps to 0x14c; note_head_ws_len 148
       sym_steps to 0x154; note_head_ws_len 148; sym_steps to 0x15c; note_head_ws_len 148
       sym_steps to 0x164; note_head_ws_len 148; sym_steps to 0x16c; note_head_ws_len 148
       sym_steps to 0x174; note_head_ws_len 148; sym_steps to 0x178; note_head_ws_len 148
       sym_steps to 0x180; note_head_ws_len 148; sym_steps to 0x18c; note_head_ws_len 148
       sym_steps to 0x194; note_head_ws_len 148; sym_steps to 0x19c; note_head_ws_len 112
       sym_steps to 0x1a0; note_head_ws_len 112; sym_steps to 0x1a4; note_head_ws_len 112
       sym_steps to 0x1a8; note_head_ws_len 112; sym_steps to 0x1bc; note_head_ws_len 112
       sym_steps to 0x1c0; note_head_ws_len 112; sym_steps to 0x1c8)
      (sym_open_inv as ⟨rbFinal, stkFinal, hspF, hx29F, hx0F, hx3F, hx8F, hx9F, hx10F, hx11F,
        hx19F, hx20F, hcsF, hstkF⟩)

theorem intoPb_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl)
    (spF : BitVec 64) (rbRef : Carbon.MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 288 ≤ 2 ^ 64) :
    ∀ (e : ChainEpoch) (rest : List ChainEpoch) (src dst : BitVec 64)
      (stkBs : List (BitVec 8)) (rb : Carbon.MachineRegs),
      (e :: rest).length * 112 < 2 ^ 63 →
      src.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      dst.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      stkBs.length = 148 →
      rb.sp = spF → rb.x29 = spF + 0xc0#64 → rb.x10 = spF + 0x80#64 →
      rb.x12 = spF + 0x80#64 → rb.x13 = spF + 0x50#64 → rb.x14 = spF + 0x1c#64 →
      rb.x16 = src + 0x38#64 → rb.x15 = dst + 0x34#64 →
      rb.x9 = BitVec.ofNat 64 ((e :: rest).length * 112) →
      CsAboveX20 rbRef rb →
      ReachesAt onExit (pl.atomAddr chainIntoPbAtom.id + 0x200#64)
        (pl.atomAddr chainIntoPbAtom.id + 0x2a0#64)
        (ctx ∗ regsOwn rb ∗
          ChainEpochSliceOwn block src .full (e :: rest) ∗
          ptsToUninit dst ((e :: rest).length * 112) ∗
          ptsTo (spF + 0x1c#64) .full stkBs)
        (ctx ∗
          ∃ₛ (rb' : Carbon.MachineRegs) (stkBs' : List (BitVec 8)),
            ⌜rb'.sp = spF ∧ rb'.x29 = spF + 0xc0#64 ∧
              rb'.x0 = rb.x0 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧
              rb'.x8 = rb.x8 ∧ rb'.x11 = rb.x11 ∧
              rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧
              CsAboveX20 rbRef rb' ∧ stkBs'.length = 148⌝ ∗
            regsOwn rb' ∗
            ptsToUninit src ((e :: rest).length * 112) ∗
            ChainEpochPBSliceOwn block dst .full ((e :: rest).map intoPbMapFn) ∗
            ptsTo (spF + 0x1c#64) .full stkBs')
  | e, rest, src, dst, stkBs, rb, hlen63, hsrc_bnd, hdst_bnd, hstk,
      hsp, hx29, hx10, hx12, hx13, hx14, hx16, hx15, hx9, hcs0 => by
    have hrb : rb = { rb with
        sp := spF, x29 := spF + 0xc0#64, x10 := spF + 0x80#64, x12 := spF + 0x80#64,
        x13 := spF + 0x50#64, x14 := spF + 0x1c#64, x16 := src + 0x38#64,
        x15 := dst + 0x34#64, x9 := BitVec.ofNat 64 ((e :: rest).length * 112) } := by
      cases rb; dsimp only at *; simp only [hsp, hx29, hx10, hx12, hx13, hx14, hx16, hx15, hx9]
    intoPb_loop_body intoPb_loop2 onExit e rest src dst stkBs rb hlen63 hsrc_bnd hdst_bnd hstk hcs0
      block hcode spF rbRef hsp_al hsp_bnd hrb rbFinal stkFinal 0x2a0 0x200
      (sym_steps to 0x218; note_head_ws_len 148; sym_steps to 0x220; note_head_ws_len 148
       sym_steps to 0x228; note_head_ws_len 148; sym_steps to 0x230; note_head_ws_len 148
       sym_steps to 0x238; note_head_ws_len 148; sym_steps to 0x240; note_head_ws_len 148
       sym_steps to 0x248; note_head_ws_len 148; sym_steps to 0x24c; note_head_ws_len 148
       sym_steps to 0x254; note_head_ws_len 148; sym_steps to 0x260; note_head_ws_len 148
       sym_steps to 0x268; note_head_ws_len 148; sym_steps to 0x270; note_head_ws_len 112
       sym_steps to 0x274; note_head_ws_len 112; sym_steps to 0x278; note_head_ws_len 112
       sym_steps to 0x27c; note_head_ws_len 112; sym_steps to 0x290; note_head_ws_len 112
       sym_steps to 0x294; note_head_ws_len 112; sym_steps to 0x29c)
      (sym_open_inv as ⟨rbFinal, stkFinal, hspF, hx29F, hx0F, hx2F, hx3F, hx8F, hx11F,
        hx19F, hx20F, hcsF, hstkF⟩)

/-! ## 2. `chainIntoPbSpec` & Shared Epilogue (`0x334..0x3c0`) -/

/-- `AbiSpec` for `spqrChainIntoPbSym` (`Chain::into_pb(self @ x0, sret @ x8)`). -/
@[expose] def chainIntoPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 352 + allocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat + 0x50 ≤ 2 ^ 64 ∧
      112 * ch.links.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (112 * ch.links.length) ≤ physAvail ∧
      optAllocSlotsCost (112 * ch.links.length) ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x50 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit selfPtr 0x58 ∗
    ChainPBOwn block sretPtr .full ch.intoPb ∗
    heap (physAvail - optAllocPhysCost (112 * ch.links.length))
      (slotsAvail - optAllocSlotsCost (112 * ch.links.length))

theorem chainIntoPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) :
    (chainIntoPbSpec heap block selfPtr sretPtr ch
      physAvail slotsAvail allocStackNeed freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainIntoPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) :
    (chainIntoPbSpec heap block selfPtr sretPtr ch
      physAvail slotsAvail allocStackNeed freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_forget_chain_self {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (selfPtr : BitVec 64)
    (w0 w1 w2 w3 : BitVec 64) (bsNr : List (BitVec 8))
    (ep0 ep1 : BitVec 64) (bsParams pad : List (BitVec 8)) (dirW : BitVec 32)
    (_hbnd : selfPtr.toNat + 88 ≤ 2 ^ 64)
    (hnr : bsNr.length = 24) (hp : bsParams.length = 8) (hpad : pad.length = 4)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (ptsToU64 selfPtr .full w0 ∗ ptsToU64 (selfPtr + 8#64) .full w1 ∗
        ptsToU64 (selfPtr + 0x10#64) .full w2 ∗ ptsToU64 (selfPtr + 0x18#64) .full w3 ∗
        ptsTo (selfPtr + 0x20#64) .full bsNr ∗
        ptsToU64 (selfPtr + 0x38#64) .full ep0 ∗ ptsToU64 (selfPtr + 0x40#64) .full ep1 ∗
        ptsTo (selfPtr + 0x48#64) .full bsParams ∗
        ptsToU32 (selfPtr + 0x50#64) .full dirW ∗
        ptsTo (selfPtr + 0x54#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit selfPtr 88 ∗ R) post) :
    Reaches onExit pc P post := by
  have hu :
      (ptsToU64 selfPtr .full w0 ∗ ptsToU64 (selfPtr + 8#64) .full w1 ∗
        ptsToU64 (selfPtr + 0x10#64) .full w2 ∗ ptsToU64 (selfPtr + 0x18#64) .full w3 ∗
        ptsTo (selfPtr + 0x20#64) .full bsNr ∗
        ptsToU64 (selfPtr + 0x38#64) .full ep0 ∗ ptsToU64 (selfPtr + 0x40#64) .full ep1 ∗
        ptsTo (selfPtr + 0x48#64) .full bsParams ∗
        ptsToU32 (selfPtr + 0x50#64) .full dirW ∗
        ptsTo (selfPtr + 0x54#64) .full pad) ⊢ |==> ptsToUninit selfPtr 88 := by
    have hjoin :
        (ptsToU64 selfPtr .full w0 ∗ ptsToU64 (selfPtr + 8#64) .full w1 ∗
          ptsToU64 (selfPtr + 0x10#64) .full w2 ∗ ptsToU64 (selfPtr + 0x18#64) .full w3 ∗
          ptsTo (selfPtr + 0x20#64) .full bsNr ∗
          ptsToU64 (selfPtr + 0x38#64) .full ep0 ∗ ptsToU64 (selfPtr + 0x40#64) .full ep1 ∗
          ptsTo (selfPtr + 0x48#64) .full bsParams ∗
          ptsToU32 (selfPtr + 0x50#64) .full dirW ∗
          ptsTo (selfPtr + 0x54#64) .full pad) =
        ptsTo selfPtr .full (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
          (bsNr ++ (leBytes64 ep0 ++ (leBytes64 ep1 ++ (bsParams ++
            (leBytes32 dirW ++ pad))))))))) := by
      rw [ptsTo_append (by simp [hnr, hp, hpad]), ptsTo_append (by simp [hnr, hp, hpad]),
        ptsTo_append (by simp [hnr, hp, hpad]), ptsTo_append (by simp [hnr, hp, hpad]),
        ptsTo_append (by simp [hnr, hp, hpad]), ptsTo_append (by simp [hp, hpad]),
        ptsTo_append (by simp [hp, hpad]), ptsTo_append (by simp [hp, hpad]),
        ptsTo_append (by simp [hpad])]
      simp only [Carbon.Pure.leBytes64_length, Carbon.Pure.leBytes32_length, hnr, hp, BitVec.add_assoc]
      rfl
    rw [hjoin]
    have hlen :
        (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
          (bsNr ++ (leBytes64 ep0 ++ (leBytes64 ep1 ++ (bsParams ++
            (leBytes32 dirW ++ pad))))))))).length = 88 := by simp [hnr, hp, hpad]
    exact hlen ▸ Carbon.ptsTo_uninit_of_full selfPtr _
  exact Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R hu) (bupd_frame_r _ R))) hk

private theorem intoPb_finish_374 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr sretPtr oldBufPtr newBufPtr : BitVec 64)
    (oldCap newCap head : Nat) (ch : Chain) (padSelf : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (rb0 rb : Carbon.MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 288 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0x50 ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4)
    (hnew_eq : newCap = ch.links.length)
    (hnew_lt63 : newCap * 112 < 2 ^ 63)
    (hnew_ne : newBufPtr ≠ 0#64) (hnew_al : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + newCap * 112 ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 288#64)
    (hx19_rb : rb.x19 = selfPtr) (hx20_rb : rb.x20 = sretPtr)
    (hx21_rb : rb.x21 = BitVec.ofNat 64 ch.links.length)
    (hx22_rb : rb.x22 = BitVec.ofNat 64 newCap)
    (hx24_rb : rb.x24 = newBufPtr)
    (hx25_rb : rb.x25 = ch.currentEpoch)
    (hx26_rb : rb.x26 = ch.sendEpoch)
    (hx27_rb : rb.x27 = ch.dir.toI32.zeroExtend 64)
    (hcs_simd : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd }) :
    Reaches onExit (pl.atomAddr chainIntoPbAtom.id + 0x374#64)
      (ctx ∗ regsOwn rb ∗
        Carbon.StackBelow (rb0.sp - 288#64) (352 + allocStackNeed + freeStackNeed - 288) ∗
        ptsToUninit (rb0.sp - 288#64) 4 ∗
        ptsTo (rb0.sp - 288#64 + 4#64) .full
          (leBytes32 ((ch.dir.toI32.zeroExtend 64).truncate 32)) ∗
        ptsTo (rb0.sp - 288#64 + 8#64) .full
          (leBytes64 ch.currentEpoch ++ leBytes64 (BitVec.ofNat 64 oldCap)) ∗
        ptsToUninit (rb0.sp - 288#64 + 24#64) 168 ∗
        ptsTo (rb0.sp - 288#64 + 192#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 288#64 + 208#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (rb0.sp - 288#64 + 224#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 288#64 + 240#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 288#64 + 256#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 288#64 + 272#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldBufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf ∗
        (if newCap = 0 then emp
         else ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) ∗
           m.Block newBufPtr (newCap * 112)) ∗
        ptsToUninit sretPtr 0x50 ∗
        m.Heap (physAvail - optAllocPhysCost (112 * ch.links.length))
          (slotsAvail - optAllocSlotsCost (112 * ch.links.length)))
      (exactAbiPost rb0
        (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch
          physAvail slotsAvail allocStackNeed freeStackNeed)) := by
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : (rb0.sp - 288#64).toNat = rb0.sp.toNat - 288 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ rb0.sp.toNat; omega)]
    rfl
  have hspF_al : (rb0.sp - 288#64).toNat % 16 = 0 := by omega
  have hrb : rb = { rb with
      sp := rb0.sp - 288#64, x19 := selfPtr, x20 := sretPtr,
      x21 := BitVec.ofNat 64 ch.links.length, x22 := BitVec.ofNat 64 newCap,
      x24 := newBufPtr, x25 := ch.currentEpoch, x26 := ch.sendEpoch,
      x27 := ch.dir.toI32.zeroExtend 64 } := by
    cases rb
    dsimp only at *
    simp only [hsp_rb, hx19_rb, hx20_rb, hx21_rb, hx22_rb, hx24_rb, hx25_rb, hx26_rb, hx27_rb]
  conv in regsOwn rb => rw [hrb]
  have hnr_bnd : (selfPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 32) (n2 := 24) (by omega)
  have hrel_nr := relocatable_spqrByteVecOwn m.Block ch.nextRoot (selfPtr + 0x20#64) hnr_bnd
  refine LibsignalBinary.Proofs.Spqr.Defs.reaches_perm_from_2nd ?_
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrel_nr))
  refine reaches_pull_exists_3rd fun bsNr => ?_
  refine reaches_pull_exists_3rd fun Hnr => ?_
  refine reaches_pure_3rd ?_; rintro ⟨hbsNr, hrecNr⟩
  have hjoin_params :
      (ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys) =
      ptsTo (selfPtr + 0x48#64) .full
        (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) := by
    rw [ptsTo_append (by simp),
      show selfPtr + 0x48#64 + BitVec.ofNat 64 (leBytes32 ch.params.maxJump).length =
        selfPtr + 0x4c#64 from addr_add_nat_add selfPtr 72 4]
    rfl
  sep_rw [Entails.of_eq hjoin_params]
  sym_steps to 0x3a4
  refine reaches_forget_ptsTo (rb0.sp - 288#64 + 4#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.sp - 288#64 + 8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (rb0.sp - 288#64) 4 4 (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 288#64) 8 16 (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb0.sp - 288#64) 24 168 (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x3c0
  sym_stack_free
  conv in Reaches _ _ _ _ =>
    arg 3
    simp only [BitVec.add_assoc]
  rw [show (16#64 : BitVec 64) + (24#64 + (16#64 + 8#64)) = 0x40#64 by decide,
    show (16#64 : BitVec 64) + (24#64 + 16#64) = 0x38#64 by decide]
  have hsplit_sret0 :
      ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 newCap) ++ leBytes64 newBufPtr) =
      (ptsToU64 sretPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (sretPtr + 0x08#64) .full newBufPtr) := by
    rw [ptsTo_append (by simp),
      show sretPtr + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 newCap)).length =
        sretPtr + 0x08#64 by simp]
    rfl
  have hsplit_sret40 :
      ptsTo (sretPtr + 40#64) .full
        (leBytes64 (word64OfBytesLE (readSlice bsNr 16 8) 0) ++ leBytes64 ch.currentEpoch) =
      (ptsTo (sretPtr + 40#64) .full (leBytes64 (word64OfBytesLE (readSlice bsNr 16 8) 0)) ∗
        ptsToU64 (sretPtr + 0x30#64) .full ch.currentEpoch) := by
    rw [ptsTo_append (by simp),
      show sretPtr + 40#64 +
          BitVec.ofNat 64 (leBytes64 (word64OfBytesLE (readSlice bsNr 16 8) 0)).length =
        sretPtr + 0x30#64 by simp [Carbon.Pure.leBytes64_length]]
    rfl
  have hnr_sret :
      leBytes128 (word128OfBytesLE (readSlice bsNr 0 16) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bsNr 16 8) 0) = bsNr := by
    rw [leBytes128_w128_slice (bs := bsNr) (by omega) (by omega),
      leBytes64_w64_slice (bs := bsNr) (by omega)]
    unfold readSlice
    rw [List.drop_zero, show (bsNr.drop 16).take 8 = bsNr.drop 16 from
      List.take_of_length_le (by simp [hbsNr]), List.take_append_drop]
  have hjoin_nr_sret :
      (ptsTo (sretPtr + 24#64) .full (leBytes128 (word128OfBytesLE (readSlice bsNr 0 16) 0)) ∗
        ptsTo (sretPtr + 40#64) .full (leBytes64 (word64OfBytesLE (readSlice bsNr 16 8) 0))) =
      ptsTo (sretPtr + 0x18#64) .full bsNr := by
    conv_rhs => rw [← hnr_sret]
    rw [ptsTo_append (by simp),
      show sretPtr + 0x18#64 +
          BitVec.ofNat 64 (leBytes128 (word128OfBytesLE (readSlice bsNr 0 16) 0)).length =
        sretPtr + 40#64 by simp [Carbon.Pure.leBytes128_length]]
  have hparams_sret :
      leBytes64 (word64OfBytesLE (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) 0) =
      leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys := by
    rw [leBytes64_word64OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]
  have hsplit_params_sret :
      ptsTo (sretPtr + 68#64) .full
        (leBytes64 (word64OfBytesLE
          (leBytes32 ch.params.maxJump ++ leBytes32 ch.params.maxOooKeys) 0)) =
      (ptsToU32 (sretPtr + 0x40#64 + 4#64) .full ch.params.maxJump ∗
        ptsToU32 (sretPtr + 0x40#64 + 8#64) .full ch.params.maxOooKeys) := by
    rw [hparams_sret, ptsTo_append (by simp),
      show sretPtr + 68#64 + BitVec.ofNat 64 (leBytes32 ch.params.maxJump).length =
        sretPtr + 0x40#64 + 8#64 by simp [Carbon.Pure.leBytes32_length],
      show sretPtr + 68#64 = sretPtr + 0x40#64 + 4#64 by bv_omega]
    rfl
  sep_rw [Entails.of_eq hsplit_sret0]
  sep_rw [Entails.of_eq hsplit_sret40]
  sep_rw [Entails.of_eq hjoin_nr_sret]
  sep_rw [Entails.of_eq hsplit_params_sret]
  have hnr_out := hrecNr (sretPtr + 0x18#64) (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega))
  sep_rw [hnr_out]
  refine reaches_forget_chain_self selfPtr _ _ _ _ bsNr _ _ _ padSelf _
    hself_bnd hbsNr rfl hpadSelf (by sep_frame; exact Entails.rfl) ?_
  have hsret40_bnd : (sretPtr + 0x40#64).toNat + 12 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 64) (n2 := 12) (by omega)
  rw [show BitVec.truncate 32 (1#64 : BitVec 64) = 1#32 by decide]
  unfold exactAbiPost
  dsimp only [chainIntoPbSpec, Chain.intoPb, intoPbMapFn]
  sym_pack_post unfold [ChainPBOwn, OptChainParamsPBOwn] [newCap, newBufPtr]
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  simp only [List.length_map, ← hnew_eq, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero,
    Carbon.emp_sepConj]
  by_cases hn0 : newCap = 0 <;> simp only [hn0, ite_true, ite_false] at * <;> sep_cancel

theorem intoPb_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfPtr sretPtr oldBufPtr newBufPtr : BitVec 64)
    (oldCap newCap head : Nat) (ch : Chain) (padSelf : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat)
    (rb0 rb : Carbon.MachineRegs)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainIntoPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 288 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 0x50 ≤ 2 ^ 64)
    (hpadSelf : padSelf.length = 4)
    (hold_lt63 : oldCap * 112 < 2 ^ 63)
    (hold_ne : oldBufPtr ≠ 0#64) (_hold_al : oldBufPtr.toNat % 8 = 0)
    (_hold_bnd : oldBufPtr.toNat + oldCap * 112 ≤ 2 ^ 64)
    (hnew_eq : newCap = ch.links.length)
    (hnew_lt63 : newCap * 112 < 2 ^ 63)
    (hnew_ne : newBufPtr ≠ 0#64) (hnew_al : newBufPtr.toNat % 8 = 0)
    (hnew_bnd : newBufPtr.toNat + newCap * 112 ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 288#64)
    (hx19_rb : rb.x19 = selfPtr) (hx20_rb : rb.x20 = sretPtr)
    (hx21_rb : rb.x21 = BitVec.ofNat 64 ch.links.length)
    (hx22_rb : rb.x22 = BitVec.ofNat 64 newCap) (hx23_rb : rb.x23 = 0#64)
    (hx24_rb : rb.x24 = newBufPtr) (hx26_rb : rb.x26 = ch.sendEpoch)
    (hx28_rb : rb.x28 = oldBufPtr) (hx8_rb : rb.x8 = 0#64) (hx9_rb : rb.x9 = 0#64)
    (hcs_simd : Carbon.CalleeSavedPreserved rb0 { rb0 with simd := rb.simd }) :
    Reaches onExit (pl.atomAddr chainIntoPbAtom.id + 0x334#64)
      (ctx ∗ regsOwn rb ∗
        Carbon.StackBelow (rb0.sp - 288#64) (352 + allocStackNeed + freeStackNeed - 288) ∗
        ptsToUninit (rb0.sp - 288#64) 4 ∗
        ptsTo (rb0.sp - 288#64 + 4#64) .full
          (leBytes32 ((ch.dir.toI32.zeroExtend 64).truncate 32)) ∗
        ptsTo (rb0.sp - 288#64 + 8#64) .full
          (leBytes64 ch.currentEpoch ++ leBytes64 (BitVec.ofNat 64 oldCap)) ∗
        ptsToUninit (rb0.sp - 288#64 + 24#64) 168 ∗
        ptsTo (rb0.sp - 288#64 + 192#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 288#64 + 208#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (rb0.sp - 288#64 + 224#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 288#64 + 240#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 288#64 + 256#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 288#64 + 272#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldBufPtr ∗
        ptsToU64 (selfPtr + 0x10#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (selfPtr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        SpqrByteVecOwn m.Block (selfPtr + 0x20#64) .full ch.nextRoot ∗
        ptsToU64 (selfPtr + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (selfPtr + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (selfPtr + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (selfPtr + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (selfPtr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (selfPtr + 0x54#64) .full padSelf ∗
        (if oldCap = 0 then emp
         else ptsToUninit oldBufPtr (oldCap * 112) ∗ m.Block oldBufPtr (oldCap * 112)) ∗
        (if newCap = 0 then emp
         else ChainEpochPBSliceOwn m.Block newBufPtr .full (ch.links.map intoPbMapFn) ∗
           m.Block newBufPtr (newCap * 112)) ∗
        ptsToUninit sretPtr 0x50 ∗
        m.Heap (physAvail - optAllocPhysCost (112 * ch.links.length))
          (slotsAvail - optAllocSlotsCost (112 * ch.links.length)))
      (exactAbiPost rb0
        (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch
          physAvail slotsAvail allocStackNeed freeStackNeed)) := by
  have hven_d1 := hpl.ven_into_pb_drop1
  have hven_d2 := hpl.ven_into_pb_drop2
  have hven_da := hpl.ven_into_pb_dealloc
  have hsp0_lt := rb0.sp.isLt
  have hspF_toNat : (rb0.sp - 288#64).toNat = rb0.sp.toNat - 288 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 288 ≤ rb0.sp.toNat; omega)]
    rfl
  have hspF_al : (rb0.sp - 288#64).toNat % 16 = 0 := by omega
  have hrb : rb = { rb with
      sp := rb0.sp - 288#64, x19 := selfPtr, x20 := sretPtr,
      x21 := BitVec.ofNat 64 ch.links.length, x22 := BitVec.ofNat 64 newCap,
      x23 := 0#64, x24 := newBufPtr, x26 := ch.sendEpoch, x28 := oldBufPtr,
      x8 := 0#64, x9 := 0#64 } := by
    cases rb
    dsimp only at *
    simp only [hsp_rb, hx19_rb, hx20_rb, hx21_rb, hx22_rb, hx23_rb, hx24_rb, hx26_rb,
      hx28_rb, hx8_rb, hx9_rb]
  conv in regsOwn rb => rw [hrb]
  have hempty_drop := drop_slice_chain_epoch_empty_atom_ok m oldBufPtr
    (physAvail - optAllocPhysCost (112 * ch.links.length))
    (slotsAvail - optAllocSlotsCost (112 * ch.links.length))
    freeStackNeed hpl hctx hdealloc
  sym_steps to 0x348
  sym_call hempty_drop
  sym_steps to 0x354
  sym_call hempty_drop
  sym_steps to 0x35c
  by_cases hold0 : oldCap = 0 <;> (
    first
    | (have hcbz0 : (BitVec.ofNat 64 oldCap == 0#64) = true := by rw [hold0]; rfl
       conv in (if oldCap = 0 then _ else _) => rw [hold0]; simp only [ite_true]
       sym_steps to 0x374)
    | (have hcbz_old : (BitVec.ofNat 64 oldCap == 0#64) = false := by
         rw [Bool.eq_false_iff]; intro heq; exact hold0 ((ofNat64_eq_zero_iff (by omega)).mp heq)
       simp only [hold0, ite_false]; sym_steps to 0x370
       conv in regsOwn _ => rw [lsl7_sub_lsl4 hold_lt63]
       sym_call (dealloc_no_refund_ok m oldBufPtr (oldCap * 112)
         (physAvail - optAllocPhysCost (112 * ch.links.length))
         (slotsAvail - optAllocSlotsCost (112 * ch.links.length)) freeStackNeed hdealloc))
    sym_bind_regs rb374
    refine Reaches.mono_pre (by sep_perm) (intoPb_finish_374 m selfPtr sretPtr oldBufPtr newBufPtr
      oldCap newCap head ch padSelf physAvail slotsAvail allocStackNeed freeStackNeed
      rb0 rb374 hcode hsp0 hsp_bnd hself_bnd hsret_bnd hpadSelf hnew_eq hnew_lt63
      hnew_ne hnew_al hnew_bnd rfl rfl rfl rfl rfl rfl
      (by simp [rb374]) rfl (by simp [rb374]) (by by_cs_preserved)))

end LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop
