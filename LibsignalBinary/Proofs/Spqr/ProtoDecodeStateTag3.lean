/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base

/-!
# SPQR v1.6.0 `spqr::decode_state` Tag 3 (`V1State::merge`) Step Proof (`ProtoDecodeStateTag3`)

Proves `decode_state_v1_step_ok`, verifying Tag 3 (`PqRatchetState.mergeField curM 3#32 wt rest 100`,
delegating to `mergeV1StateAtom` at `depth = 100`) inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`
from `0x140` to `.ok` continuation `0x640` and `.error` continuation `0x740`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
  bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT decodeKey mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word nicheMinus3Word
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  ProstSubCursorOwn prostSubCursorOwn_split prostSubCursorOwn_advance
  prostSubCursorOwn_rejoin_ptsTo prostErrStepPhys prostErrStepSlots
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear mergeMessage_suffix)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (err_ptr_ne_zero regs_with_x0)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_v1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (v1StateStepCanon pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU TopLoopBudgetU
  topLoopBudgetU_step_peel DecodeStateCoreRegs v1MaxVecLen pqMaxVecLen pqChainLinksLen)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base (v1StatePBOwn_peek_word0 qChunk
  ptsTo_224_q128 ptsTo_224_of_stp uninit_224_stp core_step
  split_scratch_250 join_scratch_250 tag3_none_install5e8)

section Tag3

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
  (bs cur rest : List (BitVec 8)) (wt : WireType) (curM : PqRatchetState)
  (physAvail slotsAvail curPhys curSlots : Nat)
  (R : SepProp) (post : BitVec 64 → SepProp)

private theorem core_after_call {rb0 rb_call rb_ret rbCur : MachineRegs} {sretPtr : BitVec 64}
    (hpre : DecodeStateCoreRegs rb0 rb_call sretPtr)
    (hcs : Carbon.CalleeSavedPreserved rb_call rb_ret)
    (hsp : rbCur.sp = rb_call.sp := by rfl) (hx29 : rbCur.x29 = rb_call.x29 := by rfl)
    (hx19 : rbCur.x19 = rb_call.x19 := by rfl) (hx21 : rbCur.x21 = rb_call.x21 := by rfl)
    (hx22 : rbCur.x22 = rb_call.x22 := by rfl) (hx23 : rbCur.x23 = rb_call.x23 := by rfl)
    (hx24 : rbCur.x24 = rb_call.x24 := by rfl) (hx26 : rbCur.x26 = rb_call.x26 := by rfl)
    (hx28 : rbCur.x28 = rb_call.x28 := by rfl)
    (hv8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hv9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hv10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hv11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hv12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hv13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hv14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hv15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rbCur sretPtr :=
  core_step hpre rbCur hsp hx29 hx19 hx21 hx22 hx23 hx24 hx26 hx28
    ((congrArg (BitVec.truncate 64) hv8).trans hcs.d8_eq)
    ((congrArg (BitVec.truncate 64) hv9).trans hcs.d9_eq)
    ((congrArg (BitVec.truncate 64) hv10).trans hcs.d10_eq)
    ((congrArg (BitVec.truncate 64) hv11).trans hcs.d11_eq)
    ((congrArg (BitVec.truncate 64) hv12).trans hcs.d12_eq)
    ((congrArg (BitVec.truncate 64) hv13).trans hcs.d13_eq)
    ((congrArg (BitVec.truncate 64) hv14).trans hcs.d14_eq)
    ((congrArg (BitVec.truncate 64) hv15).trans hcs.d15_eq)

omit [SepPersistent ctx] in
private theorem top_v1_canon_peel
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((3#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.inner = none ∧
    ∃ totP totS subP subS rp rs v' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 =
        some ((), subP, subS) ∧
      mergeMessage V1State.mergeField wt default rest 100 = .ok (v', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with inner := some (.v1 v') } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc
  rcases hin : curM.inner with _ | inn
  · simp only [hin, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 with
      _ | ⟨u, sp, ss⟩
    · simp [hmc] at hsc
    · cases u; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, show (3#32 == 1#32) = false from rfl,
        show (3#32 == 2#32) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        PqRatchetState.Inner.merge, hin, Bind.bind, Except.bind] at hmf
      rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with _ | ⟨v', r'⟩
      · simp [hmv] at hmf
      · simp only [hmv, Except.ok.injEq, Prod.mk.injEq] at hmf
        rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, v', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hin] at hsc

set_option linter.unusedSectionVars false in
/-- Shared helper for `0x15c..0x1b4` inside Tag 3 (`curM.inner = none`), copying the 224-byte
`V1State` payload from `sp + 0x428` (`x29 - 0xf8`) to `sp + 0x2c0` via `q0..q2` and storing
`x24` (`sp + 0x1e0`) at `[sp + 0x3a0]`, before the `cbz x0, 0x5e8` check at `0x1b4`. -/
private theorem tag3_copy_15c_to_1b4
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (rb0 rb : MachineRegs) (vOut : V1State)
    (R15c : SepProp)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx25 : rb.x25 = 8#64)
    (hk :
      let sp := rb0.sp - 0x580#64
      ∀ (raw : List (BitVec 8)) (Hv : SepProp) (rb1b4 : MachineRegs),
        raw.length = 224 →
        (∀ dst, dst.toNat + 224 ≤ 2 ^ 64 →
          (ptsTo dst .full raw ∗ Hv) ⊢ V1StatePBOwn block dst .full vOut) →
        DecodeStateCoreRegs rb0 rb1b4 sretPtr →
        rb1b4.x25 = 8#64 →
        rb1b4.x0 = rb.x0 →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x1b4#64)
          (ctx ∗ regsOwn rb1b4 ∗
            ptsTo (sp + 0x428#64) .full raw ∗
            ptsTo (sp + 0x2c0#64) .full raw ∗ Hv ∗
            ptsToU64 (sp + 0x3a0#64) .full (sp + 0x1e0#64) ∗ R15c)
          post) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x15c#64)
      (ctx ∗ regsOwn rb ∗
        V1StatePBOwn block (sp + 0x428#64) .full vOut ∗
        ptsToUninit (sp + 0x2c0#64) 224 ∗
        ptsToUninit (sp + 0x3a0#64) 8 ∗ R15c)
      post := by
  intro sp
  have _hcode := deps.h_code_ds
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_b)]; rfl
  have hb428 : (sp + 0x428#64).toNat + 224 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hx29_sp : rb0.sp - 0x60#64 = sp + 0x520#64 := by
    dsimp only [sp]; bv_omega
  sep_rw [relocatable_v1StatePBOwn block vOut (sp + 0x428#64) hb428]
  sym_open_inv as ⟨raw, Hv⟩
  have hraw_len : raw.length = 224 := ‹_›
  have hraw_rebuild : ∀ dst, dst.toNat + 224 ≤ 2 ^ 64 →
      (ptsTo dst .full raw ∗ Hv) ⊢ V1StatePBOwn block dst .full vOut := ‹_›
  sep_rw [Entails.of_eq (ptsTo_224_q128 (sp + 0x428#64) raw hraw_len),
          Entails.of_eq (uninit_224_stp (sp + 0x2c0#64))]
  let x0Save := rb.x0
  have hrb_eq : rb =
      { rb with sp := sp, x0 := x0Save, x24 := sp + 0x1e0#64, x29 := sp + 0x520#64 } := by
    have hs := hcore.1; have h24 := hcore.2.2.2.2.2.2.1
    have h29 := hcore.2.1.trans hx29_sp
    cases rb; dsimp only [sp, x0Save] at hs h24 h29 ⊢; subst hs h24 h29; rfl
  conv in regsOwn _ => rw [hrb_eq]
  simp only [BitVec.add_assoc]
  sym_steps to 0x1b4
  sym_bind_regs rb1b4
  have hcore1b4 : DecodeStateCoreRegs rb0 rb1b4 sretPtr :=
    core_step hcore rb1b4 (hsp := hcore.1.symm)
      (hx29 := hx29_sp.symm.trans hcore.2.1.symm) (hx24 := hcore.2.2.2.2.2.2.1.symm)
  have hj_src :
      (ptsTo (sp + 0x428#64) .full (leBytes128 (qChunk raw 0)) ∗
       ptsTo (sp + 0x438#64) .full (leBytes128 (qChunk raw 1)) ∗
       ptsTo (sp + 0x448#64) .full (leBytes128 (qChunk raw 2)) ∗
       ptsTo (sp + 0x458#64) .full (leBytes128 (qChunk raw 3)) ∗
       ptsTo (sp + 0x468#64) .full (leBytes128 (qChunk raw 4)) ∗
       ptsTo (sp + 0x478#64) .full (leBytes128 (qChunk raw 5)) ∗
       ptsTo (sp + 0x488#64) .full (leBytes128 (qChunk raw 6)) ∗
       ptsTo (sp + 0x498#64) .full (leBytes128 (qChunk raw 7)) ∗
       ptsTo (sp + 0x4a8#64) .full (leBytes128 (qChunk raw 8)) ∗
       ptsTo (sp + 0x4b8#64) .full (leBytes128 (qChunk raw 9)) ∗
       ptsTo (sp + 0x4c8#64) .full (leBytes128 (qChunk raw 10)) ∗
       ptsTo (sp + 0x4d8#64) .full (leBytes128 (qChunk raw 11)) ∗
       ptsTo (sp + 0x4e8#64) .full (leBytes128 (qChunk raw 12)) ∗
       ptsTo (sp + 0x4f8#64) .full (leBytes128 (qChunk raw 13))) =
      ptsTo (sp + 0x428#64) .full raw := by
    have h := (ptsTo_224_q128 (sp + 0x428#64) raw hraw_len).symm
    simp only [BitVec.add_assoc] at h; exact h
  have hj_dst :
      (ptsTo (sp + 0x2c0#64) .full (leBytes128 (qChunk raw 0) ++ leBytes128 (qChunk raw 1)) ∗
       ptsTo (sp + 0x2e0#64) .full (leBytes128 (qChunk raw 2) ++ leBytes128 (qChunk raw 3)) ∗
       ptsTo (sp + 0x300#64) .full (leBytes128 (qChunk raw 4) ++ leBytes128 (qChunk raw 5)) ∗
       ptsTo (sp + 0x320#64) .full (leBytes128 (qChunk raw 6) ++ leBytes128 (qChunk raw 7)) ∗
       ptsTo (sp + 0x340#64) .full (leBytes128 (qChunk raw 8) ++ leBytes128 (qChunk raw 9)) ∗
       ptsTo (sp + 0x360#64) .full (leBytes128 (qChunk raw 10) ++ leBytes128 (qChunk raw 11)) ∗
       ptsTo (sp + 0x380#64) .full (leBytes128 (qChunk raw 12) ++ leBytes128 (qChunk raw 13))) =
      ptsTo (sp + 0x2c0#64) .full raw := by
    have h := ptsTo_224_of_stp (sp + 0x2c0#64) raw hraw_len
    simp only [BitVec.add_assoc] at h; exact h
  sep_rw [Entails.of_eq hj_src, Entails.of_eq hj_dst]
  exact Reaches.mono_pre (by sep_perm)
    (hk raw Hv rb1b4 hraw_len hraw_rebuild hcore1b4 hx25 rfl)

/-- Verified unified `0-sorry` step theorem for Tag 3 (`PqRatchetState.mergeField curM 3#32 wt rest 100`,
calling `mergeV1StateAtom` at `depth = 100`) inside `spqr::decode_state`, stepping from
`pc = atom + 0x140#64` to `.ok` continuation `hok_cont` (`pc = atom + 0x640#64`) and `.error`
continuation `herr_cont` (`pc = atom + 0x740#64`). -/
theorem decode_state_v1_step_ok (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hdk_top : decodeKey cur = .ok ((3#32, wt), rest))
    (hbud_top : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx25 : rb.x25 = 8#64)
    (hx0 : rb.x0 = wt.toU32.setWidth 64)
    (hok_cont :
      let sp := rb0.sp - 0x580#64
      ∀ (nextM : PqRatchetState) (rest' : List (BitVec 8)) (pa' sa' : Nat) (rb' : MachineRegs),
        PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .ok (nextM, rest') →
        rest'.length ≤ rest.length →
        rest' = rest.drop (rest.length - rest'.length) →
        pqMaxVecLen nextM + rest'.length ≤ pqMaxVecLen curM + rest.length →
        pqChainLinksLen nextM = pqChainLinksLen curM →
        DecodeStateCoreRegs rb0 rb' sretPtr →
        rb'.x25 = 8#64 →
        TopLoopBudgetU deps bs physAvail slotsAvail nextM rest' pa' sa' →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x640#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
            ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest' ∗
            ptsTo dataPtr dq bs ∗
            PqRatchetStatePBOwn block (sp + 0x160#64) .full nextM ∗
            ptsToUninit (sp + 0x2c0#64) 0x250 ∗
            heap pa' sa' ∗ R)
          post)
    (herr_cont :
      let sp := rb0.sp - 0x580#64
      mode = .linear →
      ∀ (stErr : PqRatchetState) (e : DecodeErr) (pa' sa' : Nat) (rb' : MachineRegs),
        PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e →
        DecodeStateCoreRegs rb0 rb' sretPtr →
        rb'.x25 = 8#64 →
        prostErrStepPhys ≤ pa' → prostErrStepSlots ≤ sa' →
        physAvail - deps.physNeedU bs ≤ pa' - prostErrStepPhys →
        slotsAvail - deps.slotsNeedU bs ≤ sa' - prostErrStepSlots →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x740#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
            ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
            ptsToUninit (sp + 0x150#64) 16 ∗
            ptsTo dataPtr dq bs ∗
            PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
            ptsToUninit (sp + 0x2c0#64) 0x250 ∗
            ProstDecodeErrOwn block rb'.x0 4 ∗
            heap pa' sa' ∗ R)
          post) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ProstSubCursorOwn (sp + 0x518#64) (sp + 0x150#64) dataPtr bs rest ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full curM ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        heap curPhys curSlots ∗ R)
      post := by
  intro sp
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv158 := veneerAt_of_all deps.h_ven_ds (off := 0x158)
  have hv1c0 := veneerAt_of_all deps.h_ven_ds (off := 0x1c0)
  have hv1ec := veneerAt_of_all deps.h_ven_ds (off := 0x1ec)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_b)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hb160 : (sp + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb1e0 : (sp + 0x1e0#64).toNat + 224 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb2c0 : (sp + 0x2c0#64).toNat + 224 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb428 : (sp + 0x428#64).toNat + 224 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h428_nat : (sp + 0x428#64).toNat = sp.toNat + 0x428 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hal428 : (sp + 0x428#64).toNat % 8 = 0 := by rw [h428_nat]; omega
  have h1e0_nat : (sp + 0x1e0#64).toNat = sp.toNat + 0x1e0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hal1e0 : (sp + 0x1e0#64).toNat % 8 = 0 := by rw [h1e0_nat]; omega
  have hx29_sp : rb0.sp - 0x60#64 = sp + 0x520#64 := by
    dsimp only [sp]; bv_omega
  have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrest_max : rest.length ≤ deps.codec.maxWireLen := by omega
  have hmaxWire_lt62 : rest.length < 2 ^ 62 := Nat.lt_of_le_of_lt hrest_max deps.codec.h_maxWireLen_lt
  have hstep_p : deps.codec.stepPhys ≤ deps.topStepPhys := by
    dsimp only [SpqrDecodeStateDepsU.topStepPhys]; omega
  have hstep_s : deps.codec.stepSlots ≤ deps.topStepSlots := by
    dsimp only [SpqrDecodeStateDepsU.topStepSlots]; omega
  have hlin_slack : mode = .linear →
      deps.codec.stepPhys * rest.length + 6 * deps.codec.errPhys ≤ curPhys ∧
      deps.codec.stepSlots * rest.length + 6 * deps.codec.errSlots ≤ curSlots ∧
      deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤
        deps.topStepPhys * bs.length ∧
      deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤
        deps.topStepSlots * bs.length := by
    intro hm; subst hm
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
    have hsum_p : deps.topStepPhys * (bs.length - cur.length) + deps.codec.stepPhys * rest.length ≤
        deps.topStepPhys * bs.length := by
      have hmul : deps.codec.stepPhys * rest.length ≤ deps.topStepPhys * rest.length :=
        Nat.mul_le_mul_right _ hstep_p
      have hsum : deps.topStepPhys * (bs.length - cur.length) + deps.topStepPhys * rest.length ≤
          deps.topStepPhys * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hsum_s : deps.topStepSlots * (bs.length - cur.length) + deps.codec.stepSlots * rest.length ≤
        deps.topStepSlots * bs.length := by
      have hmul : deps.codec.stepSlots * rest.length ≤ deps.topStepSlots * rest.length :=
        Nat.mul_le_mul_right _ hstep_s
      have hsum : deps.topStepSlots * (bs.length - cur.length) + deps.topStepSlots * rest.length ≤
          deps.topStepSlots * bs.length := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    exact ⟨by omega, by omega, hsum_p, hsum_s⟩
  have hsplit := prostSubCursorOwn_split (sp + 0x518#64) (sp + 0x150#64) dataPtr dq bs rest
  dsimp only at hsplit
  sep_rw [hsplit]
  sym_open_inv
  have hrest_bs : rest.length ≤ bs.length := ‹_›
  have hdata_b : dataPtr.toNat + bs.length ≤ 2 ^ 64 := ‹_›
  have hrest_drop : rest = bs.drop (bs.length - rest.length) := ‹_›
  let curDataPtr := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
  sym_open_inv [PqRatchetStatePBOwn]
  simp only [BitVec.add_assoc]
  have hrb_sp := hcore.1; have hrb_x29 := hcore.2.1.trans hx29_sp
  have hrb_x22 := hcore.2.2.2.2.1; have hrb_x24 := hcore.2.2.2.2.2.2.1
  have hrb_x26 := hcore.2.2.2.2.2.2.2.1
  have hrb_eq : rb =
      { rb with
        sp := sp, x0 := wt.toU32.setWidth 64, x22 := sp + 0x160#64,
        x24 := sp + 0x1e0#64, x26 := nicheMinus2Word, x29 := sp + 0x520#64 } := by
    cases rb; dsimp only [sp] at hrb_sp hrb_x29 hrb_x22 hrb_x24 hrb_x26 ⊢
    subst hrb_sp hrb_x29 hrb_x22 hrb_x24 hrb_x26 hx0; rfl
  conv in regsOwn _ => rw [hrb_eq]
  rcases hinner : curM.inner with _ | ⟨⟨v0⟩⟩
  · -- Case A: `curM.inner = none`
    dsimp only [OptPqRatchetInnerPBOwn]
    sym_open_inv as ⟨inTail⟩
    have hinTail_len : inTail.length = 216 := ‹_›
    sep_rw [Entails.of_eq (split_scratch_250 sp)]
    · sym_steps to 0x158
      sym_bind_regs rb158
      have hcore158 : DecodeStateCoreRegs rb0 rb158 sretPtr :=
        core_step hcore rb158 (hsp := hrb_sp.symm) (hx29 := hx29_sp.symm.trans hcore.2.1.symm)
          (hx22 := hrb_x22.symm) (hx24 := hrb_x24.symm) (hx26 := hrb_x26.symm)
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (Reaches.materialize_uninit (sp + 0x430#64) 216 fun v1Tail0 hv1Tail0 => ?_)
      have hv1_def : (ptsToU64 (sp + 0x428#64) .full nicheMinus2Word ∗
          ptsTo (sp + 0x430#64) .full v1Tail0) ⊢
          V1StatePBOwn block (sp + 0x428#64) .full default := by
        dsimp only [V1StatePBOwn]
        have : (default : V1State).innerState = none := rfl
        rw [this]; dsimp only; simp only [BitVec.add_assoc]
        refine Entails.trans ?_ (sepExists_intro _ v1Tail0)
        exact pure_sepConj_intro_left ⟨hb428, hv1Tail0⟩ Entails.rfl
      sep_rw [hv1_def]
      have hv1_vec : v1MaxVecLen (default : V1State) + rest.length ≤ deps.codec.maxVecCap := by
        have : v1MaxVecLen (default : V1State) = 0 := rfl
        rw [this, Nat.zero_add]; exact Nat.le_trans hrest_max deps.h_maxWire_le_vec
      have ⟨hp_v1, hs_v1, hcan_v1⟩ :
          msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
            wt () default rest 100 ≤ curPhys ∧
          msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
            wt () default rest 100 ≤ curSlots ∧
          (mode = .canon → (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100).isSome = true) := by
        cases mode with
        | linear =>
          have ⟨hp_lin, hs_lin, _, _⟩ := hlin_slack rfl
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          exact ⟨Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega),
            Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega),
            fun h => nomatch h⟩
        | canon =>
          obtain ⟨_, _, _, subP, subS, rp, rs, _, _, _, hmc, _, _, _, _, hcp, hcs⟩ :=
            top_v1_canon_peel hcur_ne hdk_top hbud_top
          dsimp only [msgPhysNeedU, msgSlotsNeedU]
          rw [hmc]; dsimp only
          exact ⟨by omega, by omega, fun _ => rfl⟩
      have hneed_v1 : deps.v1MergeStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.1
      have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
      have hx1_428 : sp + 0x520#64 - 0xf8#64 = sp + 0x428#64 := by bv_omega
      have hx2_518 : sp + 0x520#64 - 8#64 = sp + 0x518#64 := by bv_omega
      sym_call (deps.merge_v1_ok wt (sp + 0x428#64) (sp + 0x518#64) (sp + 0x150#64)
        curDataPtr dq default rest curPhys curSlots hrest_max hv1_vec hcan_v1)
      sym_bind_regs rbAfterA
      have hcore_ret : DecodeStateCoreRegs rb0 rbAfterA sretPtr := core_after_call hcore158 hcs
      have hx25_ret : rbAfterA.x25 = 8#64 := hx25
      rcases hmv : mergeMessage V1State.mergeField wt default rest 100 with e | ⟨v', rest'⟩
      · -- Case A `.error e`
        dsimp only
        sym_open_inv as ⟨vErr, pa1, sa1, hpa_sub, hsa_sub⟩
        have hlin : mode = .linear := by
          cases mode with
          | linear => rfl
          | canon =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmv1, _⟩ := top_v1_canon_peel hcur_ne hdk_top hbud_top
            rw [hmv] at hmv1; cases hmv1
        subst hlin
        have ⟨_, _, hsum_p, hsum_s⟩ := hlin_slack rfl
        rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
        have herr_b := deps.codec.errPhys_bounds.1
        have herr_s := deps.codec.errSlots_bounds.1
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 4)]
        sym_open_inv
        have herr_nz : rb_ret.x0 ≠ 0#64 := ‹_›
        let errPtr := rb_ret.x0
        let Rerr : SepProp :=
          StackBelow sp deps.calleeStackU ∗
          ProstDecodeErrOwn block errPtr 4 ∗
          ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
          ptsToUninit (sp + 0x150#64) 16 ∗
          ptsTo curDataPtr dq rest ∗
          ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
          OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
          OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
          ptsToU64 (sp + 0x1e0#64) .full nicheMinus3Word ∗
          ptsTo (sp + 0x1e8#64) .full inTail ∗
          ptsToUninit (sp + 0x3a8#64) 0x80 ∗
          ptsToUninit (sp + 0x508#64) 8 ∗
          heap pa1 sa1 ∗ R
        refine Reaches.mono_pre (by dsimp only [Rerr, errPtr]; sep_perm)
          (tag3_copy_15c_to_1b4 sretPtr post deps rb0 rbAfterA vErr Rerr
            hsp0 hsp_b hcore_ret hx25_ret fun rawErr Herr rb1b4
              hrawErr_len hrawErr_rebuild hcore1b4 hx25_1b4 hx0_1b4 => ?_)
        dsimp only [Rerr]
        have hrb1b4_eq : rb1b4 = { rb1b4 with sp := sp, x0 := errPtr } := by
          have hs := hcore1b4.1
          cases rb1b4; dsimp only [sp, errPtr] at hs hx0_1b4 ⊢; subst hs hx0_1b4; rfl
        conv in regsOwn _ => rw [hrb1b4_eq]
        sym_steps to 0x1b4
        sym_branch hcbz_err
        · exfalso; exact herr_nz (eq_of_beq hcbz_err)
        · sym_steps to 0x1c0
          sep_rw [hrawErr_rebuild (sp + 0x2c0#64) hb2c0]
          sym_bind_regs rb1c0
          have hcore1c0 : DecodeStateCoreRegs rb0 rb1c0 sretPtr :=
            core_step hcore1b4 rb1c0 (hsp := hcore1b4.1.symm)
          have hneed_drop : deps.dropInnerStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.2.2.2 rfl
          sym_call (deps.drop_opt_inner_ok rfl (sp + 0x2c0#64) vErr pa1 sa1)
          sym_open_inv as ⟨pa2⟩
          sym_steps to 0x1c8
          sym_branch hcbz_err2
          · sym_steps to 0x740
            sym_bind_regs rb740
            have hcore740 : DecodeStateCoreRegs rb0 rb740 sretPtr := core_after_call hcore1c0 hcs
            have hx25_740 : rb740.x25 = 8#64 := hx25_1b4
            have hu2 : ptsToU64 (sp + 0x3a0#64) .full (sp + 0x1e0#64) ⊢ |==> ptsToUninit (sp + 0x3a0#64) 8 := by
              simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (sp + 0x3a0#64) (leBytes64 (sp + 0x1e0#64))
            have hu3 : ptsTo (sp + 0x428#64) .full rawErr ⊢ |==> ptsToUninit (sp + 0x428#64) 224 := by
              simpa [hrawErr_len] using ptsTo_uninit_of_full (sp + 0x428#64) rawErr
            refine Reaches.bupd_left
              (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _))) ?_
            refine Reaches.bupd_left
              (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu3) (bupd_frame_r _ _))) ?_
            sep_rw [Entails.of_eq (join_scratch_250 sp)]
            have hrej := prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop
            dsimp only at hrej
            sep_rw [hrej]
            have hpq_err : (OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
                OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
                (ptsToU64 (sp + 0x1e0#64) .full nicheMinus3Word ∗ ptsTo (sp + 0x1e8#64) .full inTail)) ⊢
                PqRatchetStatePBOwn block (sp + 0x160#64) .full curM := by
              unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
              rw [hinner]; dsimp only; simp only [BitVec.add_assoc]
              refine pure_sepConj_intro_left hb160 (sepConj_mono_right _ (sepConj_mono_right _ ?_))
              refine Entails.trans ?_ (sepExists_intro _ inTail)
              exact pure_sepConj_intro_left ⟨hb1e0, hinTail_len⟩ Entails.rfl
            sep_rw [hpq_err]
            have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
              change PqRatchetState.mergeField curM 3#32 wt rest 100 = .error e
              simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
            dsimp only [msgPhysNeedU, mergePhysNeed] at hpa_sub; rw [hmv] at hpa_sub; dsimp only at hpa_sub
            dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_sub; rw [hmv] at hsa_sub; dsimp only at hsa_sub
            dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
            exact Reaches.mono_pre (by sep_perm)
              (herr_cont rfl curM e pa2 sa1 rb740 hmf_err hcore740 hx25_740
                (by omega) (by omega)
                (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
                (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega))
      · -- Case A `.ok (v', rest')`
        dsimp only
        sym_open_inv as ⟨pa1, sa1, hrx0, hpa_sub, hsa_sub⟩
        have ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
        have hrest'_le : rest'.length ≤ rest.length := Nat.le_of_lt hrest'_lt
        have hadv := prostSubCursorOwn_advance (sp + 0x518#64) (sp + 0x150#64) dataPtr dq bs rest rest'
          hrest_bs hdata_b hrest_drop hrest'_le hrest'_drop
        dsimp only at hadv
        sep_rw [hadv]
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (tag3_copy_15c_to_1b4 sretPtr post deps rb0 rbAfterA v' _
            hsp0 hsp_b hcore_ret hx25_ret fun rawV1 Hv1 rb1b4
              hrawV1_len hrawV1_rebuild hcore1b4 hx25_1b4 hx0_1b4 => ?_)
        have hx0_z : rb1b4.x0 = 0#64 := hx0_1b4.trans hrx0
        have hrb1b4_eq : rb1b4 = { rb1b4 with x0 := 0#64 } := by
          cases rb1b4; subst hx0_z; rfl
        conv in regsOwn _ => rw [hrb1b4_eq]
        sym_steps to 0x1b4
        sym_branch hcbz_ok
        · sym_bind_regs rb5e8
          have hcore5e8 : DecodeStateCoreRegs rb0 rb5e8 sretPtr := core_step hcore1b4 rb5e8
          have hu_in : (ptsToU64 (sp + 0x1e0#64) .full nicheMinus3Word ∗ ptsTo (sp + 0x1e8#64) .full inTail) ⊢
              |==> ptsToUninit (sp + 0x1e0#64) 224 := by
            have hj := (ptsTo_append (addr := sp + 0x1e0#64) (dq := .full)
              (bs1 := leBytes64 nicheMinus3Word) (bs2 := inTail)
              (by rw [length_leBytes64, hinTail_len]; decide)).symm
            rw [length_leBytes64, BitVec.add_assoc,
                show (0x1e0#64 + 8#64 : BitVec 64) = 0x1e8#64 from rfl] at hj
            change (ptsTo (sp + 0x1e0#64) .full _ ∗ ptsTo (sp + 0x1e8#64) .full _) ⊢ _
            rw [hj]
            have hl : (leBytes64 nicheMinus3Word ++ inTail).length = 224 := by
              rw [List.length_append, length_leBytes64, hinTail_len]
            simpa [hl] using ptsTo_uninit_of_full (sp + 0x1e0#64) (leBytes64 nicheMinus3Word ++ inTail)
          refine Reaches.bupd_left
            (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu_in) (bupd_frame_r _ _))) ?_
          have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
              .ok ({ curM with inner := some (.v1 v') }, rest') := by
            change PqRatchetState.mergeField curM 3#32 wt rest 100 = _
            simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
          have hv_le := deps.merge_v1_vec_le hmv
          have hdef0 : v1MaxVecLen (default : V1State) = 0 := rfl
          have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤
              pqMaxVecLen curM + rest.length := by
            dsimp only [pqMaxVecLen]; rw [hdef0] at hv_le; omega
          have hbud_next : TopLoopBudgetU deps bs physAvail slotsAvail
              { curM with inner := some (.v1 v') } rest' pa1 sa1 := by
            cases mode with
            | linear =>
              rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
              dsimp only [msgPhysNeedU, mergePhysNeed] at hpa_sub; rw [hmv] at hpa_sub; dsimp only at hpa_sub
              dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_sub; rw [hmv] at hsa_sub; dsimp only at hsa_sub
              have hp_adv : deps.topStepPhys * (bs.length - cur.length) +
                  deps.codec.stepPhys * (rest.length - rest'.length) ≤
                  deps.topStepPhys * (bs.length - rest'.length) := by
                have hm := Nat.mul_le_mul_right (rest.length - rest'.length) hstep_p
                have hs : deps.topStepPhys * (bs.length - cur.length) +
                    deps.topStepPhys * (rest.length - rest'.length) ≤
                    deps.topStepPhys * (bs.length - rest'.length) := by
                  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
                omega
              have hs_adv : deps.topStepSlots * (bs.length - cur.length) +
                  deps.codec.stepSlots * (rest.length - rest'.length) ≤
                  deps.topStepSlots * (bs.length - rest'.length) := by
                have hm := Nat.mul_le_mul_right (rest.length - rest'.length) hstep_s
                have hs : deps.topStepSlots * (bs.length - cur.length) +
                    deps.topStepSlots * (rest.length - rest'.length) ≤
                    deps.topStepSlots * (bs.length - rest'.length) := by
                  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
                omega
              exact ⟨hp_need, hs_need, by omega, by omega⟩
            | canon =>
              obtain ⟨_, totP, totS, subP, subS, rp, rs, v1, r1, htot, hmc, hmv1, hnext, htP, htS, hcp, hcs⟩ :=
                top_v1_canon_peel hcur_ne hdk_top hbud_top
              rw [hmv] at hmv1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmv1
              rcases hmv1 with ⟨rfl, rfl⟩
              dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
              rw [hmc] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
              exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by omega, by omega⟩
          exact Reaches.mono_pre (by sep_perm)
            (tag3_none_install5e8 deps sretPtr dataPtr dq bs cur rest wt curM
              physAvail slotsAvail R post rb0 rb5e8 v' rest' rawV1 Hv1 pa1 sa1
              hsp0 hsp_b hmf_ok hrest'_le hrest'_drop hvec_next hbud_next
              hrawV1_len hrawV1_rebuild hcore5e8 hx25_1b4 rfl hok_cont)
  · -- Case B: `curM.inner = some (.v1 v0)`
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hnone := (top_v1_canon_peel hcur_ne hdk_top hbud_top).1
        rw [hinner] at hnone; nomatch hnone
    subst hlin
    have ⟨hp_lin, hs_lin, hsum_p, hsum_s⟩ := hlin_slack rfl
    rcases hbud_top with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    have herr_b := deps.codec.errPhys_bounds.1
    have herr_s := deps.codec.errSlots_bounds.1
    dsimp only [OptPqRatchetInnerPBOwn]
    sep_rw [v1StatePBOwn_peek_word0 block (sp + 0x1e0#64) v0]
    sym_open_inv as ⟨w0, Rv0⟩
    have hw0_ne : w0 + 3#64 ≠ 0#64 := ‹_›
    have hv0_re : (ptsToU64 (sp + 0x1e0#64) .full w0 ∗ Rv0) ⊢
        V1StatePBOwn block (sp + 0x1e0#64) .full v0 := ‹_›
    sym_steps to 0x148
    sym_branch hne_m3
    · sep_rw [hv0_re]
      sym_steps to 0x1ec
      sym_bind_regs rb1ec
      have hcore1ec : DecodeStateCoreRegs rb0 rb1ec sretPtr :=
        core_step hcore rb1ec (hsp := hrb_sp.symm) (hx29 := hx29_sp.symm.trans hcore.2.1.symm)
          (hx22 := hrb_x22.symm) (hx24 := hrb_x24.symm) (hx26 := hrb_x26.symm)
      have hv0_vec : v1MaxVecLen v0 + rest.length ≤ deps.codec.maxVecCap := by
        have hcur_eq : pqMaxVecLen curM = v1MaxVecLen v0 := by dsimp only [pqMaxVecLen]; rw [hinner]
        omega
      have hp_v1 : msgPhysNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4
          wt () v0 rest 100 ≤ curPhys :=
        Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega)
      have hs_v1 : msgSlotsNeedU .linear V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4
          wt () v0 rest 100 ≤ curSlots :=
        Nat.le_trans (mergePhysNeed_le_linear _ _ _ _ _ _ _ _) (by omega)
      have hneed_v1 : deps.v1MergeStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.1
      have hwt_tr : (wt.toU32.setWidth 64).truncate 8 = wt.toU32.truncate 8 := by cases wt <;> rfl
      have hx2_518 : sp + 0x520#64 - 8#64 = sp + 0x518#64 := by bv_omega
      sym_call (deps.merge_v1_ok wt (sp + 0x1e0#64) (sp + 0x518#64) (sp + 0x150#64)
        curDataPtr dq v0 rest curPhys curSlots hrest_max hv0_vec (fun h => nomatch h))
      rcases hmv : mergeMessage V1State.mergeField wt v0 rest 100 with e | ⟨v', rest'⟩
      · -- Case B `.error e`
        dsimp only
        sym_open_inv as ⟨vErr, pa1, sa1, hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 4)]
        sym_open_inv
        have herr_nz : rb_ret.x0 ≠ 0#64 := ‹_›
        sym_branch hcbz_err
        · exfalso; exact herr_nz (eq_of_beq hcbz_err)
        · sym_steps to 0x740
          sym_bind_regs rb740
          have hcore740 : DecodeStateCoreRegs rb0 rb740 sretPtr := core_after_call hcore1ec hcs
          have hrej := prostSubCursorOwn_rejoin_ptsTo dataPtr dq bs rest hrest_bs hdata_b hrest_drop
          dsimp only at hrej
          sep_rw [hrej]
          have hpq_err : (OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
              OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
              V1StatePBOwn block (sp + 0x1e0#64) .full vErr) ⊢
              PqRatchetStatePBOwn block (sp + 0x160#64) .full { curM with inner := some (.v1 vErr) } := by
            unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
            simp only [BitVec.add_assoc]
            exact pure_sepConj_intro_left hb160 Entails.rfl
          sep_rw [hpq_err]
          have hmf_err : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT = .error e := by
            change PqRatchetState.mergeField curM 3#32 wt rest 100 = .error e
            simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
          dsimp only [msgPhysNeedU, mergePhysNeed] at hpa_sub; rw [hmv] at hpa_sub; dsimp only at hpa_sub
          dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_sub; rw [hmv] at hsa_sub; dsimp only at hsa_sub
          dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU] at hp_need hs_need
          exact Reaches.mono_pre (by sep_perm)
            (herr_cont rfl { curM with inner := some (.v1 vErr) } e pa1 sa1 rb740
              hmf_err hcore740 hx25 (by omega) (by omega)
              (by dsimp only [SpqrDecodeStateDepsU.physNeedU]; omega)
              (by dsimp only [SpqrDecodeStateDepsU.slotsNeedU]; omega))
      · -- Case B `.ok (v', rest')`
        dsimp only
        sym_open_inv as ⟨pa1, sa1, hrx0, hpa_sub, hsa_sub⟩
        have ⟨hrest'_lt, hrest'_drop⟩ := mergeMessage_suffix hmv
        have hrest'_le : rest'.length ≤ rest.length := Nat.le_of_lt hrest'_lt
        have hadv := prostSubCursorOwn_advance (sp + 0x518#64) (sp + 0x150#64) dataPtr dq bs rest rest'
          hrest_bs hdata_b hrest_drop hrest'_le hrest'_drop
        dsimp only at hadv
        sep_rw [hadv]
        conv in regsOwn _ => rw [regs_with_x0 (h0 := hrx0)]
        sym_steps to 0x1f0
        sym_branch hcbz_ok
        · sym_bind_regs rb640
          have hcore640 : DecodeStateCoreRegs rb0 rb640 sretPtr := core_after_call hcore1ec hcs
          have hpq_ok : (OptVersionNegotiationPBOwn block (sp + 0x160#64) .full curM.versionNegotiation ∗
              OptChainPBOwn block (sp + 0x190#64) .full curM.chain ∗
              V1StatePBOwn block (sp + 0x1e0#64) .full v') ⊢
              PqRatchetStatePBOwn block (sp + 0x160#64) .full { curM with inner := some (.v1 v') } := by
            unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
            simp only [BitVec.add_assoc]
            exact pure_sepConj_intro_left hb160 Entails.rfl
          sep_rw [hpq_ok]
          have hmf_ok : PqRatchetState.mergeField curM 3#32 wt rest RECURSION_LIMIT =
              .ok ({ curM with inner := some (.v1 v') }, rest') := by
            change PqRatchetState.mergeField curM 3#32 wt rest 100 = _
            simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge, hinner, hmv, Bind.bind, Except.bind]
          have hv_le := deps.merge_v1_vec_le hmv
          have hvec_next : pqMaxVecLen { curM with inner := some (.v1 v') } + rest'.length ≤
              pqMaxVecLen curM + rest.length := by
            dsimp only [pqMaxVecLen]; rw [hinner]; exact hv_le
          dsimp only [msgPhysNeedU, mergePhysNeed] at hpa_sub; rw [hmv] at hpa_sub; dsimp only at hpa_sub
          dsimp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hsa_sub; rw [hmv] at hsa_sub; dsimp only at hsa_sub
          have hp_adv : deps.topStepPhys * (bs.length - cur.length) +
              deps.codec.stepPhys * (rest.length - rest'.length) ≤
              deps.topStepPhys * (bs.length - rest'.length) := by
            have hm := Nat.mul_le_mul_right (rest.length - rest'.length) hstep_p
            have hs : deps.topStepPhys * (bs.length - cur.length) +
                deps.topStepPhys * (rest.length - rest'.length) ≤
                deps.topStepPhys * (bs.length - rest'.length) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
            omega
          have hs_adv : deps.topStepSlots * (bs.length - cur.length) +
              deps.codec.stepSlots * (rest.length - rest'.length) ≤
              deps.topStepSlots * (bs.length - rest'.length) := by
            have hm := Nat.mul_le_mul_right (rest.length - rest'.length) hstep_s
            have hs : deps.topStepSlots * (bs.length - cur.length) +
                deps.topStepSlots * (rest.length - rest'.length) ≤
                deps.topStepSlots * (bs.length - rest'.length) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
            omega
          exact Reaches.mono_pre (by sep_perm)
            (hok_cont { curM with inner := some (.v1 v') } rest' pa1 sa1 rb640
              hmf_ok hrest'_le hrest'_drop hvec_next rfl hcore640 hx25
              ⟨hp_need, hs_need, by omega, by omega⟩)
    · exfalso; exact hw0_ne (eq_of_beq (Bool.not_eq_false' _ ▸ hne_m3))

end Tag3

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3
