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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `mergeLoopBin` Helpers & `Vec<ChainEpoch>` Copy/Push (`ProtoDecodeStateChainEpochPush`)

Provides polymorphic `mergeLoopBin` / `mergeMessage` step lemmas, scratch-register rewrite helpers,
`epochDirection_expose_cap`, and `0-sorry` symbolic execution lemmas `ep_copy28c` / `ep_push27c`
(`0x27c..0x2e0`, `0x4cc..0x4d4`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_merge_step bupd_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB ChainEpochPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep
  decodeKey_length_lt mergeLoopBin mergeLoopBin_fuel)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn EpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom ProstSubCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all
  mergeMessage_of_bin_none mergeMessage_of_bin_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (ofNat_eq_iff mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chainEpochPBOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode MaybeZeroCapByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (chainEpochPBSliceOwn_append_singleton
  SpqrDecodeStateDepsU growEpochCostP growEpochCostS DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  ds_sp_bounds reaches_bupd_head ptsTo_112_q128 uninit_112_q128 ChainFlexOwn)

/-! ## 1. Polymorphic Pure `mergeLoopBin` / `mergeMessage` Step Lemmas & Register Setters -/

theorem mergeMessage_err_of_eof {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hle_lim : cur.length ≤ rest0.length - len.toNat) (hne_lim : cur.length ≠ rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [mergeLoopBin.eq_def]; simp [hle_lim, hne_lim]
  exact mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl)

theorem mergeMessage_ok_of_exit {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (heq_lim : cur.length = rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .ok (curM, rest0.drop len.toNat) := by
  have hsome_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = some curM := by
    rw [mergeLoopBin.eq_def]; simp [heq_lim]
  exact mergeMessage_of_bin_some hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hsome_cur]; rfl)

theorem mergeMessage_err_of_dk {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk_err : (decodeKey cur).toOption = none)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk_err]
  exact mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl)

theorem mergeMessage_err_of_field {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur rest : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {depth' : Nat} {ef : DecodeErr}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_f : mf curM tag wt_f rest depth' = .error ef)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk, herr_f, Except.toOption]
  exact mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl)

theorem mergeLoopBin_step_ok {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM nextM : M} {rest0 cur rest rest' : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {depth' : Nat}
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hok_f : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
  have hlt1 := decodeKey_length_lt hdk; have hle2 := (hmf curM tag wt_f depth').length_le hok_f
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hstep : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
    rw [hf', mergeLoopBin.eq_def]
    simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk, hok_f, Except.toOption]
    exact mergeLoopBin_fuel hmf _ rest' _ f' _ nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)
  exact hloop_eq.trans hstep

theorem regs_set_x0 {r : MachineRegs} {v : BitVec 64} (h : r.x0 = v) : r = { r with x0 := v } := by
  cases r; dsimp only at h; rw [h]

theorem regs_set_x0_x1 {r : MachineRegs} {v0 v1 : BitVec 64} (h0 : r.x0 = v0) (h1 : r.x1 = v1) :
    r = { r with x0 := v0, x1 := v1 } := by
  cases r; dsimp only at h0 h1; rw [h0, h1]

theorem regs_set_x25_x20 {r : MachineRegs} {v25 v20 : BitVec 64}
    (h25 : r.x25 = v25) (h20 : r.x20 = v20) : r = { r with x25 := v25, x20 := v20 } := by
  cases r; dsimp only at h25 h20; rw [h25, h20]

theorem regs_set_x25_x27_x20 {r : MachineRegs} {v25 v27 v20 : BitVec 64}
    (h25 : r.x25 = v25) (h27 : r.x27 = v27) (h20 : r.x20 = v20) :
    r = { r with x25 := v25, x27 := v27, x20 := v20 } := by
  cases r; dsimp only at h25 h27 h20; rw [h25, h27, h20]

theorem regs_set_ep_disp {r : MachineRegs} {v0 v1 v25 v27 v20 : BitVec 64}
    (h0 : r.x0 = v0) (h1 : r.x1 = v1) (h25 : r.x25 = v25) (h27 : r.x27 = v27) (h20 : r.x20 = v20) :
    r = { r with x0 := v0, x1 := v1, x25 := v25, x27 := v27, x20 := v20 } := by
  cases r; dsimp only at h0 h1 h25 h27 h20; rw [h0, h1, h25, h27, h20]

theorem epochDirection_expose_cap (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ R_ed : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed ∗
        ⌜(ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ⊢
          EpochDirectionPBOwn block ptr .full pb⌝ := by
  unfold EpochDirectionPBOwn; apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hb56, hpad⟩
  conv in SpqrByteVecOwn block ptr .full pb.next => unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap63, hnz, hbbnd⟩
  dsimp only [ptsToU64]
  let R_ed :=
    ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
    ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 pb.next.length)) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full pb.next ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 pb.next.length) (cap - pb.next.length) ∗ block bufPtr cap
        else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.prev ∗
    ptsToU32 (ptr + 0x30#64) .full pb.ctr ∗ ptsTo (ptr + 0x34#64) .full pad
  have hback : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ⊢
      EpochDirectionPBOwn block ptr .full pb := by
    unfold EpochDirectionPBOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left ⟨hb56, hpad⟩ ?_
    have hv1 : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 pb.next.length)) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full pb.next ∗
           (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 pb.next.length) (cap - pb.next.length) ∗ block bufPtr cap
            else emp))) ⊢ SpqrByteVecOwn block ptr .full pb.next := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left ⟨hb24, hle, hcap63, hnz, hbbnd⟩ Entails.rfl
    dsimp only [R_ed]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ hv1)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ R_ed)
  refine pure_sepConj_intro_left hcap63 ?_
  refine Entails.trans (by dsimp only [R_ed]; sep_perm : _ ⊢ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ?_
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (Carbon.sepConj_emp _).symm)
    (sepConj_mono_right _ (Carbon.pure_intro hback)))

/-! ## 2. `Vec<ChainEpochPB>` Copy & Push (`0x27c..0x2e0`, `0x4cc..0x4d4`) -/

section ChainEpochPush

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

abbrev ChainOk204At (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB) (rest_f : List (BitVec 8))
    (limit_ch : BitVec 64) (rb0 : MachineRegs) : Prop :=
  ∀ (ep : ChainEpochPB) (rest_f' : List (BitVec 8)) (pa' sa' : Nat) (rb204 : MachineRegs),
    ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f') →
    rest_f'.length < rest_f.length →
    (mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa') →
    (mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa') →
    DecodeStateCoreRegs rb0 rb204 sretPtr →
    rb204.x20 = limit_ch →
    rb204.x25 = 8#64 →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x204#64)
      (ctx ∗ regsOwn rb204 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f' ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64)
          { curCh with links := curCh.links ++ [ep] } ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa' sa' ∗ R_ch)
      post

theorem ep_copy28c (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB) (ep : ChainEpochPB)
    (rest_f rest_f' : List (BitVec 8)) (limit_ch : BitVec 64)
    (cap' : Nat) (bufPtr' : BitVec 64) (pa' sa' : Nat) (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx20 : rb.x20 = limit_ch) (hx25 : rb.x25 = BitVec.ofNat 64 curCh.links.length)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length)
    (hcap_lt : curCh.links.length < cap') (hcap63 : cap' * 112 < 2 ^ 63)
    (hbnz : bufPtr' ≠ 0#64) (hbal : bufPtr'.toNat % 8 = 0)
    (hbbnd : bufPtr'.toNat + cap' * 112 ≤ 2 ^ 64)
    (hexact' : (mode == .canon) = true → cap' = 4)
    (hlin_bud : mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa')
    (hcan_bud : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa')
    (hok204 : ChainOk204At deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f limit_ch rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f' ∗
        ptsTo dataPtr dq bs ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x190#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x198#64) .full bufPtr' ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x1a0#64) .full (BitVec.ofNat 64 curCh.links.length) ∗
        ChainEpochPBSliceOwn block bufPtr' .full curCh.links ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112)) ((cap' - curCh.links.length) * 112) ∗
        block bufPtr' (cap' * 112) ∗
        MaybeZeroCapByteVecOwn fr block ((rb0.sp - 0x580#64) + 0x1a8#64) curCh.nextRoot ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x1c0#64) .full curCh.currentEpoch ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x1c8#64) .full curCh.sendEpoch ∗
        OptChainParamsPBOwn ((rb0.sp - 0x580#64) + 0x1d0#64) .full curCh.params ∗
        ptsToU32 ((rb0.sp - 0x580#64) + 0x1dc#64) .full curCh.direction ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ep ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa' sa' ∗ R_ch)
      post := by
  have _hcode := deps.h_code_ds
  have hsp_b := ds_sp_bounds hsp0 hsp_bound
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := hsp_b.1
  have hb190 := hsp_b.2.2.2.2.1
  have hb2c0 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  let dst := bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112)
  have hdst_bnd : dst.toNat + 112 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have husplit : ptsToUninit dst ((cap' - curCh.links.length) * 112) =
      (ptsToUninit dst 112 ∗ ptsToUninit (dst + BitVec.ofNat 64 112) ((cap' - (curCh.links.length + 1)) * 112)) := by
    have hrem : (cap' - curCh.links.length) * 112 = 112 + (cap' - (curCh.links.length + 1)) * 112 := by
      have : cap' - curCh.links.length = 1 + (cap' - (curCh.links.length + 1)) := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hrem]
    exact (ptsToUninit_merge_step (base := dst) (m := 112) (n := (cap' - (curCh.links.length + 1)) * 112) (by omega)).symm
  sep_rw [Entails.of_eq husplit,
          relocatable_chainEpochPBOwn block ep ((rb0.sp - 0x580#64) + 0x2c0#64) hb2c0]
  sym_open_inv as ⟨epBytes, H_ep, hep_len, hmk_ep⟩
  have hsrc_q := ptsTo_112_q128 ((rb0.sp - 0x580#64) + 0x2c0#64) epBytes hep_len
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x2f0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x40#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x50#64 = (rb0.sp - 0x580#64) + 0x310#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x60#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl] at hsrc_q
  sep_rw [Entails.of_eq hsrc_q, Entails.of_eq (uninit_112_q128 dst)]
  conv in regsOwn _ =>
    rw [regs_set_x25_x20 hx25 hx20,
        regs_ds_norm (rb := { rb with x25 := BitVec.ofNat 64 curCh.links.length, x20 := limit_ch }) hcore]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x198#64) .full bufPtr' => dsimp only [ptsToU64]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x1a0#64) .full _ => dsimp only [ptsToU64]
  sym_steps to 0x29c
  have hmadd : bufPtr' + BitVec.ofNat 64 curCh.links.length * BitVec.zeroExtend 64 (BitVec.truncate 32 0x70#64) = dst := by
    dsimp only [dst]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 0x70#64)).toNat = 112 from rfl]
    omega
  conv in regsOwn _ => rw [hmadd]
  sym_steps to 0x204; sym_bind_regs rb204
  have hdst_pts := (ptsTo_112_q128 dst epBytes hep_len).symm
  sep_rw [Entails.of_eq hdst_pts, Entails.of_eq hsrc_q.symm, hmk_ep dst hdst_bnd,
          chainEpochPBSliceOwn_append_singleton block .full curCh.links ep bufPtr']
  have hsrc_uninit : (ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full epBytes ∗
      ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0) ⊢
      |==> ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 := by
    have hu70 : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full epBytes ⊢
        |==> ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x70 := by
      simpa [hep_len] using ptsTo_uninit_of_full ((rb0.sp - 0x580#64) + 0x2c0#64) epBytes
    have hm160 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x70 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 =
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 := by
      have h := ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 0x70) (n := 0xf0) (by decide)
      rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 0x70) = 0x330#64 from rfl] at h
    exact Entails.trans (sepConj_mono_left _ hu70)
      (Entails.trans (Carbon.bupd_frame_r _ _) (bupd_mono (Entails.of_eq hm160)))
  refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hsrc_uninit ?_
  have hlen_inc : BitVec.ofNat 64 curCh.links.length + 1#64 = BitVec.ofNat 64 (curCh.links ++ [ep]).length := by
    rw [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdst_next : dst + BitVec.ofNat 64 112 = bufPtr' + BitVec.ofNat 64 ((curCh.links ++ [ep]).length * 112) := by
    dsimp only [dst]; rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hch_fold : (ptsToU64 ((rb0.sp - 0x580#64) + 0x190#64) .full (BitVec.ofNat 64 cap') ∗
      ptsTo ((rb0.sp - 0x580#64) + 0x198#64) .full (leBytes64 bufPtr') ∗
      ptsTo ((rb0.sp - 0x580#64) + 0x1a0#64) .full (leBytes64 (BitVec.ofNat 64 curCh.links.length + 1#64)) ∗
      ChainEpochPBSliceOwn block bufPtr' .full (curCh.links ++ [ep]) ∗
      ptsToUninit (dst + BitVec.ofNat 64 112) ((cap' - (curCh.links.length + 1)) * 112) ∗
      block bufPtr' (cap' * 112) ∗
      MaybeZeroCapByteVecOwn fr block ((rb0.sp - 0x580#64) + 0x1a8#64) curCh.nextRoot ∗
      ptsToU64 ((rb0.sp - 0x580#64) + 0x1c0#64) .full curCh.currentEpoch ∗
      ptsToU64 ((rb0.sp - 0x580#64) + 0x1c8#64) .full curCh.sendEpoch ∗
      OptChainParamsPBOwn ((rb0.sp - 0x580#64) + 0x1d0#64) .full curCh.params ∗
      ptsToU32 ((rb0.sp - 0x580#64) + 0x1dc#64) .full curCh.direction) ⊢
      ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64)
        { curCh with links := curCh.links ++ [ep] } := by
    rw [hlen_inc, hdst_next]
    unfold ChainFlexOwn
    refine Entails.trans ?_ (sepExists_intro _ cap')
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    have hcap_nz : cap' ≠ 0 := by omega
    have hlen_app : (curCh.links ++ [ep]).length = curCh.links.length + 1 := by simp
    simp only [hcap_nz, ↓reduceIte, hlen_app]
    rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 8#64 = (rb0.sp - 0x580#64) + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x1a0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x1a8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = (rb0.sp - 0x580#64) + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
    refine pure_sepConj_intro_left
      ⟨hb190, by omega, hcap63, hbnz, hbal, hbbnd, fun hc => by simp [hexact' hc]⟩ ?_
    dsimp only [ptsToU64]; sep_perm
  sep_rw [hch_fold]
  exact Reaches.mono_pre (by sep_perm)
    (hok204 ep rest_f' pa' sa' rb204 hmf hlt_rf hlin_bud hcan_bud (decodeCore_step hcore rb204) rfl rfl)

theorem ep_push27c (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB) (ep : ChainEpochPB)
    (rest_f rest_f' : List (BitVec 8)) (limit_ch : BitVec 64)
    (pa_ep sa_ep : Nat) (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx20 : rb.x20 = limit_ch)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hlin_bud : mode = .linear →
      deps.growEpochPhys ≤ pa_ep ∧ deps.growEpochSlots ≤ sa_ep ∧
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep - deps.growEpochPhys ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep - deps.growEpochSlots)
    (hcan_bud : mode = .canon →
      curCh.links.length < 4 ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) ≤ sa_ep)
    (hok204 : ChainOk204At deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr curCh rest_f limit_ch rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x27c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ProstSubCursorOwn ((rb0.sp - 0x580#64) + 0x518#64) ((rb0.sp - 0x580#64) + 0x150#64) dataPtr bs rest_f' ∗
        ptsTo dataPtr dq bs ∗
        ChainFlexOwn (mode == .canon) fr block ((rb0.sp - 0x580#64) + 0x190#64) curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full ep ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa_ep sa_ep ∗ R_ch)
      post := by
  have _hcode := deps.h_code_ds
  have hv4d0 := veneerAt_of_all deps.h_ven_ds (off := 0x4d0)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hneed_grow : deps.growEpochStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.2.2.1
  dsimp only [ChainFlexOwn]
  sym_open_inv as ⟨cap, bufPtr, hb190, hle_cap, hcap63, hbnz, hbal, hbbnd, hexact⟩
  rw [show ((rb0.sp - 0x580#64) + 0x190#64) + 8#64 = (rb0.sp - 0x580#64) + 0x198#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x10#64 = (rb0.sp - 0x580#64) + 0x1a0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x1a8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x40#64 = (rb0.sp - 0x580#64) + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x190#64) + 0x4c#64 = (rb0.sp - 0x580#64) + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
  conv in regsOwn _ =>
    rw [show rb = { rb with x20 := limit_ch } by cases rb; dsimp only at hx20; rw [hx20],
        regs_ds_norm (rb := { rb with x20 := limit_ch }) hcore]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x190#64) .full _ => dsimp only [ptsToU64]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x1a0#64) .full _ => dsimp only [ptsToU64]
  sym_steps to 0x288; sym_branch heq_cap
  · have hcap_eq : curCh.links.length = cap :=
      (ofNat_eq_iff (by omega) (by omega)).mp (by simpa using heq_cap)
    subst hcap_eq
    have hcan_nil : mode = .canon → curCh.links = [] := by
      intro hm; subst hm
      have hcap0 := hexact (show (BudgetMode.canon == BudgetMode.canon) = true from rfl)
      have hlt4 := (hcan_bud rfl).1
      have hlen0 : curCh.links.length = 0 := by split_ifs at hcap0 <;> omega
      exact List.eq_nil_of_length_eq_zero hlen0
    have ⟨hgp, hgs⟩ : growEpochCostP mode deps.growEpochPhys ≤ pa_ep ∧
        growEpochCostS mode deps.growEpochSlots ≤ sa_ep := by
      cases mode with
      | linear => exact ⟨(hlin_bud rfl).1, (hlin_bud rfl).2.1⟩
      | canon =>
        have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
        have ⟨_, hp, hs⟩ := hcan_bud rfl
        simp only [hlen0, ↓reduceIte] at hp hs
        dsimp only [growEpochCostP, growEpochCostS]
        exact ⟨by omega, by omega⟩
    have hif_eq : (if curCh.links.length = 0 then emp
        else ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗
          (if Dfrac.full = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (curCh.links.length * 112))
               ((curCh.links.length - curCh.links.length) * 112) ∗
             block bufPtr (curCh.links.length * 112)
           else emp)) =
        (if curCh.links.length = 0 then emp
         else ChainEpochPBSliceOwn block bufPtr .full curCh.links ∗
           block bufPtr (curCh.links.length * 112)) := by
      simp only [↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]
    rw [hif_eq]
    have hback190 : ptsTo ((rb0.sp - 0x580#64) + 0x190#64) .full (leBytes64 (BitVec.ofNat 64 curCh.links.length)) =
        ptsToU64 ((rb0.sp - 0x580#64) + 0x190#64) .full (BitVec.ofNat 64 curCh.links.length) := rfl
    have hback1a0 : ptsTo ((rb0.sp - 0x580#64) + 0x1a0#64) .full (leBytes64 (BitVec.ofNat 64 curCh.links.length)) =
        ptsToU64 ((rb0.sp - 0x580#64) + 0x1a0#64) .full (BitVec.ofNat 64 curCh.links.length) := rfl
    rw [hback190, hback1a0]
    sym_steps to 0x4d0
    have hb190_24 : ((rb0.sp - 0x580#64) + 0x190#64).toNat + 24 ≤ 2 ^ 64 := by omega
    sym_call (deps.grow_epoch_ok ((rb0.sp - 0x580#64) + 0x190#64) bufPtr curCh.links pa_ep sa_ep hmax_cap hcan_nil)
    sym_open_inv as ⟨newCap, newPtr, pa', sa', hlt_new, hnew_eq4, hnew63, hnz_new, hal_new, hbnd_new, hpa_sub, hsa_sub⟩
    have hc_ret : DecodeStateCoreRegs rb0 rb_ret sretPtr :=
      ProtoDecodeStateChainEpochBase.decodeCore_call hcore rb_ret hcs
        (hsp := hcs.sp_eq) (hx29 := hcs.x29_eq) (hx19 := hcs.x19_eq)
        (hx21 := hcs.x21_eq) (hx22 := hcs.x22_eq) (hx23 := hcs.x23_eq)
        (hx24 := hcs.x24_eq) (hx26 := hcs.x26_eq) (hx28 := hcs.x28_eq)
    conv in regsOwn _ => rw [regs_ds_norm hc_ret]
    sym_steps to 0x28c; sym_bind_regs rb28c
    have hexact' : (mode == .canon) = true → newCap = 4 := by
      cases mode with
      | linear => intro h; cases h
      | canon => intro _; exact hnew_eq4 (by rw [hcan_nil rfl]; rfl)
    have hlin' : mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
        slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa' := by
      intro hm; subst hm
      have ⟨_, _, hp, hs⟩ := hlin_bud rfl
      dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub
      exact ⟨by omega, by omega⟩
    have hcan' : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa' := by
      intro hm; subst hm
      have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
      have ⟨_, hp, hs⟩ := hcan_bud rfl
      simp only [hlen0, ↓reduceIte] at hp hs
      dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub
      exact ⟨by omega, by omega⟩
    exact Reaches.mono_pre (by sep_perm)
      (ep_copy28c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr
        curCh ep rest_f rest_f' limit_ch newCap newPtr pa' sa' rb0 rb28c hsp0 hsp_bound
        (decodeCore_step hc_ret rb28c) rfl rfl hmf hlt_rf hlt_new hnew63 hnz_new hal_new hbnd_new
        hexact' hlin' hcan' hok204)
  · have hcap_ne : curCh.links.length ≠ cap := by rintro rfl; simp at heq_cap
    have hcap_lt : curCh.links.length < cap := by omega
    have hcap_nz : cap ≠ 0 := by omega
    simp only [hcap_nz, ↓reduceIte]
    sym_bind_regs rb28c
    have hexact' : (mode == .canon) = true → cap = 4 := by
      cases mode with
      | linear => intro h; cases h
      | canon =>
        intro hc; have hcap0 := hexact hc
        split_ifs at hcap0 with h0
        · exact absurd hcap0 hcap_nz
        · exact hcap0
    have hlin' : mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep ∧
        slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep := by
      intro hm; subst hm; have ⟨_, _, hp, hs⟩ := hlin_bud rfl; exact ⟨by omega, by omega⟩
    have hcan' : mode = .canon → epBaseP ≤ pa_ep ∧ epBaseS ≤ sa_ep := by
      intro hm; subst hm
      have hcap0 := hexact (show (BudgetMode.canon == BudgetMode.canon) = true from rfl)
      have hlen_nz : curCh.links.length ≠ 0 := by intro h0; simp [h0] at hcap0; exact hcap_nz hcap0
      have ⟨_, hp, hs⟩ := hcan_bud rfl
      simp only [hlen_nz, ↓reduceIte] at hp hs
      exact ⟨by omega, by omega⟩
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
      (ep_copy28c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post epBaseP epBaseS fr
        curCh ep rest_f rest_f' limit_ch cap bufPtr pa_ep sa_ep rb0 rb28c hsp0 hsp_bound
        (decodeCore_step hcore rb28c) rfl rfl hmf hlt_rf hcap_lt hcap63 hbnz hbal hbbnd
        hexact' hlin' hcan' hok204)

end ChainEpochPush

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochPush
