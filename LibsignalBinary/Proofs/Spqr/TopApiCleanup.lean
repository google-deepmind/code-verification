/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiSpecs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiCleanupBase
import LibsignalBinary.Proofs.Spqr.TopApiCleanupPre

/-!
# SPQR v1.6.0 `spqr::recv` Cleanup & Epilogue Join-Point Proofs (`TopApiCleanup`)

Machine-code proofs of all cleanup and epilogue join-point contracts (`RecvAt418`, `RecvAt9f4`,
`RecvAt3c0`, `RecvAt3b0`, `RecvAt3a8`, `RecvAt370`, `RecvAt364`, `RecvAt9cc`, `RecvAta50`) and
`forget_optVnWord_no_alloc` for **Export 32** (`spqr::recv`) in ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiCleanup

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  Entails sepConj_assoc emp_sepConj ptsTo_uninit_of_full
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPB VersionNegotiationPB PqRatchetState
  recv spqrDeps spqrHkdfWith
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord OptChainParamsPBOwn OptChainPBOwn VersionNegotiationPBOwn
  OptVersionNegotiationPBOwn SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok regs_with_sp reaches_merge_uninit
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb (
  dropOptChainPbSpec_frameX16 dropOptChainPbSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SimdD8To15Eq sp_off_props)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (RecvFrameSavedOwn)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvStackNeed recvPhysNeed recvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  RecvEnv OptVnWordOwn optVnPB_to_word PreSlotOwn reaches_with_pers
  RecvAt418 RecvAt9f4 RecvAt3c0 RecvAt3b0 RecvAt3a8
  RecvAt370 RecvAt364 RecvAt9cc RecvAta50
)
open LibsignalBinary.Proofs.Spqr.TopApiCleanupBase (
  reaches_drop_1st reaches_bupd_in reaches_bupd_after2 reaches_merge_after2
  slt_one_of_pos deallocSN_le_frame dropOptChainSN_le_frame
  spF_align16 simd_of_steps simd_of_sym_call
  uninit_of_u64_tail uninit_of_vn_shell recv_at_418_base
)
open LibsignalBinary.Proofs.Spqr.TopApiCleanupPre (
  forget_optVnWord_no_alloc_pre recv_at_9f4_pre
  recv_at_3c0_pre recv_at_3b0_pre recv_at_3a8_pre
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropOptChainPbSpec_frameX16 dropOptChainPbSpec_frameX30

attribute [local irreducible] recvPhysNeed recvSlotsNeed recvStackNeed RecvResultOwn recv

/-! ## 1. Exported Epilogue & `pre` Drop Contracts (`+0x418`, `+0x9f4`, `+0x3c0`, `+0x3b0`, `+0x3a8`) -/

/-- Forgets `OptVnWordOwn` into `ptsToUninit ptr 0x30` whenever `preVn = none ∨ w = 0#64`. -/
theorem forget_optVnWord_no_alloc (block : BitVec 64 → Nat → SepProp)
    (ptr w : BitVec 64) (preVn : Option VersionNegotiationPB)
    (h : preVn = none ∨ w = 0#64) :
    OptVnWordOwn block ptr w preVn ⊢ |==> ptsToUninit ptr 0x30 :=
  forget_optVnWord_no_alloc_pre block ptr w preVn h

/-- Proves `RecvAt418` (`+0x418..+0x438`: `add sp, #0x1320; ldp x20..x30; ret`). -/
theorem recv_at_418 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (pa sa : Nat) :
    RecvAt418 e cur pa sa :=
  recv_at_418_base e cur pa sa

/-- Proves `RecvAt9f4` (`+0x9f4..+0xa0c -> +0x40c..+0x418`). -/
theorem recv_at_9f4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) :
    RecvAt9f4 e cur preVn preInner pa sa :=
  recv_at_9f4_pre e cur preVn preInner pa sa

/-- Proves `RecvAt3c0` (`+0x3c0..+0x418`: inline `pre.chain` drop + `x26`-niche `pre.inner` drop). -/
theorem recv_at_3c0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preChain : Option ChainPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) :
    RecvAt3c0 e cur preChain preInner pa sa :=
  recv_at_3c0_pre e cur preChain preInner pa sa

/-- Proves `RecvAt3b0` (`+0x3b0..+0x3c0`: deallocates non-zero-cap `pre.vn`, then `RecvAt3c0`). -/
theorem recv_at_3b0 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (vn : VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) :
    RecvAt3b0 e cur vn preChain preInner pa sa :=
  recv_at_3b0_pre e cur vn preChain preInner pa sa

/-- Proves `RecvAt3a8` (`+0x3a8..+0x3c0`: full drop of `pre`). -/
theorem recv_at_3a8 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs)
    (preVn : Option VersionNegotiationPB) (preChain : Option ChainPB)
    (preInner : Option PqRatchetState.Inner) (pa sa : Nat) :
    RecvAt3a8 e cur preVn preChain preInner pa sa :=
  recv_at_3a8_pre e cur preVn preChain preInner pa sa

/-! ## 2. Post-`statePb` Cleanup & `dropPre` Branching (`+0x370`, `+0x364`, `+0x9cc`, `+0xa50`) -/

private theorem regs_with_sp_x23 {rb : MachineRegs} {sp x23 : BitVec 64}
    (hsp : rb.sp = sp) (hx23 : rb.x23 = x23) :
    rb = { rb with sp := sp, x23 := x23 } := by
  cases rb; subst hsp hx23; rfl

private theorem regs_with_sp_x26 {rb : MachineRegs} {sp x26 : BitVec 64}
    (hsp : rb.sp = sp) (hx26 : rb.x26 = x26) :
    rb = { rb with sp := sp, x26 := x26 } := by
  cases rb; subst hsp hx26; rfl

/-- Proves `RecvAt370` (`+0x370`: `cbz w26, 0x418; b 0x9f4`). -/
theorem recv_at_370 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat) :
    RecvAt370 e cur dropPre preVn preInner pa sa := by
  unfold RecvAt370
  intro hsp hsimd hx26 hpa hsa
  cases dropPre with
  | false =>
    simp only [PreSlotOwn, Bool.false_eq_true, ↓reduceIte] at hx26 ⊢
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x26 hsp hx26]
    sym_steps to 0x418
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_merge_uninit e.spF 0x160 (0x1320 - 0x160) (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_418 e rbCur pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
    sep_perm
  | true =>
    simp only [PreSlotOwn, ↓reduceIte, sepConj_assoc] at hx26 ⊢
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x26 hsp hx26]
    sym_steps to 0x9f4
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (recv_at_9f4 e rbCur preVn preInner pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
    sep_perm

/-- Proves `RecvAt364` (`+0x364..+0x370`: `drop_opt_chain_pb` on `[spF + 0x190..0x1e0)` -> `+0x370`). -/
theorem recv_at_364 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stChain : Option ChainPB) (pa sa : Nat) :
    RecvAt364 e cur dropPre preVn preInner stChain pa sa := by
  unfold RecvAt364
  intro hsp hsimd hx26 hpa hsa
  have hsp_al := spF_align16 e
  have hsn := dropOptChainSN_le_frame d
  have hven := e.hpl.ven_0x36c
  have ha190 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 =
      (e.rb.sp - 0x1380#64) + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  have hcall := d.drop_opt_chain_pb_ok (e.spF + 0x190#64) stChain pa sa
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp hsp]
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at hcall ⊢
  simp only [sepConj_assoc]
  sym_steps
  sym_call hcall
  refine reaches_drop_1st ?_
  sym_bind_regs rbCur
  refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x190#64) 80 (0x1320 - 0x1e0) (by decide)
    (by rw [show ((e.rb.sp - 0x1380#64) + 0x190#64) + 80#64 = (e.rb.sp - 0x1380#64) + 0x1e0#64
          by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x160#64) 0x30 (0x1320 - 0x190) (by decide)
    (by rw [show ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x190#64
          from ha190]; sep_frame; exact Entails.rfl) ?_
  have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
  refine Reaches.mono_pre ?_
    (recv_at_370 e rbCur dropPre preVn preInner pa sa rfl hsimdCur hx26 hpa hsa)
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
  sep_perm

private theorem recv_at_a68 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hsimd : SimdD8To15Eq e.rb cur)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0xa68#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
        ptsToUninit (e.spF + 0x160#64) (0x1320 - 0x160) ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  cases dropPre with
  | false =>
    simp only [PreSlotOwn, Bool.false_eq_true, ↓reduceIte] at hx26 ⊢
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x26 hsp hx26]
    sym_steps to 0x418
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_merge_uninit e.spF 0x160 (0x1320 - 0x160) (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_418 e rbCur pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
    sep_perm
  | true =>
    simp only [PreSlotOwn, ↓reduceIte, sepConj_assoc] at hx26 ⊢
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x26 hsp hx26]
    sym_steps to 0x9f4
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (recv_at_9f4 e rbCur preVn preInner pa sa rfl (simd_of_steps rbCur hsimd) hpa hsa)
    sep_perm

private theorem recv_at_9e4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stChain : Option ChainPB) (pa sa : Nat)
    (hsp : cur.sp = e.spF) (hsimd : SimdD8To15Eq e.rb cur)
    (hx26 : cur.x26 = (if dropPre then 1#64 else 0#64))
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    Reaches onExit (pl.atomAddr spqrRecvAtom.id + 0x9e4#64)
      (ctx ∗ regsOwn cur ∗ RecvFrameSavedOwn e.rb (recvStackNeed d) ∗
        PreSlotOwn m.Block e.spF cur.x20 dropPre preVn preInner ∗
        ptsToUninit (e.spF + 0x160#64) 0x30 ∗
        OptChainPBOwn m.Block (e.spF + 0x190#64) .full stChain ∗
        ptsToUninit (e.spF + 0x1e0#64) (0x1320 - 0x1e0) ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.extraPre)
      e.exitPost := by
  have hsp_al := spF_align16 e
  have hsn := dropOptChainSN_le_frame d
  have hven := e.hpl.ven_0x9ec
  have ha190 : ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 =
      (e.rb.sp - 0x1380#64) + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  have hcall := d.drop_opt_chain_pb_ok (e.spF + 0x190#64) stChain pa sa
  refine reaches_with_pers e.hcode ?_
  conv in regsOwn _ => rw [regs_with_sp_x26 hsp hx26]
  dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at hcall ⊢
  simp only [sepConj_assoc]
  sym_steps
  sym_call hcall
  have hsimdAfter : SimdD8To15Eq e.rb ‹_› := simd_of_sym_call _ hsimd ‹_›
  cases dropPre with
  | false =>
    simp only [PreSlotOwn, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x418
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x190#64) 80 (0x1320 - 0x1e0) (by decide)
      (by rw [show ((e.rb.sp - 0x1380#64) + 0x190#64) + 80#64 = (e.rb.sp - 0x1380#64) + 0x1e0#64
            by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x160#64) 0x30 (0x1320 - 0x190) (by decide)
      (by rw [show ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x190#64
            from ha190]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (e.rb.sp - 0x1380#64) 0x160 (0x1320 - 0x160) (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_418 e rbCur pa sa rfl (simd_of_steps rbCur hsimdAfter) hpa hsa)
    dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
    sep_perm
  | true =>
    simp only [PreSlotOwn, ↓reduceIte, sepConj_assoc]
    sym_steps to 0x9f4
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x190#64) 80 (0x1320 - 0x1e0) (by decide)
      (by rw [show ((e.rb.sp - 0x1380#64) + 0x190#64) + 80#64 = (e.rb.sp - 0x1380#64) + 0x1e0#64
            by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x160#64) 0x30 (0x1320 - 0x190) (by decide)
      (by rw [show ((e.rb.sp - 0x1380#64) + 0x160#64) + 0x30#64 = (e.rb.sp - 0x1380#64) + 0x190#64
            from ha190]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_9f4 e rbCur preVn preInner pa sa rfl (simd_of_steps rbCur hsimdAfter) hpa hsa)
    dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
    sep_perm

/-- Proves `RecvAt9cc` (`+0x9cc..+0x9f4`: drops `statePb.vn` and `statePb.chain`, branches on `w26`). -/
theorem recv_at_9cc {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (stChain : Option ChainPB)
    (pa sa : Nat) :
    RecvAt9cc e cur dropPre preVn preInner stVn stChain pa sa := by
  unfold RecvAt9cc
  intro hsp hsimd hx26 hpa hsa
  have hsp_al := spF_align16 e
  obtain ⟨_, h160_al, h160_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x160 8 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨_, h168_al, h168_bnd⟩ :=
    sp_off_props e.rb.sp 0x1380 0x168 8 e.hsp e.hsp_bound (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ha168 : (e.spF + 0x160#64) + 8#64 = e.spF + 0x168#64 := by rw [BitVec.add_assoc]; rfl
  cases stVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    sym_open_inv as ⟨tail, _, htail⟩
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp hsp]
    dsimp only [RecvEnv.spF] at *
    sym_steps to 0x9e4
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_bupd_in
      (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x160#64) .full vecNoneNicheWord ∗
        ptsTo (((e.rb.sp - 0x1380#64) + 0x160#64) + 8#64) .full tail)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_u64_tail ((e.rb.sp - 0x1380#64) + 0x160#64) vecNoneNicheWord 0x30 (by omega)) ?_
    refine Reaches.mono_pre ?_
      (recv_at_9e4 e rbCur dropPre preVn preInner stChain pa sa rfl (simd_of_steps rbCur hsimd)
        hx26 hpa hsa)
    dsimp only [RecvEnv.spF]
    sep_perm
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    sym_open_inv as ⟨pad, _, hpad⟩
    conv in SpqrByteVecOwn m.Block (e.spF + 0x160#64) .full vn.authKey =>
      dsimp only [SpqrByteVecOwn]
    sym_open_inv as ⟨cap, bufPtr, _, hlen, hcap63, hbuf_nz, hbuf_bnd⟩
    by_cases hcap0 : cap = 0
    · subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp hsp]
      dsimp only [RecvEnv.spF] at *
      sym_steps to 0x9e4
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      refine reaches_bupd_in
        (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x160#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 8#64) .full bufPtr ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 16#64) .full
            (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn (((e.rb.sp - 0x1380#64) + 0x160#64) + 24#64) .full vn.chainParams ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 36#64) .full vn.direction ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 40#64) .full vn.minVersion ∗
          ptsTo (((e.rb.sp - 0x1380#64) + 0x160#64) + 44#64) .full pad)
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vn_shell ((e.rb.sp - 0x1380#64) + 0x160#64) (BitVec.ofNat 64 0) bufPtr
          (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
      refine Reaches.mono_pre ?_
        (recv_at_9e4 e rbCur dropPre preVn preInner stChain pa sa rfl (simd_of_steps rbCur hsimd)
          hx26 hpa hsa)
      dsimp only [RecvEnv.spF]
      sep_perm
    · simp only [hcap0, ↓reduceIte]
      have hslt : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false :=
        slt_one_of_pos (by omega) hcap63
      have hsn := deallocSN_le_frame d
      have hven := e.hpl.ven_0x9e0
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp hsp]
      rw [ha168]
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at *
      simp only [sepConj_assoc]
      sym_steps
      refine reaches_bupd_after2 (A := ptsTo bufPtr .full vn.authKey)
        (by sep_frame; exact Entails.rfl)
        (ptsTo_uninit_of_full bufPtr vn.authKey) ?_
      refine reaches_merge_after2 bufPtr vn.authKey.length (cap - vn.authKey.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show vn.authKey.length + (cap - vn.authKey.length) = cap from by omega]
      have hdealloc := dealloc_no_refund_ok m bufPtr cap pa sa d.deallocSN d.dealloc_ok
      sym_call hdealloc
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      rw [← ha168]
      refine reaches_bupd_in
        (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x160#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 8#64) .full bufPtr ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 16#64) .full
            (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn (((e.rb.sp - 0x1380#64) + 0x160#64) + 24#64) .full vn.chainParams ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 36#64) .full vn.direction ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 40#64) .full vn.minVersion ∗
          ptsTo (((e.rb.sp - 0x1380#64) + 0x160#64) + 44#64) .full pad)
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vn_shell ((e.rb.sp - 0x1380#64) + 0x160#64) (BitVec.ofNat 64 cap) bufPtr
          (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
      have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
      refine Reaches.mono_pre ?_
        (recv_at_9e4 e rbCur dropPre preVn preInner stChain pa sa rfl hsimdCur hx26 hpa hsa)
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
      sep_perm

/-- Proves `RecvAta50` (`+0xa50..+0xa6c`: drops `statePb.vn` via `x23`, branches on `w26`). -/
theorem recv_at_a50 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : RecvEnv F K onExit pl ctx m d) (cur : MachineRegs) (dropPre : Bool)
    (preVn : Option VersionNegotiationPB) (preInner : Option PqRatchetState.Inner)
    (stVn : Option VersionNegotiationPB) (pa sa : Nat) :
    RecvAta50 e cur dropPre preVn preInner stVn pa sa := by
  unfold RecvAta50
  intro hsp hsimd hx26 hpa hsa
  have ha168 : (e.spF + 0x160#64) + 8#64 = e.spF + 0x168#64 := by rw [BitVec.add_assoc]; rfl
  have ha190 : (e.spF + 0x160#64) + 0x30#64 = e.spF + 0x190#64 := by rw [BitVec.add_assoc]; rfl
  cases stVn with
  | none =>
    conv in OptVnWordOwn m.Block (e.spF + 0x160#64) cur.x23 none => dsimp only [OptVnWordOwn]
    sym_open_inv as ⟨tail, _, htail, hx23⟩
    refine reaches_with_pers e.hcode ?_
    conv in regsOwn _ => rw [regs_with_sp_x23 hsp hx23]
    sym_steps to 0xa68
    refine reaches_drop_1st ?_
    sym_bind_regs rbCur
    refine reaches_bupd_in
      (A := ptsToU64 (e.spF + 0x160#64) .full vecNoneNicheWord ∗
        ptsTo ((e.spF + 0x160#64) + 8#64) .full tail)
      (by sep_frame; exact Entails.rfl)
      (uninit_of_u64_tail (e.spF + 0x160#64) vecNoneNicheWord 0x30 (by omega)) ?_
    refine reaches_merge_uninit (e.spF + 0x160#64) 0x30 (0x1320 - 0x190) (by decide)
      (by rw [ha190]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (recv_at_a68 e rbCur dropPre preVn preInner pa sa rfl (simd_of_steps rbCur hsimd)
        hx26 hpa hsa)
    sep_perm
  | some vn =>
    conv in OptVnWordOwn m.Block (e.spF + 0x160#64) cur.x23 (some vn) => dsimp only [OptVnWordOwn]
    sym_open_inv as ⟨cap, bufPtr, pad, _, hpad, hx23, hlen, hcap63, hbuf_nz, hbuf_bnd⟩
    by_cases hcap0 : cap = 0
    · subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp_x23 hsp hx23]
      sym_steps to 0xa68
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      refine reaches_bupd_in
        (A := ptsToU64 (e.spF + 0x160#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 ((e.spF + 0x160#64) + 8#64) .full bufPtr ∗
          ptsToU64 ((e.spF + 0x160#64) + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn ((e.spF + 0x160#64) + 24#64) .full vn.chainParams ∗
          ptsToU32 ((e.spF + 0x160#64) + 36#64) .full vn.direction ∗
          ptsToU32 ((e.spF + 0x160#64) + 40#64) .full vn.minVersion ∗
          ptsTo ((e.spF + 0x160#64) + 44#64) .full pad)
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vn_shell (e.spF + 0x160#64) (BitVec.ofNat 64 0) bufPtr
          (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
      refine reaches_merge_uninit (e.spF + 0x160#64) 0x30 (0x1320 - 0x190) (by decide)
        (by rw [ha190]; sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (recv_at_a68 e rbCur dropPre preVn preInner pa sa rfl (simd_of_steps rbCur hsimd)
          hx26 hpa hsa)
      sep_perm
    · simp only [hcap0, ↓reduceIte]
      have hslt : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false :=
        slt_one_of_pos (by omega) hcap63
      obtain ⟨_, h168_al, h168_bnd⟩ :=
        sp_off_props e.rb.sp 0x1380 0x168 8 e.hsp e.hsp_bound (by decide) (by decide)
          (by decide) (by decide) (by decide)
      have hsp_al := spF_align16 e
      have hsn := deallocSN_le_frame d
      have hven := e.hpl.ven_0xa64
      refine reaches_with_pers e.hcode ?_
      conv in regsOwn _ => rw [regs_with_sp_x23 hsp hx23]
      rw [ha168]
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn] at *
      simp only [sepConj_assoc]
      sym_steps
      refine reaches_bupd_after2 (A := ptsTo bufPtr .full vn.authKey)
        (by sep_frame; exact Entails.rfl)
        (ptsTo_uninit_of_full bufPtr vn.authKey) ?_
      refine reaches_merge_after2 bufPtr vn.authKey.length (cap - vn.authKey.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show vn.authKey.length + (cap - vn.authKey.length) = cap from by omega]
      have hdealloc := dealloc_no_refund_ok m bufPtr cap pa sa d.deallocSN d.dealloc_ok
      sym_call hdealloc
      refine reaches_drop_1st ?_
      sym_bind_regs rbCur
      rw [← ha168]
      refine reaches_bupd_in
        (A := ptsToU64 ((e.rb.sp - 0x1380#64) + 0x160#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 8#64) .full bufPtr ∗
          ptsToU64 (((e.rb.sp - 0x1380#64) + 0x160#64) + 16#64) .full
            (BitVec.ofNat 64 vn.authKey.length) ∗
          OptChainParamsPBOwn (((e.rb.sp - 0x1380#64) + 0x160#64) + 24#64) .full vn.chainParams ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 36#64) .full vn.direction ∗
          ptsToU32 (((e.rb.sp - 0x1380#64) + 0x160#64) + 40#64) .full vn.minVersion ∗
          ptsTo (((e.rb.sp - 0x1380#64) + 0x160#64) + 44#64) .full pad)
        (by sep_frame; exact Entails.rfl)
        (uninit_of_vn_shell ((e.rb.sp - 0x1380#64) + 0x160#64) (BitVec.ofNat 64 cap) bufPtr
          (BitVec.ofNat 64 vn.authKey.length) vn.chainParams vn.direction vn.minVersion hpad) ?_
      refine reaches_merge_uninit ((e.rb.sp - 0x1380#64) + 0x160#64) 0x30 (0x1320 - 0x190)
        (by decide) (by rw [ha190]; sep_frame; exact Entails.rfl) ?_
      have hsimdCur : SimdD8To15Eq e.rb rbCur := simd_of_sym_call rbCur hsimd ‹_›
      refine Reaches.mono_pre ?_
        (recv_at_a68 e rbCur dropPre preVn preInner pa sa rfl hsimdCur hx26 hpa hsa)
      dsimp only [RecvEnv.spF, RecvFrameSavedOwn]
      sep_perm

end LibsignalBinary.Proofs.Spqr.TopApiCleanup
