/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropPbMsg1Decomp

/-!
# SPQR v1.6.0 Polynomial Drop Glues (`LibsignalBinary.Proofs.Spqr.PolyDrop`)

Re-exports the 16-way slice & `PolyEncoder` drop glues from `PolyDropBase` / `PolyDrop16` and proves
the `0-sorry` `AbiCallOk` contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`) via ProofLib V5 (`SpqrV5DropPbMsg1Decomp`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left sepExists_elim sepExists_mono
  pure_elim pure_intro pure_sepConj_elim_left
  ptsToUninit_add ptsToUninit_zero
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepExists goal_bupd_trans
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ProtoPolynomialEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlDeallocNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (dropGlueProtoPolyEncoderAtom)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx dealloc_noRefund_of_mallocng
  merge_slot_uninit proto_hdr56_to_uninit cap_ofNat64_eq_zero_iff
)
open ProofLib.V4 (Val SymId BlockId V4CallSpec wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidFn)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0_bupd wpProgTerm_tailCall_ext_gpr0_bupd
)
open GeneratedLean.VDec.SpqrV5DropPbMsg1Decomp (
  spqrDropPbMsg1_cc spqrDropPbMsg1_ccTable spqrDropPbMsg1_hints
  spqrDropPbMsg1_l2 spqrDropPbMsg1_lowerSoundWith
)

/-! ## 1. Polymorphic `__rust_dealloc` Adapter & V5 Program Linking -/

private def freeAnyNoRefundSpec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := deallocSN
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ Block rb.x0 rb.x1.toNat ∗ Heap physAvail slotsAvail
  post := fun _ _ => Heap physAvail slotsAvail

private theorem freeAnyNoRefund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail deallocSN : Nat)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec Heap Block physAvail slotsAvail deallocSN) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have h1 := (AbiCallOk.def_iff.mp (hdealloc_ok rb.x0 rb.x1.toNat physAvail slotsAvail)) rb cap hsp hcap
  refine Reaches.mono_pre ?_ h1
  dsimp only [freeAnyNoRefundSpec, unifiedRdlDeallocNoRefundSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
  exact pure_elim fun hne => pure_intro ⟨rfl, hne⟩

private theorem abiCallOk_of_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with post := fun rb rb' => |==> spec.post rb rb' }) :
    AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) (h rb cap hsp hcap))
  dsimp only
  have hinner : ∀ rb' : MachineRegs,
      (⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ |==> spec.post rb rb') ⊢
      |==> (⌜AtomSep.CalleeSavedPreservedFor AtomSep.AbiFlavor.sysv rb rb'⌝ ∗
        AtomSep.regsOwn rb' ∗ AtomSep.StackBelow rb.sp cap ∗ spec.post rb rb') := fun rb' =>
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))
  exact Entails.trans (sepConj_mono_right _ (Entails.trans (sepExists_mono hinner) (bupd_sepExists _)))
    (bupd_frame_l _ _)

private def deallocPre (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → SepProp
  | [ptr, sz, _] => ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ Block ptr sz.toNat ∗ Heap physAvail slotsAvail
  | _ => ⌜False⌝

private def deallocPost (Heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => Heap physAvail slotsAvail

private def deallocV4Spec (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0 (deallocPre Heap Block physAvail slotsAvail) (deallocPost Heap physAvail slotsAvail)

private def dropPbSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustDeallocSym
  | _ => pl.atomAddr dropGlueProtoPolyEncoderAtom.id

private def dropPbStackOf (deallocSN : Nat) : SymId → Nat
  | 0 => deallocSN
  | _ => 48 + deallocSN

private def dropPbExt (pl : LinkPlacement) (Heap : Nat → Nat → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (dropPbSymAddr pl) spqrDropPbMsg1_ccTable).withCall 0 1
    (deallocV4Spec Heap Block physAvail slotsAvail)

private def dropPbMidFn : MidFn :=
  { fn := spqrDropPbMsg1_l2
    cc := 0
    abPred := FrameChunksAbLayout spqrDropPbMsg1_hints.frameSize spqrDropPbMsg1_hints.chunks }

private def dropPbProg : MidProg :=
  MidProg.add MidProg.empty 1 dropPbMidFn

private abbrev dropPbWp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    BlockId → List Val → SepProp :=
  wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased dropPbProg
    (dropPbExt pl Heap Block physAvail slotsAvail) cfg (fun o _ => onExit o))
    .erased (dropPbExt pl Heap Block physAvail slotsAvail) cfg spqrDropPbMsg1_l2 ab post post
    (fun o _ => onExit o)

private theorem dropPb_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : SpqrDropPlacement pl) :
    ctx ⊢ AtomVeneersLoaded dropGlueProtoPolyEncoderAtom pl := by
  have hemp : emp ⊢ AtomVeneersLoaded dropGlueProtoPolyEncoderAtom pl := by
    refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
    exact hpl.ven_proto_enc r.offset (by revert r hr hkind; decide)
  exact Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
    (Entails.trans (sepConj_mono_right _ hemp) (by sep_cancel))

private theorem dropPb_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    Arm64ProgLinked onExit ctx dropPbProg (dropPbExt pl Heap Block physAvail slotsAvail)
      (dropPbStackOf deallocSN) .sysv := by
  have hExt : Arm64ExtSound onExit ctx (dropPbExt pl Heap Block physAvail slotsAvail)
      (dropPbStackOf deallocSN) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty (dropPbSymAddr pl) spqrDropPbMsg1_ccTable (dropPbStackOf deallocSN))
      (by dsimp only [Arm64EnvCtx.empty]; decide) (Nat.le_refl deallocSN)
      (fun rb => by dsimp only [aapcs64GprVals, deallocPre, freeAnyNoRefundSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [deallocPost, freeAnyNoRefundSpec]; exact Entails.rfl)
      (freeAnyNoRefund_ok Heap Block physAvail slotsAvail deallocSN hdealloc_ok)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (by decide : spqrDropPbMsg1_ccTable.lookup 0 = some spqrDropPbMsg1_cc) ?_
  intro envCtx hSym _hInd hConvs hEnvCalls
  refine spqrDropPbMsg1_lowerSoundWith onExit pl ctx envCtx deallocSN (fun _ => deallocSN)
    hcode (dropPb_veneers_loaded hpl) (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hmem hCc hSig hCall
  simp only [spqrDropPbMsg1_hints, List.mem_singleton] at hmem; subst hmem
  refine ⟨rfl, ?_⟩
  simpa [dropPbExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, dropPbSymAddr, rustDeallocSym] using
    hEnvCalls 0 1 calleeCc sig spec hCc hSig hCall

/-! ## 2. Arithmetic & Separation-Logic Helpers -/

private theorem shift_mul24_toNat {cap : Nat} (hreq : cap * 24 < 2 ^ 63) :
    ((BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1) <<< 3).toNat = cap * 24 := by
  have h1 : (BitVec.ofNat 64 cap <<< 1).toNat = cap * 2 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have h2 : (BitVec.ofNat 64 cap + BitVec.ofNat 64 cap <<< 1).toNat = cap * 3 := by
    rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_shiftLeft, h2]; simp [Nat.shiftLeft_eq]; omega

private theorem inner_off_succ (k : Nat) : k * 24 + 24 = (k + 1) * 24 := by omega

private theorem inner_addr_succ (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 24#64 = outerBuf + BitVec.ofNat 64 ((k + 1) * 24) := by
  rw [BitVec.add_assoc, ← inner_off_succ k, BitVec.ofNat_add]

private theorem inner_cur32_succ (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 32#64 = outerBuf + BitVec.ofNat 64 ((k + 1) * 24) + 8#64 := by
  rw [← inner_addr_succ outerBuf k]; bv_omega

private theorem sub1_succ2 (n : Nat) :
    BitVec.ofNat 64 (n + 1 + 1) - 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]

private theorem ne_one_succ2 {n : Nat} (hlt : n + 1 + 1 < 2 ^ 63) :
    (BitVec.ofNat 64 (n + 1 + 1) == 1#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 + 1 < 2 ^ 64)] at ht
  change n + 1 + 1 = 1 at ht; omega

private theorem inner_bnd_k1 {base k r : Nat}
    (hbnd : base + (k + (r + 1) + 1) * 24 ≤ 2 ^ 64) : base + (k + 1) * 24 ≤ 2 ^ 64 :=
  Nat.le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right 24 (Nat.add_le_add_right (Nat.le_add_right k (r + 1)) 1)) base) hbnd

private theorem inner_idx_eq (k r : Nat) : (k + 1) + r + 1 = k + (r + 1) + 1 := by omega

private theorem cap_ofNat64_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) (hne : cap ≠ 0) :
    (BitVec.ofNat 64 cap == 0#64) = false := by
  cases h : (BitVec.ofNat 64 cap == 0#64)
  · rfl
  · exact absurd ((cap_ofNat64_eq_zero_iff hcap).mp h) hne

private theorem byteVec_data_to_uninit (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (sepConj_mono_left _ (AtomSep.IPM.ptsTo_to_uninit bufPtr bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  change (ptsToUninit bufPtr bs.length ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ ptsToUninit bufPtr cap
  rw [← ptsToUninit_add (by omega : bs.length + (cap - bs.length) ≤ 2 ^ 64), Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem bupd_merge_slot (outerBuf slotPtr w0 w1 w2 : BitVec 64) (k : Nat)
    (hslot : slotPtr = outerBuf + BitVec.ofNat 64 (k * 24))
    (hbnd : outerBuf.toNat + (k + 1) * 24 ≤ 2 ^ 64) :
    ((|==> ptsToUninit outerBuf (k * 24)) ∗
      ptsToU64 slotPtr .full w0 ∗ ptsToU64 (slotPtr + 8#64) .full w1 ∗ ptsToU64 (slotPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit outerBuf ((k + 1) * 24) :=
  goal_bupd_trans _ _ _ (bupd_frame_r _ _) (Entails.trans (by sep_perm)
    (merge_slot_uninit outerBuf slotPtr w0 w1 w2 (k * 24) ((k + 1) * 24) hslot (inner_off_succ k) hbnd))

private theorem bupd_merge_uninit_tail (buf : BitVec 64) (len cap : Nat)
    (hle : len ≤ cap) (hbnd : buf.toNat + cap * 24 ≤ 2 ^ 64) :
    ((|==> ptsToUninit buf (len * 24)) ∗
      ptsToUninit (buf + BitVec.ofNat 64 (len * 24)) ((cap - len) * 24)) ⊢
      |==> ptsToUninit buf (cap * 24) := by
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hsum : len * 24 + (cap - len) * 24 = cap * 24 := by rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  rw [← ptsToUninit_add (by omega : len * 24 + (cap - len) * 24 ≤ 2 ^ 64), hsum]
  exact Entails.rfl

private theorem bupd_pair_sep {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))
    (Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _))

private theorem emp_bupd_uninit0 (buf : BitVec 64) : emp ⊢ |==> ptsToUninit buf (0 * 24) := by
  rw [show 0 * 24 = 0 from rfl, ptsToUninit_zero]; exact bupd_intro _

private theorem wpTerm_condBr_true_prog {P_ : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : ProofLib.V4.VarId} {tBlk eBlk : BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (hTrue : (ProofLib.V4.envGet env cond).asBool = true)
    (h : P ⊢ jump tBlk (ProofLib.V4.envGetList env tArgs)) :
    P ⊢ ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P_ ext cfg (fun o _ => onExit o))
      .erased ext blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_true_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P_ ext cfg (fun o _ => onExit o)) hTrue h

private theorem wpTerm_condBr_false_prog {P_ : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : ProofLib.V4.VarId} {tBlk eBlk : BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (hFalse : (ProofLib.V4.envGet env cond).asBool = false)
    (h : P ⊢ jump eBlk (ProofLib.V4.envGetList env eArgs)) :
    P ⊢ ProofLib.V4.wpTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P_ ext cfg (fun o _ => onExit o))
      .erased ext blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_false_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased P_ ext cfg (fun o _ => onExit o)) hFalse h

/-! ## 3. Inner `Vec<u8>` Loops & Outer Entry / Free Helpers -/

section LoopHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
  (physAvail slotsAvail : Nat) (cfg : Arm64CallCfg)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)

set_option hygiene false in
local macro "prove_v5_step_slot" : tactic => `(tactic| (
  unfold SpqrByteVecOwn; simp only [↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ cap : Nat, ∃ₛ elemBuf : BitVec 64,
      ⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ cap ∧ cap < 2 ^ 63 ∧ elemBuf ≠ 0#64 ∧
        elemBuf.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (slotPtr + 8#64) .full elemBuf ∗
      ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
      (if cap = 0 then emp
       else ptsTo elemBuf .full v ∗ ptsToUninit (elemBuf + BitVec.ofNat 64 v.length) (cap - v.length) ∗
         Block elemBuf cap)) ∗
    ((|==> ptsToUninit outerBuf (k * 24)) ∗ Heap physAvail slotsAvail ∗ frameR)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun elemBuf => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle, hcap63, hne, hbndE⟩ => ?_
  prog_steps_block
  by_cases hcap0 : cap = 0
  · subst hcap0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, emp_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢
      (((|==> ptsToUninit outerBuf (k * 24)) ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 0) ∗
          ptsToU64 (slotPtr + 8#64) .full elemBuf ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 v.length)) ∗
        Heap physAvail slotsAvail ∗ frameR))
      (Entails.trans (sepConj_mono_left _ (bupd_merge_slot outerBuf slotPtr _ _ _ k hslot hbnd)) hLatch)
  · simp only [hcap0, cap_ofNat64_ne_zero hcap63 hcap0, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd (xs := [elemBuf, BitVec.ofNat 64 cap, 1#64])
      (F := (|==> ptsToUninit outerBuf ((k + 1) * 24)) ∗ frameR)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
    · dsimp only [deallocPre]
      rw [show (BitVec.ofNat 64 cap).toNat = cap by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo elemBuf .full v ∗ ptsToUninit (elemBuf + BitVec.ofNat 64 v.length) (cap - v.length)) ∗
        (((|==> ptsToUninit outerBuf (k * 24)) ∗ ptsToU64 slotPtr .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (slotPtr + 8#64) .full elemBuf ∗ ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 v.length)) ∗
          Block elemBuf cap ∗ Heap physAvail slotsAvail ∗ frameR)) ?_
      refine Entails.trans (sepConj_mono_left _ (byteVec_data_to_uninit elemBuf v cap hle hbndE))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
        (bupd_merge_slot outerBuf slotPtr _ _ _ k hslot hbnd))) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        emp ∗ (ptsToUninit elemBuf cap ∗ Block elemBuf cap ∗ Heap physAvail slotsAvail) ∗
        ((|==> ptsToUninit outerBuf ((k + 1) * 24)) ∗ frameR)) ?_
      exact Entails.trans (sepConj_mono_left _ (pure_intro hne)) (by sep_perm)
    · dsimp only [deallocPost, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
        ProofLib.V4.envGet]
      exact Entails.trans (by sep_perm) hLatch
))

private theorem proto_pts_step_slot (pbPtr outerBuf slotPtr rem : BitVec 64) (v : List (BitVec 8))
    (k : Nat) (frameR : SepProp) (hslot : slotPtr = outerBuf + BitVec.ofNat 64 (k * 24))
    (hbnd : outerBuf.toNat + (k + 1) * 24 ≤ 2 ^ 64)
    (hLatch : ((|==> ptsToUninit outerBuf ((k + 1) * 24)) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 2
        [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 rem, .int .w64 (slotPtr + 8#64)]) :
    ((|==> ptsToUninit outerBuf (k * 24)) ∗ SpqrByteVecOwn Block slotPtr .full v ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 3
        [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 rem, .int .w64 (slotPtr + 8#64)] := by
  prove_v5_step_slot

private theorem proto_polys_step_slot (pbPtr outerBuf slotPtr rem : BitVec 64) (v : List (BitVec 8))
    (k : Nat) (frameR : SepProp) (hslot : slotPtr = outerBuf + BitVec.ofNat 64 (k * 24))
    (hbnd : outerBuf.toNat + (k + 1) * 24 ≤ 2 ^ 64)
    (hLatch : ((|==> ptsToUninit outerBuf ((k + 1) * 24)) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 9
        [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 rem, .int .w64 (slotPtr + 8#64)]) :
    ((|==> ptsToUninit outerBuf (k * 24)) ∗ SpqrByteVecOwn Block slotPtr .full v ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 10
        [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 rem, .int .w64 (slotPtr + 8#64)] := by
  prove_v5_step_slot

set_option hygiene false in
local macro "prove_v5_loop" stepLem:ident : tactic => `(tactic| (
  intro rest
  induction rest with
  | nil =>
    intro v k htot hbnd _hlt
    dsimp only [SpqrByteVecSliceOwn, List.length_nil] at htot hbnd ⊢
    rw [Nat.add_zero] at htot hbnd; simp only [Nat.zero_add, sepConj_emp]
    refine $stepLem Heap Block physAvail slotsAvail cfg ab post pbPtr outerBuf
      (outerBuf + BitVec.ofNat 64 (k * 24)) 1#64 v k frameR rfl hbnd ?_
    prog_enter; prog_pure_n 5; dsimp only [ProofLib.V4.wpOps]
    refine wpTerm_condBr_true_prog rfl ?_
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]; rw [htot]; exact hExit
  | cons v' rest' ih =>
    intro v k htot hbnd hlt
    dsimp only [List.length_cons] at htot hbnd hlt ⊢
    rw [show SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (v :: v' :: rest') =
          (SpqrByteVecOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full v ∗
            SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24) + 24#64) .full (v' :: rest'))
        from rfl, inner_addr_succ outerBuf k]
    refine Entails.trans (by sep_perm)
      ($stepLem Heap Block physAvail slotsAvail cfg ab post pbPtr outerBuf
        (outerBuf + BitVec.ofNat 64 (k * 24)) (BitVec.ofNat 64 (rest'.length + 1 + 1)) v k
        (SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) .full (v' :: rest') ∗ frameR)
        rfl (inner_bnd_k1 hbnd) ?_)
    prog_enter; prog_pure_n 5; dsimp only [ProofLib.V4.wpOps]
    refine wpTerm_condBr_false_prog ?_ ?_
    · dsimp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool]
      exact ne_one_succ2 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_left _ k) 1) hlt)
    · dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
      rw [sub1_succ2, inner_cur32_succ]
      exact Entails.trans (by sep_perm)
        (ih v' (k + 1) (by rw [inner_idx_eq]; exact htot)
          (by rw [inner_idx_eq]; exact hbnd) (by rw [inner_idx_eq]; exact hlt))
))

private theorem proto_pts_loop (pbPtr outerBuf : BitVec 64) (total : Nat) (frameR : SepProp)
    (hExit : ((|==> ptsToUninit outerBuf (total * 24)) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 5 [.int .w64 pbPtr, .int .w64 outerBuf]) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (k : Nat),
      k + rest.length + 1 = total → outerBuf.toNat + (k + rest.length + 1) * 24 ≤ 2 ^ 64 →
      k + rest.length + 1 < 2 ^ 63 →
      ((|==> ptsToUninit outerBuf (k * 24)) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (v :: rest) ∗
        Heap physAvail slotsAvail ∗ frameR) ⊢
        dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 3
          [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
           .int .w64 (outerBuf + BitVec.ofNat 64 (k * 24) + 8#64)] := by
  prove_v5_loop proto_pts_step_slot

private theorem proto_polys_loop (pbPtr outerBuf : BitVec 64) (total : Nat) (frameR : SepProp)
    (hExit : ((|==> ptsToUninit outerBuf (total * 24)) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 12 [.int .w64 pbPtr, .int .w64 outerBuf]) :
    ∀ (rest : List (List (BitVec 8))) (v : List (BitVec 8)) (k : Nat),
      k + rest.length + 1 = total → outerBuf.toNat + (k + rest.length + 1) * 24 ≤ 2 ^ 64 →
      k + rest.length + 1 < 2 ^ 63 →
      ((|==> ptsToUninit outerBuf (k * 24)) ∗
        SpqrByteVecSliceOwn Block (outerBuf + BitVec.ofNat 64 (k * 24)) .full (v :: rest) ∗
        Heap physAvail slotsAvail ∗ frameR) ⊢
        dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 10
          [.int .w64 pbPtr, .int .w64 outerBuf, .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
           .int .w64 (outerBuf + BitVec.ofNat 64 (k * 24) + 8#64)] := by
  prove_v5_loop proto_polys_step_slot

set_option hygiene false in
local macro "prove_v5_outer_enter" loopLem:ident : tactic => `(tactic| (
  prog_steps_block
  cases xs with
  | nil =>
    simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte] at hNext ⊢
    refine Entails.trans ?_ hNext
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte, emp_sepConj]; sep_perm
    · simp only [hc, Nat.zero_mul, Nat.sub_zero, SpqrByteVecSliceOwn, BitVec.add_zero,
        ↓reduceIte, emp_sepConj]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit buf (cap * 24) ∗ (Block buf (cap * 24) ∗ ptsToU64 pBuf .full buf ∗
          ptsToU64 pLen .full (BitVec.ofNat 64 0) ∗ Heap physAvail slotsAvail ∗ frameR)) ?_
      exact Entails.trans (sepConj_mono_left _ (bupd_intro _)) (by sep_perm)
  | cons v rest =>
    have hcap_ne : cap ≠ 0 := by simp at hle; omega
    simp only [List.length_cons] at hle hlen63 hNext ⊢
    simp only [hcap_ne, cap_ofNat64_ne_zero hlen63 (by omega : rest.length + 1 ≠ 0),
      Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 2
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    let tailU := ptsToUninit (buf + BitVec.ofNat 64 ((rest.length + 1) * 24)) ((cap - (rest.length + 1)) * 24)
    let fLoop := ptsToU64 pBuf .full buf ∗ ptsToU64 pLen .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      tailU ∗ Block buf (cap * 24) ∗ frameR
    have hloop := $loopLem Heap Block physAvail slotsAvail cfg ab post pbPtr buf (rest.length + 1) fLoop
      (by
        refine Entails.trans ?_ hNext
        simp only [hcap_ne, ↓reduceIte]; dsimp only [fLoop, tailU]
        refine Entails.trans (by sep_perm : _ ⊢
          ((|==> ptsToUninit buf ((rest.length + 1) * 24)) ∗
            ptsToUninit (buf + BitVec.ofNat 64 ((rest.length + 1) * 24)) ((cap - (rest.length + 1)) * 24)) ∗
          (Block buf (cap * 24) ∗ ptsToU64 pBuf .full buf ∗
            ptsToU64 pLen .full (BitVec.ofNat 64 (rest.length + 1)) ∗ Heap physAvail slotsAvail ∗ frameR)) ?_
        exact Entails.trans (sepConj_mono_left _ (bupd_merge_uninit_tail buf (rest.length + 1) cap hle hbnd))
          (by sep_perm))
      rest v 0 (by omega) (by omega) (by omega)
    rw [show buf + BitVec.ofNat 64 (0 * 24) = buf by simp] at hloop
    refine Entails.trans ?_ hloop
    refine Entails.trans (by dsimp only [fLoop, tailU]; sep_perm : _ ⊢ emp ∗
      (SpqrByteVecSliceOwn Block buf .full (v :: rest) ∗ Heap physAvail slotsAvail ∗ fLoop))
      (sepConj_mono_left _ (emp_bupd_uninit0 buf))
))

private theorem proto_pts_enter (pbPtr buf : BitVec 64) (cap : Nat) (xs : List (List (BitVec 8)))
    (frameR : SepProp) (hle : xs.length ≤ cap) (hlen63 : xs.length < 2 ^ 63)
    (hbnd : buf.toNat + cap * 24 ≤ 2 ^ 64)
    (hNext : ((if cap = 0 then emp else (|==> ptsToUninit buf (cap * 24)) ∗ Block buf (cap * 24)) ∗
      ptsToU64 (pbPtr + 8#64) .full buf ∗ ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 5 [.int .w64 pbPtr, .int .w64 buf]) :
    (ptsToU64 (pbPtr + 8#64) .full buf ∗ ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
      (if cap = 0 then emp
       else SpqrByteVecSliceOwn Block buf .full xs ∗
         ptsToUninit (buf + BitVec.ofNat 64 (xs.length * 24)) ((cap - xs.length) * 24) ∗ Block buf (cap * 24)) ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 0 [.int .w64 pbPtr] := by
  let pBuf := pbPtr + 8#64; let pLen := pbPtr + 16#64
  prove_v5_outer_enter proto_pts_loop

private theorem proto_polys_enter (pbPtr buf : BitVec 64) (cap : Nat) (xs : List (List (BitVec 8)))
    (frameR : SepProp) (hle : xs.length ≤ cap) (hlen63 : xs.length < 2 ^ 63)
    (hbnd : buf.toNat + cap * 24 ≤ 2 ^ 64)
    (hNext : ((if cap = 0 then emp else (|==> ptsToUninit buf (cap * 24)) ∗ Block buf (cap * 24)) ∗
      ptsToU64 (pbPtr + 0x20#64) .full buf ∗ ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 xs.length) ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 12 [.int .w64 pbPtr, .int .w64 buf]) :
    (ptsToU64 (pbPtr + 0x20#64) .full buf ∗ ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 xs.length) ∗
      (if cap = 0 then emp
       else SpqrByteVecSliceOwn Block buf .full xs ∗
         ptsToUninit (buf + BitVec.ofNat 64 (xs.length * 24)) ((cap - xs.length) * 24) ∗ Block buf (cap * 24)) ∗
      Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 7 [.int .w64 pbPtr] := by
  let pBuf := pbPtr + 0x20#64; let pLen := pbPtr + 0x28#64
  prove_v5_outer_enter proto_polys_loop

private theorem proto_pts_outer (pbPtr buf1 : BitVec 64) (cap1 : Nat) (frameR : SepProp)
    (hreq1 : cap1 * 24 < 2 ^ 63) (hne1 : buf1 ≠ 0#64)
    (hB7 : (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 7 [.int .w64 pbPtr]) :
    ((if cap1 = 0 then emp else (|==> ptsToUninit buf1 (cap1 * 24)) ∗ Block buf1 (cap1 * 24)) ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ Heap physAvail slotsAvail ∗ frameR) ⊢
      dropPbWp onExit pl Heap Block physAvail slotsAvail cfg ab post 5 [.int .w64 pbPtr, .int .w64 buf1] := by
  prog_steps_block
  by_cases hc1 : cap1 = 0
  · subst hc1
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, emp_sepConj]; exact hB7
  · simp only [hc1, cap_ofNat64_ne_zero (by omega : cap1 < 2 ^ 63) hc1, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine wpProgOps_call_ext_gpr0_bupd
      (xs := [buf1, ((BitVec.ofNat 64 cap1 + BitVec.ofNat 64 cap1 <<< 1) <<< 3), 8#64])
      (F := ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ frameR)
      rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
    · dsimp only [deallocPre]; rw [shift_mul24_toNat hreq1]
      refine Entails.trans (by sep_perm : _ ⊢
        (|==> ptsToUninit buf1 (cap1 * 24)) ∗
          (emp ∗ Block buf1 (cap1 * 24) ∗ Heap physAvail slotsAvail ∗
            (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ frameR))) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro hne1))) (by sep_perm)
    · dsimp only [deallocPost, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
        ProofLib.V4.envGet]
      exact Entails.trans (by sep_perm) hB7

end LoopHelpers

/-! ## 4. Public Specifications & `AbiCallOk` Theorems -/

public section

export LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx
)
export LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16Spec dropGluePolyEncoderSpec
  drop_glue_poly16_atom_ok drop_glue_sorted_set16_atom_ok drop_glue_poly_encoder_atom_ok
)
export LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16UnifiedSpec dropGluePolyEncoderUnifiedSpec
  drop_glue_poly16_unified_atom_ok drop_glue_sorted_set16_unified_atom_ok
  drop_glue_poly_encoder_unified_atom_ok
)

/-- Parametric AAPCS64 contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
@[expose] def dropGlueProtoPolyEncoderUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 48 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = pbPtr⌝ ∗
    ProtoPolyEncoderOwn Block pbPtr .full pb ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 0x38 ∗
    Heap physAvail slotsAvail

/-- AAPCS64 contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
@[expose] def dropGlueProtoPolyEncoderSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 48 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = pbPtr⌝ ∗
    ProtoPolyEncoderOwn m.Block pbPtr .full pb ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 0x38 ∗
    m.Heap physAvail slotsAvail

/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
theorem drop_glue_proto_poly_encoder_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb physAvail slotsAvail deallocSN) := by
  refine abiCallOk_of_bupd_post ?_
  have hLinked := dropPb_prog_linked Heap Block physAvail slotsAvail deallocSN hpl hcode hdealloc_ok
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0) (tp := 0#64)
    hLinked (by dsimp only [dropPbExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty]; decide) (Nat.le_refl _)
    (fun xs => match xs with
      | [p] => ⌜p = pbPtr⌝ ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail))
    (fun rb => by dsimp only [aapcs64GprVals, dropGlueProtoPolyEncoderUnifiedSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [dropGlueProtoPolyEncoderUnifiedSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  match xs, hlen with
  | [p], _ =>
    dsimp only; prog_inline; intro ab _; dsimp only [List.map, dropPbMidFn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜p = pbPtr⌝ ∗ ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail ∗ ctx) ?_
    refine pure_sepConj_elim_left fun hp => ?_; subst p
    unfold ProtoPolyEncoderOwn
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbnd56, hpad4⟩ => ?_
    unfold SpqrNestedByteVecOwn
    rw [sepConj_assoc, sepExists_sepConj_left]; refine sepExists_elim fun cap1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun buf1 => ?_
    simp only [↓reduceIte]
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle1, hreq1, hne1, _, hbnd1⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ cap2 : Nat, ∃ₛ buf2 : BitVec 64,
        ⌜(pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.polys.length ≤ cap2 ∧ cap2 * 24 < 2 ^ 63 ∧
          buf2 ≠ 0#64 ∧ buf2.toNat % 8 = 0 ∧ buf2.toNat + cap2 * 24 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 ((pbPtr + 0x18#64) + 8#64) .full buf2 ∗
        ptsToU64 ((pbPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
        (if cap2 = 0 then emp
         else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
           ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
           Block buf2 (cap2 * 24))) ∗
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (pbPtr + 8#64) .full buf1 ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
        (if cap1 = 0 then emp
         else SpqrByteVecSliceOwn Block buf1 .full pb.pts ∗
           ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
           Block buf1 (cap1 * 24)) ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ ptsTo (pbPtr + 0x34#64) .full pad ∗
        Heap physAvail slotsAvail)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap2 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun buf2 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle2, hreq2, hne2, _, hbnd2⟩ => ?_
    rw [show (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 by rw [BitVec.add_assoc]; rfl]
    let hdrTail := ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗ ptsTo (pbPtr + 0x34#64) .full pad
    let polysBuf :=
      if cap2 = 0 then emp
      else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
        ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
        Block buf2 (cap2 * 24)
    let post0 : List Val → SepProp :=
      fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        |==> (ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail)
    -- B0..B4 → B5 (`pb.pts` inner loop)
    refine Entails.trans (by dsimp only [hdrTail, polysBuf]; sep_perm)
      (proto_pts_enter Heap Block physAvail slotsAvail { tlsBase := 0#64 } ab post0
        pbPtr buf1 cap1 pb.pts
        (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 (pbPtr + 0x20#64) .full buf2 ∗ ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
          hdrTail ∗ polysBuf)
        hle1 (by omega) hbnd1 ?_)
    -- B5..B6 → B7 (`pb.pts` outer dealloc)
    refine Entails.trans (by sep_perm)
      (proto_pts_outer Heap Block physAvail slotsAvail { tlsBase := 0#64 } ab post0 pbPtr buf1 cap1
        (ptsToU64 (pbPtr + 8#64) .full buf1 ∗ ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (pbPtr + 0x20#64) .full buf2 ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length) ∗ hdrTail ∗ polysBuf)
        hreq1 hne1 ?_)
    -- B7..B11 → B12 (`pb.polys` inner loop)
    refine Entails.trans (by dsimp only [polysBuf]; sep_perm)
      (proto_polys_enter Heap Block physAvail slotsAvail { tlsBase := 0#64 } ab post0
        pbPtr buf2 cap2 pb.polys
        (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (pbPtr + 8#64) .full buf1 ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗ hdrTail)
        hle2 (by omega) hbnd2 ?_)
    -- B12 → B14 (`ret`) or B13 (`tailCall __rust_dealloc`)
    prog_steps_block
    let hdr56 :=
      (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (pbPtr + 8#64) .full buf1 ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length)) ∗
      (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (pbPtr + 0x20#64) .full buf2 ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length)) ∗
      hdrTail
    have hhdr : hdr56 ⊢ |==> ptsToUninit pbPtr 0x38 :=
      proto_hdr56_to_uninit pbPtr (BitVec.ofNat 64 cap1) buf1 (BitVec.ofNat 64 pb.pts.length)
        (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 pb.polys.length) pb.idx pad hpad4 hbnd56
    by_cases hc2 : cap2 = 0
    · subst hc2
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte, emp_sepConj]
      prog_steps_block
      dsimp only [post0, ProofLib.Arm64.V4.Bridges.matchGprList]
      refine Entails.trans (by dsimp only [hdr56]; sep_perm : _ ⊢ hdr56 ∗ Heap physAvail slotsAvail) ?_
      exact Entails.trans (sepConj_mono_left _ hhdr) (bupd_frame_r _ _)
    · simp only [hc2, cap_ofNat64_ne_zero (by omega : cap2 < 2 ^ 63) hc2, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine wpProgTerm_tailCall_ext_gpr0_bupd
        (xs := [buf2, ((BitVec.ofNat 64 cap2 + BitVec.ofNat 64 cap2 <<< 1) <<< 3), 8#64])
        (F := ptsToUninit pbPtr 0x38)
        rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
      · dsimp only [deallocPre]; rw [shift_mul24_toNat hreq2]
        refine Entails.trans (by dsimp only [hdr56]; sep_perm : _ ⊢
          ((|==> ptsToUninit buf2 (cap2 * 24)) ∗ hdr56) ∗
            (emp ∗ Block buf2 (cap2 * 24) ∗ Heap physAvail slotsAvail)) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_pair_sep Entails.rfl hhdr))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (pure_intro hne2))) (by sep_perm)
      · dsimp only [deallocPost, post0, ProofLib.Arm64.V4.Bridges.matchGprList]
        exact Entails.trans (by sep_perm) (bupd_intro _)

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
theorem drop_glue_proto_poly_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueProtoPolyEncoderSpec m pbPtr pb physAvail slotsAvail deallocSN) :=
  drop_glue_proto_poly_encoder_unified_atom_ok m.Heap m.Block pbPtr pb physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

end

end LibsignalBinary.Proofs.Spqr.PolyDrop
