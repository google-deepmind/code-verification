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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DropPb1Decomp
import GeneratedLean.VDec.SpqrV5DropPb2Decomp

/-!
# SPQR v1.6.0 `pqrpb::chain::Epoch` & `Option<pqrpb::Chain>` Drop Glues (`KeyHistoryDropPb`)

Proves `0-sorry` `AbiCallOk` contracts for the protobuf chain drop glues in `LibsignalBinary`
using ProofLib V5 (`MidProg` + `Arm64ProgLinked`):
1. `drop_slice_epoch_pb_atom_ok`: `drop_in_place<&mut [pqrpb::chain::Epoch]>`
2. `drop_opt_chain_pb_atom_ok`: `drop_in_place<Option<pqrpb::Chain>>`
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs
  ptsTo ptsToU32 ptsToU64 ptsToUninit emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_frame_r bupd_mono bupd_trans bupd_intro
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_split
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  pure_intro assert_pure_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainEpochPB ChainPB)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropSliceEpochPbAtom dropOptChainPbAtom
  SpqrChainPlacement SpqrChainCodeCtx add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  freeBlockNoRefundSpec dealloc_no_refund_ok
  uninit_of_vecHdr24 uninit_of_dir_shell uninit_of_optDir_none
  lsl7_sub_lsl4 ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_add_one_ne_zero ofNat64_sub_one
)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open GeneratedLean.VDec.SpqrV5DropPb1Decomp (
  spqrDropPb1_ccTable spqrDropPb1_hints spqrDropPb1_l2 spqrDropPb1_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5DropPb2Decomp (
  spqrDropPb2_ccTable spqrDropPb2_hints spqrDropPb2_l2 spqrDropPb2_lowerSoundWith
)

/-! ## Shared SL, Pure, & Dealloc Helpers -/

private theorem ofNat64_ne_zero_beq {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  cases h : (BitVec.ofNat 64 n == 0#64) with
  | false => rfl
  | true => exact absurd ((ofNat64_eq_zero_iff hlt).mp (by simpa using h)) hne

private theorem pure_elim_r {φ : Prop} {A B C : SepProp} (h : φ → (A ∗ B) ⊢ C) :
    (A ∗ ⌜φ⌝ ∗ B) ⊢ C := Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem reaches_pure_elim3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ D) post) :
    AtomSep.Reaches onExit pc (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ D) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) (AtomSep.Reaches.pure_left fun hφ =>
    AtomSep.Reaches.mono_pre (by sep_perm) (h hφ))

private theorem uninit_of_vec_buf (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hsplit := ptsToUninit_split ptr bs.length (cap - bs.length) (by omega)
  rw [Nat.add_sub_of_le hle] at hsplit; rw [hsplit]; exact Entails.rfl

private theorem bupd_merge_uninit (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ((|==> ptsToUninit addr m) ∗ (|==> ptsToUninit (addr + BitVec.ofNat 64 m) n)) ⊢
      |==> ptsToUninit addr (m + n) := by
  refine Entails.trans (AtomSep.bupd_sep_pair Entails.rfl Entails.rfl) (bupd_mono ?_)
  rw [ptsToUninit_split addr m n h]; exact Entails.rfl

private theorem bupd_uninit_of_dir (p : BitVec 64) (ctr : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) :
    ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24) ∗
      ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) ⊢
      |==> ptsToUninit p 56 := by
  have hpair : ((|==> ptsToUninit p 24) ∗ (|==> ptsToUninit (p + 0x18#64) 24)) ⊢
      |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24) :=
    AtomSep.bupd_sep_pair Entails.rfl Entails.rfl
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left
      (ptsToU32 (p + 0x30#64) .full ctr ∗ ptsTo (p + 0x34#64) .full pad) hpair)
      (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono (Entails.trans (by sep_perm) (uninit_of_dir_shell p ctr hpad)))
          (by rw [bupd_trans]; exact Entails.rfl))))

private theorem uninit_of_optChainParamsPb (p : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    dsimp only [OptChainParamsPBOwn]; apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; rintro ⟨_, htail⟩
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) =
        ptsTo p .full (leBytes32 0#32 ++ tail) := by rw [ptsTo_append (by simp [htail])]; rfl
    rw [heq]; exact (by simp [htail] : (leBytes32 0#32 ++ tail).length = 12) ▸ ptsTo_uninit_of_full p _
  | some params =>
    dsimp only [OptChainParamsPBOwn]; apply pure_sepConj_elim_left; intro _
    have heq : (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full params.maxJump ∗
        ptsToU32 (p + 8#64) .full params.maxOooKeys) =
        ptsTo p .full (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys) := by
      rw [List.append_assoc,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 params.maxJump).length = 4#64 from rfl,
        show p + 4#64 + 4#64 = p + 8#64 from addr_add_nat_add p 4 4]; rfl
    rw [heq]
    exact (by simp : (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys).length = 12) ▸
      ptsTo_uninit_of_full p _

private theorem uninit_of_optChainPb_none (p : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 72) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p 80 := by
  have heq : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail) := by rw [ptsTo_append (by simp [htail])]; rfl
  rw [heq]; exact (by simp [htail] : (leBytes64 vecNoneNicheWord ++ tail).length = 80) ▸ ptsTo_uninit_of_full p _

private theorem uninit_of_chainPb_shell (ptr w0 w1 w2 w3 w4 w5 ep0 ep1 : BitVec 64)
    (optParams : Option ChainParamsPB) (dir : BitVec 32) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗
      ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ⊢ |==> ptsToUninit ptr 80 := by
  have h12 := Entails.trans (sepConj_mono (uninit_of_vecHdr24 ptr w0 w1 w2)
    (uninit_of_vecHdr24 (ptr + 0x18#64) w3 w4 w5)) (bupd_merge_uninit ptr 24 24 (by decide))
  have h3 : (ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ⊢
      |==> ptsToUninit (ptr + 0x30#64) 16 := by
    have heq : (ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) =
        ptsTo (ptr + 0x30#64) .full (leBytes64 ep0 ++ leBytes64 ep1) := by
      rw [← addr_add_nat_add ptr 48 8, ptsTo_append (by simp)]; rfl
    rw [heq]; exact (by simp : (leBytes64 ep0 ++ leBytes64 ep1).length = 16) ▸ ptsTo_uninit_of_full _ _
  have h34 : ((ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full optParams) ⊢ |==> ptsToUninit (ptr + 0x30#64) 28 := by
    refine Entails.trans (sepConj_mono h3 (uninit_of_optChainParamsPb (ptr + 0x40#64) optParams)) ?_
    rw [show ptr + 0x40#64 = (ptr + 0x30#64) + BitVec.ofNat 64 16 from (addr_add_nat_add ptr 48 16).symm]
    exact bupd_merge_uninit (ptr + 0x30#64) 16 12 (by decide)
  have h345 : (((ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1) ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full optParams) ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ⊢ |==> ptsToUninit (ptr + 0x30#64) 32 := by
    refine Entails.trans (sepConj_mono h34 (ptsTo_uninit_of_full (ptr + 0x4c#64) (leBytes32 dir))) ?_
    rw [show ptr + 0x4c#64 = (ptr + 0x30#64) + BitVec.ofNat 64 28 from (addr_add_nat_add ptr 48 28).symm]
    exact bupd_merge_uninit (ptr + 0x30#64) 28 4 (by decide)
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono h12 h345) (bupd_merge_uninit ptr 48 32 (by decide)))

private def freeAnyNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ∃ₛ req : Nat, ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 req ∗ block rb.x0 req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

private theorem dealloc_any_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeAnyNoRefundSpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [freeAnyNoRefundSpec]
  refine AtomSep.Reaches.mono_pre (by simp only [AtomSep.sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply AtomSep.Reaches.exists_left; intro req; apply reaches_pure_elim3; intro hne
  refine AtomSep.Reaches.mono_pre ?_
    ((dealloc_no_refund_ok m rb0.x0 req physAvail slotsAvail freeStackNeed hdealloc)
      rb0 freeStackNeed hsp0 (Nat.le_refl _))
  dsimp only [freeBlockNoRefundSpec]; sep_frame

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  ∃ₛ req : Nat, ⌜xs.getD 0 0#64 ≠ 0#64⌝ ∗
    ptsToUninit (xs.getD 0 0#64) req ∗ block (xs.getD 0 0#64) req ∗ heap physAvail slotsAvail

private theorem bupd_deallocPre_of_vec_buf (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (bufPtr w1 w2 : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hne : bufPtr ≠ 0#64) (hle : bs.length ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block bufPtr cap ∗ heap physAvail slotsAvail) ⊢
      |==> deallocPre heap block physAvail slotsAvail [bufPtr, w1, w2] := by
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left (block bufPtr cap ∗ heap physAvail slotsAvail)
      (uninit_of_vec_buf bufPtr bs cap hle hcap))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  dsimp only [deallocPre, List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  exact pure_sepConj_intro_left hne (by sep_perm)

private theorem enter_blk {onExit : ProcessOutcome → Prop}
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {Pre : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
      cfg ab (fun o _ => onExit o) blk.ops args.reverse
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
        blkId (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
          cfg fn ab post tailPost (fun o _ => onExit o)) post tailPost blk.term env')) :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
      cfg fn ab post tailPost (fun o _ => onExit o) blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased
    (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) hBlk hBody

/-! ## 1. `drop_in_place<&mut [pqrpb::chain::Epoch]>` (`dropSliceEpochPbAtom`) -/

public section

/-- `AbiSpec` for `core::ptr::drop_in_place<&mut [pqrpb::chain::Epoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropSliceEpochPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochPBSliceOwn block basePtr .full es ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit basePtr (es.length * 112) ∗ heap physAvail slotsAvail

#derive_abi_frames dropSliceEpochPbSpec

end

private theorem atomVeneers_drop_slice_epb {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrChainPlacement pl) : ctx ⊢ AtomVeneersLoaded dropSliceEpochPbAtom pl := by
  refine Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩⟩
  · exact hpl.ven_drop_slice_epb_dealloc1
  · exact hpl.ven_drop_slice_epb_dealloc2
  · exact hpl.ven_drop_slice_epb_dealloc3
  · exact hpl.ven_drop_slice_epb_dealloc4
  · cases h

private def dropSliceExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.symAddr rustDeallocSym else pl.atomAddr dropSliceEpochPbAtom.id)
    spqrDropPb2_ccTable).withCall 0 1
      (mkV4GprSpec 1 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
        (fun _ _ => m.Heap physAvail slotsAvail))

private def dropSliceProg : MidProg :=
  MidProg.add MidProg.empty 1
    { fn := spqrDropPb2_l2, cc := 0
      abPred := FrameChunksAbLayout spqrDropPb2_hints.frameSize spqrDropPb2_hints.chunks }

private abbrev dropSliceBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased dropSliceProg (dropSliceExt m physAvail slotsAvail)
    cfg (fun o _ => onExit o)) .erased (dropSliceExt m physAvail slotsAvail) cfg
    spqrDropPb2_l2 ab post post (fun o _ => onExit o) blkId args

section DropSliceStages

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
  (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)

/-- Shared V5 dealloc block (`B5`/`B7`/`B10`/`B12`). -/
private theorem dropSlice_vec_call_blk (blkCall blkNext : BlockId)
    (ptrOff hdrAddr ptr56 remBv bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (R : SepProp)
    (hPtrAddr : ptr56 + ptrOff = hdrAddr + 8#64)
    (hne : bufPtr ≠ 0#64) (hle : bs.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hBlkCall : spqrDropPb2_l2.blocks[blkCall]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 ptrOff) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
                .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call 0 1 [2, 7, 0]]
        term := .br blkNext [6, 5] })
    (hCont : ((|==> ptsToUninit hdrAddr 24) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post blkNext [.int .w64 remBv, .int .w64 ptr56]) :
    (ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      m.Block bufPtr cap ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post blkCall
        [.int .w64 (BitVec.ofNat 64 cap), .int .w64 remBv, .int .w64 ptr56] := by
  refine enter_blk hBlkCall ?_; dsimp only [List.reverse, List.reverseAux]
  prog_pure_n 2; rw [hPtrAddr]; prog_load; prog_pure_n 2
  refine wpProgOps_call_ext_gpr0_bupd (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64])
    (F := ptsToU64 hdrAddr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrAddr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrAddr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ R)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
  · refine Entails.trans ?_ (bupd_frame_r _ _)
    refine Entails.trans ?_ (sepConj_mono_left _ (bupd_deallocPre_of_vec_buf m.Heap m.Block
      physAvail slotsAvail bufPtr (BitVec.ofNat 64 cap) 1#64 bs cap hne hle (by omega)))
    sep_perm
  · prog_steps_block
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _
      (uninit_of_vecHdr24 hdrAddr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length)))) hCont

/-- Shared V5 stage for both `e.send = some dir` (`B4..B7 -> B8`) and `e.recv = some dir` (`B9..B12 -> B2`). -/
private theorem dropSlice_optDir_some (blkCheck blkCall1 blkLoad2 blkCall2 blkNext : BlockId)
    (ptrOff1 capOff2 ptrOff2 dirPtr ptr56 remBv bufPtr : BitVec 64)
    (cap : Nat) (dir : CryptoVerification.LibsignalSpqrV1.EpochDirectionPB)
    (pad : List (BitVec 8)) (R : SepProp)
    (hPtr1 : ptr56 + ptrOff1 = dirPtr + 8#64) (hCap2 : ptr56 + capOff2 = dirPtr + 24#64)
    (hPtr2 : ptr56 + ptrOff2 = (dirPtr + 24#64) + 8#64)
    (hpad : pad.length = 4) (hne : bufPtr ≠ 0#64) (hle : dir.next.length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hBlkCheck : spqrDropPb2_l2.blocks[blkCheck]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0]]
        term := .condBr 0 blkLoad2 [3, 2] blkCall1 [4, 3, 2] })
    (hBlkCall1 : spqrDropPb2_l2.blocks[blkCall1]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 ptrOff1) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
                .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call 0 1 [2, 7, 0]]
        term := .br blkLoad2 [6, 5] })
    (hBlkLoad2 : spqrDropPb2_l2.blocks[blkLoad2]? = some
      { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 capOff2) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
                .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
        term := .condBr 0 blkNext [6, 5] blkCall2 [2, 6, 5] })
    (hBlkCall2 : spqrDropPb2_l2.blocks[blkCall2]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops := [.pure (.const .w64 ptrOff2) [], .pure (.bin .add .w64) [1, 0], .load .w64 0,
                .pure (.const .w32 1#32) [], .pure (.const .w64 1#64) [], .call 0 1 [2, 7, 0]]
        term := .br blkNext [6, 5] })
    (hCont : ((|==> ptsToUninit dirPtr 56) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post blkNext [.int .w64 remBv, .int .w64 ptr56]) :
    (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
      ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 dir.next.length) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full dir.next ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 dir.next.length) (cap - dir.next.length) ∗
         m.Block bufPtr cap) ∗
      SpqrByteVecOwn m.Block (dirPtr + 24#64) .full dir.prev ∗
      ptsToU32 (dirPtr + 48#64) .full dir.ctr ∗ ptsTo (dirPtr + 52#64) .full pad ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post blkCheck
        [.int .w64 (BitVec.ofNat 64 cap), .int .w64 remBv, .int .w64 ptr56] := by
  have hAtLoad2 : ((|==> ptsToUninit dirPtr 24) ∗
      SpqrByteVecOwn m.Block (dirPtr + 24#64) .full dir.prev ∗
      ptsToU32 (dirPtr + 48#64) .full dir.ctr ∗ ptsTo (dirPtr + 52#64) .full pad ∗
      m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post blkLoad2 [.int .w64 remBv, .int .w64 ptr56] := by
    dsimp only [SpqrByteVecOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro cap2; apply sepExists_elim; intro buf2
    simp only [AtomSep.sepConj_assoc]
    apply pure_elim_r; rintro ⟨_, hle2, hcap2, hne2, _⟩
    refine enter_blk hBlkLoad2 ?_; dsimp only [List.reverse, List.reverseAux]
    prog_pure_n 2; rw [hCap2]; prog_load; prog_steps_block
    have hDone : ((|==> ptsToUninit (dirPtr + 24#64) 24) ∗ m.Heap physAvail slotsAvail ∗
        (|==> ptsToUninit dirPtr 24 ∗ ptsToU32 (dirPtr + 48#64) .full dir.ctr ∗
          ptsTo (dirPtr + 52#64) .full pad ∗ R)) ⊢
        dropSliceBlk m physAvail slotsAvail cfg ab post blkNext [.int .w64 remBv, .int .w64 ptr56] :=
      Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _
        (bupd_uninit_of_dir dirPtr dir.ctr hpad))) hCont
    by_cases hc2 : cap2 = 0
    · subst hc2; simp only [beq_self_eq_true, ↓reduceIte]
      exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _
        (uninit_of_vecHdr24 (dirPtr + 24#64) 0#64 buf2 (BitVec.ofNat 64 dir.prev.length)))) hDone
    · simp only [hc2, ofNat64_ne_zero_beq hc2 (by omega), Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm) (dropSlice_vec_call_blk m physAvail slotsAvail cfg ab post
        blkCall2 blkNext ptrOff2 (dirPtr + 24#64) ptr56 remBv buf2 cap2 dir.prev _ hPtr2 hne2 hle2
        hcap2 hBlkCall2 hDone)
  refine enter_blk hBlkCheck ?_; dsimp only [List.reverse, List.reverseAux]; prog_steps_block
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [beq_self_eq_true, ↓reduceIte]
    exact Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _
      (uninit_of_vecHdr24 dirPtr 0#64 bufPtr (BitVec.ofNat 64 dir.next.length)))) hAtLoad2
  · simp only [hcap0, ofNat64_ne_zero_beq hcap0 (by omega), Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm) (dropSlice_vec_call_blk m physAvail slotsAvail cfg ab post
      blkCall1 blkLoad2 ptrOff1 dirPtr ptr56 remBv bufPtr cap dir.next _ hPtr1 hne hle hcap63
      hBlkCall1 (Entails.trans (by sep_perm) hAtLoad2))

private theorem dropSlice_loop_wp :
    ∀ (e : ChainEpochPB) (rest : List ChainEpochPB) (elemPtr : BitVec 64) (R : SepProp),
      (e :: rest).length < 2 ^ 63 →
      elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (((|==> ptsToUninit elemPtr ((e :: rest).length * 112)) ∗ m.Heap physAvail slotsAvail ∗ R) ⊢ post []) →
      (ChainEpochPBOwn m.Block elemPtr .full e ∗
        ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 3
        [.int .w64 (BitVec.ofNat 64 (e :: rest).length), .int .w64 (elemPtr + 0x38#64)]
  | e, rest, elemPtr, R, hlen, hbnd, hPost => by
    dsimp only [ChainEpochPBOwn]; rw [AtomSep.sepConj_assoc]
    apply pure_sepConj_elim_left; intro _
    have hAtB2 : ((|==> ptsToUninit elemPtr 56) ∗ (|==> ptsToUninit (elemPtr + 56#64) 56) ∗
        ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 2
        [.int .w64 (BitVec.ofNat 64 (e :: rest).length), .int .w64 (elemPtr + 0x38#64)] := by
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left
          (ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
            m.Heap physAvail slotsAvail ∗ R) (bupd_merge_uninit elemPtr 56 56 (by decide))) ?_)
      prog_enter; prog_steps_block
      cases rest with
      | nil =>
        simp only [ChainEpochPBSliceOwn, List.length_singleton, beq_self_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block; exact Entails.trans (by sep_perm) hPost
      | cons e2 rest2 =>
        have hneq1 : (BitVec.ofNat 64 (e :: e2 :: rest2).length == 1#64) = false := by
          cases h : (BitVec.ofNat 64 (e :: e2 :: rest2).length == 1#64) with
          | false => rfl
          | true =>
            exfalso; simp only [List.length_cons] at hlen h
            have := (ofNat64_eq_one_iff (n := rest2.length + 2) (by omega)).mp (by simpa using h)
            omega
        simp only [hneq1, Bool.false_eq_true, ↓reduceIte]
        rw [show BitVec.ofNat 64 (e :: e2 :: rest2).length - 1#64 =
              BitVec.ofNat 64 (e2 :: rest2).length by
            simpa [List.length_cons] using ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega),
          show elemPtr + 168#64 = (elemPtr + 0x70#64) + 0x38#64 by bv_omega]
        dsimp only [ChainEpochPBSliceOwn]
        refine Entails.trans (by sep_perm) (dropSlice_loop_wp e2 rest2 (elemPtr + 0x70#64)
          ((|==> ptsToUninit elemPtr 112) ∗ R)
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega)) ?_)
        refine Entails.trans ?_ hPost
        refine Entails.trans ?_ (sepConj_mono_left (m.Heap physAvail slotsAvail ∗ R) (by
          rw [show (e :: e2 :: rest2).length * 112 = 112 + (e2 :: rest2).length * 112 by
            simp only [List.length_cons]; omega]
          exact bupd_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega)))
        sep_perm
    have hAfterSend : ((|==> ptsToUninit elemPtr 56) ∗
        OptEpochDirectionPBOwn m.Block (elemPtr + 56#64) .full e.recv ∗
        ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
        m.Heap physAvail slotsAvail ∗ R) ⊢
      dropSliceBlk m physAvail slotsAvail cfg ab post 8
        [.int .w64 (BitVec.ofNat 64 (e :: rest).length), .int .w64 (elemPtr + 0x38#64)] := by
      cases hrecv : e.recv with
      | none =>
        dsimp only [OptEpochDirectionPBOwn]
        simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
        apply sepExists_elim; intro tail; simp only [AtomSep.sepConj_assoc]
        apply pure_elim_r; rintro ⟨_, htail⟩
        prog_enter; prog_steps_block
        simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
        exact Entails.trans (sepConj_mono_right _ (Entails.trans (by sep_perm)
          (sepConj_mono_left _ (uninit_of_optDir_none (elemPtr + 56#64) htail)))) hAtB2
      | some dir =>
        dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]
        simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
        apply sepExists_elim; intro pad; simp only [AtomSep.sepConj_assoc]
        apply pure_elim_r; rintro ⟨_, hpad⟩; rw [SpqrByteVecOwn]
        simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
        apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
        simp only [AtomSep.sepConj_assoc]; apply pure_elim_r; rintro ⟨_, hle, hcap63, hne, _⟩
        prog_enter; prog_steps_block
        simp only [ofNat64_add_one_ne_zero hcap63, Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm) (dropSlice_optDir_some m physAvail slotsAvail cfg ab post
          9 10 11 12 2 8#64 0x18#64 0x20#64 (elemPtr + 56#64) (elemPtr + 0x38#64)
          (BitVec.ofNat 64 (e :: rest).length) bufPtr cap dir pad
          (|==> ptsToUninit elemPtr 56 ∗ ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ R)
          (by bv_omega) (by bv_omega) (by bv_omega) hpad hne hle hcap63 rfl rfl rfl rfl
          (Entails.trans (by sep_perm) hAtB2))
    cases hsend : e.send with
    | none =>
      rw [OptEpochDirectionPBOwn]; simp only [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro tail; simp only [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, htail⟩
      prog_enter; prog_pure_n 2; prog_load; prog_steps_block
      simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
      exact Entails.trans (Entails.trans (by sep_perm)
        (sepConj_mono_left _ (uninit_of_optDir_none elemPtr htail))) hAfterSend
    | some dir =>
      rw [OptEpochDirectionPBOwn, EpochDirectionPBOwn]; simp only [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad; simp only [AtomSep.sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, hpad⟩; rw [SpqrByteVecOwn]
      simp only [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
      simp only [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap63, hne, _⟩
      prog_enter; prog_pure_n 2; prog_load; prog_steps_block
      simp only [ofNat64_add_one_ne_zero hcap63, Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm) (dropSlice_optDir_some m physAvail slotsAvail cfg ab post
        4 5 6 7 8 0xffffffffffffffd0#64 0xffffffffffffffe0#64 0xffffffffffffffe8#64
        elemPtr (elemPtr + 0x38#64) (BitVec.ofNat 64 (e :: rest).length) bufPtr cap dir pad
        (OptEpochDirectionPBOwn m.Block (elemPtr + 56#64) .full e.recv ∗
          ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ R)
        (by bv_omega) (by bv_omega) (by bv_omega) hpad hne hle hcap63 rfl rfl rfl rfl
        (Entails.trans (by sep_perm) hAfterSend))

end DropSliceStages

public section

/-- Verified `AbiCallOk` contract for `drop_in_place<&mut [pqrpb::chain::Epoch]>`. -/
theorem drop_slice_epoch_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbSpec m.Heap m.Block basePtr es physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropSliceEpochPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded dropSliceEpochPbAtom pl := atomVeneers_drop_slice_epb hpl
  let stackOf : SymId → Nat := fun s => if s = 0 then freeStackNeed else 32 + freeStackNeed
  have hExtSound : Arm64ExtSound onExit ctx (dropSliceExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _) rfl (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail freeStackNeed hdealloc) (by decide) (by decide)
  have hLinked : Arm64ProgLinked onExit ctx dropSliceProg (dropSliceExt m physAvail slotsAvail)
      stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls => ?_
    exact spqrDropPb2_lowerSoundWith onExit pl ctx envCtx freeStackNeed
      (fun d => stackOf d.sym) hcode hven
      (fun d hd => by
        simp only [spqrDropPb2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; exact Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLook hSig hCall => by
        simp only [spqrDropPb2_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl; refine ⟨rfl, ?_⟩
        convert hCalls 0 1 calleeCc sig spec hLook hSig hCall using 2
        dsimp [AtomSep.ObjLink.LinkPlacement.resolveTarget, dropSliceExt, rustDeallocSym,
          ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty]
        exact BitVec.add_zero _)
  apply AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      ⌜xs.getD 0 0#64 = basePtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 es.length ∧
        es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochPBSliceOwn m.Block basePtr .full es ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => |==> (ptsToUninit basePtr (es.length * 112) ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hxs
  apply pure_elim_r; rintro ⟨hx0, hx1, hlen, hbnd⟩
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at hx0 hx1
  subst x0; subst x1
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps_block
  cases es with
  | nil =>
    simp only [ChainEpochPBSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero,
      beq_self_eq_true, ↓reduceIte]
    prog_steps_block; dsimp only [matchGprList]; exact Entails.trans (by sep_cancel) (bupd_intro _)
  | cons e rest =>
    simp only [ofNat64_ne_zero_beq (by simp : (e :: rest).length ≠ 0) (by omega),
      Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; dsimp only [ChainEpochPBSliceOwn]
    refine Entails.trans (by sep_perm) (dropSlice_loop_wp m physAvail slotsAvail { tlsBase := 0#64 }
      ab _ e rest basePtr ctx hlen hbnd ?_)
    dsimp only [matchGprList]; exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_cancel))

@[expose] def dropSliceEpochPbEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

theorem drop_slice_epoch_pb_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbEmptySpec m.Heap basePtr physAvail slotsAvail freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := dropSliceEpochPbSpec m.Heap m.Block basePtr [] physAvail slotsAvail freeStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (drop_slice_epoch_pb_atom_ok m basePtr [] physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  · dsimp only [dropSliceEpochPbEmptySpec, dropSliceEpochPbSpec, ChainEpochPBSliceOwn]
    apply pure_sepConj_elim_left; rintro ⟨hx0, hx1⟩; rw [AtomSep.emp_sepConj]
    exact assert_pure_left (pure_intro ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩)
  · dsimp only [dropSliceEpochPbEmptySpec, dropSliceEpochPbSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, AtomSep.emp_sepConj]; exact Entails.rfl

/-! ## 2. `drop_in_place<Option<pqrpb::Chain>>` (`dropOptChainPbAtom`) -/

/-- `AbiSpec` for `core::ptr::drop_in_place<Option<pqrpb::Chain>>(ptr @ x0)`. -/
@[expose] def dropOptChainPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = ptr⌝ ∗ OptChainPBOwn block ptr .full opt ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit ptr 80 ∗ heap physAvail slotsAvail

#derive_abi_frames dropOptChainPbSpec

end

private theorem atomVeneers_drop_opt_cpb {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : SpqrChainPlacement pl) : ctx ⊢ AtomVeneersLoaded dropOptChainPbAtom pl := by
  refine Entails.trans (AtomSep.affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rcases hr with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · exact hpl.ven_drop_opt_cpb_slice
  · exact hpl.ven_drop_opt_cpb_dealloc1
  · exact hpl.ven_drop_opt_cpb_dealloc2
  · cases h

private def dropSliceAnySpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ∃ₛ es : List ChainEpochPB,
      ⌜rb.x1 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
        rb.x0.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
      ChainEpochPBSliceOwn block rb.x0 .full es ∗ heap physAvail slotsAvail
  post := fun rb _ => ptsToUninit rb.x0 (rb.x1.toNat * 112) ∗ heap physAvail slotsAvail

private theorem drop_slice_epoch_pb_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (r pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p r pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceAnySpec m.Heap m.Block physAvail slotsAvail freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropSliceAnySpec]
  refine AtomSep.Reaches.mono_pre (by simp only [AtomSep.sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply AtomSep.Reaches.exists_left; intro es; apply reaches_pure_elim3; rintro ⟨hx1, hlen, hbnd⟩
  rw [show rb0.x1.toNat = es.length by rw [hx1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
  refine AtomSep.Reaches.mono_pre ?_
    ((drop_slice_epoch_pb_atom_ok m rb0.x0 es physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
      rb0 (32 + freeStackNeed) hsp0 (Nat.le_refl _))
  dsimp only [dropSliceEpochPbSpec]; sep_frame

private def dropSlicePre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs : List (BitVec 64)) : SepProp :=
  ∃ₛ es : List ChainEpochPB,
    ⌜xs.getD 1 0#64 = BitVec.ofNat 64 es.length ∧ es.length < 2 ^ 63 ∧
      (xs.getD 0 0#64).toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochPBSliceOwn block (xs.getD 0 0#64) .full es ∗ heap physAvail slotsAvail

private def dropSlicePost (heap : Nat → Nat → SepProp)
    (physAvail slotsAvail : Nat) (xs _ : List (BitVec 64)) : SepProp :=
  ptsToUninit (xs.getD 0 0#64) ((xs.getD 1 0#64).toNat * 112) ∗ heap physAvail slotsAvail

private def dropOptExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty
    (fun s => match s with
      | 0 => pl.atomAddr dropSliceEpochPbAtom.id
      | 1 => pl.symAddr rustDeallocSym
      | _ => pl.atomAddr dropOptChainPbAtom.id)
    spqrDropPb1_ccTable).withCall 0 1
      (mkV4GprSpec 1 2 0 (dropSlicePre m.Heap m.Block physAvail slotsAvail)
        (dropSlicePost m.Heap physAvail slotsAvail))).withCall 1 2
      (mkV4GprSpec 2 3 0 (deallocPre m.Heap m.Block physAvail slotsAvail)
        (fun _ _ => m.Heap physAvail slotsAvail))

private def dropOptProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := spqrDropPb1_l2, cc := 0
      abPred := FrameChunksAbLayout spqrDropPb1_hints.frameSize spqrDropPb1_hints.chunks }

/-- Shared V5 tail (`B3 -> B4/B5`) dropping `pb.nextRoot` and forgetting the 80-byte shell. -/
private theorem dropOpt_nextRoot_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (ptr w0 w1 w2 ep0 ep1 : BitVec 64) (pb : ChainPB) (R : SepProp)
    (hPost : (|==> (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail ∗ R)) ⊢ post []) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
      SpqrByteVecOwn m.Block (ptr + 0x18#64) .full pb.nextRoot ∗
      ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
      ptsToU32 (ptr + 0x4c#64) .full pb.direction ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased dropOptProg (dropOptExt m physAvail slotsAvail)
        cfg (fun o _ => onExit o)) .erased (dropOptExt m physAvail slotsAvail) cfg
        spqrDropPb1_l2 ab post post (fun o _ => onExit o) 3 [.int .w64 ptr] := by
  dsimp only [SpqrByteVecOwn]
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro capNr; apply sepExists_elim; intro bufNr
  refine Entails.trans (by sep_perm) (pure_sepConj_elim_left
    (φ := (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.nextRoot.length ≤ capNr ∧
      capNr < 2 ^ 63 ∧ bufNr ≠ 0#64 ∧ bufNr.toNat + capNr ≤ 2 ^ 64) ?_)
  rintro ⟨_, hleNr, hcapNr63, hneNr, _⟩
  prog_enter; prog_steps_block
  let shell80 (w3 : BitVec 64) :=
    ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 0x10#64) .full w2 ∗
    ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full bufNr ∗
    ptsToU64 (ptr + 0x18#64 + 16#64) .full (BitVec.ofNat 64 pb.nextRoot.length) ∗
    ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hFinish (w3 : BitVec 64) : (shell80 w3 ∗ m.Heap physAvail slotsAvail ∗ R) ⊢ post [] :=
    Entails.trans (Entails.trans (sepConj_mono_left (m.Heap physAvail slotsAvail ∗ R)
      (uninit_of_chainPb_shell ptr w0 w1 w2 w3 bufNr (BitVec.ofNat 64 pb.nextRoot.length)
        ep0 ep1 pb.params pb.direction)) (bupd_frame_r _ _)) hPost
  by_cases hnr0 : capNr = 0
  · subst hnr0; simp only [beq_self_eq_true, ↓reduceIte]; prog_steps_block
    exact Entails.trans (by dsimp only [shell80]; sep_perm) (hFinish 0#64)
  · simp only [hnr0, ofNat64_ne_zero_beq hnr0 (by omega), Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_pure_n 2
    rw [show ptr + 0x20#64 = (ptr + 0x18#64) + 8#64 by bv_omega]
    prog_load; prog_pure_n 1; dsimp only [wpOps]
    refine wpProgTerm_tailCall_ext_gpr0_bupd (xs := [bufNr, BitVec.ofNat 64 capNr, 1#64])
      (F := shell80 (BitVec.ofNat 64 capNr) ∗ R) rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
    · refine Entails.trans ?_ (bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono_left _
        (bupd_deallocPre_of_vec_buf m.Heap m.Block physAvail slotsAvail bufNr
          (BitVec.ofNat 64 capNr) 1#64 pb.nextRoot capNr hneNr hleNr (by omega)))
      dsimp only [shell80]; sep_perm
    · exact Entails.trans (by sep_perm) (hFinish (BitVec.ofNat 64 capNr))

public section

/-- Verified `AbiCallOk` contract for `drop_in_place<Option<pqrpb::Chain>>`. -/
theorem drop_opt_chain_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl) (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropOptChainPbAtom.id) ctx
      (dropOptChainPbSpec m.Heap m.Block ptr opt physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptChainPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded dropOptChainPbAtom pl := atomVeneers_drop_opt_cpb hpl
  let stackOf : SymId → Nat := fun s => match s with
    | 0 => 32 + freeStackNeed | 1 => freeStackNeed | _ => 80 + freeStackNeed
  have hExtSound : Arm64ExtSound onExit ctx (dropOptExt m physAvail slotsAvail) stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _) rfl (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (drop_slice_epoch_pb_any_ok m physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
        (by decide) (by decide))
      rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (dealloc_any_no_refund_ok m physAvail slotsAvail freeStackNeed hdealloc) (by decide) (by decide)
  have hLinked : Arm64ProgLinked onExit ctx dropOptProg (dropOptExt m physAvail slotsAvail)
      stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl fun envCtx _ _ _ hCalls => ?_
    refine arm64NoTpidrWith_mono_stackNeed (by simp only [stackOf, spqrDropPb1_hints]; omega)
      (spqrDropPb1_lowerSoundWith onExit pl ctx envCtx (32 + freeStackNeed)
        (fun d => stackOf d.sym) hcode hven
        (fun d hd => by
          simp only [spqrDropPb1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl; exact Nat.le_refl _; exact Nat.le_add_left _ _)
        (fun desc calleeCc sig spec hmem hLook hSig hCall => by
          simp only [spqrDropPb1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨rfl, ?_⟩; convert hCalls 0 1 calleeCc sig spec hLook hSig hCall using 2
            dsimp [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, dropOptExt, dropSliceEpochPbAtom,
              ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty]
            simp only [BitVec.add_zero]; rfl
          · refine ⟨rfl, ?_⟩; convert hCalls 1 2 calleeCc sig spec hLook hSig hCall using 2
            dsimp [AtomSep.ObjLink.LinkPlacement.resolveTarget, dropOptExt, rustDeallocSym,
              ProofLib.Arm64.V4.Arm64EnvCtx.withCall, ProofLib.Arm64.V4.Arm64EnvCtx.empty]
            exact BitVec.add_zero _))
  apply AbiCallOk.elim_post_bupd
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs.getD 0 0#64 = ptr⌝ ∗ OptChainPBOwn m.Block ptr .full opt ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => |==> (ptsToUninit ptr 80 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hxs
  apply pure_elim_r; intro hx0
  dsimp only [List.getD, List.getElem?_cons_zero, Option.getD] at hx0; subst x0
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  cases opt with
  | none =>
    dsimp only [OptChainPBOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro tail; rw [AtomSep.sepConj_assoc]
    apply pure_elim_r; rintro ⟨_, htail⟩; prog_steps_block
    simp only [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide, ↓reduceIte]
    prog_steps_block; dsimp only [matchGprList]
    exact Entails.trans (Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left (ctx ∗ m.Heap physAvail slotsAvail)
        (uninit_of_optChainPb_none ptr htail)) (bupd_frame_r _ _))) (bupd_mono (by sep_cancel))
  | some pb =>
    dsimp only [OptChainPBOwn, ChainPBOwn]
    simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
    rw [AtomSep.sepConj_assoc]; apply pure_elim_r; rintro ⟨_, hle, hcap112, hneBuf, _, hbndBuf⟩
    have hcap63 : cap < 2 ^ 63 := by omega
    prog_steps_block
    simp only [ofNat64_add_one_ne_zero hcap63, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    let shell := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.links.length) ∗
      SpqrByteVecOwn m.Block (ptr + 24#64) .full pb.nextRoot ∗
      ptsToU64 (ptr + 48#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 56#64) .full pb.sendEpoch ∗
      OptChainParamsPBOwn (ptr + 64#64) .full pb.params ∗ ptsToU32 (ptr + 76#64) .full pb.direction ∗ ctx
    let bufTail := if cap = 0 then emp
      else ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
          ((cap - pb.links.length) * 112) ∗ m.Block bufPtr (cap * 112)
    refine wpProgOps_call_ext_gpr0 (xs := [bufPtr, BitVec.ofNat 64 pb.links.length])
      (F := bufTail ∗ shell) rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl ?_ ?_
    · dsimp only [dropSlicePre, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pb.links))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, by omega, by omega⟩ Entails.rfl))
      by_cases hcap0 : cap = 0
      · have hlen0 : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
        dsimp only [bufTail, shell]; rw [hlen0]; simp only [hcap0, ite_true, ChainEpochPBSliceOwn]; sep_perm
      · dsimp only [bufTail, shell]; simp only [hcap0, ite_false]; sep_perm
    · dsimp only [dropSlicePost]
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [show (BitVec.ofNat 64 pb.links.length).toNat = pb.links.length by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]
      by_cases hcap0 : cap = 0
      · subst hcap0; have hlen0 : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
        dsimp only [bufTail, shell]; rw [hlen0]
        simp only [ite_true, List.length_nil, Nat.zero_mul, ptsToUninit_zero]
        prog_steps 2
        exact Entails.trans (by sep_perm)
          (dropOpt_nextRoot_wp m physAvail slotsAvail { tlsBase := 0#64 } ab _
            ptr 0#64 bufPtr 0#64 pb.currentEpoch pb.sendEpoch pb ctx
            (by dsimp only [matchGprList]; exact bupd_mono (by sep_cancel)))
      · dsimp only [bufTail]; simp only [hcap0, ite_false]
        prog_steps_block
        simp only [ofNat64_ne_zero_beq hcap0 (by omega), Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_pure_n 9; rw [lsl7_sub_lsl4 hcap112]
        refine wpProgOps_call_ext_gpr0 (xs := [bufPtr, BitVec.ofNat 64 (cap * 112), 8#64])
          (F := shell) rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [deallocPre, List.getD, List.getElem?_cons_zero, Option.getD]
          have hmerge : (ptsToUninit bufPtr (pb.links.length * 112) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
                ((cap - pb.links.length) * 112)) ⊢ ptsToUninit bufPtr (cap * 112) := by
            have hsplit := ptsToUninit_split bufPtr (pb.links.length * 112)
              ((cap - pb.links.length) * 112) (by omega)
            rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
              rw [← Nat.add_mul, Nat.add_sub_of_le hle]] at hsplit
            rw [hsplit]; exact Entails.rfl
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (cap * 112)))
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hneBuf Entails.rfl))
          exact Entails.trans (Entails.trans (by sep_perm)
            (sepConj_mono_left (m.Block bufPtr (cap * 112) ∗ m.Heap physAvail slotsAvail ∗ shell) hmerge))
            (by sep_perm)
        · prog_steps 1; dsimp only [shell]
          exact Entails.trans (by sep_perm)
            (dropOpt_nextRoot_wp m physAvail slotsAvail { tlsBase := 0#64 } ab _
              ptr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 pb.links.length)
              pb.currentEpoch pb.sendEpoch pb ctx
              (by dsimp only [matchGprList]; exact bupd_mono (by sep_cancel)))

end

end LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
