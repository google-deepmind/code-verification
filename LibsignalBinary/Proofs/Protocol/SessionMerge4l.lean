/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge3
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge4e
import LibsignalBinary.Proofs.Protocol.SessionMerge4j
import LibsignalBinary.Proofs.Protocol.SessionMerge4k

/-!
# `P029` (`SessionStructure::merge_field`) Tag 7 (`receiver_chains`) (`SessionMerge4l`)

Proves `recv_chain_push_at_450` (`+0x450..+0x4b4`, `+0x9b4..+0x9c0`) and `ss_arm_tag7_at_278`
(`tag = 7`, `receiver_chains : Vec<Chain>` at `+0x48`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4l

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  emp_sepConj sepExists_intro sepExists_sepConj_left sepImp_mp_symm pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn VecProtoChainOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reloc_protoChain)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyChain mergeChain
  mergeLengthDelimited mergeSessionStructureField varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen mergeChain_some_drop protoChainSliceOwn_append)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom chainMergeSubStack
  reaches_materialize_any reaches_forget_any uninit_split)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (reaches_sep_pure_left relocAny_chainSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104 madd_104_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (reaches_forget_cursor)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_unified_ok)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genDelimitedCost ChainCapMode
  ProtoChainModeOwn protoChainModeOwn_to_own ProtoMergeEnv SsMergeUnifiedPost
  uGrow104FreshSpec_frameX16 uGrow104FreshSpec_frameX30
  uGrow104GrowSpec_frameX16 uGrow104GrowSpec_frameX30
  uChainMergeSpec_frameX16 uChainMergeSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom
  mov_w_trunc8 mov_w_trunc32 ss_sub240_bound ss_sp0_aligned
  SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call SsSavedArea
  reaches_ss_err_from_heap reaches_ss_err_from_tier ss_ok_ret_at_760)
open LibsignalBinary.Proofs.Protocol.SessionMerge4e (and255_cmp32_wt_eq)
open LibsignalBinary.Proofs.Protocol.SessionMerge4j (reaches_with_cst16_off0
  reaches_errLe_nz pack_empty_chain_fresh_pairs)
open LibsignalBinary.Proofs.Protocol.SessionMerge4k (SsWithoutRecvOwn unpack_session_recv
  pack_session_with_recv recv_wt_err_at_3f4 drop_stack_chain_to_414)

attribute [local simp]
  mov_w_trunc8 mov_w_trunc32
  uGrow104FreshSpec_frameX16 uGrow104FreshSpec_frameX30
  uGrow104GrowSpec_frameX16 uGrow104GrowSpec_frameX30
  uChainMergeSpec_frameX16 uChainMergeSpec_frameX30

attribute [local irreducible] chainMergeSubStack ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack SsWithoutRecvOwn

/-! ## 1. `Vec<Chain>` Grow & `104`-Byte SIMD Push (`+0x450..+0x4b4`, `+0x9b4..+0x9c0`) -/

set_option maxHeartbeats 400000 in
private theorem copy_chain_at_464 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth cap' : Nat)
    (selfPtr bufPtr' : BitVec 64) (ch' : ProtoChainData) (sd : ProtoSessionData)
    (pa' sa' : Nat) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hlt_cap : sd.receiverChains.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0) (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx8 : r.x8 = selfPtr) (hx19 : r.x19 = BitVec.ofNat 64 sd.receiverChains.length)
    (hk : ∀ rNext : MachineRegs, SsSavedRegs rb rNext → rNext.x0 = 0#64 →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x760#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with receiverChains := sd.receiverChains ++ [ch'] } ∗
          E.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x464#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ProtoChainOwn E.Block (rb.sp - 240#64 + 8#64) .full ch' ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48 ∗
        SsWithoutRecvOwn E.Block selfPtr sd ∗
        ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (selfPtr + 0x50#64) .full bufPtr' ∗
        ptsToU64 (selfPtr + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ProtoChainSliceOwn E.Block bufPtr' .full sd.receiverChains ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (cap' - sd.receiverChains.length)) ∗
        E.Block bufPtr' (104 * cap') ∗ E.Heap pa' sa' ∗ Frame) post := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  let len := sd.receiverChains.length; let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp only [len]; have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide); omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
        Nat.mod_eq_of_lt (by dsimp only [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]; dsimp only [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
         show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
         show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  have hrel := reloc_protoChain E.Block .full ch' (rb.sp - 240#64 + 8#64) dst hdst104
  dsimp only at hrel; sep_rw [hrel]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun chRaw => ?_
  refine reaches_sep_pure_left fun hraw104 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 hraw104
  rw [hcat, ptsTo_chunks_104 (rb.sp - 240#64 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
      hu_tail, uninit_chunks_104 dst hdst104]
  simp only [show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 32#64 = rb.sp - 240#64 + 40#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 48#64 = rb.sp - 240#64 + 56#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 64#64 = rb.sp - 240#64 + 72#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 80#64 = rb.sp - 240#64 + 88#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 96#64 = rb.sp - 240#64 + 104#64 by bv_omega]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x8 := selfPtr, x19 := BitVec.ofNat 64 len, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp [len] at hsp_r hx29_r hx8 hx19; subst hsp_r hx29_r hx8 hx19; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp [len]; omega
  have hmadd : bufPtr' + BitVec.ofNat 64 len * (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)) = dst :=
    madd_104_eq bufPtr' len h104_lt64
  sym_steps to 0x474; rw [hmadd]
  sym_steps to 0x760; sym_bind_regs rNext
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
      leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5, leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb :
      (ptsTo (rb.sp - 240#64 + 8#64) .full c0 ∗ ptsTo (rb.sp - 240#64 + 24#64) .full c1 ∗
       ptsTo (rb.sp - 240#64 + 40#64) .full c2 ∗ ptsTo (rb.sp - 240#64 + 56#64) .full c3 ∗
       ptsTo (rb.sp - 240#64 + 72#64) .full c4 ∗ ptsTo (rb.sp - 240#64 + 88#64) .full c5 ∗
       ptsTo (rb.sp - 240#64 + 104#64) .full c6) = ptsTo (rb.sp - 240#64 + 8#64) .full chRaw := by
    have h := (ptsTo_chunks_104 (rb.sp - 240#64 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
    simp only [show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 32#64 = rb.sp - 240#64 + 40#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 48#64 = rb.sp - 240#64 + 56#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 64#64 = rb.sp - 240#64 + 72#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 80#64 = rb.sp - 240#64 + 88#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 96#64 = rb.sp - 240#64 + 104#64 by bv_omega] at h
    rwa [← hcat] at h
  rw [← hcat] at hdst_comb; sep_rw [Entails.of_eq hdst_comb]; sep_rw [Entails.of_eq hsrc_comb]; rw [← hcat]
  sep_rw [sepImp_mp_symm (ptsTo dst .full chRaw) (ProtoChainOwn E.Block dst .full ch')]
  sep_rw [Entails.of_eq (protoChainSliceOwn_append E.Block .full sd.receiverChains ch' bufPtr' h104_lt64).symm]
  refine reaches_forget_any (rb.sp - 240#64 + 8#64) chRaw 104 hraw104 (by sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 240#64) 160 =
      (ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToUninit (rb.sp - 240#64 + 8#64) 104 ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 8 160 (by omega) (by omega), uninit_split _ 8 104 160 (by omega) (by omega), BitVec.add_zero]
  have hc_ne0 : cap' ≠ 0 := by omega
  have hpack_vec :
      (ptsToU64 (selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗ ptsToU64 (selfPtr + 0x50#64) .full bufPtr' ∗
       ptsTo (selfPtr + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 (len + 1))) ∗
       ProtoChainSliceOwn E.Block bufPtr' .full (sd.receiverChains ++ [ch']) ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗ E.Block bufPtr' (104 * cap')) ⊢
      VecProtoChainOwn E.Block (selfPtr + 0x48#64) .full (sd.receiverChains ++ [ch']) := by
    unfold VecProtoChainOwn
    have hhdr24 : (selfPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (0x48#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    refine Entails.trans ?_ (sepExists_intro _ cap')
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    simp only [hc_ne0, ↓reduceIte, show (sd.receiverChains ++ [ch']).length = len + 1 by simp [len],
               show (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 by bv_omega,
               show (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
      (by dsimp only [ptsToU64]; sep_frame)
  have hpack_ss := pack_session_with_recv E.Block selfPtr sd (sd.receiverChains ++ [ch']) h344
  refine Reaches.mono_pre ?_ (hk rNext (ssSavedRegs_upd rNext hs) rfl)
  dsimp only [SsSavedArea]; sep_rw [hpack_vec]; sep_rw [hpack_ss]; rw [hm160]; sep_frame

set_option maxHeartbeats 400000 in
private theorem recv_chain_push_at_450 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr : BitVec 64) (ch' : ProtoChainData) (sd : ProtoSessionData)
    (paCur saCur : Nat) (rb : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hlen_cap : sd.receiverChains.length < E.lenCap)
    (hpa_in : E.grow104P .any sd.receiverChains.length ≤ paCur)
    (hsa_in : E.grow104S .any sd.receiverChains.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx20 : r.x20 = selfPtr)
    (hk : ∀ (rNext : MachineRegs) (paNext saNext : Nat), SsSavedRegs rb rNext → rNext.x0 = 0#64 →
      paCur - E.grow104P .any sd.receiverChains.length ≤ paNext →
      saCur - E.grow104S .any sd.receiverChains.length ≤ saNext →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x760#64)
        (ctx ∗ regsOwn rNext ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
          SessionStructureOwn E.Block selfPtr .full { sd with receiverChains := sd.receiverChains ++ [ch'] } ∗
          E.Heap paNext saNext ∗ Frame) post) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x450#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ProtoChainOwn E.Block (rb.sp - 240#64 + 8#64) .full ch' ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48 ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗ E.Heap paCur saCur ∗ Frame) post := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := E.ssSubStack_bounds depth hd2
  have hst_fresh := hst_bnds.2.2.2.2.2.2.2.1; have hst_grow := hst_bnds.2.2.2.2.2.2.2.2.1
  have hv9b8 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x9b8
  sep_rw [unpack_session_recv E.Block selfPtr sd]; sym_open_inv as ⟨h344⟩
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  rw [show (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 by bv_omega,
      show (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 by bv_omega]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := selfPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx20; subst hsp_r hx29_r hx20; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps; sym_branch heq_cap
  · have hcap_eq : sd.receiverChains.length = cap := by
      rw [beq_iff_eq] at heq_cap; have ht := congrArg BitVec.toNat heq_cap
      have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    by_cases hc0 : cap = 0
    · have hnil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero (hcap_eq.trans hc0)
      subst hc0; simp only [↓reduceIte, hnil, List.length_nil] at hpa_in hsa_in ⊢; sym_steps
      have h16_bd : (selfPtr + 0x48#64).toNat + 16 ≤ 2 ^ 64 := by omega
      sym_call (E.grow_104_fresh_ok .any (selfPtr + 0x48#64) bufPtr paCur saCur)
      have hcs_f : CalleeSavedPreserved _ _ := ‹_›
      sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bd⟩; sym_steps to 0x464; sym_bind_regs rMid
      have husd : SsWithoutRecvOwn E.Block selfPtr sd = SsWithoutRecvOwn E.Block selfPtr { sd with receiverChains := [] } := by
        unfold SsWithoutRecvOwn; rfl
      refine Reaches.mono_pre ?_
        (copy_chain_at_464 (r := rMid) E depth 4 selfPtr newPtr ch' { sd with receiverChains := [] }
          (paCur - E.grow104P .any 0) (saCur - E.grow104S .any 0) rb Frame post
          hsp hsp512 h344 (by simp) (by decide) (by decide) hnp_ne (by omega) (by omega) hcode
          (ssSavedRegs_post_call rMid hs hcs_f) rfl rfl
          (fun rNext hsN hx0N => by
            have hsd_eq : ({ { sd with receiverChains := [] } with receiverChains := [] ++ [ch'] } : ProtoSessionData) =
                { sd with receiverChains := sd.receiverChains ++ [ch'] } := by simp [hnil]
            dsimp only; rw [hsd_eq]
            exact hk rNext (paCur - E.grow104P .any 0) (saCur - E.grow104S .any 0)
              hsN hx0N (by rw [hnil]; exact Nat.le_refl _) (by rw [hnil]; exact Nat.le_refl _)))
      dsimp only [SsSavedArea, ProtoChainSliceOwn]; rw [husd]
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj]; sep_frame
    · have h1 : 1 ≤ sd.receiverChains.length := by omega
      have hlc := E.lenCap_le; have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
      have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
      let newCap := rawVecGrowOneCap sd.receiverChains.length
      have hnc_gt : sd.receiverChains.length < newCap := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc_le : newCap ≤ 2 * 67108864 := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc63 : newCap < 2 ^ 63 := by omega
      have h104nc63 : 104 * newCap < 2 ^ 63 := by omega
      simp only [hc0, ↓reduceIte]; sym_steps
      have h104_bd : 104 * sd.receiverChains.length ≤ 2 ^ 64 := by have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide); omega
      have hrel := relocAny_chainSlice E.Block .full sd.receiverChains h104_bd bufPtr
      dsimp only at hrel; sep_rw [hrel]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun sliceRaw => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hslice => ?_
      refine reaches_sep_pure_left fun ⟨hsl_len, hsl_restore⟩ => ?_
      simp only [Carbon.sepConj_assoc]; subst hcap_eq
      rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (sd.receiverChains.length - sd.receiverChains.length)) =
            ptsToUninit (bufPtr + BitVec.ofNat 64 sliceRaw.length) (104 * sd.receiverChains.length - sliceRaw.length) by
          rw [hsl_len, Nat.sub_self, Nat.sub_self]]
      have h16_bd : (selfPtr + 0x48#64).toNat + 16 ≤ 2 ^ 64 := by omega
      have hsl_le : sliceRaw.length ≤ 104 * sd.receiverChains.length := by omega
      have hmode_any : ChainCapMode.any = .fresh → sd.receiverChains.length = AutoArm64W1S7Defs.exactVecCap sd.receiverChains.length := fun h => nomatch h
      sym_call (E.grow_104_grow_ok .any (selfPtr + 0x48#64) bufPtr sliceRaw sd.receiverChains.length paCur saCur)
      have hcs_g : CalleeSavedPreserved _ _ := ‹_›
      sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bd⟩
      rw [hsl_len, show 104 * newCap - 104 * sd.receiverChains.length = 104 * (newCap - sd.receiverChains.length) by dsimp [newCap]; omega]
      sym_steps to 0x464; sym_bind_regs rMid
      have hrest := hsl_restore newPtr (by dsimp [newCap] at *; omega)
      let paAfter := paCur - E.grow104P .any sd.receiverChains.length
      let saAfter := saCur - E.grow104S .any sd.receiverChains.length
      refine Reaches.mono_pre ?_
        (copy_chain_at_464 (r := rMid) E depth newCap selfPtr newPtr ch' sd paAfter saAfter rb Frame post
          hsp hsp512 h344 hnc_gt hnc63 h104nc63 hnp_ne (by omega) (by dsimp [newCap] at *; omega) hcode
          (ssSavedRegs_post_call rMid hs hcs_g) rfl rfl
          (fun rNext hsN hx0N => hk rNext paAfter saAfter hsN hx0N (Nat.le_refl _) (Nat.le_refl _)))
      dsimp only [SsSavedArea]; sep_rw [hrest]; sep_frame
  · have hlt_cap : sd.receiverChains.length < cap := by have hne : sd.receiverChains.length ≠ cap := (fun heq => by subst heq; simp at heq_cap); omega
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]; sym_bind_regs rMid
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame)
      (copy_chain_at_464 (r := rMid) E depth cap selfPtr bufPtr ch' sd paCur saCur rb Frame post
        hsp hsp512 h344 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd hcode (ssSavedRegs_upd rMid hs) rfl rfl
        (fun rNext hsN hx0N => hk rNext paCur saCur hsN hx0N (Nat.sub_le _ _) (Nat.sub_le _ _)))

/-! ## 2. Tag 7 (`receiver_chains`) Entry (`ss_arm_tag7_at_278`) -/

set_option maxHeartbeats 400000 in
/-- `tag = 7` (`+0x278`, `receiver_chains : Vec<Chain>` at `+0x48`). -/
theorem ss_arm_tag7_at_278 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sd : ProtoSessionData) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ E.lenCap) (hmax : ssMaxVecLen sd + bs.length ≤ E.lenCap)
    (hpa_in : E.chainMergeP .fresh depth wt emptyChain bs + E.grow104P .any sd.receiverChains.length ≤ paCur)
    (hsa_in : E.chainMergeS .fresh depth wt emptyChain bs + E.grow104S .any sd.receiverChains.length ≤ saCur)
    (hpa_out : physOut ≤ paCur - (E.chainMergeP .fresh depth wt emptyChain bs + E.grow104P .any sd.receiverChains.length))
    (hsa_out : slotsOut ≤ saCur - (E.chainMergeS .fresh depth wt emptyChain bs + E.grow104S .any sd.receiverChains.length))
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = selfPtr)
    (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx3 : r.x3 = bufPtrPtr) (hx4 : r.x4.truncate 32 = BitVec.ofNat 32 depth) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x278#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗
        ptsToUninit (rb.sp - 240#64) 160 ∗ SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
        (mergeSessionStructureField depth sd 7 wt bs) physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_cm := (E.ssSubStack_bounds depth hd2).1
  have hv2c0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x2c0
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := selfPtr, x3 := bufPtrPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0 hx3; subst hsp_r hx29_r hx0 hx3; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; have hand8 := and255_cmp32_wt_eq hx2
  sym_steps; sym_branch hne_ld
  · have hwt_ne : (wt == .lengthDelimited) = false := by
      rw [hand8] at hne_ld; cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    simp only [mergeSessionStructureField, mergeChain, mergeLengthDelimited, ProtoMergeEnv.chainMergeP,
      ProtoMergeEnv.chainMergeS, genDelimitedCost, hwt_ne, Bool.false_eq_true, ↓reduceIte, Option.map_none, Nat.add_zero]
      at hpa_in hsa_in hpa_out hsa_out ⊢
    sym_bind_regs rErr
    refine reaches_forget_cursor bufPtrPtr slicePtr _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_ss_err_from_heap E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none
      paCur saCur physOut slotsOut rb rfl (by omega) (by omega) (by sep_frame; exact Entails.rfl)
      fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext _ _ _ => ?_
    refine Reaches.mono_pre ?_
      (recv_wt_err_at_3f4 (r := rErr) mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq sd bs none
        paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2 rfl
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega)
        (by unfold varintErrPhys; omega) (by unfold varintErrSlots; omega) hpl hcode hext (ssSavedRegs_upd rErr hs))
    dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_frame
  · have hwt_eq : wt = .lengthDelimited := by
      rw [hand8] at hne_ld; cases wt <;> first | rfl | (exfalso; simp [WireType.toNat] at hne_ld)
    subst hwt_eq
    have hu160 : ptsToUninit (rb.sp - 240#64) 160 =
        (ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToUninit (rb.sp - 240#64 + 8#64) 16 ∗ ptsToUninit (rb.sp - 240#64 + 24#64) 16 ∗
         ptsToUninit (rb.sp - 240#64 + 40#64) 16 ∗ ptsToUninit (rb.sp - 240#64 + 56#64) 16 ∗ ptsToUninit (rb.sp - 240#64 + 72#64) 16 ∗
         ptsToUninit (rb.sp - 240#64 + 88#64) 24 ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48) := by
      have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
      rw [h0, uninit_split _ 0 8 160 (by omega) (by omega), uninit_split _ 8 16 160 (by omega) (by omega),
          uninit_split _ 24 16 160 (by omega) (by omega), uninit_split _ 40 16 160 (by omega) (by omega),
          uninit_split _ 56 16 160 (by omega) (by omega), uninit_split _ 72 16 160 (by omega) (by omega),
          uninit_split _ 88 24 160 (by omega) (by omega), BitVec.add_zero]
    rw [hu160]
    refine reaches_materialize_any (rb.sp - 240#64 + 88#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 htail24 => ?_
    refine reaches_with_cst16_off0 hmro (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_bind_regs rCall
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]
    have hch104 : (rb.sp - 240#64 + 8#64).toNat + 104 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hpack_e := pack_empty_chain_fresh_pairs E.Block (rb.sp - 240#64 + 8#64) tail24 hch104 htail24
    simp only [show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 32#64 = rb.sp - 240#64 + 40#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 48#64 = rb.sp - 240#64 + 56#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 64#64 = rb.sp - 240#64 + 72#64 by bv_omega,
               show (rb.sp - 240#64 + 8#64) + 80#64 = rb.sp - 240#64 + 88#64 by bv_omega] at hpack_e
    sep_rw [hpack_e]
    have hclean : Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x2c0#64)
        (ctx ∗ regsOwn rCall ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
          ProtoChainModeOwn .fresh E.Block (rb.sp - 240#64 + 8#64) .full emptyChain ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48 ∗
          SessionStructureOwn E.Block selfPtr .full sd ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
        (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
          (mergeSessionStructureField depth sd 7 .lengthDelimited bs) physOut slotsOut rb) := by
      dsimp only [SsSavedArea]
      have hmk0_cap : emptyChain.messageKeys.length + bs.length ≤ E.lenCap := by simpa [emptyChain] using hbs_cap
      have hpa_cm : E.chainMergeP .fresh depth .lengthDelimited emptyChain bs ≤ paCur := by omega
      have hsa_cm : E.chainMergeS .fresh depth .lengthDelimited emptyChain bs ≤ saCur := by omega
      have hx3_d : rCall.x3.truncate 32 = BitVec.ofNat 32 depth := by dsimp only [rCall]; rw [mov_w_trunc32]; exact hx4
      sym_call (chain_merge_unified_ok E .fresh .lengthDelimited depth (rb.sp - 240#64 + 8#64)
        bufPtrPtr slicePtr dataPtr dq emptyChain bs paCur saCur hpl hcm hrt)
      have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
      cases hmc : mergeChain depth .lengthDelimited emptyChain bs with
      | some p =>
        rcases p with ⟨ch', bs'⟩; dsimp only; sym_open_inv as ⟨hx0_0⟩
        obtain ⟨⟨k, hk1, hkl, _⟩, _⟩ := mergeChain_some_drop hmc
        have hlen_cap : sd.receiverChains.length < E.lenCap := by
          unfold ssMaxVecLen at hmax; simp only [Nat.max_def] at hmax; split at hmax <;> omega
        rw [hx0_0]; sym_steps to 0x450; sym_bind_regs rPush
        have hch_own := protoChainModeOwn_to_own .fresh E.Block (rb.sp - 240#64 + 8#64) .full ch'
        exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_rw [hch_own]; sep_frame)
          (recv_chain_push_at_450 (r := rPush) E depth selfPtr ch' sd
            ((paCur - E.chainMergeP .fresh depth .lengthDelimited emptyChain bs) + E.errPushP)
            ((saCur - E.chainMergeS .fresh depth .lengthDelimited emptyChain bs) + E.errPushS) rb
            (ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗ ptsTo dataPtr dq bs)
            (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
              (mergeSessionStructureField depth sd 7 .lengthDelimited bs) physOut slotsOut rb)
            hsp hsp512 hd2 hlen_cap (by omega) (by omega) hpl hcode (ssSavedRegs_post_call rPush hs hcall_cs) rfl
            (fun rNext paN saN hsN hx0N hpaN hsaN =>
              Reaches.mono_pre (by sep_frame)
                (ss_ok_ret_at_760 (r := rNext) E depth selfPtr bufPtrPtr slicePtr dataPtr dq
                  { sd with receiverChains := sd.receiverChains ++ [ch'] } bs bs'
                  (mergeSessionStructureField depth sd 7 .lengthDelimited bs) paN saN physOut slotsOut rb hsp hsp512
                  (by simp [mergeSessionStructureField, hmc]) (by omega) (by omega) hcode hsN hx0N)))
      | none =>
        dsimp only; sym_open_inv as ⟨chErr⟩
        refine reaches_errLe_nz 2 rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
        sym_branch hcbz
        · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
        · sym_bind_regs rDrop
          refine reaches_ss_err_from_tier E 1 depth selfPtr bufPtrPtr slicePtr dataPtr dq bs
            (mergeSessionStructureField depth sd 7 .lengthDelimited bs)
            ((paCur - E.chainMergeP .fresh depth .lengthDelimited emptyChain bs) + E.errPushP)
            ((saCur - E.chainMergeS .fresh depth .lengthDelimited emptyChain bs) + E.errPushS)
            physOut slotsOut rb (by decide) (by simp [mergeSessionStructureField, hmc]) (by omega) (by omega)
            (by sep_frame; exact Entails.rfl)
            fun mErr paE saE paFloorE saFloorE hBlk hCh hSub hext hmErr _ _ => ?_
          refine Reaches.mono_pre ?_
            (drop_stack_chain_to_414 (r := rDrop) mErr depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
              dq chErr sd bs (mergeSessionStructureField depth sd 7 .lengthDelimited bs)
              paE saE paFloorE saFloorE rb hsp (by rw [hCh]; exact hsp512) hd2
              (by simp [mergeSessionStructureField, hmc]) (by omega) (by omega) (by omega) (by omega)
              hpl hcode halloc hrt hmErr hext (ssSavedRegs_post_call rDrop hs hcall_cs) rfl rfl)
          dsimp only [SsSavedArea]; rw [hSub, hBlk]; sep_frame
    exact Reaches.mono_pre (by dsimp only [SsSavedArea]; sep_frame) hclean

end LibsignalBinary.Proofs.Protocol.SessionMerge4l
