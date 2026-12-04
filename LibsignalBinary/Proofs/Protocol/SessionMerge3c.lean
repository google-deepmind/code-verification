/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) `MessageKey` Push (`Protocol.SessionMerge3c`)

Proves `chain_mk_push_at_5b8` (`+0x5b8..+0x624` -> `+0x260`) parameterized over
`ProtoMergeEnv` and `ChainCapMode` (`.fresh` and `.any`), for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  emp_sepConj sepExists_intro sepExists_sepConj_left
  sepImp_mp_symm pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoMessageKeySliceOwn OptProtoChainKeyOwn ProtoChainData
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  reloc_protoMessageKey protoMessageKeySliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeAtom reaches_forget_any uninit_split
  ChainSavedRegs ChainSavedArea chain_sub256_bound
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (
  chain_sp0_aligned chainSavedRegs_of_call
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (
  reaches_sep_pure_left chainSavedRegs_v8_15 relocAny_mkSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  exactVecCap exactVecCap_ge_four_of_pos
  ChainCapMode VecProtoMessageKeyExactCapOwn ProtoChainModeOwn
  pack_chain_mode_after_push unpack_chain_mode_for_push
  uGrow104FreshSpec_frameX16 uGrow104FreshSpec_frameX30
  uGrow104GrowSpec_frameX16 uGrow104GrowSpec_frameX30
  ProtoMergeEnv
)

attribute [local simp]
  uGrow104FreshSpec_frameX16 uGrow104FreshSpec_frameX30
  uGrow104GrowSpec_frameX16 uGrow104GrowSpec_frameX30

private theorem grow_mk_cap_bounds {len capMax : Nat} (hlen : len < capMax)
    (hcapMax : capMax ≤ PROTO_LEN_CAP) (h1 : 1 ≤ len) :
    let newCap := rawVecGrowOneCap len
    len < newCap ∧ newCap < 2 ^ 63 ∧ 104 * newCap < 2 ^ 63 := by
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  dsimp only [rawVecGrowOneCap]
  have hnc_gt : len < (2 * len).max 4 := by
    have : 2 * len ≤ (2 * len).max 4 := Nat.le_max_left _ _; omega
  have hnc_le : (2 * len).max 4 ≤ 2 * 67108864 := by rw [Nat.max_le]; omega
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  exact ⟨hnc_gt, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem copy_mk_at_5c8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth cap' : Nat)
    (chainPtr bufPtr' : BitVec 64)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (pa' sa' : Nat) (rb : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hch104 : chainPtr.toNat + 104 ≤ 2 ^ 64)
    (hlt_cap : ch.messageKeys.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r)
    (hx20 : r.x20 = chainPtr)
    (hx23 : r.x23 = BitVec.ofNat 64 ch.messageKeys.length)
    (hk : ∀ rNext : MachineRegs,
      ChainSavedRegs rb rNext →
      rNext.x0 = 0#64 →
      rNext.x19 = r.x19 → rNext.x20 = chainPtr →
      rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = r.x25 → rNext.x26 = r.x26 →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x260#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗
          RustVecU8Own E.Block chainPtr .full ch.senderRatchetKey ∗
          RustVecU8Own E.Block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
          VecProtoMessageKeyExactCapOwn E.Block (chainPtr + 48#64) .full
            cap' (ch.messageKeys ++ [mk]) ∗
          OptProtoChainKeyOwn E.Block (chainPtr + 72#64) .full ch.chainKey ∗
          E.Heap pa' sa' ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x5c8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗
        RustVecU8Own E.Block chainPtr .full ch.senderRatchetKey ∗
        RustVecU8Own E.Block (chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
        ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
        ptsToU64 (chainPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ProtoMessageKeySliceOwn E.Block bufPtr' .full ch.messageKeys ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (cap' - ch.messageKeys.length)) ∗
        E.Block bufPtr' (104 * cap') ∗
        OptProtoChainKeyOwn E.Block (chainPtr + 72#64) .full ch.chainKey ∗
        E.Heap pa' sa' ∗ Frame)
      post := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  let len := ch.messageKeys.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by
    dsimp only [len]
    have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
        Nat.mod_eq_of_lt (by dsimp only [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]
    dsimp only [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
         show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
         show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  have hrel := reloc_protoMessageKey E.Block .full mk (rb.sp - 256#64 + 8#64) dst hdst104
  dsimp only at hrel
  sep_rw [hrel]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mkRaw => ?_
  refine reaches_sep_pure_left fun hraw104 => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ :=
    split_bytes_104 hraw104
  rw [hcat,
      ptsTo_chunks_104 (rb.sp - 256#64 + 8#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
      hu_tail, uninit_chunks_104 dst hdst104]
  simp only [show (rb.sp - 256#64 + 8#64) + 16#64 = rb.sp - 256#64 + 24#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 32#64 = rb.sp - 256#64 + 40#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 64#64 = rb.sp - 256#64 + 72#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 80#64 = rb.sp - 256#64 + 88#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x20 := chainPtr, x23 := BitVec.ofNat 64 len,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp [len] at hsp_r hx29_r hx20 hx23; subst hsp_r hx29_r hx20 hx23; rfl
  rw [hr_eq]
  have hmadd : bufPtr' + BitVec.ofNat 64 len * (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)) = dst :=
    madd_104_eq bufPtr' len h104_lt64
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    dsimp [len]; omega
  sym_steps to 0x5dc
  rw [hmadd]
  sym_steps to 0x260
  sym_bind_regs rNext
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
      leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
      leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb :
      (ptsTo (rb.sp - 256#64 + 8#64) .full c0 ∗
       ptsTo (rb.sp - 256#64 + 24#64) .full c1 ∗
       ptsTo (rb.sp - 256#64 + 40#64) .full c2 ∗
       ptsTo (rb.sp - 256#64 + 56#64) .full c3 ∗
       ptsTo (rb.sp - 256#64 + 72#64) .full c4 ∗
       ptsTo (rb.sp - 256#64 + 88#64) .full c5 ∗
       ptsTo (rb.sp - 256#64 + 104#64) .full c6) =
      ptsTo (rb.sp - 256#64 + 8#64) .full mkRaw := by
    have h := (ptsTo_chunks_104 (rb.sp - 256#64 + 8#64) .full c0 c1 c2 c3 c4 c5 c6
      hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
    simp only [show (rb.sp - 256#64 + 8#64) + 16#64 = rb.sp - 256#64 + 24#64 by bv_omega,
               show (rb.sp - 256#64 + 8#64) + 32#64 = rb.sp - 256#64 + 40#64 by bv_omega,
               show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
               show (rb.sp - 256#64 + 8#64) + 64#64 = rb.sp - 256#64 + 72#64 by bv_omega,
               show (rb.sp - 256#64 + 8#64) + 80#64 = rb.sp - 256#64 + 88#64 by bv_omega,
               show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega] at h
    rwa [← hcat] at h
  rw [← hcat] at hdst_comb
  sep_rw [Entails.of_eq hdst_comb]
  sep_rw [Entails.of_eq hsrc_comb]
  rw [← hcat]
  have hwand : (ptsTo dst .full mkRaw ∗ (ptsTo dst .full mkRaw -∗ ProtoMessageKeyOwn E.Block dst .full mk)) ⊢
      ProtoMessageKeyOwn E.Block dst .full mk := sepImp_mp_symm _ _
  sep_rw [hwand]
  have happ_mk := (protoMessageKeySliceOwn_append E.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm
  sep_rw [Entails.of_eq happ_mk]
  refine reaches_forget_any (rb.sp - 256#64 + 8#64) mkRaw 104 hraw104
    (by sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 104 ∗
       ptsToUninit (rb.sp - 256#64 + 112#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 104 160 (by omega) (by omega), BitVec.add_zero]
  have hc_ne0 : cap' ≠ 0 := by omega
  have hpack_vec :
      (ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
       ptsToU64 (chainPtr + 56#64) .full bufPtr' ∗
       ptsTo (chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 (len + 1))) ∗
       ProtoMessageKeySliceOwn E.Block bufPtr' .full (ch.messageKeys ++ [mk]) ∗
       ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
       E.Block bufPtr' (104 * cap')) ⊢
      VecProtoMessageKeyExactCapOwn E.Block (chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk]) := by
    unfold VecProtoMessageKeyExactCapOwn
    have hhdr24 : (chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hlen_app : (ch.messageKeys ++ [mk]).length = len + 1 := by simp [len]
    let qBp : BitVec 64 → SepProp := fun bp =>
      ⌜(chainPtr + 48#64).toNat + 24 ≤ 2 ^ 64 ∧
        (ch.messageKeys ++ [mk]).length ≤ cap' ∧ cap' < 2 ^ 63 ∧ 104 * cap' < 2 ^ 63 ∧
        bp ≠ 0#64 ∧ bp.toNat % 8 = 0 ∧ bp.toNat + 104 * cap' ≤ 2 ^ 64⌝ ∗
      ptsToU64 (chainPtr + 48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 ((chainPtr + 48#64) + 8#64) .full bp ∗
      ptsToU64 ((chainPtr + 48#64) + 16#64) .full (BitVec.ofNat 64 (ch.messageKeys ++ [mk]).length) ∗
      (if cap' = 0 then emp
       else ProtoMessageKeySliceOwn E.Block bp .full (ch.messageKeys ++ [mk]) ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (bp + BitVec.ofNat 64 (104 * (ch.messageKeys ++ [mk]).length))
              (104 * (cap' - (ch.messageKeys ++ [mk]).length)) ∗
            E.Block bp (104 * cap')
          else emp))
    refine Entails.trans ?_ (sepExists_intro qBp bufPtr')
    dsimp only [qBp]
    simp only [hc_ne0, ↓reduceIte, hlen_app,
               show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
               show (chainPtr + 48#64) + 16#64 = chainPtr + 64#64 by bv_omega]
    refine pure_sepConj_intro_left
      ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ ?_
    dsimp only [ptsToU64]; sep_frame
  refine Reaches.mono_pre ?_
    (hk rNext (chainSavedRegs_v8_15 rNext hs) rfl rfl rfl rfl rfl rfl rfl rfl)
  sep_rw [hpack_vec]
  rw [hm160]; sep_frame

set_option maxHeartbeats 400000 in
/-- `+0x5b8..+0x624` -> `+0x260`: unified `MessageKey` push preserving `ProtoChainModeOwn mode`. -/
theorem chain_mk_push_at_5b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr : BitVec 64) (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (paCur saCur : Nat) (rb : MachineRegs)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth)
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.grow104P mode ch.messageKeys.length ≤ paCur)
    (hsa_in : E.grow104S mode ch.messageKeys.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r)
    (hx20 : r.x20 = chainPtr)
    (hk : ∀ (rNext : MachineRegs) (paNext saNext : Nat),
      ChainSavedRegs rb rNext →
      rNext.x0 = 0#64 →
      rNext.x19 = r.x19 → rNext.x20 = chainPtr →
      rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = r.x25 → rNext.x26 = r.x26 →
      paCur - E.grow104P mode ch.messageKeys.length ≤ paNext →
      saCur - E.grow104S mode ch.messageKeys.length ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x260#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗
          ProtoChainModeOwn mode E.Block chainPtr .full
            { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
          E.Heap paNext saNext ∗ Frame)
        post) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x5b8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        E.Heap paCur saCur ∗ Frame)
      post := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_fresh := hst_bnds.2.2.2.2.2.2.1
  have hst_grow := hst_bnds.2.2.2.2.2.2.2.1
  have hv620 := hpl.no_veneers chainMergeAtom.id 0x620
  sep_rw [unpack_chain_mode_for_push mode E.Block chainPtr ch]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  refine reaches_sep_pure_left fun ⟨hch104, hcap_mode⟩ => ?_
  simp only [Carbon.sepConj_assoc]
  sym_open_inv [VecProtoMessageKeyExactCapOwn] as
    ⟨bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  rw [show (chainPtr + 48#64) + 8#64 = chainPtr + 56#64 by bv_omega,
      show (chainPtr + 48#64) + 16#64 = chainPtr + 64#64 by bv_omega]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with x20 := chainPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx20; subst hsp_r hx29_r hx20; rfl
  rw [hr_eq]
  dsimp only [ChainSavedArea]
  sym_steps; sym_branch heq_cap
  · have hcap_eq : ch.messageKeys.length = cap := by
      rw [beq_iff_eq] at heq_cap
      have ht := congrArg BitVec.toNat heq_cap
      have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
    by_cases hc0 : cap = 0
    · have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero (hcap_eq.trans hc0)
      subst hc0
      have hpa_f : E.grow104P mode 0 ≤ paCur := by rwa [hnil, List.length_nil] at hpa_in
      have hsa_f : E.grow104S mode 0 ≤ saCur := by rwa [hnil, List.length_nil] at hsa_in
      simp only [↓reduceIte, hnil, List.length_nil]
      sym_steps
      have hpure_f : chainPtr + 48#64 = chainPtr + 48#64 ∧
          (chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 ∧
          E.grow104P mode 0 ≤ paCur ∧ E.grow104S mode 0 ≤ saCur :=
        ⟨rfl, by omega, hpa_f, hsa_f⟩
      sym_call (E.grow_104_fresh_ok mode (chainPtr + 48#64) bufPtr paCur saCur)
      have hcs_f : CalleeSavedPreserved _ _ := ‹_›
      have hs_f := chainSavedRegs_of_call hs hcs_f
      sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bd⟩
      sym_steps to 0x5c8
      sym_bind_regs rMid
      refine Reaches.mono_pre ?_
        (copy_mk_at_5c8 (r := rMid) E depth 4 chainPtr newPtr mk { ch with messageKeys := [] }
          (paCur - E.grow104P mode 0) (saCur - E.grow104S mode 0) rb Frame post
          hsp hsp256 hch104 (by simp) (by decide) (by decide) hnp_ne (by omega) (by omega) hcode
          (chainSavedRegs_v8_15 rMid hs_f) rfl rfl
          (fun rNext hsN hx0N h19N h20N h21N h22N h24N h25N h26N => by
            have hpack := pack_chain_mode_after_push mode E.Block chainPtr
              { ch with messageKeys := [] } mk 4 hch104 (fun _ => rfl)
            have hch_eq : ({ { ch with messageKeys := [] } with messageKeys := [] ++ [mk] } : ProtoChainData) =
                { ch with messageKeys := ch.messageKeys ++ [mk] } := by simp [hnil]
            refine Reaches.mono_pre ?_
              (hk rNext (paCur - E.grow104P mode 0) (saCur - E.grow104S mode 0)
                hsN hx0N h19N h20N h21N h22N h24N h25N h26N
                (by rw [hnil, List.length_nil]) (by rw [hnil, List.length_nil]))
            sep_rw [hpack]; rw [hch_eq]; sep_frame))
      dsimp only [ChainSavedArea, ProtoMessageKeySliceOwn]
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj]
      sep_frame
    · have h1 : 1 ≤ ch.messageKeys.length := by omega
      obtain ⟨hnc_gt, hnc63, h104nc63⟩ := grow_mk_cap_bounds hlen_cap E.lenCap_le h1
      simp only [hc0, ↓reduceIte]
      sym_steps
      have h104_bd : 104 * ch.messageKeys.length ≤ 2 ^ 64 := by
        have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
        omega
      have hrel := relocAny_mkSlice E.Block .full ch.messageKeys h104_bd bufPtr
      dsimp only at hrel
      sep_rw [hrel]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun sliceRaw => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hslice => ?_
      refine reaches_sep_pure_left fun ⟨hsl_len, hsl_restore⟩ => ?_
      simp only [Carbon.sepConj_assoc]
      subst hcap_eq
      let newCap := rawVecGrowOneCap ch.messageKeys.length
      have hu_zero :
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
            (104 * (ch.messageKeys.length - ch.messageKeys.length)) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 sliceRaw.length)
            (104 * ch.messageKeys.length - sliceRaw.length) := by
        rw [hsl_len, Nat.sub_self, Nat.sub_self]
      rw [hu_zero]
      have hpure_g : chainPtr + 48#64 = chainPtr + 48#64 ∧
          (chainPtr + 48#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ ch.messageKeys.length ∧
          ch.messageKeys.length < E.lenCap ∧
          (mode = .fresh → ch.messageKeys.length = exactVecCap ch.messageKeys.length) ∧
          bufPtr ≠ 0#64 ∧ sliceRaw.length ≤ 104 * ch.messageKeys.length ∧
          E.grow104P mode ch.messageKeys.length ≤ paCur ∧
          E.grow104S mode ch.messageKeys.length ≤ saCur :=
        ⟨rfl, by omega, h1, hlen_cap, hcap_mode, hbp_ne, by omega, hpa_in, hsa_in⟩
      sym_call (E.grow_104_grow_ok mode (chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length
        paCur saCur)
      have hcs_g : CalleeSavedPreserved _ _ := ‹_›
      have hs_g := chainSavedRegs_of_call hs hcs_g
      sym_open_inv as ⟨newPtr, hnp_ne, hnp_al16, _, hnp_bd⟩
      rw [hsl_len,
          show 104 * newCap - 104 * ch.messageKeys.length =
            104 * (newCap - ch.messageKeys.length) by dsimp [newCap]; omega]
      sym_steps to 0x5c8
      sym_bind_regs rMid
      have hnp_sl_bd : newPtr.toNat + 104 * ch.messageKeys.length ≤ 2 ^ 64 := by
        dsimp [newCap] at *; omega
      have hrest := hsl_restore newPtr hnp_sl_bd
      let paAfter := paCur - E.grow104P mode ch.messageKeys.length
      let saAfter := saCur - E.grow104S mode ch.messageKeys.length
      refine Reaches.mono_pre ?_
        (copy_mk_at_5c8 (r := rMid) E depth newCap chainPtr newPtr mk ch paAfter saAfter rb Frame post
          hsp hsp256 hch104 hnc_gt hnc63 h104nc63 hnp_ne (by omega) (by dsimp [newCap] at *; omega) hcode
          (chainSavedRegs_v8_15 rMid hs_g) rfl rfl
          (fun rNext hsN hx0N h19N h20N h21N h22N h24N h25N h26N => by
            have hpack := pack_chain_mode_after_push mode E.Block chainPtr ch mk newCap hch104
              (fun hm_f => by
                have hf := hcap_mode hm_f
                have h4 : 4 ≤ exactVecCap ch.messageKeys.length := exactVecCap_ge_four_of_pos h1
                rw [exactVecCap]
                simp only [← hf, ↓reduceIte, hc0]
                dsimp only [newCap, rawVecGrowOneCap]
                rw [Nat.max_eq_max, Nat.max_eq_left (by omega)])
            refine Reaches.mono_pre ?_
              (hk rNext paAfter saAfter hsN hx0N h19N h20N h21N h22N h24N h25N h26N
                (Nat.le_refl _) (Nat.le_refl _))
            sep_rw [hpack]; sep_frame))
      dsimp only [ChainSavedArea]
      sep_rw [hrest]; sep_frame
  · have hlt_cap : ch.messageKeys.length < cap := by
      have hne : ch.messageKeys.length ≠ cap := by
        intro heq; subst heq; simp at heq_cap
      omega
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]
    sym_bind_regs rMid
    refine Reaches.mono_pre ?_
      (copy_mk_at_5c8 (r := rMid) E depth cap chainPtr bufPtr mk ch paCur saCur rb Frame post
        hsp hsp256 hch104 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd hcode
        (chainSavedRegs_v8_15 rMid hs) rfl rfl
        (fun rNext hsN hx0N h19N h20N h21N h22N h24N h25N h26N => by
          have hpack := pack_chain_mode_after_push mode E.Block chainPtr ch mk cap hch104
            (fun hm_f => by
              have hf := hcap_mode hm_f
              have hne : ch.messageKeys.length ≠ exactVecCap ch.messageKeys.length := by omega
              rw [exactVecCap]; simp [hne, hf])
          refine Reaches.mono_pre ?_
            (hk rNext paCur saCur hsN hx0N h19N h20N h21N h22N h24N h25N h26N
              (Nat.sub_le _ _) (Nat.sub_le _ _))
          sep_rw [hpack]; sep_frame))
    dsimp only [ChainSavedArea]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge3c
