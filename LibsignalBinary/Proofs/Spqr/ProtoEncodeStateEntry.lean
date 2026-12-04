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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVn
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChain
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntryLen

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Allocation & Stage Composition (`ProtoEncodeStateEntry`)

Proves the zero-length fast path (`+0x218 -> +0x318 -> +0x4bc -> +0x6cc -> +0x710`),
positive-length allocation + `VersionNegotiation` / `Chain` dispatch (`+0x218..+0x6cc`), and
top-level `AbiCallOk` composition (`pq_ratchet_encode_to_vec_of_v1_6cc_ok`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntry

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp
  ptsTo ptsToUninit Reaches StackBelow regsOwn ptsTo_append ptsToUninit_add pure_sepConj_intro_left
  sepExists_intro sepConj_mono_left sepConj_mono_right stackBelow_split_bottom)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (ChainPB VersionNegotiationPB V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage encodeOptMessage encodeState)
open LibsignalBinary.Proofs.Spqr.Defs (OptVersionNegotiationPBOwn OptChainPBOwn SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn spqrByteVecCapOwn_zero_to_own spqrByteVecCapOwn_pos_to_own)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ofNat_pos_eq_zero_false)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv pqRatchetEncodePhysNeed
  pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed req_le_max_of_phys_avail encodeState_eq
  encodeState_len_zero V1Word0Spec SavedRegs144 StateScratchSaved
  EpilogueJoin state_epilogue_710_epilogue)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase (InnerWord0Spec innerWord0_cmn3_iff
  reaches_focus_left savedRegs144_of_sp savedRegs144_norm reaches_perm_tail reaches_perm_head1)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVn (state_vn_244_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChain (state_chain_4bc_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntryLen (
  add_off_al8 state_prologue_to_218
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

private theorem ptsTo_pair64 (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) :=
  ptsTo_append
    (by have h1 : (leBytes64 a).length = 8 := rfl; have h2 : (leBytes64 b).length = 8 := rfl; omega)

theorem state_empty_218_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (outVecPtr selfPtr vnWord0 chainWord0 innerWord0 : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (extraStack : Nat) (rb r0 : MachineRegs) (tailPost : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hout_bnd : outVecPtr.toNat + 24 ≤ 2 ^ 64) (hout_al : outVecPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (h0 : (encodeState st).length = 0)
    (hvn_w : (vnWord0 + 1#64 == 0#64) = st.versionNegotiation.isNone)
    (hch_w : (chainWord0 + 1#64 == 0#64) = st.chain.isNone)
    (hin_w : InnerWord0Spec st.inner innerWord0) (hs0 : SavedRegs144 rb r0)
    (h19 : r0.x19 = chainWord0) (h20 : r0.x20 = selfPtr) (h21 : r0.x21 = selfPtr + 0x80#64)
    (h22 : r0.x22 = selfPtr + 0x30#64) (h23 : r0.x23 = BitVec.ofNat 64 (encodeState st).length)
    (h25 : r0.x25 = vnWord0) (h27 : r0.x27 = outVecPtr) (h28 : r0.x28 = innerWord0) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x218#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        StateScratchSaved (rb.sp - 144#64) rb ∗
        ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗
        OptVersionNegotiationPBOwn block selfPtr dq st.versionNegotiation ∗
        OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
        OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗
        ptsToUninit outVecPtr 24 ∗ tailPost)
      (fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (144 + extraStack) ∗
        (SpqrByteVecOwn block outVecPtr .full (encodeState st) ∗
          PqRatchetStatePBOwn block selfPtr dq st ∗ tailPost)) := by
  have hcode := env.code_self
  rcases encodeState_len_zero st h0 with ⟨hvn0, hch0, hin0, hnil⟩
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have hvec_bnd : (rb.sp - 144#64 + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) (by change (rb.sp - 144#64).toNat + 24 < _; omega)]
    change (rb.sp - 144#64).toNat + 24 + 24 ≤ 2 ^ 64; omega
  have hsplit24 : ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 =
      (ptsToUninit (rb.sp - 144#64 + 0x18#64) 16 ∗
        ptsToUninit (rb.sp - 144#64 + 0x28#64) 8) := by
    rw [ptsToUninit_add (addr := rb.sp - 144#64 + 0x18#64) (m := 16) (n := 8) (by decide)]
    have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha28]
  rw [hsplit24]
  have hin_cmn := innerWord0_cmn3_iff hin_w
  rw [hvn0, Option.isNone_none] at hvn_w; rw [hch0, Option.isNone_none] at hch_w; rw [hin0, Option.isNone_none] at hin_cmn
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x23 := 0#64, x25 := vnWord0, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hx23_0 : r0.x23 = 0#64 := by rw [h23, h0]
    have hsp := hs0.1; cases r0; dsimp [r0'] at hsp h19 h20 h21 h22 hx23_0 h25 h27 h28 ⊢
    subst hsp h19 h20 h21 h22 hx23_0 h25 h27 h28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']; sym_steps to 0x710; rw [ptsTo_pair64]
  have hpack_vec : (ptsTo (rb.sp - 144#64 + 0x18#64) .full (leBytes64 0#64) ∗
      ptsTo ((rb.sp - 144#64 + 0x18#64) + 8#64) .full (leBytes64 1#64) ∗
      ptsTo (rb.sp - 144#64 + 0x28#64) .full (leBytes64 0#64)) ⊢
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) 1#64 0 [] := by
    unfold SpqrByteVecCapOwn
    have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha28]; refine pure_sepConj_intro_left ⟨hvec_bnd, by decide, by decide, by decide, by decide⟩ ?_
    dsimp; sep_perm
  have hpack_st : (OptVersionNegotiationPBOwn block selfPtr dq st.versionNegotiation ∗
      OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
      OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner) ⊢ PqRatchetStatePBOwn block selfPtr dq st :=
    pure_sepConj_intro_left hself_bnd Entails.rfl
  sep_rw [hpack_vec]
  refine Reaches.mono_post ?_ (reaches_perm_head1
    (state_epilogue_710_epilogue rb _ outVecPtr 1#64 0 extraStack [] (PqRatchetStatePBOwn block selfPtr dq st ∗ tailPost)
      hcode hsp hsp_bound hout_bnd hout_al rfl (savedRegs144_of_sp hs0) rfl)
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (OptVersionNegotiationPBOwn block selfPtr dq st.versionNegotiation ∗
        OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗ OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner) ∗ _)
      (Entails.trans (sepConj_mono_left _ hpack_st) (by sep_perm))))
  intro pc; refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  rw [hnil]; exact sepConj_mono_left _ (spqrByteVecCapOwn_zero_to_own block outVecPtr 1#64)

set_option maxHeartbeats 350000 in
theorem state_alloc_218_to_6cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (m : MallocngIface onExit pl)
    (outVecPtr selfPtr vnWord0 chainWord0 innerWord0 : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed extraStack : Nat)
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hextra_ch : 112 ≤ extraStack) (hextra_al : allocStackNeed ≤ extraStack)
    (hpos : 0 < (encodeState st).length) (hfit_st : (encodeState st).length < 2 ^ 62)
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_av : mallocPhysCost (encodeState st).length ≤ physAvail)
    (hslots_av : mallocSlotsCost (encodeState st).length ≤ slotsAvail)
    (hvn_w : (vnWord0 + 1#64 == 0#64) = st.versionNegotiation.isNone)
    (hch_w : (chainWord0 + 1#64 == 0#64) = st.chain.isNone)
    (hs0 : SavedRegs144 rb r0)
    (h19 : r0.x19 = chainWord0) (h20 : r0.x20 = selfPtr) (h21 : r0.x21 = selfPtr + 0x80#64)
    (h22 : r0.x22 = selfPtr + 0x30#64) (h23 : r0.x23 = BitVec.ofNat 64 (encodeState st).length)
    (h25 : r0.x25 = vnWord0) (h27 : r0.x27 = outVecPtr) (h28 : r0.x28 = innerWord0)
    (hk : ∀ (bufPtr : BitVec 64) (r6cc : MachineRegs),
      bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 →
      bufPtr.toNat + (encodeState st).length ≤ USER_VA_LIMIT →
      VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length →
      SavedRegs144 rb r6cc →
      r6cc.x20 = selfPtr → r6cc.x21 = selfPtr + 0x80#64 →
      r6cc.x27 = outVecPtr → r6cc.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
        (ctx ∗ regsOwn r6cc ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length
            (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
              encodeOptMessage ChainPB.encodeRaw 2#32 st.chain) ∗
          m.Block bufPtr (encodeState st).length ∗
          m.Heap (physAvail - mallocPhysCost (encodeState st).length)
            (slotsAvail - mallocSlotsCost (encodeState st).length) ∗
          OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x218#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        StateScratchSaved (rb.sp - 144#64) rb ∗
        ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗
        m.Heap physAvail slotsAvail ∗
        OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
        OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ Frame) post := by
  have hcode := env.code_self
  have hv21c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x21c)
  have hv22c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x22c)
  let cap := (encodeState st).length
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have hvec_bnd : (rb.sp - 144#64 + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) (by change (rb.sp - 144#64).toNat + 24 < _; omega)]
    change (rb.sp - 144#64).toNat + 24 + 24 ≤ 2 ^ 64; omega
  have hcap_nat : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreq_max : cap ≤ MAX_MALLOC_REQ := req_le_max_of_phys_avail hphys_av hmax
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x23 := BitVec.ofNat 64 cap,
              x25 := vnWord0, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hsp := hs0.1; cases r0; dsimp [cap, r0'] at hsp h19 h20 h21 h22 h23 h25 h27 h28 ⊢
    subst hsp h19 h20 h21 h22 h23 h25 h27 h28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']; sym_branch hcbz_cap
  · exfalso; exact ofNat_pos_eq_zero_false hpos (by omega) hcbz_cap
  · sym_call hshim
    have hs1 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs0 hcs
    sym_steps
    have _hpure_alloc : 1 ≤ (BitVec.ofNat 64 cap).toNat ∧ (BitVec.ofNat 64 cap).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 cap).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 cap).toNat ≤ physAvail ∧
        mallocSlotsCost (BitVec.ofNat 64 cap).toNat ≤ slotsAvail := by
      rw [hcap_nat]; exact ⟨by omega, hreq_max, by decide, by change 1 ≤ cap; omega, hphys_av, hslots_av⟩
    sym_call halloc
    have hs2 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs1 hcs
    rw [hcap_nat]
    refine reaches_focus_left
      (⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧ rb_ret.x0.toNat + cap ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + cap ≤ 2 ^ 64⌝)
      (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_)
    let bufPtr := rb_ret.x0
    have hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap := ⟨hvec_bnd, by omega, hbuf_ne, hbuf_64⟩
    have hsplit24 : ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 =
        (ptsToUninit (rb.sp - 144#64 + 0x18#64) 16 ∗
          ptsToUninit (rb.sp - 144#64 + 0x28#64) 8) := by
      rw [ptsToUninit_add (addr := rb.sp - 144#64 + 0x18#64) (m := 16) (n := 8) (by decide)]
      have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha28]
    rw [hsplit24]; sym_branch hnull
    · exfalso; exact hbuf_ne (beq_iff_eq.mp hnull)
    · sym_steps to 0x240; rw [ptsTo_pair64]
      have hpack_vec : (ptsTo (rb.sp - 144#64 + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo ((rb.sp - 144#64 + 0x18#64) + 8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (rb.sp - 144#64 + 0x28#64) .full (leBytes64 0#64) ∗ ptsToUninit bufPtr cap) ⊢
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [] := by
        unfold SpqrByteVecCapOwn
        have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha28]; refine pure_sepConj_intro_left ⟨hvec_bnd, Nat.zero_le _, by omega, hbuf_ne, hbuf_64⟩ ?_
        have hpos_ne : cap ≠ 0 := by omega
        have hnil_pts : ptsTo bufPtr .full ([] : List (BitVec 8)) = emp := by simp
        simp only [hpos_ne, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, hnil_pts, Carbon.emp_sepConj]
        dsimp [Carbon.ptsToU64]; sep_perm
      have hst_len : (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length +
          (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length +
          (match st.inner with | none => 0 | some (.v1 v) => (encodeMessage V1State.encodeRaw 3#32 v).length) = cap := by
        dsimp [cap]; rw [encodeState_eq st, List.length_append, List.length_append]
        cases st.inner with | none => rfl | some i => cases i; rfl
      let inLen := match st.inner with | none => 0 | some (.v1 v) => (encodeMessage V1State.encodeRaw 3#32 v).length
      have h4bc : ∀ rM : MachineRegs, SavedRegs144 rb rM →
          rM.x19 = chainWord0 → rM.x20 = selfPtr → rM.x21 = selfPtr + 0x80#64 →
          rM.x22 = selfPtr + 0x30#64 → rM.x27 = outVecPtr → rM.x28 = innerWord0 →
          Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x4bc#64)
            (ctx ∗ regsOwn rM ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
              SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
              m.Block bufPtr cap ∗ m.Heap (physAvail - mallocPhysCost cap) (slotsAvail - mallocSlotsCost cap) ∗
              OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
              OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ Frame) post :=
        fun rM hsM h19M h20M h21M h22M h27M h28M =>
          reaches_perm_tail
            (state_chain_4bc_ok (block := m.Block) (post := post) env selfPtr outVecPtr bufPtr chainWord0 innerWord0 dq st.chain cap extraStack inLen
              (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) rb rM
              (StateScratchSaved (rb.sp - 144#64) rb ∗ m.Block bufPtr cap ∗
                m.Heap (physAvail - mallocPhysCost cap) (slotsAvail - mallocSlotsCost cap) ∗
                OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗ Frame)
              hsp hsp_bound hself_al hself_bnd hextra_ch hvf (by omega) hfit_st hch_w
              hsM h19M h20M h21M h22M h27M h28M fun r6cc hs6 h20_6 h21_6 h27_6 h28_6 =>
                reaches_perm_tail (hk bufPtr r6cc hbuf_ne hbuf_al hbuf_va hvf hs6 h20_6 h21_6 h27_6 h28_6) (by sep_perm))
            (by sep_perm)
      sym_branch hcmn_vn
      · cases hvn : st.versionNegotiation with
        | none =>
          sep_rw [hpack_vec]
          exact reaches_perm_head1 (h4bc _ (savedRegs144_of_sp hs2) rfl rfl rfl rfl rfl rfl)
            (by rw [hvn]; dsimp only [encodeOptMessage, bufPtr]; sep_perm)
        | some _ => exfalso; simp [hvn] at hcmn_vn
      · cases hvn : st.versionNegotiation with
        | none => exfalso; simp [hvn] at hcmn_vn
        | some vn =>
          sep_rw [hpack_vec]
          have hvn_fit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length +
              ((encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length + inLen) ≤ cap := by
            have hvn_opt : encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn) =
                encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn := rfl
            rw [hvn, hvn_opt] at hst_len; dsimp only [inLen]; omega
          exact reaches_perm_head1
            (state_vn_244_ok (block := m.Block) (post := post) env selfPtr outVecPtr bufPtr chainWord0 innerWord0 dq vn cap extraStack
              ((encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length + inLen) rb _
              (m.Block bufPtr cap ∗ m.Heap (physAvail - mallocPhysCost cap) (slotsAvail - mallocSlotsCost cap) ∗
                OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ Frame)
              hsp hsp_bound hself_al (by omega) hvf hvn_fit
              (savedRegs144_of_sp hs2) rfl rfl rfl rfl rfl rfl rfl
              fun rEnd hsE h19E h20E h21E h22E h27E h28E =>
                reaches_perm_tail (h4bc rEnd hsE h19E h20E h21E h22E h27E h28E)
                  (by rw [hvn]; dsimp only [encodeOptMessage, OptVersionNegotiationPBOwn]; sep_perm))
            (by dsimp only [OptVersionNegotiationPBOwn, bufPtr]; sep_perm)

set_option maxHeartbeats 350000 in
theorem pq_ratchet_encode_to_vec_of_v1_6cc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx) (m : MallocngIface onExit pl)
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (physAvail slotsAvail allocStackNeed physNeed slotsNeed stackNeed : Nat)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed))
    (hmax : (encodeState st).length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hv1 : ∀ (v : V1State) (bufPtr innerWord0 : BitVec 64) (curBs : List (BitVec 8)) (rb r6cc : MachineRegs)
        (rest : SepProp) (post : BitVec 64 → SepProp),
      rb.sp.toNat % 16 = 0 → 144 + 176 ≤ rb.sp.toNat → selfPtr.toNat % 8 = 0 → selfPtr.toNat + 0x160 ≤ 2 ^ 64 →
      VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length →
      curBs.length + (encodeMessage V1State.encodeRaw 3#32 v).length = (encodeState st).length →
      (encodeState st).length < 2 ^ 62 → V1Word0Spec v innerWord0 → SavedRegs144 rb r6cc →
      r6cc.x20 = selfPtr → r6cc.x21 = selfPtr + 0x80#64 → r6cc.x27 = outVecPtr → r6cc.x28 = innerWord0 →
      EpilogueJoin (onExit := onExit) pl ctx rb outVecPtr bufPtr (encodeState st).length
        (curBs ++ encodeMessage V1State.encodeRaw 3#32 v) (V1StatePBOwn m.Block (selfPtr + 0x80#64) dq v) rest post →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
        (ctx ∗ regsOwn r6cc ∗ StackBelow (rb.sp - 144#64) 176 ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length curBs ∗
          V1StatePBOwn m.Block (selfPtr + 0x80#64) dq v ∗ rest) post)
    (hphys : pqRatchetEncodePhysNeed st ≤ physNeed := by omega)
    (hslots : pqRatchetEncodeSlotsNeed st ≤ slotsNeed := by omega)
    (hstack : pqRatchetEncodeStackNeed allocStackNeed ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode := env.code_self
  let extraStack := stackNeed - 144
  have h176_sn : 144 + 176 ≤ stackNeed :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left 176 allocStackNeed) 144) hstack
  have hal_sn : 144 + allocStackNeed ≤ stackNeed :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 176 allocStackNeed) 144) hstack
  have hsn_eq : stackNeed = 144 + extraStack := by dsimp [extraStack]; omega
  have hextra176 : 176 ≤ extraStack := by dsimp [extraStack]; omega
  have hextra_al : allocStackNeed ≤ extraStack := by dsimp [extraStack]; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [pqRatchetEncodeToVecSpec]; rw [hsn_eq]
  refine reaches_focus_left
    (⌜rb.x0 = outVecPtr ∧ rb.x1 = selfPtr ∧ outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧ (encodeState st).length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝)
    (by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hx0, hx1, hout_bnd, hout_al, hself_bnd, hself_al, hfit_st, hpa, hsa⟩ => ?_)
  refine reaches_perm_tail
    (state_prologue_to_218 (block := m.Block) env outVecPtr selfPtr dq st extraStack rb (ptsToUninit outVecPtr 24 ∗ m.Heap physAvail slotsAvail)
      hsp hx0 hx1 hself_bnd hself_al (by omega) hfit_st
      fun hsp_bound vnWord0 chainWord0 innerWord0 r218 hvn_w hch_w hin_w hs218 h19 h20 h21 h22 h23 h25 h27 h28 => ?_)
    (by sep_perm)
  by_cases h0 : (encodeState st).length = 0
  · refine Reaches.mono_post ?_ (reaches_perm_tail
      (state_empty_218_ok (block := m.Block) env outVecPtr selfPtr vnWord0 chainWord0 innerWord0 dq st extraStack rb r218
        (m.Heap physAvail slotsAvail) hsp hsp_bound hout_bnd hout_al hself_bnd h0
        hvn_w hch_w hin_w hs218 h19 h20 h21 h22 h23 h25 h27 h28) (by sep_perm))
    intro pc; refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ physAvail); refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
  · have hpos : 0 < (encodeState st).length := Nat.pos_of_ne_zero h0
    have hphys_av : mallocPhysCost (encodeState st).length ≤ physAvail := by
      unfold pqRatchetEncodePhysNeed at hphys; simp only [h0, ↓reduceIte] at hphys; omega
    have hslots_av : mallocSlotsCost (encodeState st).length ≤ slotsAvail := by
      unfold pqRatchetEncodeSlotsNeed at hslots; simp only [h0, ↓reduceIte] at hslots; omega
    refine reaches_perm_tail
      (state_alloc_218_to_6cc env m outVecPtr selfPtr vnWord0 chainWord0 innerWord0 dq st
        physAvail slotsAvail allocStackNeed extraStack rb r218
        (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq st.inner ∗ ptsToUninit outVecPtr 24)
        hshim halloc hsp hsp_bound hself_bnd hself_al (by omega) hextra_al hpos hfit_st
        hmax hphys_av hslots_av hvn_w hch_w hs218 h19 h20 h21 h22 h23 h25 h27 h28
        fun bufPtr r6cc _hbuf_ne _hbuf_al _hbuf_va hvf hs6 h20_6 h21_6 h27_6 h28_6 => ?_) (by sep_perm)
    let curBs := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
      encodeOptMessage ChainPB.encodeRaw 2#32 st.chain
    let physAfter := physAvail - mallocPhysCost (encodeState st).length
    let slotsAfter := slotsAvail - mallocSlotsCost (encodeState st).length
    have hfinish : ∀ (r710 : MachineRegs), SavedRegs144 rb r710 → r710.x27 = outVecPtr →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
          (ctx ∗ regsOwn r710 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
            SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length (encodeState st) ∗
            ptsToUninit outVecPtr 24 ∗
            (m.Block bufPtr (encodeState st).length ∗ m.Heap physAfter slotsAfter ∗ PqRatchetStatePBOwn m.Block selfPtr dq st))
          (fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp (144 + extraStack) ∗
            (∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
              SpqrByteVecOwn m.Block outVecPtr .full (encodeState st) ∗
              PqRatchetStatePBOwn m.Block selfPtr dq st ∗ m.Heap pa sa)) := by
      intro r710 hs7 hx27_7
      refine Reaches.mono_post ?_
        (state_epilogue_710_epilogue rb r710 outVecPtr bufPtr (encodeState st).length extraStack (encodeState st)
          (m.Block bufPtr (encodeState st).length ∗ m.Heap physAfter slotsAfter ∗ PqRatchetStatePBOwn m.Block selfPtr dq st)
          hcode hsp hsp_bound hout_bnd hout_al rfl hs7 hx27_7)
      intro pc; refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ physAfter); refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
      have hp_le : physAvail - physNeed ≤ physAfter := by
        dsimp [physAfter]; unfold pqRatchetEncodePhysNeed at hphys; simp only [h0, ↓reduceIte] at hphys; omega
      have hs_le : slotsAvail - slotsNeed ≤ slotsAfter := by
        dsimp [slotsAfter]; unfold pqRatchetEncodeSlotsNeed at hslots; simp only [h0, ↓reduceIte] at hslots; omega
      refine pure_sepConj_intro_left ⟨hp_le, hs_le⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        (SpqrByteVecCapOwn outVecPtr bufPtr (encodeState st).length (encodeState st) ∗
          m.Block bufPtr (encodeState st).length) ∗
        (PqRatchetStatePBOwn m.Block selfPtr dq st ∗ m.Heap physAfter slotsAfter)) ?_
      exact Entails.trans
        (sepConj_mono_left _ (spqrByteVecCapOwn_pos_to_own m.Block outVecPtr bufPtr
          (encodeState st).length (encodeState st) hpos)) (by sep_perm)
    cases hin : st.inner with
    | none =>
      have hin_cmn := innerWord0_cmn3_iff hin_w; rw [hin, Option.isNone_none] at hin_cmn
      let r6' : MachineRegs :=
        { r6cc with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
      have hr6 : r6cc = r6' := by
        have hsp6 := hs6.1; cases r6cc; dsimp [r6'] at hsp6 h20_6 h21_6 h27_6 h28_6 ⊢
        subst hsp6 h20_6 h21_6 h27_6 h28_6; rfl
      conv => arg 3; arg 2; arg 1; rw [hr6]
      dsimp only [r6']; sym_steps to 0x710
      have hcur_eq : curBs = encodeState st := by rw [encodeState_eq st, hin]; dsimp [curBs]; rw [List.append_nil]
      have hpack_st : (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq none) ⊢ PqRatchetStatePBOwn m.Block selfPtr dq st := by
        unfold PqRatchetStatePBOwn; rw [hin]; exact pure_sepConj_intro_left hself_bnd Entails.rfl
      change Reaches onExit _ (ctx ∗ regsOwn _ ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr (encodeState st).length curBs ∗ _) _
      rw [hcur_eq]; refine reaches_perm_tail (hfinish _ (savedRegs144_of_sp hs6) rfl) ?_
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq none) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hpack_st) (by sep_perm)
    | some inn =>
      cases inn with | v1 v =>
      rw [hin] at hin_w; dsimp only [InnerWord0Spec] at hin_w
      have hcur_v : curBs ++ encodeMessage V1State.encodeRaw 3#32 v = encodeState st := by rw [encodeState_eq st, hin]
      have hsb_split := stackBelow_split_bottom (sp := rb.sp - 144#64) (need := 176) (cap := extraStack) hextra176
      let botStack : SepProp :=
        ⌜extraStack ≤ (rb.sp - 144#64).toNat⌝ ∗
          ptsToUninit (rb.sp - 144#64 - BitVec.ofNat 64 extraStack) (extraStack - 176)
      let restFrame := botStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        ptsToUninit outVecPtr 24 ∗ m.Block bufPtr (encodeState st).length ∗ m.Heap physAfter slotsAfter ∗
        OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗ OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain
      have hcur_len : curBs.length + (encodeMessage V1State.encodeRaw 3#32 v).length =
          (encodeState st).length :=
        (@List.length_append _ curBs _).symm.trans (congrArg List.length hcur_v)
      refine Reaches.mono_pre ?_
        (hv1 v bufPtr innerWord0 curBs rb r6cc restFrame _ hsp (by omega) hself_al hself_bnd hvf
          hcur_len hfit_st hin_w hs6 h20_6 h21_6 h27_6 h28_6 fun r710 hs7 hx27_7 => ?_)
      · exact Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ StackBelow (rb.sp - 144#64) extraStack ∗ _)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq hsb_split))
            (by dsimp only [OptPqRatchetInnerPBOwn, restFrame, botStack, curBs, physAfter, slotsAfter]; sep_perm))
      · rw [hcur_v]
        have hpack_st : (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
            OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ V1StatePBOwn m.Block (selfPtr + 0x80#64) dq v) ⊢
            PqRatchetStatePBOwn m.Block selfPtr dq st := by
          unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn; rw [hin]; exact pure_sepConj_intro_left hself_bnd Entails.rfl
        refine Reaches.mono_pre ?_ (hfinish r710 hs7 hx27_7)
        refine Entails.trans (by dsimp only [restFrame, botStack]; sep_frame; exact Entails.rfl : _ ⊢
          (StackBelow (rb.sp - 144#64) 176 ∗ botStack) ∗
          (OptVersionNegotiationPBOwn m.Block selfPtr dq st.versionNegotiation ∗
            OptChainPBOwn m.Block (selfPtr + 0x30#64) dq st.chain ∗ V1StatePBOwn m.Block (selfPtr + 0x80#64) dq v) ∗ _) ?_
        dsimp only [botStack]; rw [← hsb_split]; exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpack_st)) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntry
