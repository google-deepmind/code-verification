/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVn

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Entry & Raw-Length Phase (`ProtoEncodeStateEntryLen`)

Proves the entry prologue and raw-length calculation (`+0x000..+0x218`, `state_prologue_to_218`)
for `PqRatchetState::encode_to_vec` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntryLen

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsToUninit Reaches StackBelow regsOwn
  ptsToUninit_add pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainPB VersionNegotiationPB V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage encodeOptMessage encodeState)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Spqr.Defs (VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ChainPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (hw_clz_lsr6_eq_varintLen msg_wrap_eq
  msg_wrap_ls_false adds_ofNat_hs_false ofNat_add_comm_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv encodeState_eq
  ofNat64_msb_false reaches_unpeek SavedRegs144 StateScratchSaved)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase (InnerWord0Spec innerWord0_cmn3_iff
  reaches_focus_left savedRegs144_of_sp savedRegs144_norm reaches_perm_tail reaches_perm_head1
  reaches_peek_optVn reaches_peek_optChain reaches_peek_optInner vn_raw_len_034)

attribute [local simp]
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30

theorem add_off_al8 {base : BitVec 64} (off : BitVec 64)
    (hbnd : base.toNat + off.toNat < 2 ^ 64) (hb : base.toNat % 8 = 0)
    (ho : off.toNat % 8 = 0 := by decide) : (base + off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) hbnd]; omega

private theorem state_len_v1_1ac_to_218 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr vnWord0 chainWord0 : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (extraStack : Nat) (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack) (hfit_st : (encodeState st).length < 2 ^ 62)
    (hs0 : SavedRegs144 rb r0) (h19 : r0.x19 = chainWord0) (h20 : r0.x20 = selfPtr)
    (h21 : r0.x21 = BitVec.ofNat 64 (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length)
    (h22 : r0.x22 = selfPtr + 0x30#64) (h25 : r0.x25 = vnWord0) (h27 : r0.x27 = outVecPtr)
    (h8 : r0.x8 = BitVec.ofNat 64 (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length)
    (hk : ∀ (innerWord0 : BitVec 64) (rEnd : MachineRegs),
      InnerWord0Spec st.inner innerWord0 → SavedRegs144 rb rEnd →
      rEnd.x19 = chainWord0 → rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 →
      rEnd.x22 = selfPtr + 0x30#64 → rEnd.x23 = BitVec.ofNat 64 (encodeState st).length →
      rEnd.x25 = vnWord0 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x218#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1ac#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post := by
  have hcode := env.code_self
  have hv1d0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1d0)
  have _ := add_off_al8 0x80#64 (by change selfPtr.toNat + 128 < _; omega) hself_al
  have hst_len : (encodeState st).length =
      (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length +
      (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length +
      (match st.inner with | none => 0 | some (.v1 v) => (encodeMessage V1State.encodeRaw 3#32 v).length) := by
    rw [encodeState_eq st, List.length_append, List.length_append]
    cases st.inner with | none => rfl | some i => cases i; rfl
  let vnLen := (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length
  let chLen := (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length
  let inLen := match st.inner with | none => 0 | some (.v1 v) => (encodeMessage V1State.encodeRaw 3#32 v).length
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := BitVec.ofNat 64 vnLen,
              x22 := selfPtr + 0x30#64, x25 := vnWord0, x27 := outVecPtr, x8 := BitVec.ofNat 64 chLen }
  have hr0 : r0 = r0' := by
    have hsp := hs0.1; cases r0; dsimp [r0', vnLen, chLen] at hsp h19 h20 h21 h22 h25 h27 h8 ⊢
    subst hsp h19 h20 h21 h22 h25 h27 h8; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']; sym_steps to 0x1b0; sym_branch hhs1
  · exfalso; exact adds_ofNat_hs_false (by omega) hhs1
  · refine reaches_peek_optInner (selfPtr + 0x80#64) dq st.inner (by sep_frame; exact Entails.rfl)
      fun innerWord0 inRest hin_w hin_rep => ?_
    have hin_cmn := innerWord0_cmn3_iff hin_w
    suffices h1fc : ∀ rF : MachineRegs, SavedRegs144 rb rF →
        rF.x19 = chainWord0 → rF.x20 = selfPtr → rF.x21 = selfPtr + 0x80#64 →
        rF.x22 = selfPtr + 0x30#64 → rF.x23 = BitVec.ofNat 64 (vnLen + chLen) →
        rF.x25 = vnWord0 → rF.x27 = outVecPtr → rF.x28 = innerWord0 → rF.x8 = BitVec.ofNat 64 inLen →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1fc#64)
          (ctx ∗ regsOwn rF ∗ StackBelow (rb.sp - 144#64) extraStack ∗
            OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post by
      cases hin : st.inner with
      | none =>
        rw [hin, Option.isNone_none] at hin_cmn
        have heq3 : innerWord0 + 3#64 = 0#64 := beq_iff_eq.mp hin_cmn
        sym_steps to 0x1c0; sym_branch hne_in
        · exfalso; simp [heq3] at hne_in
        · sym_steps to 0x1fc; refine reaches_unpeek hin_rep (by sep_frame; exact Entails.rfl) ?_
          exact reaches_perm_head1 (h1fc _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl (ofNat_add_comm_eq vnLen chLen) rfl rfl rfl
            (by dsimp [inLen]; rw [hin])) (by rw [hin]; sep_perm)
      | some inn =>
        cases inn with | v1 v =>
        rw [hin, Option.isNone_some] at hin_cmn
        have hne3 : innerWord0 + 3#64 ≠ 0#64 := beq_eq_false_iff_ne.mp hin_cmn
        sym_steps to 0x1c0; sym_branch hne_in
        · refine reaches_unpeek hin_rep (by sep_frame; exact Entails.rfl) ?_
          have hv1_msg := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
          have hv_fit : V1State.encodedLen v < 2 ^ 63 := by
            rw [hin] at hst_len; dsimp only at hst_len
            rw [hv1_msg] at hst_len; dsimp only [V1State.encodedLen]; omega
          rw [hin]; dsimp only [OptPqRatchetInnerPBOwn]; sym_steps
          sym_call (env.comp.enc_len_v1_state block (selfPtr + 0x80#64) dq v)
          have hs1 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs0 hcs
          refine reaches_focus_left (⌜rb_ret.x0 = BitVec.ofNat 64 (V1State.encodedLen v)⌝)
            (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hx0_v1 => ?_)
          conv in regsOwn _ => rw [hx0_v1]
          have hv1_fit : 1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen v)) + V1State.encodedLen v < 2 ^ 64 := by
            have := (varintLen_bounds (BitVec.ofNat 64 v.encodeRaw.length)).2
            dsimp only [V1State.encodedLen] at hv_fit ⊢; omega
          sym_steps to 0x1f8; sym_branch hls_v1
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls_v1; exact msg_wrap_ls_false hv1_fit hls_v1
          · exact reaches_perm_tail (h1fc _ (savedRegs144_of_sp hs1) rfl rfl rfl rfl (ofNat_add_comm_eq vnLen chLen) rfl rfl rfl
              (by dsimp only [inLen, V1State.encodedLen]; rw [hin, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hv1_msg]))
              (by rw [hin]; dsimp only [OptPqRatchetInnerPBOwn]; sep_perm)
        · exfalso; simp [hne3] at hne_in
    intro rF hsF h19F h20F h21F h22F h23F h25F h27F h28F h8F
    let rF' : MachineRegs :=
      { rF with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
                x22 := selfPtr + 0x30#64, x23 := BitVec.ofNat 64 (vnLen + chLen),
                x25 := vnWord0, x27 := outVecPtr, x28 := innerWord0, x8 := BitVec.ofNat 64 inLen }
    have hrF : rF = rF' := by
      have hsp := hsF.1; cases rF; dsimp [rF'] at hsp h19F h20F h21F h22F h23F h25F h27F h28F h8F ⊢
      subst hsp h19F h20F h21F h22F h23F h25F h27F h28F h8F; rfl
    conv => arg 3; arg 2; arg 1; rw [hrF]
    dsimp only [rF']; sym_steps to 0x200; sym_branch hhs2
    · exfalso; exact adds_ofNat_hs_false (by omega) hhs2
    · have hx23_eq : BitVec.ofNat 64 inLen + BitVec.ofNat 64 (vnLen + chLen) = BitVec.ofNat 64 (encodeState st).length := by
        rw [ofNat_add_comm_eq, hst_len]
      (conv in regsOwn _ => rw [hx23_eq]); sym_branch htbz
      · exact hk innerWord0 _ hin_w (savedRegs144_of_sp hsF) rfl rfl rfl rfl rfl rfl rfl rfl
      · exfalso
        have hmsb := ofNat64_msb_false (n := (encodeState st).length) (by omega)
        rw [hmsb] at htbz; revert htbz; decide

private theorem state_len_chain_0fc_170 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr vnWord0 off : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (extraStack : Nat) (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack) (hfit_st : (encodeState st).length < 2 ^ 62)
    (hoff : off = 0x0fc#64 ∨ off = 0x170#64) (hs0 : SavedRegs144 rb r0)
    (h20 : r0.x20 = selfPtr)
    (h21 : r0.x21 = BitVec.ofNat 64 (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length)
    (h22 : r0.x22 = selfPtr) (h25 : r0.x25 = vnWord0) (h27 : r0.x27 = outVecPtr)
    (hk : ∀ (chainWord0 innerWord0 : BitVec 64) (rEnd : MachineRegs),
      (chainWord0 + 1#64 == 0#64) = st.chain.isNone → InnerWord0Spec st.inner innerWord0 → SavedRegs144 rb rEnd →
      rEnd.x19 = chainWord0 → rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 → rEnd.x22 = selfPtr + 0x30#64 →
      rEnd.x23 = BitVec.ofNat 64 (encodeState st).length → rEnd.x25 = vnWord0 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x218#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
        OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post := by
  have hcode := env.code_self; have hv180 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x180)
  have _ := add_off_al8 0x30#64 (by change selfPtr.toNat + 48 < _; omega) hself_al
  let vnLen := (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation).length
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := BitVec.ofNat 64 vnLen, x22 := selfPtr, x25 := vnWord0, x27 := outVecPtr }
  have hr0 : r0 = r0' := by
    have hsp := hs0.1; cases r0; dsimp [r0', vnLen] at hsp h20 h21 h22 h25 h27 ⊢; subst hsp h20 h21 h22 h25 h27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  refine reaches_peek_optChain (selfPtr + 0x30#64) dq st.chain (by sep_frame; exact Entails.rfl)
    fun chainWord0 chRest hch_w hch_rep => ?_
  have h1ac : ∀ rM : MachineRegs, SavedRegs144 rb rM →
      rM.x19 = chainWord0 → rM.x20 = selfPtr → rM.x21 = BitVec.ofNat 64 vnLen → rM.x22 = selfPtr + 0x30#64 →
      rM.x25 = vnWord0 → rM.x27 = outVecPtr → rM.x8 = BitVec.ofNat 64 (encodeOptMessage ChainPB.encodeRaw 2#32 st.chain).length →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1ac#64)
        (ctx ∗ regsOwn rM ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post :=
    fun rM hsM h19M h20M h21M h22M h25M h27M h8M =>
      reaches_perm_tail
        (state_len_v1_1ac_to_218 (block := block) env selfPtr outVecPtr vnWord0 chainWord0 dq st extraStack rb rM
          (OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗ Frame)
          hsp0_al hself_al hself_bnd hextra hfit_st hsM h19M h20M h21M h22M h25M h27M h8M
          fun innerWord0 rEnd hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E =>
            reaches_perm_tail (hk chainWord0 innerWord0 rEnd hch_w hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E) (by sep_perm))
        (by sep_perm)
  dsimp only [r0']
  cases hch : st.chain with
  | none =>
    rw [hch, Option.isNone_none] at hch_w
    have heq1 : chainWord0 + 1#64 = 0#64 := beq_iff_eq.mp hch_w
    rcases hoff with rfl | rfl
    · sym_steps to 0x104; sym_branch hbr
      · exfalso; simp [heq1] at hbr
      · sym_steps to 0x1ac; refine reaches_unpeek hch_rep (by sep_frame; exact Entails.rfl) ?_
        exact reaches_perm_head1 (h1ac _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl (by rw [hch]; rfl))
          (by rw [hch]; sep_perm)
    · sym_steps to 0x1ac; refine reaches_unpeek hch_rep (by sep_frame; exact Entails.rfl) ?_
      exact reaches_perm_head1 (h1ac _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl (by rw [hch]; rfl))
        (by rw [hch]; sep_perm)
  | some ch =>
    rw [hch, Option.isNone_some] at hch_w
    have hne1 : chainWord0 + 1#64 ≠ 0#64 := beq_eq_false_iff_ne.mp hch_w
    suffices h17c : ∀ rK : MachineRegs, SavedRegs144 rb rK →
        rK.x19 = chainWord0 → rK.x20 = selfPtr → rK.x21 = BitVec.ofNat 64 vnLen →
        rK.x22 = selfPtr + 0x30#64 → rK.x25 = vnWord0 → rK.x27 = outVecPtr →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x17c#64)
          (ctx ∗ regsOwn rK ∗ StackBelow (rb.sp - 144#64) extraStack ∗
            OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
            OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post by
      rcases hoff with rfl | rfl
      · sym_steps to 0x104; sym_branch hbr
        · refine reaches_unpeek hch_rep (by sep_frame; exact Entails.rfl) ?_
          exact reaches_perm_head1 (h17c _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl) (by rw [hch]; sep_perm)
        · exfalso; simp [hne1] at hbr
      · sym_steps to 0x17c; refine reaches_unpeek hch_rep (by sep_frame; exact Entails.rfl) ?_
        exact reaches_perm_head1 (h17c _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl) (by rw [hch]; sep_perm)
    intro rK hsK h19K h20K h21K h22K h25K h27K
    let rK' : MachineRegs :=
      { rK with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := BitVec.ofNat 64 vnLen,
                x22 := selfPtr + 0x30#64, x25 := vnWord0, x27 := outVecPtr }
    have hrK : rK = rK' := by
      have hsp := hsK.1; cases rK; dsimp [rK'] at hsp h19K h20K h21K h22K h25K h27K ⊢
      subst hsp h19K h20K h21K h22K h25K h27K; rfl
    conv => arg 3; arg 2; arg 1; rw [hrK]
    have hch_msg := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hch_fit63 : ChainPB.encodedLen ch < 2 ^ 63 := by
      have hst := encodeState_eq st; rw [hst, hch] at hfit_st
      dsimp only [encodeOptMessage, ChainPB.encodedLen] at hfit_st ⊢
      rw [List.length_append, List.length_append, hch_msg] at hfit_st; omega
    rw [hch]; dsimp only [rK', OptChainPBOwn]; sym_steps
    sym_call (env.comp.enc_len_chain block (selfPtr + 0x30#64) dq ch)
    have hs1 : SavedRegs144 rb { rK with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hsK hcs
    refine reaches_focus_left (⌜rb_ret.x0 = BitVec.ofNat 64 (ChainPB.encodedLen ch)⌝)
      (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hx0_ch => ?_)
    conv in regsOwn _ => rw [hx0_ch]
    have hch_fit : 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodedLen ch)) + ChainPB.encodedLen ch < 2 ^ 64 := by
      have := (varintLen_bounds (BitVec.ofNat 64 ch.encodeRaw.length)).2
      dsimp only [ChainPB.encodedLen] at hch_fit63 ⊢; omega
    sym_steps to 0x1a8; sym_branch hls_ch
    · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls_ch; exact msg_wrap_ls_false hch_fit hls_ch
    · exact reaches_perm_tail
        (h1ac _ (savedRegs144_of_sp hs1) rfl rfl rfl rfl rfl rfl
          (by rw [hch]; dsimp only [encodeOptMessage, ChainPB.encodedLen]; rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hch_msg]))
        (by rw [hch]; dsimp only [OptChainPBOwn]; sep_perm)

set_option maxHeartbeats 350000 in
theorem state_prologue_to_218 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx) {block : BitVec 64 → Nat → SepProp}
    (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState)
    (extraStack : Nat) (rb : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hx0 : rb.x0 = outVecPtr) (hx1 : rb.x1 = selfPtr)
    (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hextra : 96 ≤ extraStack) (hfit_st : (encodeState st).length < 2 ^ 62)
    (hk : (144 + extraStack ≤ rb.sp.toNat) → ∀ (vnWord0 chainWord0 innerWord0 : BitVec 64) (r218 : MachineRegs),
      (vnWord0 + 1#64 == 0#64) = st.versionNegotiation.isNone → (chainWord0 + 1#64 == 0#64) = st.chain.isNone →
      InnerWord0Spec st.inner innerWord0 → SavedRegs144 rb r218 →
      r218.x19 = chainWord0 → r218.x20 = selfPtr → r218.x21 = selfPtr + 0x80#64 → r218.x22 = selfPtr + 0x30#64 →
      r218.x23 = BitVec.ofNat 64 (encodeState st).length → r218.x25 = vnWord0 → r218.x27 = outVecPtr → r218.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x218#64)
        (ctx ∗ regsOwn r218 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗ OptVersionNegotiationPBOwn block selfPtr dq st.versionNegotiation ∗
          OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
          OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + extraStack) ∗ PqRatchetStatePBOwn block selfPtr dq st ∗ Frame) post := by
  have hcode := env.code_self
  have hsp_bound_pull : StackBelow rb.sp (144 + extraStack) =
      (⌜144 + extraStack ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp (144 + extraStack)) := by
    apply Carbon.Entails.antisymm
    · unfold StackBelow; apply Carbon.pure_sepConj_elim_left; intro h
      exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
    · exact Carbon.pure_sepConj_elim_left fun _ => Entails.rfl
  rw [hsp_bound_pull]
  refine reaches_focus_left (⌜144 + extraStack ≤ rb.sp.toNat⌝) (by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hsp_total => ?_)
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 144) % 16 = 0; omega
  refine reaches_focus_left (PqRatchetStatePBOwn block selfPtr dq st) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [PqRatchetStatePBOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp (144 + extraStack) ∗
    OptVersionNegotiationPBOwn block selfPtr dq st.versionNegotiation ∗ OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
    OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame) ?_
  sym_stack_alloc 144; simp only [Nat.add_sub_cancel_left]
  refine reaches_peek_optVn selfPtr dq st.versionNegotiation (by sep_frame; exact Entails.rfl)
    fun vnWord0 vnRest hvn_w hvn_rep => ?_
  have hrb : rb = { rb with x0 := outVecPtr, x1 := selfPtr } := by cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl
  (conv in regsOwn _ => rw [hrb]); sym_steps to 0x030
  have ha80 : rb.sp - 144#64 + 64#64 + 16#64 = rb.sp - 144#64 + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : rb.sp - 144#64 + 80#64 + 16#64 = rb.sp - 144#64 + 96#64 := by rw [BitVec.add_assoc]; rfl
  have ha112 : rb.sp - 144#64 + 96#64 + 16#64 = rb.sp - 144#64 + 112#64 := by rw [BitVec.add_assoc]; rfl
  have ha128 : rb.sp - 144#64 + 112#64 + 16#64 = rb.sp - 144#64 + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha80, ha96, ha112, ha128]
  have h48_split : ptsToUninit (rb.sp - 144#64) 48 =
      (ptsToUninit (rb.sp - 144#64) 24 ∗ ptsToUninit (rb.sp - 144#64 + 0x18#64) 24) :=
    ptsToUninit_add (addr := rb.sp - 144#64) (m := 24) (n := 24) (by decide)
  rw [h48_split]
  let r_init : MachineRegs :=
    { rb with x0 := outVecPtr, x1 := selfPtr, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
              x29 := rb.sp - 144#64 + 0x30#64, sp := rb.sp - 144#64,
              pstate := Carbon.addPState vnWord0 1#64 }
  have hs_init : SavedRegs144 rb r_init := ⟨rfl, {}⟩
  sym_branch hcmn_vn
  · cases hvn : st.versionNegotiation with
    | none =>
      sym_steps to 0x0fc; refine reaches_unpeek hvn_rep (by sep_frame; exact Entails.rfl) ?_
      rw [hvn]
      exact reaches_perm_head1
        (state_len_chain_0fc_170 (block := block) env selfPtr outVecPtr vnWord0 0x0fc#64 dq st extraStack rb _
          (StateScratchSaved (rb.sp - 144#64) rb ∗ ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗
            OptVersionNegotiationPBOwn block selfPtr dq none ∗ Frame)
          hsp0_al hself_al hself_bnd hextra hfit_st (Or.inl rfl) (savedRegs144_of_sp hs_init) rfl (by rw [hvn]; rfl) rfl rfl rfl
          fun chainWord0 innerWord0 rEnd hch_w hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E =>
            reaches_perm_tail (hk hsp_total vnWord0 chainWord0 innerWord0 rEnd hvn_w hch_w hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E)
              (by rw [hvn]; sep_perm))
        (by dsimp only [StateScratchSaved]; sep_perm)
    | some _ => exfalso; simp [hvn] at hcmn_vn
  · cases hvn : st.versionNegotiation with
    | none => exfalso; simp [hvn] at hcmn_vn
    | some vn =>
      refine reaches_unpeek hvn_rep (by sep_frame; exact Entails.rfl) ?_
      rw [hvn]; dsimp only [OptVersionNegotiationPBOwn]
      have hfit_vn : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length < 2 ^ 62 := by
        have hst := encodeState_eq st; rw [hst, hvn] at hfit_st; dsimp only [encodeOptMessage] at hfit_st
        rw [List.length_append, List.length_append] at hfit_st; omega
      refine reaches_perm_head1
        (vn_raw_len_034 (block := block) env selfPtr outVecPtr vnWord0 dq vn rb _
          (StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
            ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗ OptChainPBOwn block (selfPtr + 0x30#64) dq st.chain ∗
            OptPqRatchetInnerPBOwn block (selfPtr + 0x80#64) dq st.inner ∗ Frame)
          hself_al hfit_vn (savedRegs144_of_sp hs_init) rfl rfl rfl fun r16c hs16c h20_1 h25_1 h27_1 h21_1 => ?_)
        (by dsimp only [StateScratchSaved]; sep_perm)
      let r16c' : MachineRegs :=
        { r16c with sp := rb.sp - 144#64, x20 := selfPtr, x25 := vnWord0, x27 := outVecPtr,
                    x21 := BitVec.ofNat 64 (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length }
      have hr16c : r16c = r16c' := by
        have hsp1 := hs16c.1; cases r16c; dsimp [r16c'] at hsp1 h20_1 h25_1 h27_1 h21_1 ⊢
        subst hsp1 h20_1 h25_1 h27_1 h21_1; rfl
      conv => arg 3; arg 2; arg 1; rw [hr16c]
      dsimp only [r16c']; sym_steps to 0x170
      exact reaches_perm_tail
        (state_len_chain_0fc_170 (block := block) env selfPtr outVecPtr vnWord0 0x170#64 dq st extraStack rb _
          (StateScratchSaved (rb.sp - 144#64) rb ∗ ptsToUninit (rb.sp - 144#64 + 0x18#64) 24 ∗
            VersionNegotiationPBOwn block selfPtr dq vn ∗ Frame)
          hsp0_al hself_al hself_bnd hextra hfit_st (Or.inr rfl) (savedRegs144_of_sp hs16c) rfl (by rw [hvn]; rfl) rfl rfl rfl
          fun chainWord0 innerWord0 rEnd hch_w hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E =>
            reaches_perm_tail (hk hsp_total vnWord0 chainWord0 innerWord0 rEnd hvn_w hch_w hin_w hsE h19E h20E h21E h22E h23E h25E h27E h28E)
              (by rw [hvn]; dsimp only [OptVersionNegotiationPBOwn]; sep_perm))
        (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateEntryLen
