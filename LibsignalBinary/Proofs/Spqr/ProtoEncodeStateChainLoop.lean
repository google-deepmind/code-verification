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
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Stage 2 `Chain.links` Loop (`ProtoEncodeStateChainLoop`)

Proves the per-epoch body (`chain_epoch_step_588`), `Chain.links` `Vec<Epoch>` loop
(`chain_links_loop_588`, `+0x588..+0x610`), and `Chain.params` tail (`chain_params_6b0_to_6cc`,
`+0x6b0..+0x6cc`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU32
  Reaches StackBelow regsOwn pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB EpochDirectionPB ChainEpochPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage encodeOptMessage encodeRepeatedMessage)
open LibsignalBinary.Proofs.Spqr.Defs (EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeChainParamsCapSpec_frameX16 prostMsgEncodeChainParamsCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts spqrByteVecCapOwn_close_byte
  encodeKey_3_lenDelim)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_chain_params_ok
  prost_msg_encode_epoch_direction_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv spqrByteVecCapOwn_open_byte
  reaches_unpeek SavedRegs144)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase (add_off_al4
  subs_112_step reaches_focus_left savedRegs144_of_sp savedRegs144_norm
  reaches_perm_tail reaches_perm_head1 optCp_none_pack optCp_some_pack reaches_peek_optEpochDir)

attribute [local simp]
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeChainParamsCapSpec_frameX16 prostMsgEncodeChainParamsCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

theorem add_off_al8 {base : BitVec 64} (off : BitVec 64)
    (hbnd : base.toNat + off.toNat < 2 ^ 64) (hb : base.toNat % 8 = 0)
    (ho : off.toNat % 8 = 0 := by decide) : (base + off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) hbnd]; omega

set_option maxHeartbeats 350000 in
theorem chain_epoch_step_588 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr innerWord0 curPtr remBytes : BitVec 64) (dq : Dfrac)
    (e : ChainEpochPB) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hcur_al : curPtr.toNat % 8 = 0)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hextra : 112 ≤ extraStack) (_hcap62 : cap < 2 ^ 62)
    (hfit : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0) (h19 : r0.x19 = remBytes) (h20 : r0.x20 = selfPtr)
    (h21 : r0.x21 = selfPtr + 0x80#64) (h22 : r0.x22 = curPtr) (h23 : r0.x23.truncate 32 = 0x1a#32)
    (h27 : r0.x27 = outVecPtr) (h28 : r0.x28 = innerWord0)
    (hk : ∀ rE : MachineRegs, SavedRegs144 rb rE →
      rE.x19 = remBytes → rE.x20 = selfPtr → rE.x21 = selfPtr + 0x80#64 →
      rE.x22 = curPtr → rE.x23.truncate 32 = 0x1a#32 → rE.x27 = outVecPtr → rE.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x57c#64)
        (ctx ∗ regsOwn rE ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗
          ChainEpochPBOwn block curPtr dq e ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x588#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        ChainEpochPBOwn block curPtr dq e ∗ Frame) post := by
  have hcode := env.code_self
  have hv5ac := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x5ac)
  have hv5b4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x5b4)
  have hv5d0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x5d0)
  have hv5ec := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x5ec)
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have ha20 : (rb.sp - 144#64 + 0x18#64) + 8#64 = rb.sp - 144#64 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hmsg_eq : encodeMessage ChainEpochPB.encodeRaw 3#32 e =
      [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodeRaw e).length) ++
      (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
        encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv) := by
    unfold encodeMessage ChainEpochPB.encodeRaw; rw [encodeKey_3_lenDelim]
  have hep_fit : ChainEpochPB.encodedLen e < 2 ^ 63 := by
    have hml := encodeMessage_length ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
    dsimp only [ChainEpochPB.encodedLen]; omega
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := remBytes, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := curPtr, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hsp0 := hs0.1; cases r0; dsimp [r0'] at hsp0 h19 h20 h21 h22 h27 h28 ⊢
    subst hsp0 h19 h20 h21 h22 h27 h28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']
  sep_rw [spqrByteVecCapOwn_open_byte curBs hvf (by rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega)]
  rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
  · exfalso; exact bv64_cap_ne_len (by rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega) hvf.2.1 hcap_eq
  · sym_steps; rw [← ha20, ← ha28]
    have hw23 : r0.x23.truncate 8 = 0x1a#8 := by
      have ht : (r0.x23.truncate 32).truncate 8 = 0x1a#8 := by rw [h23]; rfl
      simpa using ht
    rw [hw23]
    sep_rw [spqrByteVecCapOwn_close_byte curBs 0x1a#8 hvf (by rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega)]
    sym_call (env.comp.enc_len_epoch block curPtr dq e)
    have hs1 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs0 hcs
    refine reaches_focus_left (⌜rb_ret.x0 = BitVec.ofNat 64 (ChainEpochPB.encodedLen e)⌝)
      (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hx0_ep => ?_)
    conv in regsOwn _ => rw [hx0_ep]
    sym_steps
    have hfit_ev : curBs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))).length ≤ cap := by
      dsimp only [ChainEpochPB.encodedLen]; rw [hmsg_eq] at hfit
      simp only [List.length_append, List.length_singleton] at hfit; omega
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
    have hs2 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs1 hcs
    let bsHdr := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
    refine reaches_focus_left (ChainEpochPBOwn block curPtr dq e) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [ChainEpochPBOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hep_bnd => ?_
    have hpack_ep : (OptEpochDirectionPBOwn block curPtr dq e.send ∗
        OptEpochDirectionPBOwn block (curPtr + 0x38#64) dq e.recv) ⊢ ChainEpochPBOwn block curPtr dq e :=
      pure_sepConj_intro_left hep_bnd Entails.rfl
    have _ := add_off_al8 0x38#64 (by change curPtr.toNat + 56 < _; omega) hcur_al
    suffices h5d4 : ∀ (bsS : List (BitVec 8)) (rS : MachineRegs),
        bsS = bsHdr ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send →
        SavedRegs144 rb rS → rS.x19 = remBytes → rS.x20 = selfPtr →
        rS.x21 = selfPtr + 0x80#64 → rS.x22 = curPtr → rS.x23.truncate 32 = 0x1a#32 →
        rS.x27 = outVecPtr → rS.x28 = innerWord0 →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x5d4#64)
          (ctx ∗ regsOwn rS ∗ StackBelow (rb.sp - 144#64) extraStack ∗
            SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bsS ∗
            OptEpochDirectionPBOwn block curPtr dq e.send ∗
            OptEpochDirectionPBOwn block (curPtr + 0x38#64) dq e.recv ∗ Frame) post by
      refine reaches_peek_optEpochDir curPtr dq e.send (by sep_frame; exact Entails.rfl) fun wS restS hwS hrepS => ?_
      sym_steps to 0x5c0; sym_branch hcmnS
      · cases hs_opt : e.send with
        | none =>
          refine reaches_unpeek hrepS (by sep_frame; exact Entails.rfl) ?_
          exact reaches_perm_head1 (h5d4 bsHdr _ (by simp [hs_opt, encodeOptMessage])
            (savedRegs144_of_sp hs2) rfl rfl rfl rfl h23 rfl rfl) (by dsimp only [bsHdr]; (try rw [hs_opt]); sep_perm)
        | some _ => exfalso; simp [hs_opt] at hcmnS
      · cases hs_opt : e.send with
        | none => exfalso; simp [hs_opt] at hcmnS
        | some edS =>
          refine reaches_unpeek hrepS (by sep_frame; exact Entails.rfl) ?_
          have hoptS : OptEpochDirectionPBOwn block curPtr dq (some edS) =
              EpochDirectionPBOwn block curPtr dq edS := rfl
          (try rw [hs_opt]); rw [hoptS]; sym_steps
          have hfitS : bsHdr.length + (encodeMessage EpochDirectionPB.encodeRaw 1#32 edS).length ≤ cap := by
            dsimp only [bsHdr, ChainEpochPB.encodedLen]; rw [hmsg_eq, hs_opt] at hfit
            dsimp only [encodeOptMessage] at hfit; simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
          sym_call (prost_msg_encode_epoch_direction_ok block 1#32 curPtr (rb.sp - 144#64 + 0x18#64) bufPtr dq edS cap bsHdr
            env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
          rw [← hoptS]
          exact reaches_perm_tail
            (h5d4 (bsHdr ++ encodeMessage EpochDirectionPB.encodeRaw 1#32 edS) _
              (by simp [hs_opt, encodeOptMessage]) (savedRegs144_norm hs2 hcs) rfl rfl rfl rfl h23 rfl rfl)
            (by dsimp only [bsHdr]; (try rw [hs_opt]); sep_perm)
    intro bsS rS hbsS hsS h19S h20S h21S h22S h23S h27S h28S
    let rS' : MachineRegs :=
      { rS with sp := rb.sp - 144#64, x19 := remBytes, x20 := selfPtr, x21 := selfPtr + 0x80#64,
                x22 := curPtr, x27 := outVecPtr, x28 := innerWord0 }
    have hrS : rS = rS' := by
      have hspS := hsS.1; cases rS; dsimp [rS'] at hspS h19S h20S h21S h22S h27S h28S ⊢
      subst hspS h19S h20S h21S h22S h27S h28S; rfl
    conv => arg 3; arg 2; arg 1; rw [hrS]
    dsimp only [rS']
    refine reaches_peek_optEpochDir (curPtr + 0x38#64) dq e.recv (by sep_frame; exact Entails.rfl) fun wR restR hwR hrepR => ?_
    sym_steps to 0x5e0; sym_branch hcmnR
    · cases hr_opt : e.recv with
      | none =>
        refine reaches_unpeek hrepR (by sep_frame; exact Entails.rfl) ?_
        have htot : bsS = curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
          rw [hbsS, hmsg_eq, hr_opt]; dsimp [bsHdr, ChainEpochPB.encodedLen, encodeOptMessage]; simp [List.append_assoc]
        rw [htot]; sep_rw [hpack_ep]
        exact reaches_perm_head1 (hk _ (savedRegs144_of_sp hsS) rfl rfl rfl rfl h23S rfl rfl) (by sep_perm)
      | some _ => exfalso; simp [hr_opt] at hcmnR
    · cases hr_opt : e.recv with
      | none => exfalso; simp [hr_opt] at hcmnR
      | some edR =>
        refine reaches_unpeek hrepR (by sep_frame; exact Entails.rfl) ?_
        have hoptR' : EpochDirectionPBOwn block (curPtr + 0x38#64) dq edR =
            OptEpochDirectionPBOwn block (curPtr + 0x38#64) dq e.recv := by rw [hr_opt]; rfl
        rw [← hoptR']; sym_steps
        have hfitR : bsS.length + (encodeMessage EpochDirectionPB.encodeRaw 2#32 edR).length ≤ cap := by
          rw [hbsS]; rw [hmsg_eq, hr_opt] at hfit
          dsimp only [bsHdr, ChainEpochPB.encodedLen, encodeOptMessage] at hfit ⊢
          simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
        sym_call (prost_msg_encode_epoch_direction_ok block 2#32 (curPtr + 0x38#64) (rb.sp - 144#64 + 0x18#64) bufPtr dq edR cap bsS
          env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
        have hs4 : SavedRegs144 rb { rS with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hsS hcs
        sym_steps to 0x57c
        have htot : bsS ++ encodeMessage EpochDirectionPB.encodeRaw 2#32 edR =
            curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
          rw [hbsS, hmsg_eq, hr_opt]; dsimp [bsHdr, ChainEpochPB.encodedLen, encodeOptMessage]; simp [List.append_assoc]
        rw [htot, hoptR']; sep_rw [hpack_ep]
        exact reaches_perm_head1 (hk _ (savedRegs144_of_sp hs4) rfl rfl rfl rfl h23S rfl rfl) (by sep_perm)

private theorem chain_loop_cont_57c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr curPtr innerWord0 : BitVec 64) (k : Nat) (extraStack : Nat)
    (rb rE : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hk_pos : 1 ≤ k) (hmul_lt : (k + 1) * 112 < 2 ^ 63)
    (hsE : SavedRegs144 rb rE)
    (h19E : rE.x19 = BitVec.ofNat 64 ((k + 1) * 112))
    (h20E : rE.x20 = selfPtr) (h21E : rE.x21 = selfPtr + 0x80#64)
    (h22E : rE.x22 = curPtr) (h23E : rE.x23.truncate 32 = 0x1a#32)
    (h27E : rE.x27 = outVecPtr) (h28E : rE.x28 = innerWord0)
    (hcont : ∀ rNext : MachineRegs, SavedRegs144 rb rNext →
      rNext.x19 = BitVec.ofNat 64 (k * 112) →
      rNext.x20 = selfPtr → rNext.x21 = selfPtr + 0x80#64 →
      rNext.x22 = curPtr + 0x70#64 → rNext.x23.truncate 32 = 0x1a#32 →
      rNext.x27 = outVecPtr → rNext.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x588#64)
        (ctx ∗ regsOwn rNext ∗ StackBelow (rb.sp - 144#64) extraStack ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x57c#64)
      (ctx ∗ regsOwn rE ∗ StackBelow (rb.sp - 144#64) extraStack ∗ Rest) post := by
  have hcode := env.code_self
  have hsub := subs_112_step (k := k) hmul_lt
  have hspE := hsE.1
  conv => arg 3; arg 2; arg 1; rw [show rE =
    { rE with sp := rb.sp - 144#64, x19 := BitVec.ofNat 64 ((k + 1) * 112),
              x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := curPtr,
              x27 := outVecPtr, x28 := innerWord0 } by
    cases rE; dsimp at hspE h19E h20E h21E h22E h27E h28E ⊢
    subst hspE h19E h20E h21E h22E h27E h28E; rfl]
  sym_steps; sym_branch hdone
  · exfalso
    have hnat := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)] at hnat
    change (k + 1) * 112 = 112 at hnat; omega
  · exact hcont _ (savedRegs144_of_sp hsE) hsub rfl rfl rfl h23E rfl rfl

set_option maxHeartbeats 350000 in
theorem chain_links_loop_588 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr innerWord0 : BitVec 64) (dq : Dfrac) (cap extraStack rem : Nat)
    {rb : MachineRegs}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hextra : 112 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    {post : BitVec 64 → SepProp}
    (e : ChainEpochPB) (es : List ChainEpochPB) :
    ∀ (curPtr : BitVec 64) (curBs : List (BitVec 8)) (r0 : MachineRegs) (Frame : SepProp),
      curPtr.toNat % 8 = 0 →
      curPtr.toNat + (e :: es).length * 112 ≤ 2 ^ 64 →
      ((e :: es).length * 112 < 2 ^ 63) →
      (curBs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: es)).length + rem ≤ cap) →
      SavedRegs144 rb r0 → r0.x19 = BitVec.ofNat 64 ((e :: es).length * 112) →
      r0.x20 = selfPtr → r0.x21 = selfPtr + 0x80#64 → r0.x22 = curPtr → r0.x23.truncate 32 = 0x1a#32 →
      r0.x27 = outVecPtr → r0.x28 = innerWord0 →
      (∀ rOut : MachineRegs, SavedRegs144 rb rOut →
        rOut.x20 = selfPtr → rOut.x21 = selfPtr + 0x80#64 → rOut.x27 = outVecPtr → rOut.x28 = innerWord0 →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x610#64)
          (ctx ∗ regsOwn rOut ∗ StackBelow (rb.sp - 144#64) extraStack ∗
            SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
              (curBs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: es)) ∗
            ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ Frame) post) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x588#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
          ChainEpochPBSliceOwn block curPtr dq (e :: es) ∗ Frame) post := by
  induction es generalizing e with
  | nil =>
    intro curPtr curBs r0 Frame hcur_al _hcur_bnd _hmul_lt hfit hs0 h19 h20 h21 h22 h23 h27 h28 hk
    have hcode := env.code_self
    dsimp only [ChainEpochPBSliceOwn]; rw [Carbon.sepConj_assoc]
    have hrep1 : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 [e] =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e := List.append_nil _
    refine chain_epoch_step_588 env selfPtr outVecPtr bufPtr innerWord0 curPtr 112#64 dq e cap extraStack rem curBs
      rb r0 (emp ∗ Frame) hsp0_al hsp0_bnd hcur_al hvf hextra hcap62 (by rw [hrep1] at hfit; exact hfit)
      hs0 (by simpa using h19) h20 h21 h22 h23 h27 h28
      fun rE hsE h19E h20E h21E h22E _h23E h27E h28E => ?_
    let rE' : MachineRegs :=
      { rE with sp := rb.sp - 144#64, x19 := 112#64, x20 := selfPtr, x21 := selfPtr + 0x80#64,
                x22 := curPtr, x27 := outVecPtr, x28 := innerWord0 }
    have hrE : rE = rE' := by
      have hspE := hsE.1; cases rE; dsimp [rE'] at hspE h19E h20E h21E h22E h27E h28E ⊢
      subst hspE h19E h20E h21E h22E h27E h28E; rfl
    conv => arg 3; arg 2; arg 1; rw [hrE]
    dsimp only [rE']; sym_steps to 0x610
    dsimp only [ChainEpochPBSliceOwn] at hk; rw [← hrep1]
    exact reaches_perm_tail (hk _ (savedRegs144_of_sp hsE) rfl rfl rfl rfl) (by sep_perm)
  | cons e2 es' ih =>
    intro curPtr curBs r0 Frame hcur_al hcur_bnd hmul_lt hfit hs0 h19 h20 h21 h22 h23 h27 h28 hk
    have hrep_c : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: e2 :: es') =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e ++
          encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: es') := rfl
    have hmul_k1 : ((e2 :: es').length + 1) * 112 < 2 ^ 63 := hmul_lt
    have hpos2 : 2 * 112 ≤ (e :: e2 :: es').length * 112 :=
      Nat.mul_le_mul_right 112 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
    have hcur_lt64 : curPtr.toNat + (0x70#64 : BitVec 64).toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le
        (by change curPtr.toNat + 112 < curPtr.toNat + 2 * 112; omega)
        (Nat.le_trans (Nat.add_le_add_left hpos2 _) hcur_bnd)
    have hnext_nat : (curPtr + 0x70#64).toNat = curPtr.toNat + 112 := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) hcur_lt64]; rfl
    have hnext_al : (curPtr + 0x70#64).toNat % 8 = 0 := by
      rw [hnext_nat]; exact Nat.dvd_iff_mod_eq_zero.mp
        (Nat.dvd_add (Nat.dvd_iff_mod_eq_zero.mpr hcur_al) ⟨14, rfl⟩)
    have hcur_bnd' : (curPtr + 0x70#64).toNat + (e2 :: es').length * 112 ≤ 2 ^ 64 := by
      rw [hnext_nat]
      have hstep : curPtr.toNat + 112 + (e2 :: es').length * 112 =
          curPtr.toNat + (e :: e2 :: es').length * 112 := by
        change curPtr.toNat + 112 + (e2 :: es').length * 112 =
          curPtr.toNat + ((e2 :: es').length + 1) * 112
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm ((e2 :: es').length * 112), Nat.add_assoc]
      rw [hstep]; exact hcur_bnd
    have hmul_lt' : (e2 :: es').length * 112 < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 112 (Nat.le_succ _)) hmul_k1
    have hfit_step : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length +
        ((encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: es')).length + rem) ≤ cap := by
      simpa only [hrep_c, List.length_append, Nat.add_assoc] using hfit
    have hfit' : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length +
        (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: es')).length + rem ≤ cap := by
      simpa only [List.length_append, Nat.add_assoc] using hfit_step
    dsimp only [ChainEpochPBSliceOwn]; rw [Carbon.sepConj_assoc]
    refine chain_epoch_step_588 env selfPtr outVecPtr bufPtr innerWord0 curPtr
      (BitVec.ofNat 64 (((e2 :: es').length + 1) * 112)) dq e cap extraStack
      ((encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: es')).length + rem) curBs
      rb r0 (ChainEpochPBSliceOwn block (curPtr + 0x70#64) dq (e2 :: es') ∗ Frame)
      hsp0_al hsp0_bnd hcur_al hvf hextra hcap62 hfit_step
      hs0 h19 h20 h21 h22 h23 h27 h28 fun rE hsE h19E h20E h21E h22E h23E h27E h28E => ?_
    refine chain_loop_cont_57c env selfPtr outVecPtr curPtr innerWord0 (e2 :: es').length extraStack
      rb rE _ (by simp) hmul_k1 hsE h19E h20E h21E h22E h23E h27E h28E
      fun rNext hsN h19N h20N h21N h22N h23N h27N h28N => ?_
    refine reaches_perm_tail
      (ih e2 (curPtr + 0x70#64) (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) rNext
        (ChainEpochPBOwn block curPtr dq e ∗ Frame) hnext_al hcur_bnd' hmul_lt' hfit'
        hsN h19N h20N h21N h22N h23N h27N h28N
        fun rOut hsO h20O h21O h27O h28O => ?_) (by sep_perm)
    rw [List.append_assoc, ← hrep_c]
    exact reaches_perm_tail (hk rOut hsO h20O h21O h27O h28O) (by dsimp only [ChainEpochPBSliceOwn]; sep_perm)

theorem chain_params_6b0_to_6cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr bufPtr innerWord0 : BitVec 64) (dq : Dfrac)
    (optCp : Option ChainParamsPB) (cap extraStack : Nat) (bs2 : List (BitVec 8))
    (rb r2 : MachineRegs) (Tail : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack)
    (hfit : bs2.length + (encodeOptMessage ChainParamsPB.encodeRaw 6#32 optCp).length ≤ cap)
    (hs2 : SavedRegs144 rb r2) (h20 : r2.x20 = selfPtr) (h21 : r2.x21 = selfPtr + 0x80#64)
    (h27 : r2.x27 = outVecPtr) (h28 : r2.x28 = innerWord0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (bs2 ++ encodeOptMessage ChainParamsPB.encodeRaw 6#32 optCp) ∗
          OptChainParamsPBOwn (selfPtr + 0x70#64) dq optCp ∗ Tail) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6b0#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptChainParamsPBOwn (selfPtr + 0x70#64) dq optCp ∗ Tail) post := by
  have hcode := env.code_self; have hv6c8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x6c8)
  have _ := add_off_al4 0x70#64 (by change selfPtr.toNat + 112 < _; omega) hself_al
  have _ := add_off_al4 0x74#64 (by change selfPtr.toNat + 116 < _; omega) hself_al
  have _ := add_off_al4 0x78#64 (by change selfPtr.toNat + 120 < _; omega) hself_al
  let r2' : MachineRegs :=
    { r2 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
  have hr2 : r2 = r2' := by
    have hsp := hs2.1; cases r2; dsimp [r2'] at hsp h20 h21 h27 h28 ⊢; subst hsp h20 h21 h27 h28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr2]
  cases optCp with
  | none =>
    refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x70#64) dq none) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptChainParamsPBOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun t => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun htp => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn r2' ∗ StackBelow (rb.sp - 144#64) extraStack ∗
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
      ptsToU32 (selfPtr + 0x70#64) dq 0#32 ∗ ptsTo ((selfPtr + 0x70#64) + 4#64) dq t ∗ Tail) ?_
    dsimp only [r2']; sym_steps to 0x6cc; sep_rw [optCp_none_pack (selfPtr + 0x70#64) dq t htp]
    dsimp only [encodeOptMessage] at hk; rw [List.append_nil] at hk
    exact reaches_perm_head1 (hk _ (savedRegs144_of_sp hs2) rfl rfl rfl rfl) (by sep_perm)
  | some cp =>
    dsimp only [encodeOptMessage] at hfit hk
    refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x70#64) dq (some cp)) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptChainParamsPBOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hcp_bnd => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn r2' ∗ StackBelow (rb.sp - 144#64) extraStack ∗
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
      ptsToU32 (selfPtr + 0x70#64) dq 1#32 ∗ ptsToU32 ((selfPtr + 0x70#64) + 4#64) dq cp.maxJump ∗
      ptsToU32 ((selfPtr + 0x70#64) + 8#64) dq cp.maxOooKeys ∗ Tail) ?_
    dsimp only [r2']
    have ha74 : (selfPtr + 0x70#64) + 4#64 = selfPtr + 0x74#64 := by rw [BitVec.add_assoc]; rfl
    have ha78 : (selfPtr + 0x70#64) + 8#64 = selfPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha74, ha78]; sym_steps
    sym_call (prost_msg_encode_chain_params_ok 6#32 cp (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 env.hpl env.hctx)
    sep_rw [optCp_some_pack selfPtr 0x70#64 0x74#64 0x78#64 dq cp ha74 ha78 hcp_bnd]
    exact reaches_perm_head1 (hk _ (savedRegs144_norm hs2 hcs) rfl rfl rfl rfl) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainLoop
