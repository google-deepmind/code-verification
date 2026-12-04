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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# Decode Loop `bytes::merge` Tag Branches `2`, `3`, `4`, `8` (`Protocol.CodecsPksm2f`)

Proves the four `bytes::merge` field branches (tags `2` `baseKey`, `3` `identityKey`,
`4` `message`, and `8` `kyberCiphertext`) of `P028` (`PreKeySignalMessage::try_from`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2f

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Generated.Protocol (
  cst8_off100Atom cst16_off680Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_79Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_120Atom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded PksmCalleeSavedArea PksmProtoFieldsOwn PksmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  add_off_bd pksm_spF_off_bounds PksmProtoFieldsL
  pksmLoopRegs_preserved pksmLoopRegs_after_sym_call
  writeSlice_zero_eq cmn_one_false_of_lt_pow63
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2d (
  PksmTagStep PksmTagPre PksmTagStepInv
  pksm_push_err_at_46c pksm_bytes_call_pure pksm_bytes_merge_post
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  VecTailOwn deserSubBytesMergeVecSpec
  deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30
  reaches_optVecSlot_none reaches_optVecSlot_some
)

attribute [local simp] deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30

/-! ## 1. `bytes::merge` Tag Branches (`2`, `3`, `4`, `8`) -/

theorem pksm_tag2_at_194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 2 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x194#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x1b0
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hpbs_bs := st.hpbs_bs
  have hbs32 := st.hbs32; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : st.L.ops.State → SepProp := fun st' =>
    st.L.ops.OptVecSlot 0 st' (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 2 st' (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 st' (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : List (BitVec 8) → ProtoPreKeySignalMessage := fun v => { pCur with baseKey := some v }
  have hslot24 : (st.spF + 0x140#64).toNat + 24 ≤ 2 ^ 64 :=
    add_off_bd (off := 0x140) (by have := st.hspF; omega)
  have hadd24 : (st.spF + 0x128#64) + 24#64 = st.spF + 0x140#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ s' v, (st.L.ops.OptVecSlot 1 s' (st.spF + 0x140#64) (some v) ∗ RestFields s') ⊢
      PksmProtoFieldsL st.L st.spF s' (pUpd v) := fun s' v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hrest_eq : ∀ s',
      (∀ j : Fin 4, j ≠ 1 → ∀ sl o, st.L.ops.OptVecSlot j s sl o = st.L.ops.OptVecSlot j s' sl o) →
      RestFields s = RestFields s' := fun s' hoth => by
    dsimp only [RestFields]
    rw [hoth 0 (by decide), hoth 2 (by decide), hoth 3 (by decide)]
  have hrest_to_own : ∀ v, (OptVecU8Own m.Block (st.spF + 0x140#64) .full (some v) ∗ RestFields s) ⊢
      PksmProtoFieldsOwn m.Block st.spF (pUpd v) := fun v => by
    dsimp only [PksmProtoFieldsOwn, RestFields, pUpd]
    sep_rw [st.L.optVecSlot_to_own 0 s (st.spF + 0x128#64) pCur.kyberCiphertext]
    sep_rw [st.L.optVecSlot_to_own 2 s (st.spF + 0x158#64) pCur.identityKey]
    sep_rw [st.L.optVecSlot_to_own 3 s (st.spF + 0x170#64) pCur.message]
    sep_frame
  have hbnd_upd : ∀ v, v.length ≤ st.bsLen → PksmFieldsBounded st.bsLen (pUpd v) :=
    fun _ hv_le => ⟨hp_bnd.1, fun _ hb => by cases hb; exact hv_le, hp_bnd.2.2.1, hp_bnd.2.2.2⟩
  have hmf_eq' : (match mergeBytes wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeBytes wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initBs : List (BitVec 8)),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x140#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x1b0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          st.L.ops.VecSlot 1 s (st.spF + 0x140#64) initBs ∗ RestFields s ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initBs hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    have _ := pksm_bytes_call_pure st hx0_1 hx1_1 hx2_1 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ st.L.ops.VecSlot 1 s (st.spF + 0x140#64) initBs ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.bytes_merge_vec_ok 1 wt (st.spF + 0x140#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initBs st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubBytesMergeVecSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_bytes_merge_post st 1 (pl.atomAddr pksmTryFromAtom.id + 0x1b4#64)
        (st.spF + 0x140#64) initBs
        RestFields pUpd r1 rCall wt s rest hpack hrest_eq hrest_to_own hbnd_upd
        hrest_lt hrest_le hmf_eq' hs_call
        (fun valBs nextBs s' hr0 hgo => by
          unfold PksmTagPre
          sym_branch hbr
          · exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame) hgo
          · exfalso; rw [hr0] at hbr; simp at hbr)
        (fun bs8 pa' sa' hr0_nz hbs8 hdec_none hpa128 hsa128 hpa_out hsa_out => by
          sym_branch hbr
          · exfalso; rw [beq_iff_eq] at hbr; exact hr0_nz hbr
          · sym_steps
            rw [hoff.2.1]
            refine reaches_with_regs fun rErr hrErr => ?_
            have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
              pksmLoopRegs_preserved hs_call
                (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_call.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            exact Reaches.mono_pre (by dsimp [ptsToU64]; sep_frame)
              (pksm_push_err_at_46c st rErr rCall.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id)
                (pl.atomAddr cst8_off100Atom.id) 8#64
                pa' sa' (pUpd initBs)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.baseKey with
  | none =>
    refine reaches_optVecSlot_none st.L 1 s (st.spF + 0x140#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 _ ht1 _ => ?_
    rw [show (st.spF + 0x140#64) + 8#64 = st.spF + 0x148#64 by bv_omega,
      show (st.spF + 0x140#64) + 16#64 = st.spF + 0x150#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x140#64) .full vecNoneNicheWord ∗
        ptsTo (st.spF + 0x148#64) .full t1 ∗ ptsTo (st.spF + 0x150#64) .full t2 ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [writeSlice_zero_eq (by simp [leBytes64, ht1])]
    have hz := st.L.vecSlot_zero_init 1 s (st.spF + 0x140#64) hc0 hslot24
    rw [show (st.spF + 0x140#64) + 16#64 = st.spF + 0x150#64 by bv_omega] at hz
    have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
  | some oldBs =>
    refine reaches_optVecSlot_some st.L 1 s (st.spF + 0x140#64) oldBs
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x140#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (st.spF + 0x140#64) cap oldBs ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rPre hrPre => ?_
      have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre
        (by sep_rw [st.L.vecSlot_repack 1 s (st.spF + 0x140#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
    · exfalso; rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

theorem pksm_tag3_at_2a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 3 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x2a4#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x2c0
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hpbs_bs := st.hpbs_bs
  have hbs32 := st.hbs32; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : st.L.ops.State → SepProp := fun st' =>
    st.L.ops.OptVecSlot 0 st' (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 st' (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 3 st' (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : List (BitVec 8) → ProtoPreKeySignalMessage := fun v => { pCur with identityKey := some v }
  have hslot24 : (st.spF + 0x158#64).toNat + 24 ≤ 2 ^ 64 :=
    add_off_bd (off := 0x158) (by have := st.hspF; omega)
  have hadd48 : (st.spF + 0x128#64) + 48#64 = st.spF + 0x158#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ s' v, (st.L.ops.OptVecSlot 2 s' (st.spF + 0x158#64) (some v) ∗ RestFields s') ⊢
      PksmProtoFieldsL st.L st.spF s' (pUpd v) := fun s' v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hrest_eq : ∀ s',
      (∀ j : Fin 4, j ≠ 2 → ∀ sl o, st.L.ops.OptVecSlot j s sl o = st.L.ops.OptVecSlot j s' sl o) →
      RestFields s = RestFields s' := fun s' hoth => by
    dsimp only [RestFields]
    rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide)]
  have hrest_to_own : ∀ v, (OptVecU8Own m.Block (st.spF + 0x158#64) .full (some v) ∗ RestFields s) ⊢
      PksmProtoFieldsOwn m.Block st.spF (pUpd v) := fun v => by
    dsimp only [PksmProtoFieldsOwn, RestFields, pUpd]
    sep_rw [st.L.optVecSlot_to_own 0 s (st.spF + 0x128#64) pCur.kyberCiphertext]
    sep_rw [st.L.optVecSlot_to_own 1 s (st.spF + 0x140#64) pCur.baseKey]
    sep_rw [st.L.optVecSlot_to_own 3 s (st.spF + 0x170#64) pCur.message]
    sep_frame
  have hbnd_upd : ∀ v, v.length ≤ st.bsLen → PksmFieldsBounded st.bsLen (pUpd v) :=
    fun _ hv_le => ⟨hp_bnd.1, hp_bnd.2.1, fun _ hb => by cases hb; exact hv_le, hp_bnd.2.2.2⟩
  have hmf_eq' : (match mergeBytes wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeBytes wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initBs : List (BitVec 8)),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x158#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x2c0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          st.L.ops.VecSlot 2 s (st.spF + 0x158#64) initBs ∗ RestFields s ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initBs hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    have _ := pksm_bytes_call_pure st hx0_1 hx1_1 hx2_1 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ st.L.ops.VecSlot 2 s (st.spF + 0x158#64) initBs ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.bytes_merge_vec_ok 2 wt (st.spF + 0x158#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initBs st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubBytesMergeVecSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_bytes_merge_post st 2 (pl.atomAddr pksmTryFromAtom.id + 0x2c4#64)
        (st.spF + 0x158#64) initBs
        RestFields pUpd r1 rCall wt s rest hpack hrest_eq hrest_to_own hbnd_upd
        hrest_lt hrest_le hmf_eq' hs_call
        (fun valBs nextBs s' hr0 hgo => by
          unfold PksmTagPre
          sym_branch hbr
          · exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame) hgo
          · exfalso; rw [hr0] at hbr; simp at hbr)
        (fun bs8 pa' sa' hr0_nz hbs8 hdec_none hpa128 hsa128 hpa_out hsa_out => by
          sym_branch hbr
          · exfalso; rw [beq_iff_eq] at hbr; exact hr0_nz hbr
          · sym_steps
            rw [hoff.2.1]
            refine reaches_with_regs fun rErr hrErr => ?_
            have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
              pksmLoopRegs_preserved hs_call
                (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_call.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            exact Reaches.mono_pre (by dsimp [ptsToU64]; sep_frame)
              (pksm_push_err_at_46c st rErr rCall.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id)
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_79Atom.id) 12#64
                pa' sa' (pUpd initBs)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.identityKey with
  | none =>
    refine reaches_optVecSlot_none st.L 2 s (st.spF + 0x158#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 _ ht1 _ => ?_
    rw [show (st.spF + 0x158#64) + 8#64 = st.spF + 0x160#64 by bv_omega,
      show (st.spF + 0x158#64) + 16#64 = st.spF + 0x168#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x158#64) .full vecNoneNicheWord ∗
        ptsTo (st.spF + 0x160#64) .full t1 ∗ ptsTo (st.spF + 0x168#64) .full t2 ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [writeSlice_zero_eq (by simp [leBytes64, ht1])]
    have hz := st.L.vecSlot_zero_init 2 s (st.spF + 0x158#64) hc0 hslot24
    rw [show (st.spF + 0x158#64) + 16#64 = st.spF + 0x168#64 by bv_omega] at hz
    have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
  | some oldBs =>
    refine reaches_optVecSlot_some st.L 2 s (st.spF + 0x158#64) oldBs
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x158#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (st.spF + 0x158#64) cap oldBs ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rPre hrPre => ?_
      have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre
        (by sep_rw [st.L.vecSlot_repack 2 s (st.spF + 0x158#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
    · exfalso; rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

theorem pksm_tag4_at_204 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 4 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x204#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x220
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hpbs_bs := st.hpbs_bs
  have hbs32 := st.hbs32; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : st.L.ops.State → SepProp := fun st' =>
    st.L.ops.OptVecSlot 0 st' (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 st' (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 st' (st.spF + 0x158#64) pCur.identityKey ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : List (BitVec 8) → ProtoPreKeySignalMessage := fun v => { pCur with message := some v }
  have hslot24 : (st.spF + 0x170#64).toNat + 24 ≤ 2 ^ 64 :=
    add_off_bd (off := 0x170) (by have := st.hspF; omega)
  have hadd72 : (st.spF + 0x128#64) + 72#64 = st.spF + 0x170#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ s' v, (st.L.ops.OptVecSlot 3 s' (st.spF + 0x170#64) (some v) ∗ RestFields s') ⊢
      PksmProtoFieldsL st.L st.spF s' (pUpd v) := fun s' v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hrest_eq : ∀ s',
      (∀ j : Fin 4, j ≠ 3 → ∀ sl o, st.L.ops.OptVecSlot j s sl o = st.L.ops.OptVecSlot j s' sl o) →
      RestFields s = RestFields s' := fun s' hoth => by
    dsimp only [RestFields]
    rw [hoth 0 (by decide), hoth 1 (by decide), hoth 2 (by decide)]
  have hrest_to_own : ∀ v, (OptVecU8Own m.Block (st.spF + 0x170#64) .full (some v) ∗ RestFields s) ⊢
      PksmProtoFieldsOwn m.Block st.spF (pUpd v) := fun v => by
    dsimp only [PksmProtoFieldsOwn, RestFields, pUpd]
    sep_rw [st.L.optVecSlot_to_own 0 s (st.spF + 0x128#64) pCur.kyberCiphertext]
    sep_rw [st.L.optVecSlot_to_own 1 s (st.spF + 0x140#64) pCur.baseKey]
    sep_rw [st.L.optVecSlot_to_own 2 s (st.spF + 0x158#64) pCur.identityKey]
    sep_frame
  have hbnd_upd : ∀ v, v.length ≤ st.bsLen → PksmFieldsBounded st.bsLen (pUpd v) :=
    fun _ hv_le => ⟨hp_bnd.1, hp_bnd.2.1, hp_bnd.2.2.1, fun _ hb => by cases hb; exact hv_le⟩
  have hmf_eq' : (match mergeBytes wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeBytes wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initBs : List (BitVec 8)),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x170#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x220#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          st.L.ops.VecSlot 3 s (st.spF + 0x170#64) initBs ∗ RestFields s ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initBs hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    have _ := pksm_bytes_call_pure st hx0_1 hx1_1 hx2_1 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ st.L.ops.VecSlot 3 s (st.spF + 0x170#64) initBs ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.bytes_merge_vec_ok 3 wt (st.spF + 0x170#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initBs st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubBytesMergeVecSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_bytes_merge_post st 3 (pl.atomAddr pksmTryFromAtom.id + 0x224#64)
        (st.spF + 0x170#64) initBs
        RestFields pUpd r1 rCall wt s rest hpack hrest_eq hrest_to_own hbnd_upd
        hrest_lt hrest_le hmf_eq' hs_call
        (fun valBs nextBs s' hr0 hgo => by
          unfold PksmTagPre
          sym_branch hbr
          · exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame) hgo
          · exfalso; rw [hr0] at hbr; simp at hbr)
        (fun bs8 pa' sa' hr0_nz hbs8 hdec_none hpa128 hsa128 hpa_out hsa_out => by
          sym_branch hbr
          · exfalso; rw [beq_iff_eq] at hbr; exact hr0_nz hbr
          · sym_steps
            rw [hoff.2.1]
            refine reaches_with_regs fun rErr hrErr => ?_
            have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
              pksmLoopRegs_preserved hs_call
                (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_call.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            exact Reaches.mono_pre (by dsimp [ptsToU64]; sep_frame)
              (pksm_push_err_at_46c st rErr rCall.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id)
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_120Atom.id) 7#64
                pa' sa' (pUpd initBs)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.message with
  | none =>
    refine reaches_optVecSlot_none st.L 3 s (st.spF + 0x170#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 _ ht1 _ => ?_
    rw [show (st.spF + 0x170#64) + 8#64 = st.spF + 0x178#64 by bv_omega,
      show (st.spF + 0x170#64) + 16#64 = st.spF + 0x180#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x170#64) .full vecNoneNicheWord ∗
        ptsTo (st.spF + 0x178#64) .full t1 ∗ ptsTo (st.spF + 0x180#64) .full t2 ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [writeSlice_zero_eq (by simp [leBytes64, ht1])]
    have hz := st.L.vecSlot_zero_init 3 s (st.spF + 0x170#64) hc0 hslot24
    rw [show (st.spF + 0x170#64) + 16#64 = st.spF + 0x180#64 by bv_omega] at hz
    have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
  | some oldBs =>
    refine reaches_optVecSlot_some st.L 3 s (st.spF + 0x170#64) oldBs
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x170#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (st.spF + 0x170#64) cap oldBs ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rPre hrPre => ?_
      have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre
        (by sep_rw [st.L.vecSlot_repack 3 s (st.spF + 0x170#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.1))
    · exfalso; rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

theorem pksm_tag8_at_23c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 8 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x23c#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x258
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hpbs_bs := st.hpbs_bs
  have hbs32 := st.hbs32; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : st.L.ops.State → SepProp := fun st' =>
    st.L.ops.OptVecSlot 1 st' (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 st' (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 st' (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : List (BitVec 8) → ProtoPreKeySignalMessage :=
    fun v => { pCur with kyberCiphertext := some v }
  have hslot24 : (st.spF + 0x128#64).toNat + 24 ≤ 2 ^ 64 :=
    add_off_bd (off := 0x128) (by have := st.hspF; omega)
  have hsub216 : (st.spF + 0x200#64) - 216#64 = st.spF + 0x128#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ s' v, (st.L.ops.OptVecSlot 0 s' (st.spF + 0x128#64) (some v) ∗ RestFields s') ⊢
      PksmProtoFieldsL st.L st.spF s' (pUpd v) := fun s' v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hrest_eq : ∀ s',
      (∀ j : Fin 4, j ≠ 0 → ∀ sl o, st.L.ops.OptVecSlot j s sl o = st.L.ops.OptVecSlot j s' sl o) →
      RestFields s = RestFields s' := fun s' hoth => by
    dsimp only [RestFields]
    rw [hoth 1 (by decide), hoth 2 (by decide), hoth 3 (by decide)]
  have hrest_to_own : ∀ v, (OptVecU8Own m.Block (st.spF + 0x128#64) .full (some v) ∗ RestFields s) ⊢
      PksmProtoFieldsOwn m.Block st.spF (pUpd v) := fun v => by
    dsimp only [PksmProtoFieldsOwn, RestFields, pUpd]
    sep_rw [st.L.optVecSlot_to_own 1 s (st.spF + 0x140#64) pCur.baseKey]
    sep_rw [st.L.optVecSlot_to_own 2 s (st.spF + 0x158#64) pCur.identityKey]
    sep_rw [st.L.optVecSlot_to_own 3 s (st.spF + 0x170#64) pCur.message]
    sep_frame
  have hbnd_upd : ∀ v, v.length ≤ st.bsLen → PksmFieldsBounded st.bsLen (pUpd v) :=
    fun _ hv_le => ⟨fun _ hb => by cases hb; exact hv_le, hp_bnd.2.1, hp_bnd.2.2.1, hp_bnd.2.2.2⟩
  have hmf_eq' : (match mergeBytes wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeBytes wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initBs : List (BitVec 8)),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x128#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x258#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          st.L.ops.VecSlot 0 s (st.spF + 0x128#64) initBs ∗ RestFields s ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initBs hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    have _ := pksm_bytes_call_pure st hx0_1 hx1_1 hx2_1 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ st.L.ops.VecSlot 0 s (st.spF + 0x128#64) initBs ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.bytes_merge_vec_ok 0 wt (st.spF + 0x128#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initBs st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubBytesMergeVecSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_bytes_merge_post st 0 (pl.atomAddr pksmTryFromAtom.id + 0x25c#64)
        (st.spF + 0x128#64) initBs
        RestFields pUpd r1 rCall wt s rest hpack hrest_eq hrest_to_own hbnd_upd
        hrest_lt hrest_le hmf_eq' hs_call
        (fun valBs nextBs s' hr0 hgo => by
          unfold PksmTagPre
          sym_branch hbr
          · exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame) hgo
          · exfalso; rw [hr0] at hbr; simp at hbr)
        (fun bs8 pa' sa' hr0_nz hbs8 hdec_none hpa128 hsa128 hpa_out hsa_out => by
          sym_branch hbr
          · exfalso; rw [beq_iff_eq] at hbr; exact hr0_nz hbr
          · sym_steps
            rw [hoff.2.1]
            refine reaches_with_regs fun rErr hrErr => ?_
            have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
              pksmLoopRegs_preserved hs_call
                (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_call.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            exact Reaches.mono_pre (by dsimp [ptsToU64]; sep_frame)
              (pksm_push_err_at_46c st rErr rCall.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id)
                (pl.atomAddr cst16_off680Atom.id) 16#64
                pa' sa' (pUpd initBs)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.kyberCiphertext with
  | none =>
    refine reaches_optVecSlot_none st.L 0 s (st.spF + 0x128#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 _ ht1 _ => ?_
    rw [show (st.spF + 0x128#64) + 8#64 = st.spF + 0x130#64 by bv_omega,
      show (st.spF + 0x128#64) + 16#64 = st.spF + 0x138#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x128#64) .full vecNoneNicheWord ∗
        ptsTo (st.spF + 0x130#64) .full t1 ∗ ptsTo (st.spF + 0x138#64) .full t2 ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [writeSlice_zero_eq (by simp [leBytes64, ht1])]
    have hz := st.L.vecSlot_zero_init 0 s (st.spF + 0x128#64) hc0 hslot24
    rw [show (st.spF + 0x128#64) + 16#64 = st.spF + 0x138#64 by bv_omega] at hz
    have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]; exact hsub216) (by rw [hrPre]; exact hoff.1))
  | some oldBs =>
    refine reaches_optVecSlot_some st.L 0 s (st.spF + 0x128#64) oldBs
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, x23 := 1#64, x22 := st.spF + 0x128#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x128#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (st.spF + 0x128#64) cap oldBs ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rPre hrPre => ?_
      have hs1 : PksmLoopRegs st.rb0 rPre st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_preserved hs
          (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre
        (by sep_rw [st.L.vecSlot_repack 0 s (st.spF + 0x128#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]; exact hsub216) (by rw [hrPre]; exact hoff.1))
    · exfalso; rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

end LibsignalBinary.Proofs.Protocol.CodecsPksm2f
