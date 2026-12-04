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
# Decode Loop `int32::merge` Tag Branches `1`, `5`, `6`, `7` (`Protocol.CodecsPksm2e`)

Proves the four `int32::merge` field branches (tags `1` `preKeyId`, `5` `registrationId`,
`6` `signedPreKeyId`, and `7` `kyberPreKeyId`) of `P028` (`PreKeySignalMessage::try_from`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2e

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (WireType mergeUint32)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Generated.Protocol (
  cst16_off670Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_99Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_121Atom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (PksmCalleeSavedArea PksmLoopRegs)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  add_off_bd pksm_spF_off_bounds PksmProtoFieldsL
  pksmLoopRegs_preserved pksmLoopRegs_after_sym_call
  writeSlice_zero_eq optU32_of_d8_one
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2d (
  PksmTagStep PksmTagPre PksmTagStepInv
  pksm_push_err_at_46c reaches_optU32_none reaches_optU32_some
  pksm_int32_call_pure pksm_int32_merge_post
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  deserSubInt32MergeSpec deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
)

attribute [local simp] deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30

/-! ## 1. `int32::merge` Tags (`1`, `5`, `6`, `7`) -/

theorem pksm_tag1_at_264 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 1 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x264#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x278
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : SepProp :=
    st.L.ops.OptVecSlot 0 s (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 s (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 s (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 s (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : BitVec 32 → ProtoPreKeySignalMessage := fun v => { pCur with preKeyId := some v }
  have hslot8 : (st.spF + 0x190#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x190) (by have := st.hspF; omega)
  have hval4 : (st.spF + 0x194#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0x194) (by have := st.hspF; omega)
  have hslot_add4 : (st.spF + 0x190#64) + 4#64 = st.spF + 0x194#64 := by bv_omega
  have hadd108 : (st.spF + 0x128#64) + 108#64 = st.spF + 0x194#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ v, (OptU32WordAt (st.spF + 0x190#64) .full (some v) ∗ RestFields) ⊢
      PksmProtoFieldsL st.L st.spF s (pUpd v) := fun v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hmf_eq' : (match mergeUint32 wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeUint32 wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initVal : BitVec 32),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x194#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x278#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          ptsToU32 (st.spF + 0x190#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x194#64) .full initVal ∗
          RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    obtain ⟨_, _, _, _, _, _, _, hpbs32, _, _⟩ :=
      pksm_int32_call_pure st hx0_1 hx1_1 hx2_1 hval4 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ ptsToU32 (st.spF + 0x194#64) .full initVal ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        ptsToU32 (st.spF + 0x190#64) .full 1#32 ∗ RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.int32_merge_ok wt (st.spF + 0x194#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initVal st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubInt32MergeSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_int32_merge_post st (pl.atomAddr pksmTryFromAtom.id + 0x27c#64)
        (st.spF + 0x190#64) (st.spF + 0x194#64) initVal
        RestFields pUpd r1 rCall wt s rest hslot8 hslot_add4 hpack (fun _ => hp_bnd)
        hrest_lt hmf_eq' hs_inv hs_call
        (fun v nextBs hr0 hgo => by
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
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_97Atom.id) 10#64
                pa' sa' (pUpd initVal)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx22_r hx29_r hsp_r; subst hx22_r hx29_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.preKeyId with
  | none =>
    refine reaches_optU32_none (st.spF + 0x190#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun pad4 _ hp4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x190#64) .full 0#32 ∗ ptsTo ((st.spF + 0x190#64) + 4#64) .full pad4 ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hp4]),
      optU32_of_d8_one, hslot_add4]
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 0#32 hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))
  | some oldVal =>
    refine reaches_optU32_some (st.spF + 0x190#64) oldVal
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl) fun _ => ?_
    rw [hslot_add4]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x190#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x194#64) .full oldVal ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 oldVal hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))

theorem pksm_tag5_at_284 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 5 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x284#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x298
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : SepProp :=
    st.L.ops.OptVecSlot 0 s (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 s (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 s (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 s (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : BitVec 32 → ProtoPreKeySignalMessage := fun v => { pCur with registrationId := some v }
  have hslot8 : (st.spF + 0x188#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x188) (by have := st.hspF; omega)
  have hval4 : (st.spF + 0x18c#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0x18c) (by have := st.hspF; omega)
  have hslot_add4 : (st.spF + 0x188#64) + 4#64 = st.spF + 0x18c#64 := by bv_omega
  have hadd100 : (st.spF + 0x128#64) + 100#64 = st.spF + 0x18c#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ v, (OptU32WordAt (st.spF + 0x188#64) .full (some v) ∗ RestFields) ⊢
      PksmProtoFieldsL st.L st.spF s (pUpd v) := fun v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hmf_eq' : (match mergeUint32 wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeUint32 wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initVal : BitVec 32),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x18c#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x298#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          ptsToU32 (st.spF + 0x188#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x18c#64) .full initVal ∗
          RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    obtain ⟨_, _, _, _, _, _, _, hpbs32, _, _⟩ :=
      pksm_int32_call_pure st hx0_1 hx1_1 hx2_1 hval4 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ ptsToU32 (st.spF + 0x18c#64) .full initVal ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        ptsToU32 (st.spF + 0x188#64) .full 1#32 ∗ RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.int32_merge_ok wt (st.spF + 0x18c#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initVal st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubInt32MergeSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_int32_merge_post st (pl.atomAddr pksmTryFromAtom.id + 0x29c#64)
        (st.spF + 0x188#64) (st.spF + 0x18c#64) initVal
        RestFields pUpd r1 rCall wt s rest hslot8 hslot_add4 hpack (fun _ => hp_bnd)
        hrest_lt hmf_eq' hs_inv hs_call
        (fun v nextBs hr0 hgo => by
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
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_121Atom.id) 15#64
                pa' sa' (pUpd initVal)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx22_r hx29_r hsp_r; subst hx22_r hx29_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.registrationId with
  | none =>
    refine reaches_optU32_none (st.spF + 0x188#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun pad4 _ hp4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x188#64) .full 0#32 ∗ ptsTo ((st.spF + 0x188#64) + 4#64) .full pad4 ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hp4]),
      optU32_of_d8_one, hslot_add4]
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 0#32 hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))
  | some oldVal =>
    refine reaches_optU32_some (st.spF + 0x188#64) oldVal
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl) fun _ => ?_
    rw [hslot_add4]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x188#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x18c#64) .full oldVal ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 oldVal hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))

theorem pksm_tag6_at_1d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 6 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x1d4#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x1e8
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : SepProp :=
    st.L.ops.OptVecSlot 0 s (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 s (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 s (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 s (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x1a0#64) .full pCur.kyberPreKeyId
  let pUpd : BitVec 32 → ProtoPreKeySignalMessage := fun v => { pCur with signedPreKeyId := some v }
  have hslot8 : (st.spF + 0x198#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x198) (by have := st.hspF; omega)
  have hval4 : (st.spF + 0x19c#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0x19c) (by have := st.hspF; omega)
  have hslot_add4 : (st.spF + 0x198#64) + 4#64 = st.spF + 0x19c#64 := by bv_omega
  have hadd116 : (st.spF + 0x128#64) + 116#64 = st.spF + 0x19c#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ v, (OptU32WordAt (st.spF + 0x198#64) .full (some v) ∗ RestFields) ⊢
      PksmProtoFieldsL st.L st.spF s (pUpd v) := fun v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hmf_eq' : (match mergeUint32 wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeUint32 wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initVal : BitVec 32),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x19c#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x1e8#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          ptsToU32 (st.spF + 0x198#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x19c#64) .full initVal ∗
          RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    obtain ⟨_, _, _, _, _, _, _, hpbs32, _, _⟩ :=
      pksm_int32_call_pure st hx0_1 hx1_1 hx2_1 hval4 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ ptsToU32 (st.spF + 0x19c#64) .full initVal ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        ptsToU32 (st.spF + 0x198#64) .full 1#32 ∗ RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.int32_merge_ok wt (st.spF + 0x19c#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initVal st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubInt32MergeSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_int32_merge_post st (pl.atomAddr pksmTryFromAtom.id + 0x1ec#64)
        (st.spF + 0x198#64) (st.spF + 0x19c#64) initVal
        RestFields pUpd r1 rCall wt s rest hslot8 hslot_add4 hpack (fun _ => hp_bnd)
        hrest_lt hmf_eq' hs_inv hs_call
        (fun v nextBs hr0 hgo => by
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
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_99Atom.id) 17#64
                pa' sa' (pUpd initVal)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx22_r hx29_r hsp_r; subst hx22_r hx29_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.signedPreKeyId with
  | none =>
    refine reaches_optU32_none (st.spF + 0x198#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun pad4 _ hp4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x198#64) .full 0#32 ∗ ptsTo ((st.spF + 0x198#64) + 4#64) .full pad4 ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hp4]),
      optU32_of_d8_one, hslot_add4]
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 0#32 hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))
  | some oldVal =>
    refine reaches_optU32_some (st.spF + 0x198#64) oldVal
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl) fun _ => ?_
    rw [hslot_add4]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x198#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x19c#64) .full oldVal ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 oldVal hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))

theorem pksm_tag7_at_2cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hinv : PksmTagStepInv st r 7 wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x2cc#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv := st.hpl.no_veneers pksmTryFromAtom.id 0x0e0
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al; have hslice_bd := st.hslice_bd
  have hoff := pksm_spF_off_bounds st.hspF
  let RestFields : SepProp :=
    st.L.ops.OptVecSlot 0 s (st.spF + 0x128#64) pCur.kyberCiphertext ∗
    st.L.ops.OptVecSlot 1 s (st.spF + 0x140#64) pCur.baseKey ∗
    st.L.ops.OptVecSlot 2 s (st.spF + 0x158#64) pCur.identityKey ∗
    st.L.ops.OptVecSlot 3 s (st.spF + 0x170#64) pCur.message ∗
    OptU32WordAt (st.spF + 0x188#64) .full pCur.registrationId ∗
    OptU32WordAt (st.spF + 0x190#64) .full pCur.preKeyId ∗
    OptU32WordAt (st.spF + 0x198#64) .full pCur.signedPreKeyId
  let pUpd : BitVec 32 → ProtoPreKeySignalMessage := fun v => { pCur with kyberPreKeyId := some v }
  have hslot8 : (st.spF + 0x1a0#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x1a0) (by have := st.hspF; omega)
  have hval4 : (st.spF + 0x1a4#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0x1a4) (by have := st.hspF; omega)
  have hslot_add4 : (st.spF + 0x1a0#64) + 4#64 = st.spF + 0x1a4#64 := by bv_omega
  have hadd124 : (st.spF + 0x128#64) + 124#64 = st.spF + 0x1a4#64 := by bv_omega
  have h1b0_8 : (st.spF + 0x1b0#64).toNat + 8 ≤ 2 ^ 64 := by have := hoff.2.2.2.2.2.2.1; omega
  have hpack : ∀ v, (OptU32WordAt (st.spF + 0x1a0#64) .full (some v) ∗ RestFields) ⊢
      PksmProtoFieldsL st.L st.spF s (pUpd v) := fun v => by
    dsimp [PksmProtoFieldsL, RestFields, pUpd]; sep_frame
  have hmf_eq' : (match mergeUint32 wt rest with
      | none => none
      | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs := by
    unfold mergeProtoField at hmf_eq; dsimp only [pUpd] at hmf_eq ⊢
    cases hm : mergeUint32 wt rest with
    | none => simp [hm] at hmf_eq; exact hmf_eq
    | some pair => rcases pair with ⟨v, nb⟩; simp [hm] at hmf_eq; exact hmf_eq
  have h_at_bl : ∀ (r1 : MachineRegs) (initVal : BitVec 32),
      PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = st.spF + 0x1a4#64 → r1.x2 = st.spF + 0x1a8#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0e0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow st.spF st.subStack ∗
          ptsToU32 (st.spF + 0x1a0#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x1a4#64) .full initVal ∗
          RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
          ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
            (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame)
        st.finalPost := by
    intro r1 initVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    obtain ⟨_, _, _, _, _, _, _, hpbs32, _, _⟩ :=
      pksm_int32_call_pure st hx0_1 hx1_1 hx2_1 hval4 hrest_lt hrest_le hrest_drop hs_inv
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗ ptsToU32 (st.spF + 0x1a4#64) .full initVal ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗
        ptsToU32 (st.spF + 0x1a0#64) .full 1#32 ∗ RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
        ptsToUninit st.spF 280 ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (st.L.int32_merge_ok wt (st.spF + 0x1a4#64) (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice initVal st.protoBs rest st.curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    have hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre
      (by dsimp only [deserSubInt32MergeSpec]; rw [hrCall]; dsimp only; sep_frame)
      (pksm_int32_merge_post st (pl.atomAddr pksmTryFromAtom.id + 0x0e4#64)
        (st.spF + 0x1a0#64) (st.spF + 0x1a4#64) initVal
        RestFields pUpd r1 rCall wt s rest hslot8 hslot_add4 hpack (fun _ => hp_bnd)
        hrest_lt hmf_eq' hs_inv hs_call
        (fun v nextBs hr0 hgo => by
          unfold PksmTagPre
          sym_branch hbr
          · exfalso; rw [hr0] at hbr; simp at hbr
          · exact Reaches.mono_pre (by unfold PksmTagPre; sep_frame) hgo)
        (fun bs8 pa' sa' hr0_nz hbs8 hdec_none hpa128 hsa128 hpa_out hsa_out => by
          sym_branch hbr
          · sym_steps
            rw [hoff.2.1]
            refine reaches_with_regs fun rErr hrErr => ?_
            have hs_err : PksmLoopRegs st.rb0 rErr st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
              pksmLoopRegs_preserved hs_call
                (by rw [hrErr]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_call.2.2.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            exact Reaches.mono_pre (by dsimp [ptsToU64]; sep_frame)
              (pksm_push_err_at_46c st rErr rCall.x0
                (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_119Atom.id)
                (pl.atomAddr cst16_off670Atom.id) 16#64
                pa' sa' (pUpd initVal)
                hdec_none hpa128 hsa128 hpa_out hsa_out hs_err
                (by rw [hrErr]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
          · exfalso; by_cases h0 : rCall.x0 = 0#64
            · exact hr0_nz h0
            · simp [h0] at hbr))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx22_r hx29_r hsp_r; subst hx22_r hx29_r hsp_r; rfl
  unfold PksmTagPre
  cases hopt : pCur.kyberPreKeyId with
  | none =>
    refine reaches_optU32_none (st.spF + 0x1a0#64)
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl)
      fun pad4 _ hp4 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x1a0#64) .full 0#32 ∗ ptsTo ((st.spF + 0x1a0#64) + 4#64) .full pad4 ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hp4]),
      optU32_of_d8_one, hslot_add4]
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 0#32 hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))
  | some oldVal =>
    refine reaches_optU32_some (st.spF + 0x1a0#64) oldVal
      (by dsimp [PksmProtoFieldsL]; rw [hopt]; sep_frame; exact Entails.rfl) fun _ => ?_
    rw [hslot_add4]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x22 := st.spF + 0x128#64, x29 := st.spF + 0x200#64, sp := st.spF } ∗
        StackBelow st.spF st.subStack ∗
        ptsToU32 (st.spF + 0x1a0#64) .full 1#32 ∗ ptsToU32 (st.spF + 0x1a4#64) .full oldVal ∗
        RestFields ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        dsimp only [RestFields]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun r1 hr1 => ?_
    have hs1 : PksmLoopRegs st.rb0 r1 st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
      pksmLoopRegs_preserved hs
        (by rw [hr1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl r1 oldVal hs1 (by rw [hr1]; exact hx0)
        (by rw [hr1]) (by rw [hr1]; exact hoff.1))

end LibsignalBinary.Proofs.Protocol.CodecsPksm2e
