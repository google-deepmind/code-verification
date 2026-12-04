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
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-!
# `PreviousSessionStates::next` Key Validation (`P063`, `Protocol.SessionRecord4b`)

Proves wire-key validation and `P029` `SessionStructure::merge_field` dispatch
(`p063_key_validate_at_104`) plus `forget_sret24_at_0` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac MachineRegs CalleeSavedPreserved
  SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU64 ptsToUninit
  CodeAtomLoaded ptsToUninit_add
  sepConj_assoc sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP decodeSubmessageLoop mergeSessionStructureField decodeSessionStructureAt
  ssMergeFieldPhys ssMergeFieldSlots submessageLoopPhys submessageLoopSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ssMaxVecLen mergeSessionStructureField_some_drop
  drop_chain cursor_chain_ptr
  ProstDecodeErrLeOwn prostDecodeErrLe_peek_nz
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack reaches_forget_any
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  reaches_forget_cursor ptsTo_split_at_drop
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionStatesNextAtom ProtocolSessionRecordCodecs
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevNextSubStack
  P063SavedRegs p063SavedRegs_upd p063SavedRegs_call
  P063SavedArea P063Post p063_sp_facts
  p063_err_drop_at_1dc p063_err_word_at_1d0
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom)

attribute [local irreducible] chainMergeSubStack

private theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
private theorem ubfm_self_and :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
attribute [local simp] ubfm_self ubfm_self_and

/-! ## 1. Key Validation & Field Dispatch (`+0x104..+0x134`) -/

private theorem p063_upd (r' : MachineRegs) {rb0 r : MachineRegs}
    (hs : P063SavedRegs rb0 r)
    (hsp : r'.sp = rb0.sp - 752#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 752#64) + 688#64 := by rfl)
    (hx19 : r'.x19 = rb0.x0 := by rfl)
    (hx23 : r'.x23 = r.x23 := by rfl) (hx24 : r'.x24 = r.x24 := by rfl)
    (hx25 : r'.x25 = r.x25 := by rfl) (hx26 : r'.x26 = r.x26 := by rfl)
    (hx27 : r'.x27 = r.x27 := by rfl)
    (hsimd : r.simd = r'.simd := by rfl) :
    P063SavedRegs rb0 r' :=
  p063SavedRegs_upd r' hs hsp hx29 (hx19.trans hs.2.2.1.symm) hx23 hx24 hx25 hx26 hx27 hsimd

private theorem reaches_peek_errLe_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (block : BitVec 64 → Nat → SepProp) (k : Nat) (p : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hex : P ⊢ ProstDecodeErrLeOwn block k p ∗ F)
    (hk : p ≠ 0#64 → Reaches onExit pc (ProstDecodeErrLeOwn block k p ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hex (Entails.trans (sepConj_mono_left F (prostDecodeErrLe_peek_nz block k p))
      (Entails.of_eq (sepConj_assoc _ _ _)))) ?_
  exact Reaches.pure_left hk

set_option maxHeartbeats 400000 in
/-- `+0x104..+0x134`: validates wire key `r.x0 = key` and dispatches `P029`
`SessionStructure::merge_field` at `depth = 100`. -/
theorem p063_key_validate_at_104 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (rb0 : MachineRegs) (fuel : Nat)
    (iterPtr curPtr rawBuf key : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw cur bs1 : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (sd : ProtoSessionData) (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat)
    (hout344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hraw_cap : raw.length ≤ PROTO_LEN_CAP)
    (hmax_sd : ssMaxVecLen sd + cur.length ≤ PROTO_LEN_CAP)
    (hbs1_le_cur : bs1.length ≤ cur.length)
    (hbs1_le : bs1.length ≤ raw.length) (hbs1_drop : bs1 = raw.drop (raw.length - bs1.length))
    (hcur_pos : 0 < cur.length) (hdv : decodeVarint cur = some (key, bs1))
    (hpa_in : submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0
        (fuel + 1) sd cur ≤ paCur)
    (hsa_in : submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0
        (fuel + 1) sd cur ≤ saCur)
    (hpa_out : physOut ≤ paCur - submessageLoopPhys (mergeSessionStructureField 100)
        (ssMergeFieldPhys 100) 0 (fuel + 1) sd cur)
    (hsa_out : slotsOut ≤ saCur - submessageLoopSlots (mergeSessionStructureField 100)
        (ssMergeFieldSlots 100) 0 (fuel + 1) sd cur)
    (hres_eq : (decodeSubmessageLoop (mergeSessionStructureField 100) 0 (fuel + 1) sd cur).map Prod.fst =
        decodeSessionStructureAt 100 raw)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P063SavedRegs rb0 r) (hx0 : r.x0 = key)
    (hk_step : ∀ (rNext : MachineRegs) (sd' : ProtoSessionData) (bs2 : List (BitVec 8))
        (tag : Nat) (wt : WireType) (paNext saNext : Nat),
      decodeKey cur = some ((tag, wt), bs1) →
      mergeSessionStructureField 100 sd tag wt bs1 = some (sd', bs2) →
      bs2.length ≤ raw.length → bs2 = raw.drop (raw.length - bs2.length) →
      P063SavedRegs rb0 rNext →
      paCur - ssMergeFieldPhys 100 sd tag wt bs1 ≤ paNext →
      saCur - ssMergeFieldSlots 100 sd tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x09c#64)
        (ctx ∗ regsOwn rNext ∗
          P063SavedArea m rb0 iterPtr curPtr (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))
            dqSlice rest eCap rawBuf raw.length ∗
          ptsToUninit (rb0.sp - 752#64) 320 ∗
          SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd' ∗
          ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
            (rawBuf + BitVec.ofNat 64 (raw.length - bs2.length)) bs2 ∗
          ptsToUninit rb0.x0 344 ∗
          ptsTo rawBuf dqSlice raw ∗
          m.Heap paNext saNext)
        (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut)) :
    let endPtr := curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length)
    Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x104#64)
      (ctx ∗ regsOwn r ∗ P063SavedArea m rb0 iterPtr curPtr endPtr dqSlice rest eCap rawBuf raw.length ∗
        ptsToUninit (rb0.sp - 752#64) 320 ∗
        SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd ∗
        ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
          (rawBuf + BitVec.ofNat 64 (raw.length - bs1.length)) bs1 ∗
        ptsToUninit rb0.x0 344 ∗
        ptsTo rawBuf dqSlice raw ∗
        m.Heap paCur saCur)
      (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
  intro endPtr
  obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
  have hnle : ¬ cur.length ≤ 0 := by omega
  have hraw_lt64 := proto_cap_lt64 hraw_cap
  have hv12c := hpl.no_veneers prevSessionStatesNextAtom.id 0x12c
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := key, x19 := rb0.x0, x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx19_r hx0; subst hsp_r hx29_r hx19_r hx0; rfl
  rw [hr_eq]; dsimp only [P063SavedArea]
  sym_steps; sym_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
      hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
    have hu320 : ptsToUninit (rb0.sp - 752#64) 320 =
        (ptsToUninit (rb0.sp - 752#64) 8 ∗
         ptsToUninit (rb0.sp - 752#64 + 8#64) 8 ∗
         ptsToUninit (rb0.sp - 752#64 + 16#64) 304) := by
      rw [ptsToUninit_add (addr := rb0.sp - 752#64) (m := 16) (n := 304) (by omega),
          ptsToUninit_add (addr := rb0.sp - 752#64) (m := 8) (n := 8) (by omega), sepConj_assoc]
    rw [hu320]
    sym_steps to 0x1d0; sym_bind_regs rErr
    refine reaches_forget_cursor (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64) _ bs1
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (rb0.sp - 752#64 + 8#64) (leBytes64 key) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by dsimp only [P063SavedArea]; rw [hu320]; sep_frame)
      (p063_err_word_at_1d0 (r := rErr) m rb0 4 iterPtr curPtr rawBuf
        (speTagBaseWord + BitVec.ofNat 64 4) dqSlice eCap raw rest sd paCur saCur physOut slotsOut
        hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm (by decide) rfl
        hpa_in hsa_in hpa_out hsa_out h169_nz hpl hcode halloc hfmt hrt hm codecs.mergeExt
        (p063_upd rErr hs) rfl)
  · have hhi32' : (key >>> 32 != 0#64) = false := by
      clear *- hhi32; simp at hhi32; rw [hhi32]; rfl
    sym_steps; sym_branch hge6
    · have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32' (by simpa using hge6)
      simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
        hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
      have hu320 : ptsToUninit (rb0.sp - 752#64) 320 =
          (ptsToUninit (rb0.sp - 752#64) 8 ∗
           ptsToUninit (rb0.sp - 752#64 + 8#64) 8 ∗
           ptsToUninit (rb0.sp - 752#64 + 16#64) 304) := by
        rw [ptsToUninit_add (addr := rb0.sp - 752#64) (m := 16) (n := 304) (by omega),
            ptsToUninit_add (addr := rb0.sp - 752#64) (m := 8) (n := 8) (by omega), sepConj_assoc]
      rw [hu320]
      sym_steps to 0x1d0; sym_bind_regs rErr
      refine reaches_forget_cursor (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64) _ bs1
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_any (rb0.sp - 752#64 + 8#64) (leBytes64 (key &&& 0x7#64)) 8
        (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by dsimp only [P063SavedArea]; rw [hu320]; sep_frame)
        (p063_err_word_at_1d0 (r := rErr) m rb0 3 iterPtr curPtr rawBuf
          (speTagBaseWord + BitVec.ofNat 64 3) dqSlice eCap raw rest sd paCur saCur physOut slotsOut
          hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm (by decide) rfl
          hpa_in hsa_in hpa_out hsa_out h169_nz hpl hcode halloc hfmt hrt hm codecs.mergeExt
          (p063_upd rErr hs) rfl)
    · have hlt6 : key &&& 0x7#64 < 6#64 := by clear *- hge6; simp at hge6; exact hge6
      sym_steps; sym_branch htag0
      · have htag0' : (key.truncate 32 >>> 3 == 0#32) = true := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        have hdk_n := decodeKey_none_of_tag0 hdv hhi32' hlt6 htag0'
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
          hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
        sym_steps to 0x1d0; sym_bind_regs rErr
        refine reaches_forget_cursor (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64) _ bs1
          (by sep_frame; exact Entails.rfl) ?_
        refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_frame)
          (p063_err_word_at_1d0 (r := rErr) m rb0 5 iterPtr curPtr rawBuf
            (speTagBaseWord + BitVec.ofNat 64 5) dqSlice eCap raw rest sd paCur saCur physOut slotsOut
            hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm (by decide) rfl
            hpa_in hsa_in hpa_out hsa_out h169_nz hpl hcode halloc hfmt hrt hm codecs.mergeExt
            (p063_upd rErr hs) rfl)
      · have htag_nz : (key.truncate 32 >>> 3 == 0#32) = false := by
          clear *- htag0; simp at htag0 ⊢; bv_omega
        obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv hhi32' hlt6 htag_nz
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
          hdk_s] at hpa_in hsa_in hpa_out hsa_out hres_eq
        have hsplit := ptsTo_split_at_drop (dq := dqSlice)
          (by omega : rawBuf.toNat + raw.length ≤ 2 ^ 64) hbs1_le hbs1_drop
        rw [hsplit]
        sym_steps to 0x12c
        simp only [ubfm_self, ↓reduceIte,
          show ((rb0.sp - 752#64) + 688#64) - 8#64 = rb0.sp - 752#64 + 680#64 by bv_omega]
        have hst_mf : 512 + chainMergeSubStack 100 m ≤ prevNextSubStack m := Nat.le_refl _
        have hpa_mf : ssMergeFieldPhys 100 sd (key.toNat / 8) wt bs1 ≤ paCur := by
          cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
          | none => simp only [hmf0] at hpa_in; omega
          | some p => rcases p with ⟨_, _⟩; simp only [hmf0] at hpa_in; omega
        have hsa_mf : ssMergeFieldSlots 100 sd (key.toNat / 8) wt bs1 ≤ saCur := by
          cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
          | none => simp only [hmf0] at hsa_in; omega
          | some p => rcases p with ⟨_, _⟩; simp only [hmf0] at hsa_in; omega
        have htag_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 (key.truncate 32) >>> 3) =
            BitVec.ofNat 32 (key.toNat / 8) := by
          clear *- htag_eq; simp [← htag_eq]; bv_omega
        have hwt_trunc : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [hwt_eq]; simp
        simp only [htag_trunc]
        sym_call (codecs.merge_field_ok 100 (key.toNat / 8) wt
          (rb0.sp - 752#64 + 336#64) (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
          (rawBuf + BitVec.ofNat 64 (raw.length - bs1.length)) dqSlice sd bs1 paCur saCur)
        have hs_mf := p063SavedRegs_call hs ‹CalleeSavedPreserved _ _›
        cases hmf : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
        | some p =>
          rcases p with ⟨sd', bs2⟩; dsimp only
          sym_open_inv as ⟨paNext, saNext, hx0_0, hpaN, hsaN⟩
          obtain ⟨⟨kDrop, hkDrop_le, hbs2_drop1⟩, _⟩ := mergeSessionStructureField_some_drop hmf
          have hbs2_le1 : bs2.length ≤ bs1.length := by rw [hbs2_drop1]; simp
          have hbs2_drop1' : bs2 = bs1.drop (bs1.length - bs2.length) := by
            rw [hbs2_drop1]; simp [Nat.sub_sub_self hkDrop_le]
          obtain ⟨hbs2_le, hbs2_drop⟩ := drop_chain hbs1_le hbs1_drop hbs2_le1 hbs2_drop1'
          rw [hx0_0,
              show raw.length - bs1.length + (bs1.length - bs2.length) = raw.length - bs2.length by omega]
          sym_steps to 0x09c
          sym_bind_regs rNext
          refine Reaches.mono_pre
            (by dsimp only [P063SavedArea]; sep_rw [Entails.of_eq hsplit.symm]; sep_frame)
            (hk_step rNext sd' bs2 (key.toNat / 8) wt paNext saNext hdk_s hmf hbs2_le hbs2_drop
              (p063_upd rNext hs_mf) hpaN hsaN)
        | none =>
          dsimp only
          simp only [hmf, Option.map_none] at hres_eq
          sym_open_inv as ⟨sdErr, paErr, saErr, hpaE, hsaE⟩
          refine reaches_peek_errLe_nz m.Block 3 rb_ret.x0 (by sep_frame; exact Entails.rfl)
            fun herr_nz => ?_
          sym_branch hcbz_err
          · exact absurd (beq_iff_eq.mp hcbz_err) herr_nz
          · sym_steps to 0x1dc; sym_bind_regs rErr
            refine Reaches.mono_pre
              (by dsimp only [P063SavedArea]; sep_rw [Entails.of_eq hsplit.symm]; sep_frame)
              (p063_err_drop_at_1dc (r := rErr) m rb0 iterPtr curPtr rawBuf rb_ret.x0 dqSlice
                eCap raw rest sdErr paErr saErr physOut slotsOut
                hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm
                (by omega) (by omega) h169_nz hpl hcode halloc hfmt hrt hm
                (p063_upd rErr hs_mf) rfl)

theorem forget_sret24_at_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (sp0 w0 w1 : BitVec 64) (b2 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (_hsp0 : sp0.toNat + 752 ≤ 2 ^ 64) (hb2 : b2.length = 8)
    (hex : P ⊢ ptsToU64 sp0 .full w0 ∗ ptsToU64 (sp0 + 8#64) .full w1 ∗
      ptsTo (sp0 + 16#64) .full b2 ∗ ptsToUninit (sp0 + 24#64) 296 ∗ F)
    (hk : Reaches onExit pc (ptsToUninit sp0 320 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hex ?_
  change Reaches onExit pc (ptsTo sp0 .full (leBytes64 w0) ∗
    ptsTo (sp0 + 8#64) .full (leBytes64 w1) ∗
    ptsTo (sp0 + 16#64) .full b2 ∗ ptsToUninit (sp0 + 24#64) 296 ∗ F) post
  refine reaches_forget_any sp0 (leBytes64 w0) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 8#64) (leBytes64 w1) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 16#64) b2 8 hb2 (by sep_frame; exact Entails.rfl) ?_
  have hu320 : (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗
      ptsToUninit (sp0 + 16#64) 8 ∗ ptsToUninit (sp0 + 24#64) 296) =
      ptsToUninit sp0 320 := by
    rw [ptsToUninit_add (addr := sp0) (m := 24) (n := 296) (by omega),
        ptsToUninit_add (addr := sp0) (m := 8) (n := 16) (by omega),
        ptsToUninit_add (addr := sp0 + 8#64) (m := 8) (n := 8) (by bv_omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hu320]; sep_frame) hk

end LibsignalBinary.Proofs.Protocol.SessionRecord4b
