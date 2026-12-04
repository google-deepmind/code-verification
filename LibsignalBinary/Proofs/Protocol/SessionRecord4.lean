/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord4b

/-!
# `PreviousSessionStates::next` Loop & Top-Level Contract (`P063`, `Protocol.SessionRecord4`)

Proves the varint/field decode loop (`p063_loop_at_09c`) and the top-level `0-sorry`
contract `previous_session_states_next_atom_ok` (`P063`, `145` instructions) over
`SessionMerge1a.decodeSessionStructureAt 100` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded
  ptsTo_nil ptsToUninit_add
  pure_sepConj_intro_left
  sepConj_assoc sepConj_emp emp_sepConj
  pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
  ProtocolMergedRoCtx ro_alias_cst16_off4e0
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reaches_pure_4th)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData
  decodeSubmessageLoop mergeSessionStructureField decodeSessionStructureAt
  varintErrPhys varintErrSlots ssMergeFieldPhys ssMergeFieldSlots
  submessageLoopPhys submessageLoopSlots decodeKey_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ssMaxVecLen mergeSessionStructureField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack reaches_materialize_any uninit_split ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  proto_cap_lt64 reaches_forget_sliceRef
  sub_decode_varint_slice_ok sub_decode_varint_slow_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (slice_varint_cursor_advance)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  signExtend64_lsb63_eq
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ptsTo_pair64_split decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionStatesNextAtom prevSessionDecodePhys prevSessionDecodeSlots
  ProtocolSessionRecordCodecs
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  PrevIterNextOutOwn
  prevNextPhys prevNextSlots PrevNextBounded
  prevNextSubStack prevNextStackNeed prevNextSubStack_bounds
  previousSessionStatesNextSpec
  cst16_off4e0_extract cst16_off4e0_le128 pack_empty_session_structure
  P063SavedRegs p063SavedRegs_upd p063SavedRegs_call
  P063SavedArea P063Post p063_sp_facts
  p063_err_drop_at_1dc p063_eof_at_170
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4b (
  p063_key_validate_at_104 forget_sret24_at_0
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
)

attribute [local irreducible] chainMergeSubStack

private theorem ubfm_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
private theorem ubfm_self_and :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM && decide True) = true := rfl
attribute [local simp] ubfm_self ubfm_self_and

/-! ## 1. Varint / Field Loop (`+0x09c..+0x14c`) & Top-Level `P063` Contract -/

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

set_option maxHeartbeats 400000 in
private theorem p063_loop_at_09c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (rb0 : MachineRegs)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat)
    (hout344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hraw_cap : raw.length ≤ PROTO_LEN_CAP)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ∀ (fuel : Nat) (r : MachineRegs) (sd : ProtoSessionData) (cur : List (BitVec 8))
      (paCur saCur : Nat),
      cur.length < fuel →
      cur.length ≤ raw.length →
      cur = raw.drop (raw.length - cur.length) →
      ssMaxVecLen sd + cur.length ≤ PROTO_LEN_CAP →
      submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ≤ paCur →
      submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ≤ saCur →
      physOut ≤ paCur - submessageLoopPhys (mergeSessionStructureField 100)
        (ssMergeFieldPhys 100) 0 fuel sd cur →
      slotsOut ≤ saCur - submessageLoopSlots (mergeSessionStructureField 100)
        (ssMergeFieldSlots 100) 0 fuel sd cur →
      (decodeSubmessageLoop (mergeSessionStructureField 100) 0 fuel sd cur).map Prod.fst =
        decodeSessionStructureAt 100 raw →
      P063SavedRegs rb0 r →
      Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x09c#64)
        (ctx ∗ regsOwn r ∗
          P063SavedArea m rb0 iterPtr curPtr
            (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))
            dqSlice rest eCap rawBuf raw.length ∗
          ptsToUninit (rb0.sp - 752#64) 320 ∗
          SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd ∗
          ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
            (rawBuf + BitVec.ofNat 64 (raw.length - cur.length)) cur ∗
          ptsToUninit rb0.x0 344 ∗
          ptsTo rawBuf dqSlice raw ∗
          m.Heap paCur saCur)
        (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut)
  | 0, _, _, cur, _, _, hlt, _, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, r, sd, cur, paCur, saCur, hlt, hcur_le, hdrop, hmax_sd,
      hpa_in, hsa_in, hpa_out, hsa_out, hres_eq, hs => by
    obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
    have hst := prevNextSubStack_bounds m
    have hst_sl := hst.1; have hst_slow := hst.2.2.1
    have hv0d8 := hpl.no_veneers prevSessionStatesNextAtom.id 0x0d8
    have hv13c := hpl.no_veneers prevSessionStatesNextAtom.id 0x13c
    have hraw_lt64 := proto_cap_lt64 hraw_cap
    have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hraw_lt64
    have hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64 := by omega
    sym_open_inv [ProstBufCursorOwn] as ⟨hbp8, hsl16, hcur_bd⟩
    have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
    have hr_eq : r = { r with
        x19 := rb0.x0, x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
      cases r; dsimp only at hsp_r hx29_r hx19_r; subst hsp_r hx29_r hx19_r; rfl
    rw [hr_eq]
    rcases cur with _ | ⟨b0, tail⟩
    · simp only [List.length_nil, decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots,
        Nat.le_refl, ↓reduceIte, Option.map_some, Nat.sub_zero] at hpa_out hsa_out hres_eq ⊢
      dsimp only [P063SavedArea]
      sym_steps to 0x170
      sym_bind_regs rEof
      refine reaches_forget_sliceRef (rb0.sp - 752#64 + 320#64) _ 0
        (by unfold SliceRefOwn; sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_frame)
        (p063_eof_at_170 (r := rEof) m rb0 iterPtr curPtr rawBuf dqSlice eCap raw rest sd
          paCur saCur physOut slotsOut hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm
          hpa_out hsa_out hpl hcode hrt (p063_upd rEof hs))
    · have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
      have hpa_ve : varintErrPhys ≤ paCur := by
        simp only [submessageLoopPhys, hnle, ↓reduceIte] at hpa_in
        cases hd : decodeKey (b0 :: tail) with
        | none => simp only [hd] at hpa_in; omega
        | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hpa_in; omega
      have hsa_ve : varintErrSlots ≤ saCur := by
        simp only [submessageLoopSlots, hnle, ↓reduceIte] at hsa_in
        cases hd : decodeKey (b0 :: tail) with
        | none => simp only [hd] at hsa_in; omega
        | some p => rcases p with ⟨⟨_, _⟩, _⟩; simp only [hd] at hsa_in; omega
      have hstep_ih : ∀ (rNext : MachineRegs) (sd' : ProtoSessionData) (bs1 bs2 : List (BitVec 8))
          (tag : Nat) (wt : WireType) (paNext saNext : Nat),
          decodeKey (b0 :: tail) = some ((tag, wt), bs1) →
          mergeSessionStructureField 100 sd tag wt bs1 = some (sd', bs2) →
          bs2.length ≤ raw.length → bs2 = raw.drop (raw.length - bs2.length) →
          P063SavedRegs rb0 rNext →
          paCur - ssMergeFieldPhys 100 sd tag wt bs1 ≤ paNext →
          saCur - ssMergeFieldSlots 100 sd tag wt bs1 ≤ saNext →
          Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x09c#64)
            (ctx ∗ regsOwn rNext ∗
              P063SavedArea m rb0 iterPtr curPtr
                (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))
                dqSlice rest eCap rawBuf raw.length ∗
              ptsToUninit (rb0.sp - 752#64) 320 ∗
              SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd' ∗
              ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
                (rawBuf + BitVec.ofNat 64 (raw.length - bs2.length)) bs2 ∗
              ptsToUninit rb0.x0 344 ∗
              ptsTo rawBuf dqSlice raw ∗
              m.Heap paNext saNext)
            (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
        intro rNext sd' bs1 bs2 tag wt paNext saNext hdk hmf hbs2_le hbs2_drop hsN hpaN hsaN
        obtain ⟨k1, hk1_pos, hk1_le, hbs1_drop1, _, _⟩ := decodeKey_some_drop hdk
        have hbs1_lt : bs1.length < (b0 :: tail).length := by rw [hbs1_drop1]; simp; omega
        obtain ⟨⟨_, _, hbs2_drop2⟩, hmax_sd'⟩ := mergeSessionStructureField_some_drop hmf
        have hbs2_le1 : bs2.length ≤ bs1.length := by rw [hbs2_drop2]; simp
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
          hdk, hmf] at hpa_in hsa_in hpa_out hsa_out hres_eq
        exact p063_loop_at_09c m codecs rb0 iterPtr curPtr rawBuf dqSlice eCap raw rest
          physOut slotsOut hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hraw_cap h169_nz
          hpl hcode halloc hfmt hrt hm fuel rNext sd' bs2 paNext saNext
          (by omega) hbs2_le hbs2_drop (by omega)
          (by omega) (by omega) (by omega) (by omega) hres_eq hsN
      have hcons_bs := ptsTo_sub_cons_u8 (dq := dqSlice) hraw_cap hraw_bd hcur_le hdrop
      dsimp only at hcons_bs; rw [hcons_bs]; dsimp only [P063SavedArea]
      sym_steps to 0x0a4; sym_branch hcbz_ne
      · exfalso
        exact absurd ((ofNat64_eq_zero_iff hcur_lt64).mp (by simpa using hcbz_ne)) (by simp)
      · sym_steps to 0x0b0; sym_branch htbnz63
        · sep_rw [Entails.of_eq hcons_bs.symm]
          have hne_cur : b0 :: tail ≠ [] := List.cons_ne_nil _ _
          have hslice_path : ∀ (rS : MachineRegs), P063SavedRegs rb0 rS →
              rS.x1 = rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length) →
              rS.x2 = BitVec.ofNat 64 (b0 :: tail).length →
              rS.x20 = rb0.sp - 752#64 + 320#64 →
              (11 ≤ (b0 :: tail).length ∨ ((b0 :: tail).getLast hne_cur).getLsbD 7 = false) →
              Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x0d4#64)
                (ctx ∗ regsOwn rS ∗
                  P063SavedArea m rb0 iterPtr curPtr
                    (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))
                    dqSlice rest eCap rawBuf raw.length ∗
                  ptsToUninit (rb0.sp - 752#64) 320 ∗
                  SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd ∗
                  ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
                  ptsToU64 (rb0.sp - 752#64 + 320#64) .full
                    (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length)) ∗
                  ptsToU64 ((rb0.sp - 752#64 + 320#64) + 8#64) .full
                    (BitVec.ofNat 64 (b0 :: tail).length) ∗
                  ptsToUninit rb0.x0 344 ∗
                  ptsTo rawBuf dqSlice raw ∗
                  m.Heap paCur saCur)
                (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
            intro rS hsS hx1S hx2S hx20S hcond
            have hspS := hsS.1; have hx29S := hsS.2.1; have hx19S := hsS.2.2.1
            have hrS_eq : rS = { rS with
                x1 := rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length),
                x2 := BitVec.ofNat 64 (b0 :: tail).length,
                x19 := rb0.x0, x20 := rb0.sp - 752#64 + 320#64,
                x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
              cases rS; dsimp only at hspS hx29S hx19S hx1S hx2S hx20S
              subst hspS hx29S hx19S hx1S hx2S hx20S; rfl
            rw [hrS_eq]; dsimp only [P063SavedArea]
            rw [ptsToUninit_add (addr := rb0.sp - 752#64) (m := 24) (n := 296) (by omega)]
            sym_steps to 0x0d8
            have hsret24 : (rb0.sp - 752#64).toNat + 24 ≤ 2 ^ 64 := by omega
            have hcond' : 10 ≤ tail.length ∨ ((b0 :: tail).getLast hne_cur).getLsbD 7 = false :=
              hcond.imp (fun h => by simp at h; omega) id
            have hex : ∃ (hne' : b0 :: tail ≠ []),
                10 ≤ tail.length ∨ ((b0 :: tail).getLast hne').getLsbD 7 = false := ⟨hne_cur, hcond'⟩
            sym_call (sub_decode_varint_slice_ok codecs.mergeExt.prost (rb0.sp - 752#64) rawBuf
              dqSlice raw (b0 :: tail) paCur saCur)
            have hs_sl := p063SavedRegs_call hsS ‹CalleeSavedPreserved _ _›
            cases hdv : decodeVarint (b0 :: tail) with
            | some p =>
              rcases p with ⟨key, bs1⟩; dsimp only
              obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
                slice_varint_cursor_advance_u64 hraw_cap hbp8 hsl16 hraw_bd hcur_le hdrop hdv
              obtain ⟨_, hbs1_lt_cur, _, _⟩ := slice_varint_cursor_advance
                hraw_cap hbp8 hsl16 hraw_bd hcur_le hdrop hdv
              sym_steps; sym_branch hblo
              · exact absurd (by simpa using hblo) hnlt
              · sym_steps to 0x104; sym_bind_regs rVal
                have h16 : ptsToU64 (rb0.sp - 752#64 + 16#64) .full
                    (BitVec.ofNat 64 (tail.length + 1 - bs1.length)) =
                    ptsTo (rb0.sp - 752#64 + 16#64) .full
                      (leBytes64 (BitVec.ofNat 64 (tail.length + 1 - bs1.length))) := rfl
                refine forget_sret24_at_0 (rb0.sp - 752#64) 0#64 key
                  (leBytes64 (BitVec.ofNat 64 (tail.length + 1 - bs1.length)))
                  hf752 (by simp [leBytes64]) (by rw [h16]; sep_frame; exact Entails.rfl) ?_
                refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_rw [hcur_adv]; sep_frame)
                  (p063_key_validate_at_104 (r := rVal) m codecs rb0 fuel iterPtr curPtr rawBuf key
                    dqSlice eCap raw (b0 :: tail) bs1 rest sd paCur saCur physOut slotsOut
                    hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hraw_cap hmax_sd
                    (Nat.le_of_lt hbs1_lt_cur) hbs1_le hbs1_drop (by simp) hdv
                    hpa_in hsa_in hpa_out hsa_out hres_eq h169_nz hpl hcode halloc hfmt hrt hm
                    (p063_upd rVal hs_sl) rfl
                    (fun rN sd' bs2 tag wt paN saN hdk hmf =>
                      hstep_ih rN sd' bs1 bs2 tag wt paN saN hdk hmf))
            | none =>
              dsimp only
              sym_open_inv as ⟨boxPtr, pad8, hpad8, _⟩
              have hdk_n := decodeKey_none_of_varint_none hdv
              simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots,
                hnle, ↓reduceIte, hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
              unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
              sym_steps to 0x1dc; sym_bind_regs rErr
              refine reaches_forget_sliceRef (rb0.sp - 752#64 + 320#64) _ (b0 :: tail).length
                (by unfold SliceRefOwn; simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
              refine forget_sret24_at_0 (rb0.sp - 752#64) 1#64 boxPtr pad8
                hf752 hpad8 (by sep_frame; exact Entails.rfl) ?_
              sep_rw [prostDecodeErrLe_of_err0 m.Block 3 boxPtr]
              refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_frame)
                (p063_err_drop_at_1dc (r := rErr) m rb0 iterPtr curPtr rawBuf boxPtr dqSlice
                  eCap raw rest sd (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
                  physOut slotsOut hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm
                  (by omega) (by omega) h169_nz hpl hcode halloc hfmt hrt hm
                  (p063_upd rErr hs_sl) rfl)
          sym_steps; sym_branch hbhi10
          · have h11 : 11 ≤ (b0 :: tail).length := by
              have hlt10 : 10#64 < BitVec.ofNat 64 (tail.length + 1) := by simpa using hbhi10
              rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hcur_lt64)] at hlt10
              simp; omega
            sym_bind_regs rS
            refine Reaches.mono_pre
              (by dsimp only [P063SavedArea]; simp only [List.length_cons]; sep_frame)
              (hslice_path rS (p063_upd rS hs)
                (by dsimp only [rS]; simp only [List.length_cons])
                (by dsimp only [rS]; simp only [List.length_cons]) rfl (Or.inl h11))
          · have hlast_bs := ptsTo_sub_last_u8 (dq := dqSlice) hne_cur hraw_cap hraw_bd hcur_le hdrop
            dsimp only at hlast_bs; simp only [List.length_cons] at hlast_bs; rw [hlast_bs]
            sym_steps; sym_branch hlast31
            · sep_rw [Entails.of_eq hlast_bs.symm]
              sym_steps to 0x13c
              simp only [show ((rb0.sp - 752#64) + 688#64) - 8#64 = rb0.sp - 752#64 + 680#64 by bv_omega]
              have hcur_pack :
                  (ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
                   ptsToU64 (rb0.sp - 752#64 + 320#64) .full
                     (rawBuf + BitVec.ofNat 64 (raw.length - (tail.length + 1))) ∗
                   ptsToU64 ((rb0.sp - 752#64 + 320#64) + 8#64) .full
                     (BitVec.ofNat 64 (tail.length + 1))) ⊢
                  ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
                    (rawBuf + BitVec.ofNat 64 (raw.length - (b0 :: tail).length)) (b0 :: tail) := by
                simp only [List.length_cons]
                exact pure_sepConj_intro_left ⟨hbp8, hsl16, by simpa using hcur_bd⟩ (by sep_frame)
              sep_rw [hcur_pack]
              sym_call (sub_decode_varint_slow_ok codecs.mergeExt
                (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64) rawBuf dqSlice
                raw (b0 :: tail) paCur saCur)
              have hs_sw := p063SavedRegs_call hs ‹CalleeSavedPreserved _ _›
              cases hdv : decodeVarint (b0 :: tail) with
              | some p =>
                rcases p with ⟨key, bs1⟩; dsimp only
                sym_open_inv as ⟨hx0_0, hx1_k, hbs1_le, hbs1_drop⟩
                have hbs1_le_cur : bs1.length ≤ (b0 :: tail).length := by
                  have := (decodeVarint_len_drop hdv).1; omega
                rw [hx0_0, hx1_k]
                sym_steps to 0x104; sym_bind_regs rVal
                refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_frame)
                  (p063_key_validate_at_104 (r := rVal) m codecs rb0 fuel iterPtr curPtr rawBuf key
                    dqSlice eCap raw (b0 :: tail) bs1 rest sd paCur saCur physOut slotsOut
                    hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hraw_cap hmax_sd
                    hbs1_le_cur hbs1_le hbs1_drop (by simp) hdv
                    hpa_in hsa_in hpa_out hsa_out hres_eq h169_nz hpl hcode halloc hfmt hrt hm
                    (p063_upd rVal hs_sw) rfl
                    (fun rN sd' bs2 tag wt paN saN hdk hmf =>
                      hstep_ih rN sd' bs1 bs2 tag wt paN saN hdk hmf))
              | none =>
                dsimp only
                sym_open_inv as ⟨hx0_1, _⟩
                have hdk_n := decodeKey_none_of_varint_none hdv
                simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots,
                  hnle, ↓reduceIte, hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
                unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
                rw [hx0_1]
                sym_steps to 0x1dc; sym_bind_regs rErr
                refine reaches_forget_sliceRef (rb0.sp - 752#64 + 320#64) _ _
                  (by sep_frame; exact Entails.rfl) ?_
                sep_rw [prostDecodeErrLe_of_err0 m.Block 3 rb_ret.x1]
                refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_frame)
                  (p063_err_drop_at_1dc (r := rErr) m rb0 iterPtr curPtr rawBuf rb_ret.x1 dqSlice
                    eCap raw rest sd (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
                    physOut slotsOut hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres_eq.symm
                    (by omega) (by omega) h169_nz hpl hcode halloc hfmt hrt hm
                    (p063_upd rErr hs_sw) rfl)
            · sep_rw [Entails.of_eq hlast_bs.symm]
              have hb7 : ((b0 :: tail).getLast hne_cur).getLsbD 7 = false := by
                clear *- hlast31; simp at hlast31 ⊢; bv_omega
              sym_bind_regs rS
              refine Reaches.mono_pre
                (by dsimp only [P063SavedArea]; simp only [List.length_cons]; sep_frame)
                (hslice_path rS (p063_upd rS hs)
                  (by dsimp only [rS]; simp only [List.length_cons])
                  (by dsimp only [rS]; simp only [List.length_cons]) rfl (Or.inr hb7))
        · sep_rw [Entails.of_eq hcons_bs.symm]
          have htbnz63' : (b0.signExtend 64).getLsbD 63 = false := by
            rw [signExtend64_lsb63_eq]; simpa using htbnz63
          have hdv := decodeVarint_fast1 (rest := tail) htbnz63'
          obtain ⟨hr_le, hr_drop, hcur_adv⟩ :=
            fast1_cursor_advance_u64 hraw_cap hbp8 hsl16 hraw_bd hcur_le hdrop
          sym_steps to 0x104; sym_bind_regs rVal
          refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_rw [hcur_adv]; sep_frame)
            (p063_key_validate_at_104 (r := rVal) m codecs rb0 fuel iterPtr curPtr rawBuf
              (b0.signExtend 64) dqSlice eCap raw (b0 :: tail) tail rest sd paCur saCur
              physOut slotsOut hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hraw_cap hmax_sd
              (by simp) hr_le hr_drop (by simp) hdv
              hpa_in hsa_in hpa_out hsa_out hres_eq h169_nz hpl hcode halloc hfmt hrt hm
              (p063_upd rVal hs) rfl
              (fun rN sd' bs2 tag wt paN saN hdk hmf =>
                hstep_ih rN sd' tail bs2 tag wt paN saN hdk hmf))

private theorem extract_vec_slice_ptsTo {block : BitVec 64 → Nat → SepProp}
    (rawBuf : BitVec 64) (dq : Dfrac) (eCap : Nat) (raw : List (BitVec 8))
    (hle : raw.length ≤ eCap) :
    (if eCap = 0 then emp
     else ptsTo rawBuf dq raw ∗
       if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗
         block rawBuf eCap else emp) ⊢
    ptsTo rawBuf dq raw ∗
      (if eCap = 0 then emp
       else if dq = .full then
         ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ block rawBuf eCap
       else emp) := by
  by_cases hc0 : eCap = 0
  · have hr0 : raw = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hr0; simp only [↓reduceIte, ptsTo_nil, Carbon.sepConj_emp]; exact Entails.rfl
  · simp only [hc0, ↓reduceIte]; exact Entails.rfl

theorem stackBelow_peek (sp : BitVec 64) (n : Nat) :
    StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
  have h := Carbon.stackBelow_split_bottom (sp := sp) (cap := n) (need := n) (Nat.le_refl n)
  rw [Nat.sub_self, Carbon.ptsToUninit_zero] at h
  conv => lhs; rw [h]
  sep_perm

set_option maxHeartbeats 400000 in
/-- Top-level `0-sorry` contract for `P063` `PreviousSessionStates::next` (`145` instructions). -/
theorem previous_session_states_next_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (outPtr iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (slice : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr prevSessionStatesNextAtom.id) ctx
      (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off4e0 hpl))
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [previousSessionStatesNextSpec, prevNextStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hout344, hiter16, hsl63, hslBnd, hbnd_sl, hpa_in, hsa_in⟩ => ?_
  subst hx0 hx1
  cases slice with
  | nil =>
    dsimp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      prevNextPhys, prevNextSlots, Nat.sub_zero, PrevIterNextOutOwn]
    rw [ptsToUninit_add (addr := rb0.x0) (m := 8) (n := 336) (by omega)]
    sym_stack_alloc 752
    sym_steps to 0x16c
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_stack_free; sym_ret
    sym_pack_post [physAvail, slotsAvail]
  | cons raw rest =>
    dsimp only [PrevNextBounded, prevNextPhys, prevNextSlots] at hbnd_sl hpa_in hsa_in ⊢
    dsimp only [RustVecU8SliceOwn]
    sym_open_inv [RustVecU8Own] as ⟨eCap, rawBuf, hhdr, hle, hc63, hne, hbnd⟩
    sep_rw [extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle]
    have hdup_ro : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off4e0AtomId) .discarded cst16_off4e0Atom.bytes :=
      Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
        (Carbon.sepConj_mono_right _ (Entails.trans hro4e0 (cst16_off4e0_extract pl)))
    sep_rw [hdup_ro]
    sep_rw [stackBelow_peek rb0.sp (752 + prevNextSubStack m)]
    sym_open_inv as ⟨hsp752⟩
    sym_stack_alloc 752
    obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
    rw [show 752 + prevNextSubStack m - 752 = prevNextSubStack m by omega]
    have _hneq_end : (curPtr == curPtr + BitVec.ofNat 64 (24 * (rest.length + 1))) = false := by
      have hsl63' : 24 * (rest.length + 1) < 2 ^ 63 := by simpa [List.length_cons] using hsl63
      apply beq_false_of_ne; intro heq
      have h0 : BitVec.ofNat 64 (24 * (rest.length + 1)) = 0#64 := by
        have h1 : curPtr + 0#64 = curPtr + BitVec.ofNat 64 (24 * (rest.length + 1)) := by
          simpa [BitVec.add_zero] using heq
        generalize BitVec.ofNat 64 (24 * (rest.length + 1)) = d at h1 ⊢
        clear *- h1; bv_omega
      have hto := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
      simp at hto
    have hsp_sub : rb0.sp - 64#64 - 688#64 = rb0.sp - 752#64 := by clear *- ; bv_omega
    have hsp64 : rb0.sp - 64#64 = rb0.sp - 752#64 + 688#64 := by clear *- ; bv_omega
    -- Step `+0x000..+0x018` first so `[sp, #-64]!` splits `ptsToUninit (rb0.sp - 752#64) 752` automatically:
    sym_steps to 0x018
    simp only [hsp_sub]
    rw [show ptsToUninit (rb0.sp - 752#64) 688 =
          ptsToUninit (rb0.sp - 752#64) 320 ∗
          ptsToUninit (rb0.sp - 752#64 + 320#64) 16 ∗
          ptsToUninit (rb0.sp - 752#64 + 336#64) 152 ∗
          ptsToUninit (rb0.sp - 752#64 + 488#64) 96 ∗
          ptsToUninit (rb0.sp - 752#64 + 584#64) 8 ∗
          ptsToUninit (rb0.sp - 752#64 + 592#64) 40 ∗
          ptsToUninit (rb0.sp - 752#64 + 632#64) 8 ∗
          ptsToUninit (rb0.sp - 752#64 + 640#64) 24 ∗
          ptsToUninit (rb0.sp - 752#64 + 664#64) 16 ∗
          ptsToUninit (rb0.sp - 752#64 + 680#64) 8 by
        rw [ptsToUninit_add (addr := rb0.sp - 752#64) (m := 320) (n := 368) (by omega),
            uninit_split (rb0.sp - 752#64) 320 16 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 336 152 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 488 96 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 584 8 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 592 40 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 632 8 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 640 24 688 (by decide) (by omega),
            uninit_split (rb0.sp - 752#64) 664 16 688 (by decide) (by omega)],
      uninit_split (rb0.sp - 752#64) 664 8 680 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 336 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 352 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 368 8 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 376 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 392 8 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 400 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 416 8 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 424 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 440 8 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 448 16 488 (by decide) (by omega),
      uninit_split (rb0.sp - 752#64) 464 8 488 (by decide) (by omega)]
    refine reaches_materialize_any (rb0.sp - 752#64 + 488#64) 96 (by sep_frame; exact Entails.rfl)
      fun tail96 ht96 => ?_
    refine reaches_materialize_any (rb0.sp - 752#64 + 592#64) 40 (by sep_frame; exact Entails.rfl)
      fun tail40 ht40 => ?_
    refine reaches_materialize_any (rb0.sp - 752#64 + 640#64) 24 (by sep_frame; exact Entails.rfl)
      fun tail24 ht24 => ?_
    sym_steps to 0x024; sym_branch _hbeq_sl
    sym_steps to 0x09c; sym_bind_regs rLoop
    have hzero128 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
    have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    have hw8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
    have ho472 : BitVec.ofNat 64 (464 + 8) = 472#64 := rfl
    have ho672 : BitVec.ofNat 64 (664 + 8) = 672#64 := rfl
    simp only [cst16_off4e0_le128, hzero128, hw1, hw8, ho472, ho672]
    have hb_sp : ∀ k : Nat, k ≤ 688 → (rb0.sp - 752#64 + BitVec.ofNat 64 k).toNat + 16 ≤ 2 ^ 64 :=
      fun k hk => by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_pair64_split (rb0.sp - 752#64 + 320#64) rawBuf (BitVec.ofNat 64 raw.length) (hb_sp 320 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 336#64) 0#64 1#64 (hb_sp 336 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 352#64) 0#64 0#64 (hb_sp 352 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 376#64) 0#64 0#64 (hb_sp 376 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 400#64) 0#64 0#64 (hb_sp 400 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 424#64) 0#64 0#64 (hb_sp 424 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 448#64) 0#64 0#64 (hb_sp 448 (by decide)),
        ptsTo_pair64_split (rb0.sp - 752#64 + 472#64) 0#64 vecNoneNicheWord (hb_sp 472 (by decide))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hp344 : (rb0.sp - 752#64 + 336#64).toNat + 344 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (336#64 : BitVec 64).toNat = 336 from rfl,
          Nat.mod_eq_of_lt (by omega)]; omega
    have hpack_ss := pack_empty_session_structure m.Block (rb0.sp - 752#64 + 336#64)
      tail96 tail40 tail24 hp344 ht96 ht40 ht24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_ss
    have hcur_init : (ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
        ptsToU64 (rb0.sp - 752#64 + 320#64) .full rawBuf ∗
        ptsToU64 (rb0.sp - 752#64 + 328#64) .full (BitVec.ofNat 64 raw.length)) ⊢
        ProstBufCursorOwn (rb0.sp - 752#64 + 680#64) (rb0.sp - 752#64 + 320#64)
          (rawBuf + BitVec.ofNat 64 (raw.length - raw.length)) raw := by
      simp only [Nat.sub_self, BitVec.add_zero]
      have hbp8 : (rb0.sp - 752#64 + 680#64).toNat + 8 ≤ 2 ^ 64 := by
        have := hb_sp 680 (by decide); omega
      have hsl16 : (rb0.sp - 752#64 + 320#64).toNat + 16 ≤ 2 ^ 64 := hb_sp 320 (by decide)
      unfold ProstBufCursorOwn
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨hbp8, hsl16, by omega⟩ (by sep_frame)
    have hdrop_ro : ptsTo (pl.atomAddr cst16_off4e0AtomId) .discarded cst16_off4e0Atom.bytes ⊢ emp := by
      sep_cancel
    sep_rw [hdrop_ro]
    sep_rw [hpack_ss]
    sep_rw [hcur_init]
    have hs0 : P063SavedRegs rb0 rLoop :=
      ⟨rfl, by dsimp only [rLoop]; exact hsp64,
        rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    refine Reaches.mono_pre
      (by dsimp only [P063SavedArea];
          simp only [hsp64, List.length_cons, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
      (p063_loop_at_09c m codecs rb0 rb0.x1 curPtr rawBuf dqSlice eCap raw rest
        (physAvail - prevSessionDecodePhys raw) (slotsAvail - prevSessionDecodeSlots raw)
        hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hbnd_sl h169_nz
        hpl hcode halloc hfmt hrt hm
        (raw.length + 1) rLoop emptySessionData raw physAvail slotsAvail
        (Nat.lt_succ_self _) (Nat.le_refl _) (by simp)
        (by change 0 + raw.length ≤ PROTO_LEN_CAP; omega)
        hpa_in hsa_in (Nat.le_refl _) (Nat.le_refl _) rfl hs0)

end LibsignalBinary.Proofs.Protocol.SessionRecord4
