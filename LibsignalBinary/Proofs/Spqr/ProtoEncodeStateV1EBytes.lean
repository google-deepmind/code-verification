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
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase

/-!
# SPQR v1.6.0 `EkReceivedCt1Sampled` Bytes-Field Stages (`ProtoEncodeStateV1EBytes`)

Proves the three `encodeBytesField` blocks (`ekr_es_14f4`, `ekr_ek_1560`, `ekr_ct1_15cc`,
`+0x14f4..+0x1638`) of `V1State.InnerState.ekReceivedCt1Sampled` inside
`PqRatchetState::encode_to_vec` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBytes

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 StackBelow regsOwn Reaches sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeBytesField)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom veneer_none_of_all SpqrByteVecCapOwn
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  list_nil_of_bv64_len_eq_zero bv64_rem_lt_false bv64_dst_bound bv64_len_toNat
  encodeKey_3_lenDelim encodeBytesField_nil bytesField_split
  VecCapFacts VecBody vecBody_of_pos
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv SavedRegs144 encodeKey_4_lenDelim encodeKey_5_lenDelim
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_rw_in_ctx
  bv64_cap_ne_len uninit_len_toNat
  stateVecCap_open_byte stateVecCap_close_byte stateVecCap_open_slice stateVecCap_close_slice
  reaches_open_byteVec_at byteVec_pack_at
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

private theorem ekr_es_copy_1530 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 esBuf : BitVec 64) (dq : Dfrac)
    (esCap : Nat) (esBs midBs outBs : List (BitVec 8)) (cap extraStack : Nat)
    (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hes_pos : 0 < esBs.length) (hes_le : esBs.length ≤ esCap)
    (hes_63 : esCap < 2 ^ 63) (hes_bd : esBuf.toNat + esCap ≤ 2 ^ 64)
    (hfit_m : midBs.length + esBs.length ≤ cap)
    (hout : midBs ++ esBs = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wEnc0) (hx20 : r1.x20 = selfPtr)
    (hx21 : r1.x21 = BitVec.ofNat 64 esBs.length) (hx22 : r1.x22 = esBuf) (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1560#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          VecBody block esBuf dq esCap esBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1530#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap midBs ∗
        VecBody block esBuf dq esCap esBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv1554 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1554)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr,
              x21 := BitVec.ofNat 64 esBs.length, x22 := esBuf, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx21 hx22 hx27; subst hsp hx19 hx20 hx21 hx22 hx27; rfl]
  refine reaches_rw_in_ctx (stateVecCap_open_slice midBs esBs.length hvf hfit_m (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hbody := vecBody_of_pos block esBuf dq esCap esBs hes_pos hes_le
  refine reaches_rw_in_ctx (Entails.of_eq hbody) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hhi
  · exact False.elim (bv64_rem_lt_false (used := midBs.length) (n := esBs.length)
      hfit_m hvf.2.1 (by simpa using hhi))
  · sym_steps
    have hlen_nat := bv64_len_toNat hes_le hes_63
    have _ := bv64_dst_bound (used := midBs.length) hes_pos hfit_m hvf.2.1 hvf.2.2.2
    have _ : esBuf.toNat + (BitVec.ofNat 64 esBs.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
    refine reaches_rw_in_ctx
      (Entails.of_eq (uninit_len_toNat (dst := bufPtr + BitVec.ofNat 64 midBs.length) hes_le hes_63))
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (env.memcpy_ok dq esBs)
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    sym_steps to 0x1560
    sep_rw [stateVecCap_close_slice midBs esBs (by omega) hvf hfit_m]
    apply reaches_restore_head
    refine reaches_rw_in_ctx (Entails.of_eq hbody.symm) (by sep_frame; exact Entails.rfl) ?_
    subst hout
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs2) rfl rfl rfl, by sep_perm⟩

theorem ekr_es_14f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (esBs : List (BitVec 8)) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 3#32 esBs).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wEnc0) (hx20 : r0.x20 = selfPtr) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1560#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeBytesField 3#32 esBs) ∗
          SpqrByteVecOwn block (selfPtr + 0x88#64) dq esBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x14f4#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq esBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv152c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x152c)
  have ha90 : (selfPtr + 0x88#64) + 8#64 = selfPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha98 : (selfPtr + 0x88#64) + 16#64 = selfPtr + 0x98#64 := by rw [BitVec.add_assoc]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  refine reaches_open_byteVec_at (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
    dq esBs ha90 ha98 (by sep_frame; exact Entails.rfl) fun esCap esBuf hes => ?_
  rcases hes with ⟨hes24, hes_le, hes_63, hes_ne, hes_bd⟩
  sym_steps; sym_branch hcbz
  · have hnil : esBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hcbz)
    subst hnil
    rw [encodeBytesField_nil, List.append_nil] at hk
    sep_rw [byteVec_pack_at block (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
      esBuf dq esCap [] ha90 ha98 ⟨hes24, hes_le, hes_63, hes_ne, hes_bd⟩]
    apply reaches_restore_head
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs0) rfl rfl rfl, by sep_perm⟩
  · have hnil : esBs ≠ [] := by intro h; simp [h] at hcbz
    rcases bytesField_split encodeKey_3_lenDelim hnil (curBs := curBs) (rem := rem) (cap := cap) hfit
      with ⟨hes_pos, henc_s, hfit_s⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_eq
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
    · sym_steps
      sep_rw [stateVecCap_close_byte curBs 0x1a#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok (BitVec.ofNat 64 esBs.length) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
      have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
      exact reaches_to_frame ⟨_, ekr_es_copy_1530 (block := block) env selfPtr outVecPtr bufPtr wEnc0
        esBuf dq esCap esBs ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 esBs.length))
        (curBs ++ encodeBytesField 3#32 esBs) cap extraStack rb _
        (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (selfPtr + 0x90#64) dq esBuf ∗
          ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 esBs.length) ∗ Rest)
        hsp0_al hextra hvf hes_pos hes_le hes_63 hes_bd
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [henc_s]; simp [List.append_assoc])
        (savedRegs144_upd hs1) rfl rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h20E h27E => reaches_to_frame
          ⟨_, hk rEnd hsEnd h19E h20E h27E, by
            have hp := byteVec_pack_at block (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
              esBuf dq esCap esBs ha90 ha98 ⟨hes24, hes_le, hes_63, hes_ne, hes_bd⟩
            exact Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 esCap) ∗
                ptsToU64 (selfPtr + 0x90#64) dq esBuf ∗
                ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 esBs.length) ∗
                VecBody block esBuf dq esCap esBs) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  (curBs ++ encodeBytesField 3#32 esBs) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩

private theorem ekr_ek_copy_159c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 ekBuf : BitVec 64) (dq : Dfrac)
    (ekCap : Nat) (ekBs midBs outBs : List (BitVec 8)) (cap extraStack : Nat)
    (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hek_pos : 0 < ekBs.length) (hek_le : ekBs.length ≤ ekCap)
    (hek_63 : ekCap < 2 ^ 63) (hek_bd : ekBuf.toNat + ekCap ≤ 2 ^ 64)
    (hfit_m : midBs.length + ekBs.length ≤ cap)
    (hout : midBs ++ ekBs = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wEnc0) (hx20 : r1.x20 = selfPtr)
    (hx21 : r1.x21 = BitVec.ofNat 64 ekBs.length) (hx22 : r1.x22 = ekBuf) (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x15cc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          VecBody block ekBuf dq ekCap ekBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x159c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap midBs ∗
        VecBody block ekBuf dq ekCap ekBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv15c0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x15c0)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr,
              x21 := BitVec.ofNat 64 ekBs.length, x22 := ekBuf, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx21 hx22 hx27; subst hsp hx19 hx20 hx21 hx22 hx27; rfl]
  refine reaches_rw_in_ctx (stateVecCap_open_slice midBs ekBs.length hvf hfit_m (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hbody := vecBody_of_pos block ekBuf dq ekCap ekBs hek_pos hek_le
  refine reaches_rw_in_ctx (Entails.of_eq hbody) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hhi
  · exact False.elim (bv64_rem_lt_false (used := midBs.length) (n := ekBs.length)
      hfit_m hvf.2.1 (by simpa using hhi))
  · sym_steps
    have hlen_nat := bv64_len_toNat hek_le hek_63
    have _ := bv64_dst_bound (used := midBs.length) hek_pos hfit_m hvf.2.1 hvf.2.2.2
    have _ : ekBuf.toNat + (BitVec.ofNat 64 ekBs.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
    refine reaches_rw_in_ctx
      (Entails.of_eq (uninit_len_toNat (dst := bufPtr + BitVec.ofNat 64 midBs.length) hek_le hek_63))
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (env.memcpy_ok dq ekBs)
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    sym_steps to 0x15cc
    sep_rw [stateVecCap_close_slice midBs ekBs (by omega) hvf hfit_m]
    apply reaches_restore_head
    refine reaches_rw_in_ctx (Entails.of_eq hbody.symm) (by sep_frame; exact Entails.rfl) ?_
    subst hout
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs2) rfl rfl rfl, by sep_perm⟩

theorem ekr_ek_1560 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (ekBs : List (BitVec 8)) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 4#32 ekBs).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wEnc0) (hx20 : r0.x20 = selfPtr) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x15cc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeBytesField 4#32 ekBs) ∗
          SpqrByteVecOwn block (selfPtr + 0xa0#64) dq ekBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1560#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0xa0#64) dq ekBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv1598 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1598)
  have haa8 : (selfPtr + 0xa0#64) + 8#64 = selfPtr + 0xa8#64 := by rw [BitVec.add_assoc]; rfl
  have hab0 : (selfPtr + 0xa0#64) + 16#64 = selfPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  refine reaches_open_byteVec_at (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) (selfPtr + 0xb0#64)
    dq ekBs haa8 hab0 (by sep_frame; exact Entails.rfl) fun ekCap ekBuf hek => ?_
  rcases hek with ⟨hek24, hek_le, hek_63, hek_ne, hek_bd⟩
  sym_steps; sym_branch hcbz
  · have hnil : ekBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hcbz)
    subst hnil
    rw [encodeBytesField_nil, List.append_nil] at hk
    sep_rw [byteVec_pack_at block (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) (selfPtr + 0xb0#64)
      ekBuf dq ekCap [] haa8 hab0 ⟨hek24, hek_le, hek_63, hek_ne, hek_bd⟩]
    apply reaches_restore_head
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs0) rfl rfl rfl, by sep_perm⟩
  · have hnil : ekBs ≠ [] := by intro h; simp [h] at hcbz
    rcases bytesField_split encodeKey_4_lenDelim hnil (curBs := curBs) (rem := rem) (cap := cap) hfit
      with ⟨hek_pos, henc_e, hfit_e⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_eq
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
    · sym_steps
      sep_rw [stateVecCap_close_byte curBs 0x22#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok (BitVec.ofNat 64 ekBs.length) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x22#8]))
      have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
      exact reaches_to_frame ⟨_, ekr_ek_copy_159c (block := block) env selfPtr outVecPtr bufPtr wEnc0
        ekBuf dq ekCap ekBs ((curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 ekBs.length))
        (curBs ++ encodeBytesField 4#32 ekBs) cap extraStack rb _
        (ptsToU64 (selfPtr + 0xa0#64) dq (BitVec.ofNat 64 ekCap) ∗
          ptsToU64 (selfPtr + 0xa8#64) dq ekBuf ∗
          ptsToU64 (selfPtr + 0xb0#64) dq (BitVec.ofNat 64 ekBs.length) ∗ Rest)
        hsp0_al hextra hvf hek_pos hek_le hek_63 hek_bd
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [henc_e]; simp [List.append_assoc])
        (savedRegs144_upd hs1) rfl rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h20E h27E => reaches_to_frame
          ⟨_, hk rEnd hsEnd h19E h20E h27E, by
            have hp := byteVec_pack_at block (selfPtr + 0xa0#64) (selfPtr + 0xa8#64) (selfPtr + 0xb0#64)
              ekBuf dq ekCap ekBs haa8 hab0 ⟨hek24, hek_le, hek_63, hek_ne, hek_bd⟩
            exact Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0xa0#64) dq (BitVec.ofNat 64 ekCap) ∗
                ptsToU64 (selfPtr + 0xa8#64) dq ekBuf ∗
                ptsToU64 (selfPtr + 0xb0#64) dq (BitVec.ofNat 64 ekBs.length) ∗
                VecBody block ekBuf dq ekCap ekBs) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  (curBs ++ encodeBytesField 4#32 ekBs) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩

private theorem ekr_ct1_copy_1608 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 ct1Buf : BitVec 64) (dq : Dfrac)
    (ct1Cap : Nat) (ct1Bs midBs outBs : List (BitVec 8)) (cap extraStack : Nat)
    (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hct1_pos : 0 < ct1Bs.length) (hct1_le : ct1Bs.length ≤ ct1Cap)
    (hct1_63 : ct1Cap < 2 ^ 63) (hct1_bd : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (hfit_m : midBs.length + ct1Bs.length ≤ cap)
    (hout : midBs ++ ct1Bs = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wEnc0) (hx20 : r1.x20 = selfPtr)
    (hx21 : r1.x21 = BitVec.ofNat 64 ct1Bs.length) (hx22 : r1.x22 = ct1Buf) (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          VecBody block ct1Buf dq ct1Cap ct1Bs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1608#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap midBs ∗
        VecBody block ct1Buf dq ct1Cap ct1Bs ∗ Rest) post := by
  have hcode := env.code_self
  have hv162c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x162c)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr,
              x21 := BitVec.ofNat 64 ct1Bs.length, x22 := ct1Buf, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx21 hx22 hx27; subst hsp hx19 hx20 hx21 hx22 hx27; rfl]
  refine reaches_rw_in_ctx (stateVecCap_open_slice midBs ct1Bs.length hvf hfit_m (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hbody := vecBody_of_pos block ct1Buf dq ct1Cap ct1Bs hct1_pos hct1_le
  refine reaches_rw_in_ctx (Entails.of_eq hbody) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hhi
  · exact False.elim (bv64_rem_lt_false (used := midBs.length) (n := ct1Bs.length)
      hfit_m hvf.2.1 (by simpa using hhi))
  · sym_steps
    have hlen_nat := bv64_len_toNat hct1_le hct1_63
    have _ := bv64_dst_bound (used := midBs.length) hct1_pos hfit_m hvf.2.1 hvf.2.2.2
    have _ : ct1Buf.toNat + (BitVec.ofNat 64 ct1Bs.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
    refine reaches_rw_in_ctx
      (Entails.of_eq (uninit_len_toNat (dst := bufPtr + BitVec.ofNat 64 midBs.length) hct1_le hct1_63))
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (env.memcpy_ok dq ct1Bs)
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    sym_steps to 0x1638
    sep_rw [stateVecCap_close_slice midBs ct1Bs (by omega) hvf hfit_m]
    apply reaches_restore_head
    refine reaches_rw_in_ctx (Entails.of_eq hbody.symm) (by sep_frame; exact Entails.rfl) ?_
    subst hout
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs2) rfl rfl rfl, by sep_perm⟩

theorem ekr_ct1_15cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (ct1Bs : List (BitVec 8)) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 5#32 ct1Bs).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wEnc0) (hx20 : r0.x20 = selfPtr) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeBytesField 5#32 ct1Bs) ∗
          SpqrByteVecOwn block (selfPtr + 0xb8#64) dq ct1Bs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x15cc#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0xb8#64) dq ct1Bs ∗ Rest) post := by
  have hcode := env.code_self
  have hv1604 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1604)
  have hac0 : (selfPtr + 0xb8#64) + 8#64 = selfPtr + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have hac8 : (selfPtr + 0xb8#64) + 16#64 = selfPtr + 0xc8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  refine reaches_open_byteVec_at (selfPtr + 0xb8#64) (selfPtr + 0xc0#64) (selfPtr + 0xc8#64)
    dq ct1Bs hac0 hac8 (by sep_frame; exact Entails.rfl) fun ct1Cap ct1Buf hct1 => ?_
  rcases hct1 with ⟨hct124, hct1_le, hct1_63, hct1_ne, hct1_bd⟩
  sym_steps; sym_branch hcbz
  · have hnil : ct1Bs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hcbz)
    subst hnil
    rw [encodeBytesField_nil, List.append_nil] at hk
    sep_rw [byteVec_pack_at block (selfPtr + 0xb8#64) (selfPtr + 0xc0#64) (selfPtr + 0xc8#64)
      ct1Buf dq ct1Cap [] hac0 hac8 ⟨hct124, hct1_le, hct1_63, hct1_ne, hct1_bd⟩]
    apply reaches_restore_head
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs0) rfl rfl rfl, by sep_perm⟩
  · have hnil : ct1Bs ≠ [] := by intro h; simp [h] at hcbz
    rcases bytesField_split encodeKey_5_lenDelim hnil (curBs := curBs) (rem := rem) (cap := cap) hfit
      with ⟨hct1_pos, henc_c, hfit_c⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_eq
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
    · sym_steps
      sep_rw [stateVecCap_close_byte curBs 0x2a#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok (BitVec.ofNat 64 ct1Bs.length) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x2a#8]))
      have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
      exact reaches_to_frame ⟨_, ekr_ct1_copy_1608 (block := block) env selfPtr outVecPtr bufPtr wEnc0
        ct1Buf dq ct1Cap ct1Bs ((curBs ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 ct1Bs.length))
        (curBs ++ encodeBytesField 5#32 ct1Bs) cap extraStack rb _
        (ptsToU64 (selfPtr + 0xb8#64) dq (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 0xc0#64) dq ct1Buf ∗
          ptsToU64 (selfPtr + 0xc8#64) dq (BitVec.ofNat 64 ct1Bs.length) ∗ Rest)
        hsp0_al hextra hvf hct1_pos hct1_le hct1_63 hct1_bd
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [henc_c]; simp [List.append_assoc])
        (savedRegs144_upd hs1) rfl rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h20E h27E => reaches_to_frame
          ⟨_, hk rEnd hsEnd h19E h20E h27E, by
            have hp := byteVec_pack_at block (selfPtr + 0xb8#64) (selfPtr + 0xc0#64) (selfPtr + 0xc8#64)
              ct1Buf dq ct1Cap ct1Bs hac0 hac8 ⟨hct124, hct1_le, hct1_63, hct1_ne, hct1_bd⟩
            exact Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0xb8#64) dq (BitVec.ofNat 64 ct1Cap) ∗
                ptsToU64 (selfPtr + 0xc0#64) dq ct1Buf ∗
                ptsToU64 (selfPtr + 0xc8#64) dq (BitVec.ofNat 64 ct1Bs.length) ∗
                VecBody block ct1Buf dq ct1Cap ct1Bs) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  (curBs ++ encodeBytesField 5#32 ct1Bs) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBytes
