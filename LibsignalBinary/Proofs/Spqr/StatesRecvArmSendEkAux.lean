/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms

/-!
# SPQR v1.6.0 `States::recv` `SendEk` Shared Exit, Balanced Slices, & Epilogue Finishers

Balanced `O(log N)` `ptsTo` slice splitters (`ptsTo_words63_off`, `ptsTo_words57_off`,
`ptsTo_sp53_split`), shared `0x05d4` drop exit, `0x2ccc` `Ok`-epilogue finishers (`504` B and
`880` B), and `StatesOwn` builders for the `SendEk` arms in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_mono pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
  word64OfBytesLE_append_leBytes64_zero word64OfBytesLE_append_leBytes64_eight
)
open AtomSep.Pure (
  leBytes128_append word64OfBytesLE_leBytes128_lo word64OfBytesLE_leBytes128_hi
  word64OfBytesLE_leBytes64
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem spqrPolyApi spqrAuthApi States
)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  StatesOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_add_bnd_al8 leBytes128_append64_simp
  ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_epochOutOfRange_result
  pack_optEpochSecret_none pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_veneer_none reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn epilogueStage_reclaim
  states_recv_apply_ret epilogueStateBytes epilogueStateBytes_length states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (
  keysSampledEntrySubAtom keysSampledEntrySubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words57 Words63
  epiloguePayload456 epiloguePayload504 epiloguePayload880
  epilogueStateBytes_take_512 epilogueStateBytes_take_888
  reaches_pure_in
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Sub-Atom Entry Wrapper & Balanced `O(log N)` `ptsTo` Slice Splitters -/

theorem reaches_subAtom_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff))
    (hok : checkSubCodeAtom atom subAtom startOff = true)
    (hk :
      let plSub := shiftAtomPl pl atom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ {sym : String} {spec : AbiSpec},
        AbiCallOk onExit (pl.symAddr sym) ctx spec →
        AbiCallOk onExit (plSub.symAddr sym) ctxSub spec) →
      (∀ {calleeId : AtomId} {spec : AbiSpec},
        AbiCallOk onExit (pl.atomAddr calleeId) ctx spec →
        calleeId ≠ subAtom.id →
        AbiCallOk onExit (plSub.atomAddr calleeId) ctxSub spec) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post)
    (hperm : Pall ⊢ ctx ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit (pl.atomAddr atom.id + offBv) Pall post :=
  Reaches.mono_pre hperm (reaches_with_subAtom atom subAtom startOff localOff hcode hoff hok hk)

@[expose] def w8BytesB (c : Words8) : List (BitVec 8) :=
  ((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++
  ((leBytes64 c.w4 ++ leBytes64 c.w5) ++ (leBytes64 c.w6 ++ leBytes64 c.w7))

@[simp] theorem w8BytesB_length (c : Words8) : (w8BytesB c).length = 64 := by
  dsimp only [w8BytesB]; simp

@[expose] def w63_s0 (c : Words63) : List (BitVec 8) := w8BytesB c.b0 ++ w8BytesB c.b1
@[expose] def w63_s1 (c : Words63) : List (BitVec 8) := w8BytesB c.b2 ++ w8BytesB c.b3
@[expose] def w63_s2 (c : Words63) : List (BitVec 8) := w8BytesB c.b4 ++ w8BytesB c.b5
@[expose] def w63_s3 (c : Words63) : List (BitVec 8) :=
  w8BytesB c.b6 ++
    (((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++
      ((leBytes64 c.w4 ++ leBytes64 c.w5) ++ leBytes64 c.w6))

@[simp] theorem w63_s0_length (c : Words63) : (w63_s0 c).length = 128 := by
  dsimp only [w63_s0]; simp

@[simp] theorem w63_s1_length (c : Words63) : (w63_s1 c).length = 128 := by
  dsimp only [w63_s1]; simp

@[simp] theorem w63_s2_length (c : Words63) : (w63_s2 c).length = 128 := by
  dsimp only [w63_s2]; simp

@[simp] theorem w63_s3_length (c : Words63) : (w63_s3 c).length = 120 := by
  dsimp only [w63_s3]; simp

theorem ptsTo_words63_off (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3) :
    ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes =
      (ptsTo (base + BitVec.ofNat 64 o0) .full (w63_s0 c) ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full (w63_s1 c) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full (w63_s2 c) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full (w63_s3 c)) := by
  have hb : c.toBytes = w63_s0 c ++ (w63_s1 c ++ (w63_s2 c ++ w63_s3 c)) := by
    dsimp only [Words63.toBytes, Words8.toBytes, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_off base o0 o1 (w63_s0 c) _ (by simp [ho1]) (by simp),
      ← ptsTo_merge_off base o1 o2 (w63_s1 c) _ (by simp [ho2]) (by simp),
      ← ptsTo_merge_off base o2 o3 (w63_s2 c) (w63_s3 c) (by simp [ho3]) (by simp)]

theorem refold_words63_off (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3)
    {s0 s1 s2 s3 : List (BitVec 8)}
    (h0 : s0 = w63_s0 c := by rfl) (h1 : s1 = w63_s1 c := by rfl)
    (h2 : s2 = w63_s2 c := by rfl) (h3 : s3 = w63_s3 c := by rfl) :
    (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
     ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full s3) ⊢
    ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes := by
  subst h0 h1 h2 h3
  exact Entails.of_eq (ptsTo_words63_off base o0 o1 o2 o3 c ho1 ho2 ho3).symm

theorem extract_append64_lo (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  rw [← word64OfBytesLE_leBytes128_lo, leBytes128_append, word64OfBytesLE_append_leBytes64_zero]

theorem extract_append64_hi (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  rw [← word64OfBytesLE_leBytes128_hi, leBytes128_append,
      word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]

theorem reaches_refold_words63 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words63)
    (ho1 : o0 + 128 = o1) (ho2 : o1 + 128 = o2) (ho3 : o2 + 128 = o3)
    {s0 s1 s2 s3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full s3) ∗ rest := by sep_frame; try exact Entails.rfl)
    (h0 : s0 = w63_s0 c := by
      dsimp only [w63_s0, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h1 : s1 = w63_s1 c := by
      dsimp only [w63_s1, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h2 : s2 = w63_s2 c := by
      dsimp only [w63_s2, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (h3 : s3 = w63_s3 c := by
      dsimp only [w63_s3, w8BytesB]
      try simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes ∗ rest) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _
    (refold_words63_off base o0 o1 o2 o3 c ho1 ho2 ho3 h0 h1 h2 h3))) hk

@[expose] def w57_s0 (c : Words57) : List (BitVec 8) :=
  w8BytesB c.b0 ++
    (((leBytes64 c.b1.w0 ++ leBytes64 c.b1.w1) ++ (leBytes64 c.b1.w2 ++ leBytes64 c.b1.w3)) ++
      ((leBytes64 c.b1.w4 ++ leBytes64 c.b1.w5) ++ leBytes64 c.b1.w6))

@[expose] def w57_s1 (c : Words57) : List (BitVec 8) :=
  (leBytes64 c.b1.w7 ++ w8BytesB c.b2) ++ w8BytesB c.b3

@[expose] def w57_s2 (c : Words57) : List (BitVec 8) := w8BytesB c.b4 ++ w8BytesB c.b5

@[expose] def w57_s3 (c : Words57) : List (BitVec 8) := w8BytesB c.b6 ++ leBytes64 c.w0

@[simp] theorem w57_s0_length (c : Words57) : (w57_s0 c).length = 120 := by
  dsimp only [w57_s0]; simp

@[simp] theorem w57_s1_length (c : Words57) : (w57_s1 c).length = 136 := by
  dsimp only [w57_s1]; simp

@[simp] theorem w57_s2_length (c : Words57) : (w57_s2 c).length = 128 := by
  dsimp only [w57_s2]; simp

@[simp] theorem w57_s3_length (c : Words57) : (w57_s3 c).length = 72 := by
  dsimp only [w57_s3]; simp

theorem ptsTo_words57_off (base : BitVec 64) (o0 o1 o2 o3 : Nat) (c : Words57)
    (ho1 : o0 + 120 = o1) (ho2 : o1 + 136 = o2) (ho3 : o2 + 128 = o3) :
    ptsTo (base + BitVec.ofNat 64 o0) .full c.toBytes =
      (ptsTo (base + BitVec.ofNat 64 o0) .full (w57_s0 c) ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full (w57_s1 c) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full (w57_s2 c) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full (w57_s3 c)) := by
  have hb : c.toBytes = w57_s0 c ++ (w57_s1 c ++ (w57_s2 c ++ w57_s3 c)) := by
    dsimp only [Words57.toBytes, Words8.toBytes, w57_s0, w57_s1, w57_s2, w57_s3, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_off base o0 o1 (w57_s0 c) _ (by simp [ho1]) (by simp),
      ← ptsTo_merge_off base o1 o2 (w57_s1 c) _ (by simp [ho2]) (by simp),
      ← ptsTo_merge_off base o2 o3 (w57_s2 c) (w57_s3 c) (by simp [ho3]) (by simp)]

@[expose] def sp53_s0 (wHead : BitVec 64) (c : Words53) : List (BitVec 8) :=
  ((leBytes64 wHead ++ w8BytesB c.b0) ++ w8BytesB c.b1) ++
    ((leBytes64 c.b2.w0 ++ leBytes64 c.b2.w1) ++ leBytes64 c.b2.w2)

@[expose] def sp53_s1 (c : Words53) : List (BitVec 8) :=
  (((leBytes64 c.b2.w3 ++ leBytes64 c.b2.w4) ++
    (leBytes64 c.b2.w5 ++ (leBytes64 c.b2.w6 ++ leBytes64 c.b2.w7))) ++ w8BytesB c.b3) ++
  (((leBytes64 c.b4.w0 ++ leBytes64 c.b4.w1) ++ (leBytes64 c.b4.w2 ++ leBytes64 c.b4.w3)) ++
    (leBytes64 c.b4.w4 ++ (leBytes64 c.b4.w5 ++ leBytes64 c.b4.w6)))

@[expose] def sp53_s2 (c : Words53) : List (BitVec 8) :=
  (leBytes64 c.b4.w7 ++ w8BytesB c.b5) ++
  (((leBytes64 c.w0 ++ leBytes64 c.w1) ++ (leBytes64 c.w2 ++ leBytes64 c.w3)) ++ leBytes64 c.w4)

@[simp] theorem sp53_s0_length (wHead : BitVec 64) (c : Words53) : (sp53_s0 wHead c).length = 160 := by
  dsimp only [sp53_s0]; simp

@[simp] theorem sp53_s1_length (c : Words53) : (sp53_s1 c).length = 160 := by
  dsimp only [sp53_s1]; simp

@[simp] theorem sp53_s2_length (c : Words53) : (sp53_s2 c).length = 112 := by
  dsimp only [sp53_s2]; simp

theorem ptsTo_sp53_split (spF : BitVec 64) (wHead : BitVec 64) (c : Words53) :
    ptsTo spF .full (leBytes64 wHead ++ c.toBytes) =
      (ptsTo spF .full (sp53_s0 wHead c) ∗
       ptsTo (spF + 160#64) .full (sp53_s1 c) ∗
       ptsTo (spF + 320#64) .full (sp53_s2 c)) := by
  have hb : leBytes64 wHead ++ c.toBytes = sp53_s0 wHead c ++ (sp53_s1 c ++ sp53_s2 c) := by
    dsimp only [Words53.toBytes, Words8.toBytes, sp53_s0, sp53_s1, sp53_s2, w8BytesB]
    simp only [List.append_assoc]
  rw [hb,
      ← ptsTo_merge_zero spF 160 (sp53_s0 wHead c) _ (by simp) (by simp),
      ← ptsTo_merge_off spF 160 320 (sp53_s1 c) (sp53_s2 c) (by simp) (by simp)]

theorem reclaim_sp53_split (spF : BitVec 64) {s0 s1 s2 : List (BitVec 8)}
    (h0 : s0.length = 160) (h1 : s1.length = 160) (h2 : s2.length = 112) :
    (ptsTo spF .full s0 ∗ ptsTo (spF + 160#64) .full s1 ∗ ptsTo (spF + 320#64) .full s2) ⊢
      |==> ptsToUninit spF 0x1b0 := by
  have ha := bupd_uninit_join_off spF (o1 := 160) (o2 := 320) (n1 := 160) (n2 := 112) (n := 272)
    (bupd_uninit_ptsTo _ _ h1) (bupd_uninit_ptsTo _ _ h2)
  exact bupd_uninit_join_zero spF (n1 := 160) (n2 := 272) (n := 0x1b0)
    (bupd_uninit_ptsTo _ _ h0) ha

theorem reaches_reclaim_sp53 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (spF : BitVec 64) {s0 s1 s2 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢ (ptsTo spF .full s0 ∗ ptsTo (spF + 160#64) .full s1 ∗
      ptsTo (spF + 320#64) .full s2) ∗ rest := by sep_frame; try exact Entails.rfl)
    (h0 : s0.length = 160 := by simp)
    (h1 : s1.length = 160 := by simp)
    (h2 : s2.length = 112 := by simp)
    (hk : Reaches onExit pc (ptsToUninit spF 0x1b0 ∗ rest) post) :
    Reaches onExit pc Pall post :=
  reaches_bupd_focus (reclaim_sp53_split spF h0 h1 h2) hk hperm

/-! ## 2. Shared `0x05d4` Drop Exit & `0x2ccc` `Ok`-Epilogue Finishers (`504` B & `880` B) -/

theorem exit_0x05d4_drop_ct1Recv {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed physAvail slotsAvail : Nat)
    (outPtr selfPtr selfTag epMsg : BitVec 64)
    (dropSt : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (selfTail : List (BitVec 8)) (sp53 : Words53)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 a90Bs : List (BitVec 8))
    {postRest : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hdrop_sn : deps.dropCt1RecvSN ≤ stackNeed - 0x10a0)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx0 : r.x0 = selfPtr + 8#64)
    (hx19 : r.x19 = outPtr) (hx24 : r.x24 = epMsg)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (htail : selfTail.length = 416)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven5e8 : pl.veneerAt statesRecvAtom.id 0x5e8 = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x5d4#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full selfTag ∗
       ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full dropSt ∗
       ptsTo (selfPtr + 0x200#64) .full selfTail ∗
       ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
       ptsTo ((rb.sp - 0x10a0#64) + 0xa90#64) .full a90Bs ∗
       ptsToUninit ((rb.sp - 0x10a0#64) + 0xaa0#64) 0x560 ∗
       FrameSavedOwn rb stackNeed ∗
       m.Heap physAvail slotsAvail ∗ postRest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.error (.err (.epochOutOfRange epMsg))) ∗
          ptsToUninit selfPtr 0x3a0 ∗
          m.Heap pa sa ∗ postRest)) := by
  refine reaches_with_subAtom statesRecvAtom keysSampledEntrySubAtom 0x53c 0x98 hcode rfl
    keysSampledEntrySubAtom_ok fun hsub _ liftAtom => ?_
  have hvenSub : (shiftAtomPl pl statesRecvAtom.id keysSampledEntrySubAtom.id 0x53c).veneerAt
      keysSampledEntrySubAtom.id 0xac = none := shiftAtomPl_veneer_none rfl hven5e8
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hself8_bnd : (selfPtr + 8#64).toNat + 0x1f8 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  refine reaches_prep_epochOutOfRange_out outPtr (fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hr : r = { r with sp := rb.sp - 0x10a0#64, x0 := selfPtr + 8#64, x19 := outPtr, x24 := epMsg } := by
    cases r; dsimp only at hrsp hx0 hx19 hx24 ⊢; subst hrsp hx0 hx19 hx24; rfl
  rw [hr]
  unfold FrameSavedOwn
  sym_steps 5
  sym_call (liftAtom (deps.drop_chunked_ct1_recv_ok (selfPtr + 8#64) dropSt physAvail slotsAvail) (by decide))
  sym_steps 1
  have hpc_ret : (shiftAtomPl pl statesRecvAtom.id keysSampledEntrySubAtom.id 0x53c).atomAddr
      keysSampledEntrySubAtom.id + 0x2848#64 = pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ret]
  refine reaches_open_exists (fun paAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (physAvail ≤ paAfter) fun hpaAfter => ?_
  let spF := rb.sp - 0x10a0#64
  have hself_rec : (ptsToU64 selfPtr .full selfTag ∗ ptsToUninit (selfPtr + 8#64) 0x1f8 ∗
      ptsTo (selfPtr + 0x200#64) .full selfTail) ⊢ |==> ptsToUninit selfPtr 0x3a0 := by
    have h2 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 0x200) (n1 := 0x1f8) (n2 := 416) (n := 920)
      (bupd_intro _) (bupd_uninit_ptsTo _ _ htail)
    exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 0x3a0) (bupd_uninit_u64 _ _) h2
  refine reaches_bupd_focus hself_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hstk_rec : (ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380 ∗
      ptsTo (spF + 0xa90#64) .full a90Bs ∗ ptsToUninit (spF + 0xaa0#64) 0x560) ⊢
      |==> ptsToUninit spF 0x1000 := by
    have ha := bupd_uninit_join_off spF (o1 := 0xa90) (o2 := 0xaa0) (n1 := 16) (n2 := 0x560) (n := 0x570)
      (bupd_uninit_ptsTo _ _ ha90) (bupd_intro _)
    have hb := bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) ha
    have hc := bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) hb
    have hd := bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 496) (n2 := 0xc60) (n := 0xe50)
      (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390) hc
    exact bupd_uninit_join_zero spF (n1 := 0x1b0) (n2 := 0xe50) (n := 0x1000)
      (bupd_uninit_ptsTo spF _ (by simp)) hd
  refine reaches_bupd_focus hstk_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hout_pack :
      (ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗
       ptsTo (outPtr + 8#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64))] ∗
       ptsTo (outPtr + 9#64) .full pad7 ∗
       ptsTo (outPtr + 16#64) .full (leBytes64 epMsg) ∗
       ptsTo (outPtr + 24#64) .full pad8 ∗
       ptsTo (outPtr + 32#64) .full tail928) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) :=
    pack_epochOutOfRange_result (F := F) m.Block outPtr epMsg pad7 pad8 tail928 hout_bnd hp7 hp8 ht928
  have hpost_ex :
      (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
       ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter slotsAvail ∗ postRest) ⊢
      ∃ₛ pa sa : Nat,
        ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
        ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest := by
    refine Entails.trans ?_ (sepExists_intro _ paAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨hpaAfter, Nat.le_refl _⟩ Entails.rfl
  exact states_recv_apply_ret rb stackNeed hsp16 hsp_bnd hstk hcode
    (postOut := ∃ₛ pa sa : Nat,
      ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
      StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.error (.err (.epochOutOfRange epMsg))) ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)
    (by unfold FrameSavedOwn; sep_rw [hout_pack]; sep_rw [hpost_ex]; sep_cancel) rfl

/-- Shared `0x2ccc` finisher for `Ok({ key := none, state := stOut })` with a `504`-byte payload. -/
theorem finish_0x2ccc_504_none {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr tag : BitVec 64) (stOut : States spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {postRest : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64)
    (hx21 : r.x21 = tag) (hx22 : r.x22 = vecNoneNicheWord)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hpay_len : payloadBs.length = 504)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpay_eq : epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390 = payloadBs)
    (hbuild : ∀ tail416 : List (BitVec 8), tail416.length = 416 →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
       ptsTo (outPtr + 0x200#64) .full tail416) ⊢ StatesOwn m.Block outPtr .full stOut)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0xc60 ∗
       FrameSavedOwn rb stackNeed ∗
       (Hpay ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := stOut }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine states_recv_ok_epilogue deps rb r stackNeed outPtr w1b0 w1b8 w1c0 w1c8
    b1d0 b1e0 w200 b210 b390 hsp16 hsp_bnd hstk hrsp hx19 hx12 hout_al hout_bnd
    hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_
  let fullBs := epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
  have hfull : fullBs.length = 928 := epilogueStateBytes_length r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
    hb1e0 hb210 hb390
  have hpref : fullBs.take 512 = leBytes64 tag ++ payloadBs := by
    dsimp only [fullBs]
    rw [epilogueStateBytes_take_512 r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 hb390, hx21, hpay_eq]
  have hst := pack_tagged_statesOwn m.Block outPtr tag 504 stOut fullBs payloadBs Hpay
    hfull (by decide) hpay_len hpref (hbuild (fullBs.drop 512) (by simp [hfull]))
  have hsec : ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ⊢
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := by
    rw [hx22]
    exact pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) r.x20 b1d0
      (add_ofNat_bound (by omega)) hb1d0
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by
    sep_rw [hsec]
    exact Entails.trans (by sep_perm : _ ⊢ (ptsTo outPtr .full fullBs ∗ Hpay) ∗
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest)
      (sepConj_mono_left _ hst)) ?_
  refine Entails.trans ?_ (sepExists_intro _ paAfter)
  refine Entails.trans ?_ (sepExists_intro _ saAfter)
  dsimp only [StatesRecvResultOwn]
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)

/-- Shared `0x2ccc` finisher for `Ok({ key := none, state := stOut })` with an `880`-byte payload. -/
theorem finish_0x2ccc_880_none {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr tag : BitVec 64) (stOut : States spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {postRest : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hrsp : r.sp = rb.sp - 0x10a0#64)
    (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64)
    (hx21 : r.x21 = tag) (hx22 : r.x22 = vecNoneNicheWord)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hpay_len : payloadBs.length = 880)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hpay_eq : epiloguePayload880 r w1b0 w1b8 w1c0 w1c8 b210 b390 = payloadBs)
    (hbuild : ∀ tail40 : List (BitVec 8), tail40.length = 40 →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
       ptsTo (outPtr + 0x378#64) .full tail40) ⊢ StatesOwn m.Block outPtr .full stOut)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0xc60 ∗
       FrameSavedOwn rb stackNeed ∗
       (Hpay ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := stOut }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine states_recv_ok_epilogue deps rb r stackNeed outPtr w1b0 w1b8 w1c0 w1c8
    b1d0 b1e0 w200 b210 b390 hsp16 hsp_bnd hstk hrsp hx19 hx12 hout_al hout_bnd
    hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_
  let fullBs := epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
  have hfull : fullBs.length = 928 := epilogueStateBytes_length r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390
    hb1e0 hb210 hb390
  have hpref : fullBs.take 888 = leBytes64 tag ++ payloadBs := by
    dsimp only [fullBs]
    rw [epilogueStateBytes_take_888 r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 hb210 hb390, hx21, hpay_eq]
  have hst := pack_tagged_statesOwn m.Block outPtr tag 880 stOut fullBs payloadBs Hpay
    hfull (by decide) hpay_len hpref (hbuild (fullBs.drop 888) (by simp [hfull]))
  have hsec : ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ⊢
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := by
    rw [hx22]
    exact pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) r.x20 b1d0
      (add_ofNat_bound (by omega)) hb1d0
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans (by
    sep_rw [hsec]
    exact Entails.trans (by sep_perm : _ ⊢ (ptsTo outPtr .full fullBs ∗ Hpay) ∗
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
      ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest)
      (sepConj_mono_left _ hst)) ?_
  refine Entails.trans ?_ (sepExists_intro _ paAfter)
  refine Entails.trans ?_ (sepExists_intro _ saAfter)
  dsimp only [StatesRecvResultOwn]
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm)

/-! ## 3. Shared `StatesOwn` Builders (`HeaderSent`, `Ct1Received`, `EkSentCt1Received`) -/

theorem build_headerSent_state {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hrec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hpay) ⊢ ChunkedHeaderSentOwn block dst .full s)
    (tail40 : List (BitVec 8)) (ht40 : tail40.length = 40) :
    (ptsToU64 outPtr .full 4#64 ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
     ptsTo (outPtr + 0x378#64) .full tail40) ⊢ StatesOwn block outPtr .full (.headerSent s) := by
  unfold StatesOwn
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  refine pure_sepConj_intro_left ⟨by omega, ht40⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (hrec (outPtr + 8#64) (add_ofNat_bound (by omega))))

theorem build_ct1Recv_state {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hrec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hpay) ⊢ ChunkedCt1ReceivedOwn block dst .full s)
    (tail416 : List (BitVec 8)) (ht416 : tail416.length = 416) :
    (ptsToU64 outPtr .full 5#64 ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
     ptsTo (outPtr + 0x200#64) .full tail416) ⊢ StatesOwn block outPtr .full (.ct1Received s) := by
  unfold StatesOwn
  refine Entails.trans ?_ (sepExists_intro _ tail416)
  refine pure_sepConj_intro_left ⟨by omega, ht416⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (hrec (outPtr + 8#64) (add_ofNat_bound (by omega))))

theorem build_ekSentCt1_state {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hrec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full payloadBs ∗ Hpay) ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s)
    (tail416 : List (BitVec 8)) (ht416 : tail416.length = 416) :
    (ptsToU64 outPtr .full 6#64 ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
     ptsTo (outPtr + 0x200#64) .full tail416) ⊢ StatesOwn block outPtr .full (.ekSentCt1Received s) := by
  unfold StatesOwn
  refine Entails.trans ?_ (sepExists_intro _ tail416)
  refine pure_sepConj_intro_left ⟨by omega, ht416⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (hrec (outPtr + 8#64) (add_ofNat_bound (by omega))))

theorem apply_exit_0x05d4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor physAvail slotsAvail : Nat)
    (outPtr selfPtr selfTag epMsg : BitVec 64)
    (dropSt : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (selfTail : List (BitVec 8)) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      ptsToU64 selfPtr .full selfTag ∗
      ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full dropSt ∗
      ptsTo (selfPtr + 0x200#64) .full selfTail ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 0xa90#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 0xaa0#64) 0x560 ∗
      FrameSavedOwn rb stackNeed ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed) (hdrop_sn : deps.dropCt1RecvSN ≤ stackNeed - 0x10a0)
    (hpa0 : physFloor ≤ physAvail) (hsa0 : slotsFloor ≤ slotsAvail)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) (htail : selfTail.length = 416)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven5e8 : pl.veneerAt statesRecvAtom.id 0x5e8 = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx0 : r.x0 = selfPtr + 8#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx24 : r.x24 = epMsg := by rfl)
    (ha90 : a90Bs.length = 16 := by first | assumption | simp) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x5d4#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.error (.err (.epochOutOfRange epMsg))) ∗
          ptsToUninit selfPtr 0x3a0 ∗
          m.Heap pa sa ∗ postRest)) :=
  Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_mono fun pa => sepExists_mono fun sa =>
          pure_sepConj_elim_left fun h : physAvail ≤ pa ∧ slotsAvail ≤ sa =>
            pure_sepConj_intro_left ⟨Nat.le_trans hpa0 h.1, Nat.le_trans hsa0 h.2⟩ Entails.rfl)))))
    (Reaches.mono_pre hperm (exit_0x05d4_drop_ct1Recv deps rb r stackNeed physAvail slotsAvail
      outPtr selfPtr selfTag epMsg dropSt selfTail sp53 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 a90Bs
      hsp16 hsp_bnd hstk hdrop_sn hrsp hx0 hx19 hx24 hout_al hout_bnd hself_bnd htail
      hb1d0 hb1e0 hb210 hb390 ha90 hcode hven5e8))

theorem apply_finish_504_none {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr tag : BitVec 64) (stOut : States spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 : List (BitVec 8)) {b390 : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0xc60 ∗
      FrameSavedOwn rb stackNeed ∗
      (Hpay ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hpay_len : payloadBs.length = 504)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376)
    (hbuild : ∀ tail416 : List (BitVec 8), tail416.length = 416 →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
       ptsTo (outPtr + 0x200#64) .full tail416) ⊢ StatesOwn m.Block outPtr .full stOut)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx12 : r.x12 = outPtr + 0x108#64 := by rfl)
    (hx21 : r.x21 = tag := by rfl)
    (hx22 : r.x22 = vecNoneNicheWord := by rfl)
    (hb390 : b390.length = 16 := by first | assumption | simp)
    (hpay_eq : epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390 = payloadBs := by
      dsimp only [epiloguePayload504, epiloguePayload456, Words63.toBytes, Words8.toBytes]
      simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc]) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := stOut }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) :=
  Reaches.mono_pre hperm (finish_0x2ccc_504_none deps rb r stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr tag stOut payloadBs Hpay w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hsp16 hsp_bnd hstk hrsp hx19 hx12 hx21 hx22 hout_al hout_bnd hpa hsa hpay_len
    hb1d0 hb1e0 hb210 hb390 hpay_eq hbuild hcode hven2d5c)

theorem apply_finish_880_none {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr tag : BitVec 64) (stOut : States spqrPolyApi (spqrAuthApi F))
    (payloadBs : List (BitVec 8)) (Hpay : SepProp)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 : List (BitVec 8)) {b390 : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit (rb.sp - 0x10a0#64) 0x1b0 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0xc60 ∗
      FrameSavedOwn rb stackNeed ∗
      (Hpay ∗ ptsToUninit selfPtr 0x3a0 ∗ m.Heap paAfter saAfter ∗ postRest))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hpay_len : payloadBs.length = 880)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376)
    (hbuild : ∀ tail40 : List (BitVec 8), tail40.length = 40 →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payloadBs ∗ Hpay) ∗
       ptsTo (outPtr + 0x378#64) .full tail40) ⊢ StatesOwn m.Block outPtr .full stOut)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl)
    (hx19 : r.x19 = outPtr := by rfl)
    (hx12 : r.x12 = outPtr + 0x108#64 := by rfl)
    (hx21 : r.x21 = tag := by rfl)
    (hx22 : r.x22 = vecNoneNicheWord := by rfl)
    (hb390 : b390.length = 16 := by first | assumption | simp)
    (hpay_eq : epiloguePayload880 r w1b0 w1b8 w1c0 w1c8 b210 b390 = payloadBs := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456,
        Words63.toBytes, Words8.toBytes]
      simp only [leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc]) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2ccc#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := stOut }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) :=
  Reaches.mono_pre hperm (finish_0x2ccc_880_none deps rb r stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr tag stOut payloadBs Hpay w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hsp16 hsp_bnd hstk hrsp hx19 hx12 hx21 hx22 hout_al hout_bnd hpa hsa hpay_len
    hb1d0 hb1e0 hb210 hb390 hpay_eq hbuild hcode hven2d5c)

theorem reaches_statesRecv_post {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {P : SepProp} {rb : MachineRegs} {stackNeed : Nat}
    {Ppure : Nat → Nat → Prop} {R S M : SepProp} {heap : Nat → Nat → SepProp} {L : SepProp}
    (h : Reaches onExit entry P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat, ⌜Ppure pa sa⌝ ∗ R ∗ S ∗ heap pa sa ∗ (M ∗ L)))) :
    Reaches onExit entry P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat, ⌜Ppure pa sa⌝ ∗ R ∗ S ∗ M ∗ heap pa sa ∗ L)) :=
  Reaches.mono_post
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_mono fun _ => sepExists_mono fun _ => by sep_perm)))))
    h

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
