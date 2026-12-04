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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux

/-!
# SPQR v1.6.0 `States::recv` `SendEk::KeysSampled` `.ct1` Call Helpers (`StatesRecvArmSendEkKeysAux`)

Pre-call staging (`0x1518..0x15d4`), `KeysSampled::recv_ct1_chunk` call (`0x15d4`), and post-call
`880`-byte `HeaderSent` assembly (`0x15d8..0x2ccc`) for `arm_keysSampled_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeysAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  bupd_intro
)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Chunk MlKem spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (ChunkOwn PolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedHeaderSentOwn ChunkedHeaderSentOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (DecoderRecvWf relocatable_chunkedHeaderSentOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts
  keysSampledRecvCt1ChunkSpec_frameX16 keysSampledRecvCt1ChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed sp_sub_add_bnd_al8 memcpy_pure
  leBytes128_append64_simp bs_split ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_reloc_focus
  reaches_mat_uninit_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_join_off
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  spF_mod16 FrameSavedOwn EpilogueStageOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (
  keysSampledPreCallSubAtom keysSampledPreCallSubAtom_ok
  keysSampledPost1SubAtom keysSampledPost1SubAtom_ok
  keysSampledPost2SubAtom keysSampledPost2SubAtom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (
  Words8 Words53 Words63 bs_words2 bs_words63
  Words53.toBytes_length Words63.toBytes_length
  epiloguePayload456 epiloguePayload504 epiloguePayload880
  reaches_pure_in
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (
  reaches_subAtom_in w8BytesB
  w63_s0 w63_s1 w63_s2 w63_s3
  ptsTo_words63_off
  extract_append64_lo extract_append64_hi reaches_refold_words63
  sp53_s0 sp53_s1 sp53_s2 ptsTo_sp53_split reaches_reclaim_sp53
  apply_finish_880_none build_headerSent_state
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  keysSampledRecvCt1ChunkSpec_frameX16 keysSampledRecvCt1ChunkSpec_frameX30
  Words53.toBytes_length Words63.toBytes_length

attribute [local irreducible]
  PolyEncoderOwn UnchunkedHeaderSentOwn ChunkedHeaderSentOwn
  StatesRecvResultOwn ChunkOwn

theorem word128_off16 (w0 w1 w2 w3 : BitVec 64) :
    word128OfBytesLE (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3))) 16 =
      w3 ++ w2 := by
  have h : leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ leBytes64 w3)) =
      leBytes128 (w1 ++ w0) ++ (leBytes64 w2 ++ leBytes64 w3) := by
    rw [leBytes128_append64_simp, List.append_assoc]
  rw [h, Carbon.word128OfBytesLE_append_leBytes128_sixteen]
  exact Carbon.word128OfBytesLE_leBytes64_append_leBytes64 w2 w3

private theorem reaches_merge4_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o0 o1 o2 o3 : Nat)
    {s0 s1 s2 s3 : List (BitVec 8)} (target : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢
      (ptsTo (base + BitVec.ofNat 64 o0) .full s0 ∗
       ptsTo (base + BitVec.ofNat 64 o1) .full s1 ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full s2 ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full s3) ∗ rest)
    (heq : s0 ++ (s1 ++ (s2 ++ s3)) = target)
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o0) .full target ∗ rest) post)
    (hl0 : s0.length = 128 := by simp [leBytes128]) (hl1 : s1.length = 128 := by simp [leBytes128])
    (hl2 : s2.length = 128 := by simp [leBytes128]) (hl3 : s3.length = 120 := by simp [leBytes128])
    (ho1 : o0 + 128 = o1 := by decide) (ho2 : o1 + 128 = o2 := by decide) (ho3 : o2 + 128 = o3 := by decide) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [ptsTo_merge_off base o2 o3 s2 s3 (by omega) (by omega),
      ptsTo_merge_off base o1 o2 s1 (s2 ++ s3) (by omega) (by simp [hl1, hl2, hl3]),
      ptsTo_merge_off base o0 o1 s0 (s1 ++ (s2 ++ s3)) (by omega) (by simp [hl0, hl1, hl2, hl3]), heq]
  exact hk

private def spillS0 (u0 u1 u2 u3 u4 u5 : BitVec 64) (q30 q40 q50 q60 q70 q80 q90 : BitVec 128) : List (BitVec 8) :=
  leBytes64 u0 ++ (leBytes64 u1 ++ (leBytes64 u2 ++ (leBytes64 u3 ++ (leBytes64 u4 ++
    (leBytes64 u5 ++ (leBytes128 q30 ++ (leBytes128 q40 ++ (leBytes128 q50 ++
      (leBytes128 q60 ++ (leBytes128 q70 ++ (leBytes128 q80 ++ leBytes128 q90)))))))))))
private def spillS2Pre (e0 e1 e2 e3 e4 e5 e6 e7 : BitVec 64) (q180 q190 : BitVec 128) (v0 v1 : BitVec 64) : List (BitVec 8) :=
  leBytes64 e0 ++ (leBytes64 e1 ++ (leBytes64 e2 ++ (leBytes64 e3 ++ (leBytes64 e4 ++
    (leBytes64 e5 ++ (leBytes64 e6 ++ (leBytes64 e7 ++
      (leBytes128 q180 ++ (leBytes128 q190 ++ (leBytes64 v0 ++ leBytes64 v1))))))))))
private def spillS1 (qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130 : BitVec 128) : List (BitVec 8) :=
  leBytes128 qa0 ++ (leBytes128 qb0 ++ (leBytes128 qc0 ++ (leBytes128 qd0 ++
    (leBytes128 qe0 ++ (leBytes128 qf0 ++ (leBytes128 q100 ++
      (leBytes128 q110 ++ (leBytes128 q120 ++ leBytes128 q130))))))))
private def spillS2 (q140 q150 q160 q170 q180 q190 q1a0 : BitVec 128) : List (BitVec 8) :=
  leBytes128 q140 ++ (leBytes128 q150 ++ (leBytes128 q160 ++
    (leBytes128 q170 ++ (leBytes128 q180 ++ (leBytes128 q190 ++ leBytes128 q1a0)))))

private theorem keysSampled_ct1_reload_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (hdr63 : Words63) (hdrHi : List (BitVec 8)) (Hhdr : SepProp)
    {u0 u1 u2 u3 u4 u5 : BitVec 64}
    {q30 q40 q50 q60 q70 q80 q90 qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130 : BitVec 128}
    {q140 q150 q160 q170 q180 q190 q1a0 q390 : BitVec 128}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 : List (BitVec 8)) {a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full hdr63.toBytes ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2312#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (rb.sp - 0x10a0#64) .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (spillS1 qa0 qb0 qc0 qd0 qe0 qf0 q100 q110 q120 q130) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full (spillS2 q140 q150 q160 q170 q180 q190 q1a0) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 (leBytes128 q390) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 504 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗ ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter) (hhi : hdrHi.length = 376)
    (hhdr_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (hdr63.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s')
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven16c4 : pl.veneerAt statesRecvAtom.id 0x16c4 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx0 : r.x0 = (rb.sp - 0x10a0#64) + 528#64 := by rfl)
    (hx1 : r.x1 = (rb.sp - 0x10a0#64) + 2312#64 := by (try rw [BitVec.add_assoc]); try rfl)
    (hx2 : r.x2 = 376#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hpay_eq :
      epiloguePayload880
        { rb with
          x2 := r.x27, x14 := r.x21, x15 := r.x23, x16 := r.x24, x17 := r.x25,
          x18 := r.x22, x20 := r.x20, x26 := r.x26, x28 := r.x28,
          simd := { rb.simd with
            v2 := qe0, v3 := q1a0, v8 := q110, v9 := q90, v10 := q80, v11 := q70,
            v12 := q60, v13 := q50, v14 := q40, v15 := q30, v16 := q150, v17 := q130,
            v18 := q100, v19 := qd0, v20 := q190, v21 := q180, v22 := q170, v23 := q160,
            v26 := q140, v27 := q120, v28 := qf0, v29 := qc0, v30 := qb0, v31 := qa0 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi (leBytes128 q390) =
      hdr63.toBytes ++ hdrHi) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x16c4#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := spF, x0 := spF + 528#64, x1 := spF + 2312#64, x2 := 376#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx0 hx1 hx2 hx19 ⊢; subst hrsp hx0 hx1 hx2 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom keysSampledPost1SubAtom 0x15d8 0xec hcode rfl
    keysSampledPost1SubAtom_ok fun _ liftSym2 _ => ?_
  have hven16c4Sub : (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8).veneerAt
      keysSampledPost1SubAtom.id 0xec = none := shiftAtomPl_veneer_none rfl hven16c4
  unfold EpilogueStageOwn
  refine reaches_bupd_focus (bupd_uninit_ptsTo ((rb.sp - 0x10a0#64) + 528#64) b210 hb210) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have h210_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x210) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  have h908_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x908) (sz := 376)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure hdrHi ((rb.sp - 0x10a0#64) + 528#64)
    ((rb.sp - 0x10a0#64) + 2312#64) 376#64 376 (by decide) hhi h210_al.1 h908_al.1
  have hmc_sn : 0 ≤ stackNeed - 4256 := Nat.zero_le _
  dsimp only [spF]; unfold FrameSavedOwn
  sym_call (liftSym2 (deps.memcpy_ok .full hdrHi))
  have hpc16c8 : (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8).atomAddr
      keysSampledPost1SubAtom.id + 0xf0#64 = pl.atomAddr statesRecvAtom.id + 0x16c8#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc16c8]
  refine reaches_subAtom_in statesRecvAtom keysSampledPost2SubAtom 0x16c8 0 hcode rfl
    keysSampledPost2SubAtom_ok fun _ _ _ => ?_
  dsimp only [spF, spillS0, spillS1, spillS2]
  sym_block 23
  have hpc2ccc : (shiftAtomPl pl statesRecvAtom.id keysSampledPost2SubAtom.id 0x16c8).atomAddr
      keysSampledPost2SubAtom.id + 0x1604#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2ccc]
  refine reaches_reclaim_sp53 spF
    (h0 := by simp [leBytes128]) (h1 := by simp [leBytes128]) (h2 := by simp [leBytes128]) (hk := ?_)
  have hstk_hi : (ptsToUninit (spF + 928#64) 504 ∗ ptsToUninit (spF + 1432#64) 376 ∗
      ptsTo (spF + 1808#64) .full hdr63.toBytes ∗ ptsTo (spF + 2312#64) .full hdrHi ∗
      ptsToUninit (spF + 2688#64) 16 ∗ ptsTo (spF + 2704#64) .full a90Bs ∗
      ptsToUninit (spF + 2720#64) 0x560) ⊢ |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have h1 := bupd_uninit_join_off spF (o1 := 2704) (o2 := 2720) (n1 := 16) (n2 := 0x560) (n := 0x570)
      (bupd_uninit_ptsTo _ a90Bs ha90) (bupd_intro _)
    have h2 := bupd_uninit_join_off spF (o1 := 2688) (o2 := 2704) (n1 := 16) (n2 := 0x570) (n := 1408)
      (bupd_intro _) h1
    have h3 := bupd_uninit_join_off spF (o1 := 2312) (o2 := 2688) (n1 := 376) (n2 := 1408) (n := 1784)
      (bupd_uninit_ptsTo _ hdrHi hhi) h2
    have h4 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 2312) (n1 := 504) (n2 := 1784) (n := 2288)
      (bupd_uninit_ptsTo _ hdr63.toBytes (by simp)) h3
    have h5 := bupd_uninit_join_off spF (o1 := 1432) (o2 := 1808) (n1 := 376) (n2 := 2288) (n := 2664)
      (bupd_intro _) h4
    exact bupd_uninit_join_off spF (o1 := 928) (o2 := 1432) (n1 := 504) (n2 := 2664) (n := 0xc60)
      (bupd_intro _) h5
  refine reaches_bupd_focus hstk_hi ?_ (hperm := by sep_frame; try exact Entails.rfl)
  exact apply_finish_880_none deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr 4#64 (.headerSent s') (hdr63.toBytes ++ hdrHi) Hhdr b1d0 b1e0 w200 hdrHi
    (by unfold EpilogueStageOwn FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa (by simp [hhi]) hb1d0 hb1e0 hhi
    (build_headerSent_state m.Block outPtr s' (hdr63.toBytes ++ hdrHi) Hhdr hout_bnd hhdr_rec)
    hcode hven2d5c
    (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_eq ⊢
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc] at hpay_eq ⊢
      exact hpay_eq)

private theorem keysSampled_ct1_mid_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (sp53 : Words53) (hdr63 : Words63) (hdrHi : List (BitVec 8)) (Hhdr : SepProp)
    {u0 u1 u2 u3 u4 u5 e0 e1 e2 e3 e4 e5 e6 e7 v0 v1 : BitVec 64}
    {q30 q40 q50 q60 q70 q80 q90 q180 q190 : BitVec 128}
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64}
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full (w63_s0 hdr63) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1936#64) .full (w63_s1 hdr63) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2064#64) .full (w63_s2 hdr63) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2192#64) .full (w63_s3 hdr63) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2312#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (rb.sp - 0x10a0#64) .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 320#64) .full (spillS2Pre e0 e1 e2 e3 e4 e5 e6 e7 q180 q190 v0 v1) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 504 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗ ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter) (hhi : hdrHi.length = 376)
    (hhdr_rec : ∀ dst, dst.toNat + 0x370 ≤ 2 ^ 64 →
      (ptsTo dst .full (hdr63.toBytes ++ hdrHi) ∗ Hhdr) ⊢ ChunkedHeaderSentOwn m.Block dst .full s')
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven16c4 : pl.veneerAt statesRecvAtom.id 0x16c4 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx0 : r.x0 = (rb.sp - 0x10a0#64) + 528#64 := by rfl)
    (hx1 : r.x1 = (rb.sp - 0x10a0#64) + 2312#64 := by (try rw [BitVec.add_assoc]); try rfl)
    (hx2 : r.x2 = 376#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hpay_pre :
      epiloguePayload880
        { rb with
          x2 := r.x27, x14 := r.x21, x15 := r.x23, x16 := r.x24, x17 := r.x25,
          x18 := r.x22, x20 := r.x20, x26 := r.x26, x28 := r.x28,
          simd := { rb.simd with
            v2 := hdr63.b6.w3 ++ hdr63.b6.w2, v3 := hdr63.b6.w7 ++ hdr63.b6.w6,
            v8 := r.simd.v1, v9 := q90, v10 := q80, v11 := q70,
            v12 := q60, v13 := q50, v14 := q40, v15 := q30,
            v16 := hdr63.b4.w3 ++ hdr63.b4.w2, v17 := hdr63.b4.w7 ++ hdr63.b4.w6,
            v18 := hdr63.b5.w3 ++ hdr63.b5.w2, v19 := hdr63.b5.w7 ++ hdr63.b5.w6,
            v20 := q190, v21 := q180, v22 := r.simd.v2, v23 := r.simd.v0,
            v26 := hdr63.b4.w1 ++ hdr63.b4.w0, v27 := hdr63.b4.w5 ++ hdr63.b4.w4,
            v28 := hdr63.b5.w1 ++ hdr63.b5.w0, v29 := hdr63.b5.w5 ++ hdr63.b5.w4,
            v30 := hdr63.b6.w1 ++ hdr63.b6.w0, v31 := hdr63.b6.w5 ++ hdr63.b6.w4 } }
        w1b0 w1b8 w1c0 w1c8 hdrHi (leBytes128 (hdr63.w5 ++ hdr63.w4)) =
      hdr63.toBytes ++ hdrHi) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1668#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  rcases bs_words2 hb390 with ⟨b390_0, b390_1, rfl⟩
  have hr : r = { r with
      sp := spF, x0 := spF + 528#64, x1 := spF + 2312#64, x2 := 376#64, x19 := outPtr } := by
    cases r; dsimp only at hrsp hx0 hx1 hx2 hx19 ⊢; subst hrsp hx0 hx1 hx2 hx19; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom keysSampledPost1SubAtom 0x15d8 0x90 hcode rfl
    keysSampledPost1SubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded keysSampledPost1SubAtom (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8) ∗
      regsOwn { r with sp := spF, x0 := spF + 528#64, x1 := spF + 2312#64, x2 := 376#64, x19 := outPtr } ∗
      ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
      ptsTo (spF + 320#64) .full (spillS2Pre e0 e1 e2 e3 e4 e5 e6 e7 q180 q190 v0 v1) ∗
      ptsTo (spF + 2064#64) .full (w63_s2 hdr63) ∗ ptsTo (spF + 2192#64) .full (w63_s3 hdr63) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 b390_0 ++ leBytes64 b390_1) ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsTo (spF + 1808#64) .full (w63_s0 hdr63) ∗ ptsTo (spF + 1936#64) .full (w63_s1 hdr63) ∗
        ptsTo (spF + 2312#64) .full hdrHi ∗ Hhdr ∗
        ptsTo spF .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
        ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
        ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
        ptsToUninit (spF + 928#64) 504 ∗ ptsToUninit (spF + 1432#64) 376 ∗
        ptsToUninit (spF + 2688#64) 16 ∗ ptsTo (spF + 2704#64) .full a90Bs ∗
        ptsToUninit (spF + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap paAfter saAfter ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo (spF + 1808#64) .full (w63_s0 hdr63) ∗ ptsTo (spF + 1936#64) .full (w63_s1 hdr63) ∗
      ptsTo (spF + 2312#64) .full hdrHi ∗ Hhdr ∗
      ptsTo spF .full (spillS0 u0 u1 u2 u3 u4 u5 q30 q40 q50 q60 q70 q80 q90) ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
      ptsToUninit (spF + 928#64) 504 ∗ ptsToUninit (spF + 1432#64) 376 ∗
      ptsToUninit (spF + 2688#64) 16 ∗ ptsTo (spF + 2704#64) .full a90Bs ∗
      ptsToUninit (spF + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest) = restBg
  dsimp only [spF, sp53_s1, spillS2Pre, w63_s2, w63_s3, w8BytesB]; simp only [List.append_assoc]
  sym_block 23
  simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
      ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
  subst hbg
  have hpc16c4 : (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8).atomAddr
      keysSampledPost1SubAtom.id + 0xec#64 = pl.atomAddr statesRecvAtom.id + 0x16c4#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc16c4]
  refine reaches_refold_words63 spF 1808 1936 2064 2192 hdr63 rfl rfl rfl (hk := ?_)
  refine keysSampled_ct1_reload_ok deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr s' hdr63 hdrHi Hhdr b1d0 b1e0 w200 b210
    (by dsimp only [spF, spillS0, spillS1, spillS2]; unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa hhi hhdr_rec hb1d0 hb1e0 hb210 ha90
    hcode hven16c4 hven2d5c (hpay_eq := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456] at hpay_pre ⊢; exact hpay_pre)

private theorem reaches_join2_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o1 o2 : Nat) {b1 b2 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : Pall ⊢ (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full b2) ∗ rest := by sep_frame; try exact Entails.rfl)
    (ho : o1 + b1.length = o2 := by simp [w8BytesB])
    (h64 : b1.length + b2.length ≤ 2 ^ 64 := by simp [w8BytesB])
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) ∗ rest) post) :
    Reaches onExit pc Pall post :=
  Reaches.mono_pre (Entails.trans hperm (Carbon.sepConj_mono_left _
    (Entails.of_eq (ptsTo_merge_off base o1 o2 b1 b2 ho h64)))) hk

set_option maxHeartbeats 800000 in
private theorem keysSampled_ct1_post_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed physFloor slotsFloor paAfter saAfter : Nat)
    (outPtr selfPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90Bs : List (BitVec 8)}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkedHeaderSentOwn m.Block ((rb.sp - 0x10a0#64) + 1808#64) .full s' ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 504 ∗ ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗ ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full a90Bs ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1808#64) (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 1808#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa : physFloor ≤ paAfter) (hsa : slotsFloor ≤ saAfter)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) (ha90 : a90Bs.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven16c4 : pl.veneerAt statesRecvAtom.id 0x16c4 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x15d8#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (∃ₛ pa sa : Nat,
          ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ postRest)) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have h710_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 880)
    (by decide) (by decide) (by decide) (by decide)
  refine reaches_reloc_focus (ptr := spF + 1808#64) (relocatable_chunkedHeaderSentOwn m.Block s')
    h710_al.1 (fun hdrBs Hhdr hhdr_len hhdr_rec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_split (n1 := 504) (n2 := 376) hhdr_len with ⟨hdrLo, hdrHi, hlo, hhi, rfl⟩
  rcases bs_words63 hlo with ⟨hdr63, rfl⟩
  have hsplit_hdr := ptsTo_merge_off spF 1808 2312 hdr63.toBytes hdrHi (by simp) (by simp [hhi])
  have hr : r = { r with sp := spF, x19 := outPtr, x20 := spF + 1808#64, x22 := spF + 1808#64 } := by
    cases r; dsimp only at hrsp hx19 hx20 hx22 ⊢; subst hrsp hx19 hx20 hx22; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom keysSampledPost1SubAtom 0x15d8 0 hcode rfl
    keysSampledPost1SubAtom_ok fun _ _ _ => ?_
  let s0a := leBytes64 0#64 ++ (leBytes64 sp53.b0.w0 ++ (leBytes64 sp53.b0.w1 ++
    (leBytes64 sp53.b0.w2 ++ (leBytes64 sp53.b0.w3 ++ leBytes64 sp53.b0.w4))))
  let s0b := leBytes64 sp53.b0.w5 ++ (leBytes64 sp53.b0.w6 ++ (leBytes64 sp53.b0.w7 ++
    (w8BytesB sp53.b1 ++ (leBytes64 sp53.b2.w0 ++ (leBytes64 sp53.b2.w1 ++ leBytes64 sp53.b2.w2)))))
  let s2a := leBytes64 sp53.b4.w7 ++ (leBytes64 sp53.b5.w0 ++ (leBytes64 sp53.b5.w1 ++
    (leBytes64 sp53.b5.w2 ++ (leBytes64 sp53.b5.w3 ++ (leBytes64 sp53.b5.w4 ++
      (leBytes64 sp53.b5.w5 ++ leBytes64 sp53.b5.w6))))))
  let s2b := leBytes64 sp53.b5.w7 ++ (leBytes64 sp53.w0 ++ (leBytes64 sp53.w1 ++
    (leBytes64 sp53.w2 ++ (leBytes64 sp53.w3 ++ leBytes64 sp53.w4))))
  let w3b := leBytes64 hdr63.w0 ++ (leBytes64 hdr63.w1 ++ (leBytes64 hdr63.w2 ++
    (leBytes64 hdr63.w3 ++ (leBytes64 hdr63.w4 ++ (leBytes64 hdr63.w5 ++ leBytes64 hdr63.w6)))))
  have hs0_sp : ptsTo spF .full (sp53_s0 0#64 sp53) =
      (ptsTo spF .full s0a ∗ ptsTo (spF + 48#64) .full s0b) := by
    dsimp only [sp53_s0, s0a, s0b, w8BytesB]; simp only [List.append_assoc]
    exact (ptsTo_merge_zero spF 48 s0a s0b (by simp [s0a]) (by simp [s0a, s0b, w8BytesB])).symm
  have hs2_sp : ptsTo (spF + 320#64) .full (sp53_s2 sp53) =
      (ptsTo (spF + 320#64) .full s2a ∗ ptsTo (spF + 384#64) .full s2b) := by
    dsimp only [sp53_s2, s2a, s2b, w8BytesB]; simp only [List.append_assoc]
    exact (ptsTo_merge_off spF 320 384 s2a s2b (by simp [s2a]) (by simp [s2a, s2b])).symm
  have hw3_sp : ptsTo (spF + 2192#64) .full (w63_s3 hdr63) =
      (ptsTo (spF + 2192#64) .full (w8BytesB hdr63.b6) ∗ ptsTo (spF + 2256#64) .full w3b) := by
    dsimp only [w63_s3, w3b]; simp only [List.append_assoc]
    exact (ptsTo_merge_off spF 2192 2256 (w8BytesB hdr63.b6) w3b (by simp [w8BytesB]) (by simp [w8BytesB, w3b])).symm
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_sp53_split spF 0#64 sp53)]
    sep_rw [Entails.of_eq hs0_sp]; sep_rw [Entails.of_eq hs2_sp]
    sep_rw [Entails.of_eq hsplit_hdr.symm]
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 1808 1936 2064 2192 hdr63 rfl rfl rfl)]
    sep_rw [Entails.of_eq hw3_sp]; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded keysSampledPost1SubAtom (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8) ∗
      regsOwn { r with sp := spF, x19 := outPtr, x20 := spF + 1808#64, x22 := spF + 1808#64 } ∗
      ptsTo (spF + 48#64) .full s0b ∗ ptsTo (spF + 384#64) .full s2b ∗
      ptsTo (spF + 1808#64) .full (w63_s0 hdr63) ∗ ptsTo (spF + 1936#64) .full (w63_s1 hdr63) ∗
      ptsTo (spF + 2256#64) .full w3b ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
        ptsTo spF .full s0a ∗ ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗
        ptsTo (spF + 320#64) .full s2a ∗
        ptsTo (spF + 2064#64) .full (w63_s2 hdr63) ∗ ptsTo (spF + 2192#64) .full (w8BytesB hdr63.b6) ∗
        ptsTo (spF + 2312#64) .full hdrHi ∗ Hhdr ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsTo (spF + 0x390#64) .full b390 ∗
        ptsToUninit (spF + 928#64) 504 ∗ ptsToUninit (spF + 1432#64) 376 ∗
        ptsToUninit (spF + 2688#64) 16 ∗ ptsTo (spF + 2704#64) .full a90Bs ∗
        ptsToUninit (spF + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
        m.Heap paAfter saAfter ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ptsTo spF .full s0a ∗ ptsTo (spF + 160#64) .full (sp53_s1 sp53) ∗ ptsTo (spF + 320#64) .full s2a ∗
      ptsTo (spF + 2064#64) .full (w63_s2 hdr63) ∗ ptsTo (spF + 2192#64) .full (w8BytesB hdr63.b6) ∗
      ptsTo (spF + 2312#64) .full hdrHi ∗ Hhdr ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsTo (spF + 0x390#64) .full b390 ∗
      ptsToUninit (spF + 928#64) 504 ∗ ptsToUninit (spF + 1432#64) 376 ∗
      ptsToUninit (spF + 2688#64) 16 ∗ ptsTo (spF + 2704#64) .full a90Bs ∗
      ptsToUninit (spF + 2720#64) 0x560 ∗ FrameSavedOwn rb stackNeed ∗
      m.Heap paAfter saAfter ∗ postRest) = restBg
  dsimp only [spF, s0b, s2b, w3b, w63_s0, w63_s1, w8BytesB]
  simp only [List.append_assoc]
  sym_block 36
  subst hbg
  have hpc1668 : (shiftAtomPl pl statesRecvAtom.id keysSampledPost1SubAtom.id 0x15d8).atomAddr
      keysSampledPost1SubAtom.id + 0x90#64 = pl.atomAddr statesRecvAtom.id + 0x1668#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc1668]
  refine reaches_join2_off spF 2192 2256 (h64 := by simp [w8BytesB]) (hk := ?_)
  refine reaches_join2_off spF 320 384
    (ho := by dsimp only [s2a]; simp) (h64 := by dsimp only [s2a]; simp) (hk := ?_)
  have hp0 : ptsTo spF .full s0a = ptsTo (spF + 0#64) .full s0a := by rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_rw [Entails.of_eq hp0]; exact Entails.rfl) ?_
  refine reaches_join2_off spF 0 48
    (ho := by dsimp only [s0a]; simp) (h64 := by dsimp only [s0a]; simp) (hk := ?_)
  rw [BitVec.add_zero]
  exact keysSampled_ct1_mid_ok deps rb stackNeed physFloor slotsFloor paAfter saAfter
    outPtr selfPtr s' sp53 hdr63 hdrHi Hhdr b1d0 b1e0 w200 b210 b390
    (by
      dsimp only [spF, s0a, s2a, spillS0, spillS2Pre, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
      simp only [List.append_assoc]
      simp only [(fun q xs => (List.append_assoc (leBytes64 (BitVec.extractLsb' 0 64 q)) (leBytes64 (BitVec.extractLsb' 64 64 q)) xs).symm :
          ∀ (q : BitVec 128) (xs : List (BitVec 8)), leBytes64 (BitVec.extractLsb' 0 64 q) ++ (leBytes64 (BitVec.extractLsb' 64 64 q) ++ xs) = leBytes128 q ++ xs)]
      unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hout_al hout_bnd hpa hsa hhi hhdr_rec hb1d0 hb1e0 hb210 hb390 ha90
    hcode hven16c4 hven2d5c
    (hpay_pre := by
      dsimp only [epiloguePayload880, epiloguePayload504, epiloguePayload456,
        Words63.toBytes, Words8.toBytes]
      set_option linter.unusedSimpArgs false in
      simp only [word128_off16, leBytes128_append, leBytes128_append64_simp,
        extract_append64_lo, extract_append64_hi, List.append_assoc])

private theorem keysSampled_ct1_do_call_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (physAvail slotsAvail : Nat)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (selfBs : List (BitVec 8)) (Hself : SepProp)
    (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90_0 a90_1 : BitVec 64}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗
      ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full selfBs ∗ Hself ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1432#64) 376 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 880 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2688#64) 16 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes64 a90_0 ++ leBytes64 a90_1) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hks_sn : contracts.keysSampledSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hs'_ok : s.recv_ct1_chunk s.uc.epoch chunk = .ok s')
    (hpn : contracts.keysSampledPN s ≤ physAvail) (hsln : contracts.keysSampledSlN s ≤ slotsAvail)
    (hks_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
      (ptsTo dst .full selfBs ∗ Hself) ⊢
        (PolyEncoderOwn m.Block dst .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full s.uc))
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven15d4 : pl.veneerAt statesRecvAtom.id 0x15d4 = none)
    (hven16c4 : pl.veneerAt statesRecvAtom.id 0x16c4 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx0 : r.x0 = (rb.sp - 0x10a0#64) + 1808#64 := by rfl)
    (hx1 : r.x1 = (rb.sp - 0x10a0#64) + 928#64 := by rfl) (hx2 : r.x2 = s.uc.epoch := by rfl)
    (hx3 : r.x3 = msgPtr + 10#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hx20 : r.x20 = (rb.sp - 0x10a0#64) + 1808#64 := by rfl)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 1808#64 := by rfl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x15d4#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - contracts.keysSampledPN s ≤ pa ∧ slotsAvail - contracts.keysSampledSlN s ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ (ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ postRest))) := by
  refine Reaches.mono_pre hperm ?_
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x0 := (rb.sp - 0x10a0#64) + 1808#64,
      x1 := (rb.sp - 0x10a0#64) + 928#64, x2 := s.uc.epoch, x3 := msgPtr + 10#64,
      x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 1808#64, x22 := (rb.sp - 0x10a0#64) + 1808#64 } := by
    cases r; dsimp only at hrsp hx0 hx1 hx2 hx3 hx19 hx20 hx22 ⊢
    subst hrsp hx0 hx1 hx2 hx3 hx19 hx20 hx22; rfl
  rw [hr]
  refine reaches_subAtom_in statesRecvAtom keysSampledPreCallSubAtom 0x1518 0xbc hcode rfl
    keysSampledPreCallSubAtom_ok fun _ _ liftAtom2 => ?_
  have hven15d4Sub : (shiftAtomPl pl statesRecvAtom.id keysSampledPreCallSubAtom.id 0x1518).veneerAt
      keysSampledPreCallSubAtom.id 0xbc = none := shiftAtomPl_veneer_none rfl hven15d4
  obtain ⟨h3a0_bnd, h3a0_m8⟩ := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h710_bnd, h710_m8⟩ := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 880)
    (by decide) (by decide) (by decide) (by decide)
  have hchunk_bnd : (msgPtr + 10#64).toNat + 34 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  have h1328 : ((rb.sp - 0x10a0#64) + 928#64) + 0x190#64 = (rb.sp - 0x10a0#64) + 1328#64 := by
    rw [BitVec.add_assoc]; rfl
  have h3a0_own := hks_rec ((rb.sp - 0x10a0#64) + 928#64) h3a0_bnd
  rw [h1328] at h3a0_own
  unfold FrameSavedOwn
  refine Reaches.mono_pre (by sep_rw [h3a0_own]; exact Entails.rfl) ?_
  sym_call (liftAtom2 (contracts.keys_sampled_ok ((rb.sp - 0x10a0#64) + 1808#64)
    ((rb.sp - 0x10a0#64) + 928#64) (msgPtr + 10#64)
    dqMsg s s.uc.epoch chunk s' physAvail slotsAvail) (by decide))
  have hpc15d8 : (shiftAtomPl pl statesRecvAtom.id keysSampledPreCallSubAtom.id 0x1518).atomAddr
      keysSampledPreCallSubAtom.id + 0xc0#64 = pl.atomAddr statesRecvAtom.id + 0x15d8#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc15d8]
  refine reaches_open_exists (fun paAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun saAfter => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in
    (physAvail - contracts.keysSampledPN s ≤ paAfter ∧
      slotsAvail - contracts.keysSampledSlN s ≤ saAfter ∧
      DecoderRecvWf s'.receiving_ct1)
    fun ⟨hpa, hsa, _⟩ => ?_
  have ha90Len : (leBytes64 a90_0 ++ leBytes64 a90_1).length = 16 := rfl
  exact keysSampled_ct1_post_ok deps rb (statesRecvStackNeed deps contracts)
    (physAvail - contracts.keysSampledPN s) (slotsAvail - contracts.keysSampledSlN s) paAfter saAfter
    outPtr selfPtr s' sp53 b1d0 b1e0 w200 b210 b390
    (by unfold FrameSavedOwn; sep_cancel)
    hsp hsp_bound hstk
    rfl rfl rfl rfl
    hout_al hout_bnd hpa hsa hb1d0 hb1e0 hb210 hb390 ha90Len
    hcode hven16c4 hven2d5c

theorem keysSampled_ct1_call_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall postRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (physAvail slotsAvail : Nat)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (chunk : Chunk)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (selfBs : List (BitVec 8)) (Hself : SepProp) (sp53 : Words53)
    {w1b0 w1b8 w1c0 w1c8 : BitVec 64} (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) {a90_0 a90_1 : BitVec 64}
    (hperm : Pall ⊢
      ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ Hself ∗
      ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 0x370 ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 1808#64) 0x380 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 2704#64) .full (leBytes64 a90_0 ++ leBytes64 a90_1) ∗
      ptsToUninit ((rb.sp - 0x10a0#64) + 2720#64) 0x560 ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ m.Heap physAvail slotsAvail ∗ postRest)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 0x10a0 ≤ rb.sp.toNat)
    (hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts)
    (hks_sn : contracts.keysSampledSN ≤ statesRecvStackNeed deps contracts - 0x10a0)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64) (hs'_ok : s.recv_ct1_chunk s.uc.epoch chunk = .ok s')
    (hpn : contracts.keysSampledPN s ≤ physAvail) (hsln : contracts.keysSampledSlN s ≤ slotsAvail)
    (hks_rec : ∀ dst, dst.toNat + 0x1f8 ≤ 2 ^ 64 → (ptsTo dst .full selfBs ∗ Hself) ⊢
      (PolyEncoderOwn m.Block dst .full s.sending_hdr ∗ UnchunkedHeaderSentOwn m.Block (dst + 0x190#64) .full s.uc))
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven15d4 : pl.veneerAt statesRecvAtom.id 0x15d4 = none)
    (hven16c4 : pl.veneerAt statesRecvAtom.id 0x16c4 = none)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrsp : r.sp = rb.sp - 0x10a0#64 := by rfl) (hx19 : r.x19 = outPtr := by rfl)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 1808#64 := by rfl) (hx23 : r.x23 = msgPtr := by rfl)
    (hx24 : r.x24 = s.uc.epoch := by rfl) (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 928#64 := by rfl)
    (hpay_eq : epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 (leBytes64 a90_0 ++ leBytes64 a90_1) = selfBs) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1518#64) Pall
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - contracts.keysSampledPN s ≤ pa ∧ slotsAvail - contracts.keysSampledSlN s ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := .headerSent s' }) ∗
          ptsToUninit selfPtr 0x3a0 ∗ m.Heap pa sa ∗ (ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ postRest))) := by
  refine Reaches.mono_pre hperm ?_
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  have hr : r = { r with
      sp := spF, x19 := outPtr, x22 := spF + 1808#64, x23 := msgPtr, x24 := s.uc.epoch, x25 := spF + 928#64 } := by
    cases r; dsimp only at hrsp hx19 hx22 hx23 hx24 hx25 ⊢; subst hrsp hx19 hx22 hx23 hx24 hx25; rfl
  rw [hr]
  refine reaches_split_uninit_focus (spF + 928#64) 504 376 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 1808#64) 880 16 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have h1432 : (spF + 928#64) + 504#64 = spF + 1432#64 := by rw [BitVec.add_assoc]; rfl
  have h2688 : (spF + 1808#64) + 880#64 = spF + 2688#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1432, h2688]
  refine reaches_mat_uninit_focus (spF + 928#64) 504 (fun stgBs hstg => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words63 hstg with ⟨stg63, rfl⟩
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (ptsTo_words63_off spF 928 1056 1184 1312 stg63 rfl rfl rfl)]; exact Entails.rfl) ?_
  refine reaches_subAtom_in statesRecvAtom keysSampledPreCallSubAtom 0x1518 0 hcode rfl
    keysSampledPreCallSubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by
    sep_perm : _ ⊢
      CodeAtomLoaded keysSampledPreCallSubAtom (shiftAtomPl pl statesRecvAtom.id keysSampledPreCallSubAtom.id 0x1518) ∗
      regsOwn { r with
        sp := spF, x19 := outPtr, x22 := spF + 1808#64, x23 := msgPtr, x24 := s.uc.epoch, x25 := spF + 928#64 } ∗
      ptsTo (spF + 928#64) .full (w63_s0 stg63) ∗ ptsTo (spF + 1056#64) .full (w63_s1 stg63) ∗
      ptsTo (spF + 1184#64) .full (w63_s2 stg63) ∗ ptsTo (spF + 1312#64) .full (w63_s3 stg63) ∗
      ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗ ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
      ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗ ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
      ptsTo (spF + 2704#64) .full (leBytes64 a90_0 ++ leBytes64 a90_1) ∗
      (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗ ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ Hself ∗
        ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ∗
        ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
        ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
        ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗ ptsTo (spF + 0x390#64) .full b390 ∗
        ptsToUninit (spF + 1432#64) 376 ∗ ptsToUninit (spF + 1808#64) 880 ∗
        ptsToUninit (spF + 2688#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560 ∗
        FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ m.Heap physAvail slotsAvail ∗ postRest)) ?_
  generalize hbg :
    (ctx ∗ ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 0x3a0 ∗
      ChunkOwn (msgPtr + 10#64) dqMsg chunk ∗ Hself ∗
      ptsTo spF .full (leBytes64 0#64 ++ sp53.toBytes) ∗
      ptsTo (spF + 0x1d0#64) .full b1d0 ∗ ptsTo (spF + 0x1e0#64) .full b1e0 ∗
      ptsToU64 (spF + 0x200#64) .full w200 ∗ ptsToUninit (spF + 0x208#64) 8 ∗
      ptsTo (spF + 0x210#64) .full b210 ∗ ptsToUninit (spF + 0x388#64) 8 ∗
      ptsTo (spF + 0x390#64) .full b390 ∗
      ptsToUninit (spF + 1432#64) 376 ∗ ptsToUninit (spF + 1808#64) 880 ∗
      ptsToUninit (spF + 2688#64) 16 ∗ ptsToUninit (spF + 2720#64) 0x560 ∗
      FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
      m.Heap physAvail slotsAvail ∗ postRest) = restBg
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]
  simp only [List.append_assoc]
  sym_block 47
  subst hbg
  have hpc15d4 : (shiftAtomPl pl statesRecvAtom.id keysSampledPreCallSubAtom.id 0x1518).atomAddr
      keysSampledPreCallSubAtom.id + 0xbc#64 = pl.atomAddr statesRecvAtom.id + 0x15d4#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc15d4]
  refine reaches_merge4_off (rb.sp - 0x10a0#64) 928 1056 1184 1312 selfBs
    (by sep_frame; try exact Entails.rfl)
    (by
      rw [← hpay_eq]
      dsimp only [epiloguePayload504, epiloguePayload456, leBytes128]
      simp only [extract_append64_lo, extract_append64_hi, List.append_assoc]) ?_
  exact keysSampled_ct1_do_call_ok deps contracts rb physAvail slotsAvail
    outPtr selfPtr msgPtr dqMsg s chunk s' selfBs Hself sp53 b1d0 b1e0 w200 b210 b390
    (by unfold EpilogueStageOwn; sep_cancel)
    hsp hsp_bound hstk hks_sn hout_al hout_bnd hmsg_bnd hs'_ok hpn hsln hks_rec
    hb1d0 hb1e0 hb210 hb390 hcode hven15d4 hven16c4 hven2d5c

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkKeysAux
