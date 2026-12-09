/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn

/-!
# SPQR v1.6.0 `States::recv` `SendEk` Shared Sub-Atoms & Word-Chain Infrastructure

Shared dead-code-free `CodeAtom` windows, word-chain decompositions, `epilogueStateBytes` prefix
theorems, `MessageOwn` tag splitters, and tail-call framing for the four `SendEk` arms in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem spqrPolyApi spqrAuthApi StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn ChunkOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_spqrByteVecOwn relocatable_authenticatorOwn relocatable_polyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn ChunkedCt1ReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed
  bs_split words64_split_8 bs_words1 bs_words4 ptsTo_merge_zero ptsTo_merge_off
  reaches_open_exists reaches_pure_focus reaches_reloc_focus
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (epilogueStateBytes)

/-! ## 1. Stack-Budget Bounds, Word Bundles, & `epilogueStateBytes` Prefixes -/

private theorem le_max_l {a b c : Nat} (h : a ≤ b) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_left b c)
private theorem le_max_r {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem sendEk_callee_stack_bounds {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : AtomSep.ObjLink.LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) :
    let sn := statesRecvStackNeed deps contracts
    0x10a0 ≤ sn ∧
    deps.dropHeaderSentSN ≤ sn - 0x10a0 ∧
    deps.dropCt1RecvSN ≤ sn - 0x10a0 ∧
    deps.dropEkSentCt1RecvSN ≤ sn - 0x10a0 ∧
    contracts.keysSampledSN ≤ sn - 0x10a0 ∧
    contracts.hdrSentSN ≤ sn - 0x10a0 ∧
    contracts.ct1RecvSN ≤ sn - 0x10a0 ∧
    contracts.ekSentCt1SN ≤ sn - 0x10a0 := by
  dsimp only [statesRecvStackNeed]
  rw [Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold statesRecvMaxCalleeSN
    repeat (first | exact le_max_l (Nat.le_refl _) | exact Nat.le_max_right _ _ | apply le_max_r)

structure Words8 where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64
  w6 : BitVec 64
  w7 : BitVec 64

@[expose] def Words8.toBytes (c : Words8) : List (BitVec 8) :=
  leBytes64 c.w0 ++ (leBytes64 c.w1 ++ (leBytes64 c.w2 ++ (leBytes64 c.w3 ++
    (leBytes64 c.w4 ++ (leBytes64 c.w5 ++ (leBytes64 c.w6 ++ leBytes64 c.w7))))))

@[simp] theorem Words8.toBytes_length (c : Words8) : c.toBytes.length = 64 := by
  dsimp only [Words8.toBytes]; simp

theorem bs_words8 {bs : List (BitVec 8)} (h : bs.length = 64) :
    ∃ c : Words8, bs = c.toBytes := by
  rcases words64_split_8 (n := 56) h with ⟨w0, r1, hr1, rfl⟩
  rcases words64_split_8 (n := 48) hr1 with ⟨w1, r2, hr2, rfl⟩
  rcases words64_split_8 (n := 40) hr2 with ⟨w2, r3, hr3, rfl⟩
  rcases words64_split_8 (n := 32) hr3 with ⟨w3, r4, hr4, rfl⟩
  rcases bs_words4 hr4 with ⟨w4, w5, w6, w7, rfl⟩
  exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, rfl⟩

theorem bs_words2 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ∃ w0 w1 : BitVec 64, bs = leBytes64 w0 ++ leBytes64 w1 := by
  rcases words64_split_8 (n := 8) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words1 hr1 with ⟨w1, rfl⟩; exact ⟨w0, w1, rfl⟩

theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
  rcases words64_split_8 (n := 16) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words2 hr1 with ⟨w1, w2, rfl⟩; exact ⟨w0, w1, w2, rfl⟩

theorem bs_words6 {bs : List (BitVec 8)} (h : bs.length = 48) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5)))) := by
  rcases bs_split (n1 := 24) (n2 := 24) h with ⟨b1, b2, h1, h2, rfl⟩
  rcases bs_words3 h1 with ⟨w0, w1, w2, rfl⟩
  rcases bs_words3 h2 with ⟨w3, w4, w5, rfl⟩
  exact ⟨w0, w1, w2, w3, w4, w5, by simp [List.append_assoc]⟩

theorem bs_words7 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ w0 w1 w2 w3 w4 w5 w6 : BitVec 64,
      bs = leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++
        (leBytes64 w3 ++ (leBytes64 w4 ++ (leBytes64 w5 ++ leBytes64 w6))))) := by
  rcases words64_split_8 (n := 48) h with ⟨w0, r1, hr1, rfl⟩
  rcases bs_words6 hr1 with ⟨w1, w2, w3, w4, w5, w6, rfl⟩
  exact ⟨w0, w1, w2, w3, w4, w5, w6, rfl⟩

structure Words50 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  w0 : BitVec 64
  w1 : BitVec 64

@[expose] def Words50.toBytes (c : Words50) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++
    (c.b4.toBytes ++ (c.b5.toBytes ++ (leBytes64 c.w0 ++ leBytes64 c.w1))))))

@[simp] theorem Words50.toBytes_length (c : Words50) : c.toBytes.length = 400 := by
  dsimp only [Words50.toBytes]; simp

theorem bs_words50 {bs : List (BitVec 8)} (h : bs.length = 400) :
    ∃ c : Words50, bs = c.toBytes := by
  rcases bs_split (n1 := 64) (n2 := 336) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 272) hr0 with ⟨x1, r1, hx1, hr1, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 208) hr1 with ⟨x2, r2, hx2, hr2, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 144) hr2 with ⟨x3, r3, hx3, hr3, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 80) hr3 with ⟨x4, r4, hx4, hr4, rfl⟩
  rcases bs_split (n1 := 64) (n2 := 16) hr4 with ⟨x5, r5, hx5, hr5, rfl⟩
  rcases bs_words8 hx0 with ⟨b0, rfl⟩; rcases bs_words8 hx1 with ⟨b1, rfl⟩
  rcases bs_words8 hx2 with ⟨b2, rfl⟩; rcases bs_words8 hx3 with ⟨b3, rfl⟩
  rcases bs_words8 hx4 with ⟨b4, rfl⟩; rcases bs_words8 hx5 with ⟨b5, rfl⟩
  rcases bs_words2 hr5 with ⟨w0, w1, rfl⟩
  exact ⟨⟨b0, b1, b2, b3, b4, b5, w0, w1⟩, rfl⟩

structure Words53 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64

@[expose] def Words53.toBytes (c : Words53) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++ (c.b4.toBytes ++
    (c.b5.toBytes ++ (leBytes64 c.w0 ++ (leBytes64 c.w1 ++
      (leBytes64 c.w2 ++ (leBytes64 c.w3 ++ leBytes64 c.w4)))))))))

@[simp] theorem Words53.toBytes_length (c : Words53) : c.toBytes.length = 424 := by
  dsimp only [Words53.toBytes]; simp

theorem bs_words53 {bs : List (BitVec 8)} (h : bs.length = 424) :
    ∃ c : Words53, bs = c.toBytes := by
  rcases bs_split (n1 := 400) (n2 := 24) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_words50 hx0 with ⟨p, rfl⟩
  rcases bs_words3 hr0 with ⟨w2, w3, w4, rfl⟩
  exact ⟨⟨p.b0, p.b1, p.b2, p.b3, p.b4, p.b5, p.w0, p.w1, w2, w3, w4⟩,
    by simp [Words50.toBytes, Words53.toBytes, List.append_assoc]⟩

structure Words57 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  b6 : Words8
  w0 : BitVec 64

@[expose] def Words57.toBytes (c : Words57) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++
    (c.b4.toBytes ++ (c.b5.toBytes ++ (c.b6.toBytes ++ leBytes64 c.w0))))))

@[simp] theorem Words57.toBytes_length (c : Words57) : c.toBytes.length = 456 := by
  dsimp only [Words57.toBytes]; simp

theorem bs_words57 {bs : List (BitVec 8)} (h : bs.length = 456) :
    ∃ c : Words57, bs = c.toBytes := by
  rcases bs_split (n1 := 400) (n2 := 56) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_words50 hx0 with ⟨p, rfl⟩
  rcases bs_words7 hr0 with ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩
  exact ⟨⟨p.b0, p.b1, p.b2, p.b3, p.b4, p.b5, ⟨p.w0, p.w1, u0, u1, u2, u3, u4, u5⟩, u6⟩,
    by simp [Words50.toBytes, Words57.toBytes, Words8.toBytes, List.append_assoc]⟩

structure Words63 where
  b0 : Words8
  b1 : Words8
  b2 : Words8
  b3 : Words8
  b4 : Words8
  b5 : Words8
  b6 : Words8
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64
  w6 : BitVec 64

@[expose] def Words63.toBytes (c : Words63) : List (BitVec 8) :=
  c.b0.toBytes ++ (c.b1.toBytes ++ (c.b2.toBytes ++ (c.b3.toBytes ++ (c.b4.toBytes ++
    (c.b5.toBytes ++ (c.b6.toBytes ++ (leBytes64 c.w0 ++ (leBytes64 c.w1 ++
      (leBytes64 c.w2 ++ (leBytes64 c.w3 ++ (leBytes64 c.w4 ++
        (leBytes64 c.w5 ++ leBytes64 c.w6))))))))))))

@[simp] theorem Words63.toBytes_length (c : Words63) : c.toBytes.length = 504 := by
  dsimp only [Words63.toBytes]; simp

theorem bs_words63 {bs : List (BitVec 8)} (h : bs.length = 504) :
    ∃ c : Words63, bs = c.toBytes := by
  rcases bs_split (n1 := 456) (n2 := 48) h with ⟨x0, r0, hx0, hr0, rfl⟩
  rcases bs_words57 hx0 with ⟨p, rfl⟩
  rcases bs_words6 hr0 with ⟨w1, w2, w3, w4, w5, w6, rfl⟩
  exact ⟨⟨p.b0, p.b1, p.b2, p.b3, p.b4, p.b5, p.b6, p.w0, w1, w2, w3, w4, w5, w6⟩,
    by simp [Words57.toBytes, Words63.toBytes, List.append_assoc]⟩

@[expose] def epiloguePayload456 (r : MachineRegs) (w1b8 w1c0 w1c8 : BitVec 64) : List (BitVec 8) :=
  leBytes64 r.x15 ++ (leBytes64 w1c8 ++ (leBytes64 r.x14 ++ (leBytes64 r.x17 ++
  (leBytes128 r.simd.v9 ++ (leBytes64 r.x16 ++ (leBytes128 r.simd.v10 ++
  (leBytes64 w1b8 ++ (leBytes128 r.simd.v11 ++ (leBytes64 r.x18 ++ (leBytes128 r.simd.v12 ++
  (leBytes64 r.x26 ++ (leBytes128 r.simd.v13 ++ (leBytes128 r.simd.v14 ++ (leBytes128 r.simd.v15 ++
  (leBytes128 r.simd.v8 ++ (leBytes128 r.simd.v20 ++ (leBytes128 r.simd.v21 ++ (leBytes128 r.simd.v22 ++
  (leBytes128 r.simd.v23 ++ (leBytes128 r.simd.v26 ++ (leBytes128 r.simd.v16 ++
  (leBytes128 r.simd.v27 ++ (leBytes128 r.simd.v17 ++ (leBytes128 r.simd.v28 ++
  (leBytes128 r.simd.v18 ++ (leBytes128 r.simd.v29 ++ (leBytes128 r.simd.v19 ++
  (leBytes128 r.simd.v30 ++ (leBytes128 r.simd.v2 ++ (leBytes128 r.simd.v31 ++
  (leBytes128 r.simd.v3 ++ leBytes64 w1c0)))))))))))))))))))))))))))))))

@[expose] def epiloguePayload504 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b390 : List (BitVec 8)) : List (BitVec 8) :=
  epiloguePayload456 r w1b8 w1c0 w1c8 ++
    (leBytes64 w1b0 ++ (leBytes64 r.x28 ++ (leBytes64 r.x20 ++ (b390 ++ leBytes64 r.x2))))

@[expose] def epiloguePayload880 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b210 b390 : List (BitVec 8)) : List (BitVec 8) :=
  epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390 ++ b210

theorem epiloguePayload456_length (r : MachineRegs) (w1b8 w1c0 w1c8 : BitVec 64) :
    (epiloguePayload456 r w1b8 w1c0 w1c8).length = 456 := by
  unfold epiloguePayload456; simp

theorem epiloguePayload504_length (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    {b390 : List (BitVec 8)} (h390 : b390.length = 16) :
    (epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390).length = 504 := by
  unfold epiloguePayload504; simp [epiloguePayload456_length, h390]

theorem epiloguePayload880_length (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    {b210 b390 : List (BitVec 8)} (h210 : b210.length = 376) (h390 : b390.length = 16) :
    (epiloguePayload880 r w1b0 w1b8 w1c0 w1c8 b210 b390).length = 880 := by
  unfold epiloguePayload880; simp [epiloguePayload504_length _ _ _ _ _ h390, h210]

theorem epilogueStateBytes_take_464 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take 464 =
      leBytes64 r.x21 ++ epiloguePayload456 r w1b8 w1c0 w1c8 := by
  have heq : epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      (leBytes64 r.x21 ++ epiloguePayload456 r w1b8 w1c0 w1c8) ++
        (leBytes64 w1b0 ++ ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
          (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))) := by
    unfold epilogueStateBytes epiloguePayload456; simp only [List.append_assoc]
  rw [heq, List.take_left' (by simp [epiloguePayload456_length])]

theorem epilogueStateBytes_take_512 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h390 : b390.length = 16) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take 512 =
      leBytes64 r.x21 ++ epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390 := by
  have heq : epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      (leBytes64 r.x21 ++ epiloguePayload504 r w1b0 w1b8 w1c0 w1c8 b390) ++
        (b210 ++ (b1e0 ++ leBytes64 w200)) := by
    unfold epilogueStateBytes epiloguePayload504 epiloguePayload456; simp only [List.append_assoc]
  rw [heq, List.take_left' (by simp [epiloguePayload504_length _ _ _ _ _ h390])]

theorem epilogueStateBytes_take_888 (r : MachineRegs) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (h210 : b210.length = 376) (h390 : b390.length = 16) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take 888 =
      leBytes64 r.x21 ++ epiloguePayload880 r w1b0 w1b8 w1c0 w1c8 b210 b390 := by
  have heq : epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      (leBytes64 r.x21 ++ epiloguePayload880 r w1b0 w1b8 w1c0 w1c8 b210 b390) ++
        (b1e0 ++ leBytes64 w200) := by
    unfold epilogueStateBytes epiloguePayload880 epiloguePayload504 epiloguePayload456
    simp only [List.append_assoc]
  rw [heq, List.take_left' (by simp [epiloguePayload880_length _ _ _ _ _ h210 h390])]

/-! ## 2. Spatial Combinators, `MessageOwn` Splitters, & ICF Adapter -/

theorem reaches_pure_in (φ : Prop) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc rest post)
    (hperm : Pall ⊢ ⌜φ⌝ ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post :=
  reaches_pure_focus hk hperm

theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

theorem reaches_merge_ptsTo_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (base : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64)
    (hk : Reaches onExit pc (ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) ∗ rest) post)
    (hperm : Pall ⊢ ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full b2 ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  rw [← sepConj_assoc, ptsTo_merge_off base o1 o2 b1 b2 ho h64]
  exact hk

theorem logVal_ls2_decide {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal ≤ 2#64) = true ∧ decide (2#64 < logVal) = false := by
  refine ⟨decide_eq_true ?_, decide_eq_false ?_⟩
  · rw [BitVec.le_def]; change logVal.toNat ≤ 2; omega
  · rw [BitVec.lt_def]; change ¬ (2 < logVal.toNat); omega

theorem ofPanic_ok_of_not_isPanic {ε α : Type} [CryptoVerification.LibsignalSpqrV1.ToStatesPanic ε]
    {r : Except ε α} (h : !(StatesResult.ofPanic r).isPanic = true) :
    ∃ v : α, r = .ok v := by
  cases r with
  | ok v => exact ⟨v, rfl⟩
  | error e => simp [StatesResult.ofPanic, StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h

theorem reaches_msg_epoch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    {post : BitVec 64 → SepProp}
    (hk : ∀ Hmsg : SepProp,
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ Hmsg ⊢ MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc (ptsToU64 msgPtr dqMsg msg.epoch ∗ Hmsg ∗ rest) post)
    (hperm : Pall ⊢ MessageOwn msgPtr dqMsg msg ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold MessageOwn
  refine reaches_pure_in (msgPtr.toNat + 0x30 ≤ 2 ^ 64) fun hbnd => ?_
  exact Reaches.mono_pre (by sep_perm) (hk _ (pure_sepConj_intro_left hbnd Entails.rfl))

private theorem msg_open_raw (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (Hrest : SepProp),
        ⌜(ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
            MessageOwn msgPtr dqMsg msg) ∧
          ((∃ c, msg.payload = .ct1 c ∧ tag = 5#8 ∧
              ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
           (∃ c, msg.payload = .ct2 c ∧ tag = 6#8 ∧
              ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
           ((∀ c, msg.payload ≠ .ct1 c) ∧ (∀ c, msg.payload ≠ .ct2 c) ∧
              ((BitVec.zeroExtend 64 tag).truncate 32 == 5#32) = false ∧
              ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false))⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest := by
  let Goal := ∃ₛ (tag : BitVec 8) (Hrest : SepProp),
    ⌜(ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
        MessageOwn msgPtr dqMsg msg) ∧
      ((∃ c, msg.payload = .ct1 c ∧ tag = 5#8 ∧
          ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
       (∃ c, msg.payload = .ct2 c ∧ tag = 6#8 ∧
          ∃ Hc, Hrest = (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc)) ∨
       ((∀ c, msg.payload ≠ .ct1 c) ∧ (∀ c, msg.payload ≠ .ct2 c) ∧
          ((BitVec.zeroExtend 64 tag).truncate 32 == 5#32) = false ∧
          ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false))⌝ ∗
    ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest
  change MessageOwn msgPtr dqMsg msg ⊢ Goal
  unfold MessageOwn
  apply pure_sepConj_elim_left; intro hbnd
  cases hp : msg.payload with
  | none =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro tl
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro htl; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ 0#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tl))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inr ⟨by simp [hp], by simp [hp], rfl, rfl⟩)⟩ (by sep_perm)
    unfold MessageOwn; simp only [hp]
    refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tl)
    exact pure_sepConj_intro_left htl Entails.rfl
  | ct1Ack b =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro tl
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro htl; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ 4#8)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg tl))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inr ⟨by simp [hp], by simp [hp], rfl, rfl⟩)⟩ (by sep_perm)
    unfold MessageOwn; simp only [hp]
    refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tl)
    exact pure_sepConj_intro_left htl Entails.rfl
  | hdr c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ 1#8)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inr ⟨by simp [hp], by simp [hp], rfl, rfl⟩)⟩ (by sep_perm)
    unfold MessageOwn; simp only [hp]; refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 Entails.rfl
  | ek c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ 2#8)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inr ⟨by simp [hp], by simp [hp], rfl, rfl⟩)⟩ (by sep_perm)
    unfold MessageOwn; simp only [hp]; refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 Entails.rfl
  | ekCt1Ack c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ 3#8)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inr ⟨by simp [hp], by simp [hp], rfl, rfl⟩)⟩ (by sep_perm)
    unfold MessageOwn; simp only [hp]; refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 Entails.rfl
  | ct1 c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    let Hc := ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
    refine Entails.trans ?_ (sepExists_intro _ 5#8)
    refine Entails.trans ?_ (sepExists_intro _ (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc))
    refine pure_sepConj_intro_left ⟨?_, Or.inl ⟨c, hp, rfl, Hc, rfl⟩⟩ (by dsimp only [Hc]; sep_perm)
    unfold MessageOwn; simp only [hp]; refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 (by dsimp only [Hc]; sep_perm)
  | ct2 c =>
    dsimp only; rw [sepExists_sepConj_right]; apply sepExists_elim; intro p0
    rw [sepExists_sepConj_right]; apply sepExists_elim; intro p1
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    apply pure_sepConj_elim_left; intro hp01; dsimp only [Goal]
    let Hc := ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1
    refine Entails.trans ?_ (sepExists_intro _ 6#8)
    refine Entails.trans ?_ (sepExists_intro _ (ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ Hc))
    refine pure_sepConj_intro_left ⟨?_, Or.inr (Or.inl ⟨c, hp, rfl, Hc, rfl⟩)⟩ (by dsimp only [Hc]; sep_perm)
    unfold MessageOwn; simp only [hp]; refine pure_sepConj_intro_left hbnd (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp01 (by dsimp only [Hc]; sep_perm)

theorem reaches_msg_ct1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    {post : BitVec 64 → SepProp}
    (hct1 : ∀ (chunk : Chunk) (Hrest : SepProp),
      msg.payload = .ct1 chunk →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ⊢ MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ∗ rest) post)
    (hother : ∀ (tag : BitVec 8) (Hrest : SepProp),
      ((BitVec.zeroExtend 64 tag).truncate 32 == 5#32) = false → (∀ c, msg.payload ≠ .ct1 c) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
        MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ∗ rest) post)
    (hperm : Pall ⊢ MessageOwn msgPtr dqMsg msg ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono (msg_open_raw msgPtr dqMsg msg) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tag
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro Hrest
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hrec, hcases⟩ => ?_
  rcases hcases with ⟨c, hp, rfl, Hc, rfl⟩ | ⟨c, hp, rfl, Hc, rfl⟩ | ⟨hne1, _, hb5, _⟩
  · exact Reaches.mono_pre (by sep_perm) (hct1 c Hc hp (by simpa [sepConj_assoc] using hrec))
  · exact Reaches.mono_pre (by sep_perm) (hother 6#8 _ rfl (by simp [hp]) hrec)
  · exact Reaches.mono_pre (by sep_perm) (hother tag Hrest hb5 hne1 hrec)

theorem reaches_msg_ct2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    {post : BitVec 64 → SepProp}
    (hct2 : ∀ (chunk : Chunk) (Hrest : SepProp),
      msg.payload = .ct2 chunk →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ⊢ MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ Hrest ∗ rest) post)
    (hother : ∀ (tag : BitVec 8) (Hrest : SepProp),
      ((BitVec.zeroExtend 64 tag).truncate 32 == 6#32) = false → (∀ c, msg.payload ≠ .ct2 c) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ⊢
        MessageOwn msgPtr dqMsg msg) →
      Reaches onExit pc
        (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ Hrest ∗ rest) post)
    (hperm : Pall ⊢ MessageOwn msgPtr dqMsg msg ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre (Entails.trans hperm (sepConj_mono (msg_open_raw msgPtr dqMsg msg) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro tag
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro Hrest
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hrec, hcases⟩ => ?_
  rcases hcases with ⟨c, hp, rfl, Hc, rfl⟩ | ⟨c, hp, rfl, Hc, rfl⟩ | ⟨_, hne2, _, hb6⟩
  · exact Reaches.mono_pre (by sep_perm) (hother 5#8 _ rfl (by simp [hp]) hrec)
  · exact Reaches.mono_pre (by sep_perm) (hct2 c Hc hp (by simpa [sepConj_assoc] using hrec))
  · exact Reaches.mono_pre (by sep_perm) (hother tag Hrest hb6 hne2 hrec)

theorem keysSampled_ct1Recv_iff {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (hbnd : ptr.toNat + 0x1f8 ≤ 2 ^ 64) :
    ((PolyEncoderOwn block ptr .full s.sending_hdr ∗
      UnchunkedHeaderSentOwn block (ptr + 0x190#64) .full s.uc) ⊢
      ChunkedCt1ReceivedOwn block ptr .full
        { sending_ek := s.sending_hdr
          uc := { epoch := s.uc.epoch, auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk } }) ∧
    (ChunkedCt1ReceivedOwn block ptr .full
        { sending_ek := s.sending_hdr
          uc := { epoch := s.uc.epoch, auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk } } ⊢
      (PolyEncoderOwn block ptr .full s.sending_hdr ∗
       UnchunkedHeaderSentOwn block (ptr + 0x190#64) .full s.uc)) := by
  unfold ChunkedCt1ReceivedOwn UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn
  dsimp only
  exact ⟨pure_sepConj_intro_left hbnd Entails.rfl, pure_sepConj_elim_left fun _ => Entails.rfl⟩

theorem reaches_reloc_ct1Recv_words {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall rest : SepProp} (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    {post : BitVec 64 → SepProp}
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hk : ∀ (c : Words63) (H : SepProp),
      c.w6 = s.uc.epoch →
      (∀ dst : BitVec 64, dst.toNat + 0x1f8 ≤ 2 ^ 64 →
        (ptsTo dst .full c.toBytes ∗ H) ⊢ ChunkedCt1ReceivedOwn block dst .full s) →
      Reaches onExit pc (ptsTo (selfPtr + 8#64) .full c.toBytes ∗ H ∗ rest) post)
    (hperm : Pall ⊢ ChunkedCt1ReceivedOwn block (selfPtr + 8#64) .full s ∗ rest := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  refine Reaches.mono_pre hperm ?_
  unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  refine reaches_pure_in ((selfPtr + 8#64).toNat + 0x1f8 ≤ 2 ^ 64) fun _ => ?_
  refine reaches_pure_in (((selfPtr + 8#64) + 0x190#64).toNat + 0x68 ≤ 2 ^ 64) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_reloc_focus (ptr := selfPtr + 8#64) (relocatable_polyEncoderOwn block s.sending_ek)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 400) (by omega)) (fun encBs Henc henc hrec_enc => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := selfPtr + 408#64) (relocatable_authenticatorOwn block s.uc.auth)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 408) (n2 := 48) (by omega)) (fun authBs Hauth hauth hrec_auth => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := selfPtr + 456#64) (relocatable_spqrByteVecOwn block s.uc.dk)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 456) (n2 := 24) (by omega)) (fun dkBs Hdk hdk hrec_dk => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (ptr := selfPtr + 480#64) (relocatable_spqrByteVecOwn block s.uc.ct1)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 480) (n2 := 24) (by omega)) (fun ct1Bs Hct1 hct1 hrec_ct1 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  rcases bs_words50 henc with ⟨pe, rfl⟩
  rcases bs_words6 hauth with ⟨a0, a1, a2, a3, a4, a5, rfl⟩
  rcases bs_words3 hdk with ⟨d0, d1, d2, rfl⟩
  rcases bs_words3 hct1 with ⟨k0, k1, k2, rfl⟩
  let c : Words63 :=
    ⟨pe.b0, pe.b1, pe.b2, pe.b3, pe.b4, pe.b5, ⟨pe.w0, pe.w1, a0, a1, a2, a3, a4, a5⟩,
      d0, d1, d2, k0, k1, k2, s.uc.epoch⟩
  let authBs' := leBytes64 a0 ++ (leBytes64 a1 ++ (leBytes64 a2 ++ (leBytes64 a3 ++ (leBytes64 a4 ++ leBytes64 a5))))
  let dkBs' := leBytes64 d0 ++ (leBytes64 d1 ++ leBytes64 d2)
  let ct1Bs' := leBytes64 k0 ++ (leBytes64 k1 ++ leBytes64 k2)
  refine reaches_merge_ptsTo_off selfPtr 480 504 ct1Bs' (leBytes64 s.uc.epoch) (by simp [ct1Bs']) (by simp [ct1Bs']) ?_
  refine reaches_merge_ptsTo_off selfPtr 456 480 dkBs' (ct1Bs' ++ leBytes64 s.uc.epoch) (by simp [dkBs']) (by simp [dkBs', ct1Bs']) ?_
  refine reaches_merge_ptsTo_off selfPtr 408 456 authBs' (dkBs' ++ (ct1Bs' ++ leBytes64 s.uc.epoch)) (by simp [authBs']) (by simp [authBs', dkBs', ct1Bs']) ?_
  refine reaches_merge_ptsTo_off selfPtr 8 408 pe.toBytes (authBs' ++ (dkBs' ++ (ct1Bs' ++ leBytes64 s.uc.epoch))) (by simp) (by simp [authBs', dkBs', ct1Bs']) ?_
  have hc_eq : pe.toBytes ++ (authBs' ++ (dkBs' ++ (ct1Bs' ++ leBytes64 s.uc.epoch))) = c.toBytes := by
    dsimp only [c, authBs', dkBs', ct1Bs', Words50.toBytes, Words63.toBytes, Words8.toBytes]
    simp only [List.append_assoc]
  rw [hc_eq]
  refine Reaches.mono_pre (by sep_perm) (hk c (Henc ∗ Hauth ∗ Hdk ∗ Hct1) rfl fun dst hdst => ?_)
  rw [← hc_eq,
      ← ptsTo_merge_zero dst 400 pe.toBytes _ (by simp) (by simp [authBs', dkBs', ct1Bs']),
      ← ptsTo_merge_off dst 400 448 authBs' _ (by simp [authBs']) (by simp [authBs', dkBs', ct1Bs']),
      ← ptsTo_merge_off dst 448 472 dkBs' _ (by simp [dkBs']) (by simp [dkBs', ct1Bs']),
      ← ptsTo_merge_off dst 472 496 ct1Bs' _ (by simp [ct1Bs']) (by simp [ct1Bs'])]
  unfold ChunkedCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn
  refine pure_sepConj_intro_left hdst ?_
  have huc_bnd : (dst + 0x190#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have he := hrec_enc dst (by omega)
  have ha := hrec_auth (dst + 400#64) (add_ofNat_bound (by omega))
  have hd := hrec_dk (dst + 448#64) (add_ofNat_bound (by omega))
  have hk0 := hrec_ct1 (dst + 472#64) (add_ofNat_bound (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo dst .full pe.toBytes ∗ Henc) ∗
      ((ptsTo (dst + 400#64) .full authBs' ∗ Hauth) ∗
       (ptsTo (dst + 448#64) .full dkBs' ∗ Hdk) ∗
       (ptsTo (dst + 472#64) .full ct1Bs' ∗ Hct1) ∗
       ptsToU64 (dst + 496#64) .full s.uc.epoch)) ?_
  refine sepConj_mono he (pure_sepConj_intro_left huc_bnd ?_)
  exact sepConj_mono ha (sepConj_mono hd (sepConj_mono hk0 Entails.rfl))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
