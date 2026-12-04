/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import

/-!
# Dual-Lane NEON `libcrux_sha3` Contract Interface (`KeccakNeonSpec`)

Frozen `0-sorry` AAPCS64 `AbiSpec` and `KeccakNeonContracts` interface for the 3 top-level
`libcrux_sha3` dual-lane NEON sponge entry points (`SHA3-256`, `SHAKE-256`, `SHA3-512`), decoupling
parallel verification of `KeccakNeon` / `ValidatePk`, `Incremental768`, and `Kyber1024`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac AbiSpec AbiCallOk ptsTo ptsToUninit)
open Carbon.ObjLink (LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List sha3_512List shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom KeccakNeonLoadedCtx
)

/-- 32-byte Rust `[&[u8]; 2]` fat-pointer pair `[(p0, len0), (p1, len1)]`. -/
@[expose] def keccakSlicePairBytes (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    List (BitVec 8) :=
  leBytes64 p0 ++ leBytes64 (BitVec.ofNat 64 len0) ++
    leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)

@[simp] theorem keccakSlicePairBytes_length (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 : Nat) :
    (keccakSlicePairBytes p0 len0 p1 len1).length = 32 := by
  simp [keccakSlicePairBytes]

/-! ## 1. `keccak2<136, 0x06>` (`SHA3-256`, 2-Buffer & 1-Buffer Contracts) -/

/-- Two-buffer AAPCS64 contract for `keccak2<136, 0x06>` (`SHA3-256`, `32`-B outputs at `x1`, `x2`). -/
@[expose] def keccak2_136_06Spec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 1040
  pre := fun rb =>
    ⌜msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsToUninit rb.x1 32 ∗
    ptsToUninit rb.x2 32
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo rb.x1 .full (sha3_256List msg0) ∗
    ptsTo rb.x2 .full (sha3_256List msg1)

theorem keccak2_136_06Spec_frameX16 (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_136_06Spec_frameX30 (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Single-buffer (`p0 = p1`) AAPCS64 contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
@[expose] def keccak2_136_06SingleSpec (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 1040
  pre := fun rb =>
    ⌜msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsToUninit rb.x1 32 ∗
    ptsToUninit rb.x2 32
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo rb.x1 .full (sha3_256List msg) ∗
    ptsTo rb.x2 .full (sha3_256List msg)

theorem keccak2_136_06SingleSpec_frameX16 (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_136_06SingleSpec dqDesc dq p msg).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_136_06SingleSpec_frameX30 (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_136_06SingleSpec dqDesc dq p msg).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `keccak2<136, 0x1f>` (`SHAKE-256`, `outLen ∈ {32, 128}`, 2-Buffer & 1-Buffer Contracts) -/

/-- Two-buffer AAPCS64 contract for `keccak2<136, 0x1f>` (`SHAKE-256`, `outLen`-B outputs at `x1`, `x3`). -/
@[expose] def keccak2_136_1fSpec (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 1136
  pre := fun rb =>
    ⌜(outLen = 32 ∨ outLen = 128) ∧
      rb.x2 = BitVec.ofNat 64 outLen ∧ rb.x4 = BitVec.ofNat 64 outLen ∧
      msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsToUninit rb.x1 outLen ∗
    ptsToUninit rb.x3 outLen
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo rb.x1 .full (shake256List outLen msg0) ∗
    ptsTo rb.x3 .full (shake256List outLen msg1)

theorem keccak2_136_1fSpec_frameX16 (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_136_1fSpec_frameX30 (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Single-buffer (`p0 = p1`) AAPCS64 contract for `keccak2<136, 0x1f>` (`SHAKE-256`). -/
@[expose] def keccak2_136_1fSingleSpec (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 1136
  pre := fun rb =>
    ⌜(outLen = 32 ∨ outLen = 128) ∧
      rb.x2 = BitVec.ofNat 64 outLen ∧ rb.x4 = BitVec.ofNat 64 outLen ∧
      msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsToUninit rb.x1 outLen ∗
    ptsToUninit rb.x3 outLen
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo rb.x1 .full (shake256List outLen msg) ∗
    ptsTo rb.x3 .full (shake256List outLen msg)

theorem keccak2_136_1fSingleSpec_frameX16 (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_136_1fSingleSpec outLen dqDesc dq p msg).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_136_1fSingleSpec_frameX30 (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_136_1fSingleSpec outLen dqDesc dq p msg).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. `keccak2<72, 0x06>` (`SHA3-512` on `< 72`-Byte Inputs, 2-Buffer & 1-Buffer Contracts) -/

/-- Two-buffer AAPCS64 contract for `keccak2<72, 0x06>` (`SHA3-512`, `64`-B outputs at `x1`, `x2`). -/
@[expose] def keccak2_72_06Spec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 720
  pre := fun rb =>
    ⌜msg0.length = msg1.length ∧ msg0.length < 72 ∧
      p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsToUninit rb.x1 64 ∗
    ptsToUninit rb.x2 64
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
    ptsTo p0 dq0 msg0 ∗
    ptsTo p1 dq1 msg1 ∗
    ptsTo rb.x1 .full (sha3_512List msg0) ∗
    ptsTo rb.x2 .full (sha3_512List msg1)

theorem keccak2_72_06Spec_frameX16 (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_72_06Spec_frameX30 (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) :
    (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Single-buffer (`p0 = p1`) AAPCS64 contract for `keccak2<72, 0x06>` (`SHA3-512`). -/
@[expose] def keccak2_72_06SingleSpec (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 720
  pre := fun rb =>
    ⌜msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsToUninit rb.x1 64 ∗
    ptsToUninit rb.x2 64
  post := fun rb _ =>
    ptsTo rb.x0 dqDesc (keccakSlicePairBytes p msg.length p msg.length) ∗
    ptsTo p dq msg ∗
    ptsTo rb.x1 .full (sha3_512List msg) ∗
    ptsTo rb.x2 .full (sha3_512List msg)

theorem keccak2_72_06SingleSpec_frameX16 (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_72_06SingleSpec dqDesc dq p msg).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem keccak2_72_06SingleSpec_frameX30 (dqDesc dq : Dfrac) (p : BitVec 64)
    (msg : List (BitVec 8)) :
    (keccak2_72_06SingleSpec dqDesc dq p msg).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. Bundled `KeccakNeonContracts` Interface -/

/-- Bundled `AbiCallOk` contracts for the `libcrux_sha3` dual-lane NEON sponge functions. -/
structure KeccakNeonContracts (pl : LinkPlacement) : Prop where
  keccak2_136_06_ok :
    ∀ (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
      (msg0 msg1 : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1)
  keccak2_136_06_single_ok :
    ∀ (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64)
      (msg : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_136_06SingleSpec dqDesc dq p msg)
  keccak2_136_1f_ok :
    ∀ (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
      (msg0 msg1 : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_136_1fSpec outLen dqDesc dq0 dq1 p0 p1 msg0 msg1)
  keccak2_136_1f_single_ok :
    ∀ (onExit : ProcessOutcome → Prop) (outLen : Nat) (dqDesc dq : Dfrac) (p : BitVec 64)
      (msg : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_136_1fSingleSpec outLen dqDesc dq p msg)
  keccak2_72_06_ok :
    ∀ (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
      (msg0 msg1 : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_72_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1)
  keccak2_72_06_single_ok :
    ∀ (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64)
      (msg : List (BitVec 8)),
      AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
        (keccak2_72_06SingleSpec dqDesc dq p msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
