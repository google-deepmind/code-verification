/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Base64
public import ProofLib.X86.ABI.Contract
public import X86.Trusted.ISA.CpuProfile

import CaseStudies.Base64SimdX86.Proofs.Base64Props

/-!
# Shared Streaming Codec Contract (`CaseStudies.Base64SimdX86.Proofs.StreamContract`)

Defines the single shared pure streaming model and `ProofLib.X86.ABI.FnSpec` contracts satisfied
uniformly by all three `aklomp/base64` encode backends (`plain`, `ssse3`, `avx2`) and all three
decode backends (`plain`, `ssse3`, `avx2`), so `TopApi.lean` dispatches `call *%rax` uniformly
across all `CpuProfile.Valid` paths.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs

open CaseStudies.Base64SimdX86.Base64
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Pure Streaming Encode Model & Decomposition Lemmas -/

/-- Exact bytes emitted by `base64_stream_encode_*` starting from `{ bytes := 0, carry := 0 }`
    before `base64_stream_encode_final`. -/
@[expose] public def streamEncodePrefix : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | [b0] => [encode6Bit ((b0 >>> 2).truncate 6)]
  | [b0, b1] =>
    [encode6Bit ((b0 >>> 2).truncate 6),
     encode6Bit ((((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6)]
  | b0 :: b1 :: b2 :: rest =>
    encodeTriplet b0 b1 b2 ++ streamEncodePrefix rest

/-- Remainder byte count `state->bytes ∈ {0, 1, 2}` left after `base64_stream_encode_*`. -/
@[expose] public def streamEncodeRemBytes (src : List (BitVec 8)) : Nat :=
  src.length % 3

/-- Carry byte `state->carry` (`0..63`) left after `base64_stream_encode_*`. -/
@[expose] public def streamEncodeCarry : List (BitVec 8) → BitVec 8
  | [] => 0#8
  | [b0] => (b0 <<< 4) &&& 0x30#8
  | [_, b1] => (b1 <<< 2) &&& 0x3C#8
  | _ :: _ :: _ :: rest => streamEncodeCarry rest

/-- Finalization suffix appended by `base64_encode` (`base64_stream_encode_final`). -/
@[expose] public def streamEncodeFinalSuffix (rem : Nat) (carry : BitVec 8) : List (BitVec 8) :=
  if rem == 1 then
    [encode6Bit (carry.truncate 6), padByte, padByte]
  else if rem == 2 then
    [encode6Bit (carry.truncate 6), padByte]
  else
    []

public theorem streamEncodePrefix_length (src : List (BitVec 8)) :
    (streamEncodePrefix src).length = (src.length / 3) * 4 + src.length % 3 := by
  match src with
  | [] => rfl
  | [_] => simp [streamEncodePrefix]
  | [_, _] => simp [streamEncodePrefix]
  | b0 :: b1 :: b2 :: rest =>
    simp only [streamEncodePrefix, encodeTriplet, List.length_append, List.length_cons,
      List.length_nil]
    have ih := streamEncodePrefix_length rest
    omega

public theorem streamEncodePrefix_length_le_encodedLen (src : List (BitVec 8)) :
    (streamEncodePrefix src).length ≤ encodedLen src.length := by
  rw [streamEncodePrefix_length, encodedLen]
  omega

public theorem streamEncodeCarry_lt_64 (src : List (BitVec 8)) :
    (streamEncodeCarry src).toNat < 64 := by
  match src with
  | [] => decide
  | [b0] =>
    change (((b0 <<< 4) &&& 0x30#8).toNat < 64)
    have h : ∀ x : BitVec 8, ((x <<< 4) &&& 0x30#8).toNat < 64 := by decide
    exact h b0
  | [_, b1] =>
    change (((b1 <<< 2) &&& 0x3C#8).toNat < 64)
    have h : ∀ x : BitVec 8, ((x <<< 2) &&& 0x3C#8).toNat < 64 := by decide
    exact h b1
  | _ :: _ :: _ :: rest => exact streamEncodeCarry_lt_64 rest

private theorem trunc6_shl4_and_30 (b : BitVec 8) :
    (((b <<< 4) &&& 0x30#8).truncate 6) = ((b &&& 0x03#8) <<< 4).truncate 6 := by
  revert b; decide

private theorem trunc6_shl2_and_3C (b : BitVec 8) :
    (((b <<< 2) &&& 0x3C#8).truncate 6) = ((b &&& 0x0F#8) <<< 2).truncate 6 := by
  revert b; decide

public theorem streamEncode_final_eq_encode (src : List (BitVec 8)) :
    streamEncodePrefix src ++
      streamEncodeFinalSuffix (streamEncodeRemBytes src) (streamEncodeCarry src) =
      encode src := by
  match src with
  | [] => rfl
  | [b0] =>
    simp only [streamEncodePrefix, streamEncodeFinalSuffix, streamEncodeRemBytes,
      streamEncodeCarry, encode, List.length_singleton, trunc6_shl4_and_30]
    rfl
  | [b0, b1] =>
    simp only [streamEncodePrefix, streamEncodeFinalSuffix, streamEncodeRemBytes,
      streamEncodeCarry, encode, List.length_cons, List.length_nil, trunc6_shl2_and_3C]
    rfl
  | b0 :: b1 :: b2 :: rest =>
    have hrem : streamEncodeRemBytes (b0 :: b1 :: b2 :: rest) = streamEncodeRemBytes rest := by
      simp only [streamEncodeRemBytes, List.length_cons]; omega
    simp only [streamEncodePrefix, streamEncodeCarry, encode, hrem, List.append_assoc]
    congr 1
    exact streamEncode_final_eq_encode rest

/-- Joining a 3k-byte fast-path prefix with an arbitrary tail for `streamEncodePrefix`. -/
public theorem streamEncodePrefix_append_triplets (pfx rest : List (BitVec 8))
    (h3 : pfx.length % 3 = 0) :
    streamEncodePrefix (pfx ++ rest) = encode pfx ++ streamEncodePrefix rest := by
  match pfx with
  | [] => simp [encode]
  | [_] => simp at h3
  | [_, _] => simp at h3
  | b0 :: b1 :: b2 :: pfx' =>
    have h3' : pfx'.length % 3 = 0 := by simp at h3; omega
    simp only [List.cons_append, streamEncodePrefix, encode, List.append_assoc]
    congr 1
    exact streamEncodePrefix_append_triplets pfx' rest h3'

public theorem streamEncodeCarry_append_triplets (pfx rest : List (BitVec 8))
    (h3 : pfx.length % 3 = 0) :
    streamEncodeCarry (pfx ++ rest) = streamEncodeCarry rest := by
  match pfx with
  | [] => rfl
  | [_] => simp at h3
  | [_, _] => simp at h3
  | _ :: _ :: _ :: pfx' =>
    have h3' : pfx'.length % 3 = 0 := by simp at h3; omega
    exact streamEncodeCarry_append_triplets pfx' rest h3'

/-! ## 2. Pure Streaming Decode Helpers & Prefix-Join Lemmas -/

/-- Decodes a prefix of valid non-padding 4-byte Base64 quads (`none` if any byte is `'='` or
    invalid, or if the length is not divisible by 4). -/
@[expose] public def decodeValidQuads : List (BitVec 8) → Option (List (BitVec 8))
  | [] => some []
  | c0 :: c1 :: c2 :: c3 :: rest =>
    match decode6Bit? c0, decode6Bit? c1, decode6Bit? c2, decode6Bit? c3 with
    | some v0, some v1, some v2, some v3 =>
      (decodeValidQuads rest).map (decodeQuadBytes v0 v1 v2 v3 ++ ·)
    | _, _, _, _ => none
  | _ => none

public theorem decodeValidQuads_length {pfx out : List (BitVec 8)}
    (h : decodeValidQuads pfx = some out) :
    pfx.length % 4 = 0 ∧ out.length = (pfx.length / 4) * 3 := by
  match pfx with
  | [] => simp [decodeValidQuads] at h; subst h; exact ⟨rfl, rfl⟩
  | [_] | [_, _] | [_, _, _] => simp [decodeValidQuads] at h
  | c0 :: c1 :: c2 :: c3 :: rest =>
    simp only [decodeValidQuads] at h
    cases h0 : decode6Bit? c0 <;> simp [h0] at h
    cases h1 : decode6Bit? c1 <;> simp [h1] at h
    cases h2 : decode6Bit? c2 <;> simp [h2] at h
    cases h3 : decode6Bit? c3 <;> simp [h3] at h
    cases hr : decodeValidQuads rest with
    | none => simp [hr] at h
    | some out' =>
      rw [hr] at h; rcases h with ⟨_, h1, rfl⟩; injection h1 with h1; subst h1
      have ⟨hm, hl⟩ := decodeValidQuads_length hr
      simp only [decodeQuadBytes, List.length_append, List.length_cons, List.length_nil]
      omega

public theorem decode_append_validQuads {pfx rest outPfx : List (BitVec 8)}
    (h : decodeValidQuads pfx = some outPfx) :
    decode (pfx ++ rest) = (decode rest).map (outPfx ++ ·) := by
  match pfx with
  | [] =>
    simp [decodeValidQuads] at h; subst h
    cases hd : decode rest <;> simp [hd]
  | [_] | [_, _] | [_, _, _] => simp [decodeValidQuads] at h
  | c0 :: c1 :: c2 :: c3 :: pfx' =>
    simp only [decodeValidQuads] at h
    cases h0 : decode6Bit? c0 with | none => simp [h0] at h | some v0 =>
    cases h1 : decode6Bit? c1 with | none => simp [h0, h1] at h | some v1 =>
    cases h2 : decode6Bit? c2 with | none => simp [h0, h1, h2] at h | some v2 =>
    cases h3 : decode6Bit? c3 with | none => simp [h0, h1, h2, h3] at h | some v3 =>
    simp only [h0, h1, h2, h3] at h
    cases hr : decodeValidQuads pfx' with
    | none => simp [hr] at h
    | some out' =>
      rw [hr] at h; injection h with h; subst h
      have ih := decode_append_validQuads (rest := rest) hr
      have hne0 : c2 ≠ padByte := fun heq => by subst heq; simp [padByte, decode6Bit?] at h2
      have hne1 : c3 ≠ padByte := fun heq => by subst heq; simp [padByte, decode6Bit?] at h3
      cases htail : pfx' ++ rest with
      | nil =>
        have hlen := (List.append_eq_nil_iff.mp htail)
        rcases hlen with ⟨rfl, rfl⟩
        simp only [decodeValidQuads, Option.some.injEq] at hr
        subst hr
        simp only [decode, h0, h1, h2, h3,
          beq_eq_false_iff_ne.mpr hne0, beq_eq_false_iff_ne.mpr hne1, Bool.false_eq_true,
          ↓reduceIte, Option.map_some, List.append_nil]
      | cons x xs =>
        simp only [List.cons_append, htail, decode, h0, h1, h2, h3]
        rw [← htail, ih]
        cases decode rest with
        | none => rfl
        | some outR => simp [List.append_assoc]

public theorem decodeValidQuads_append {a b outA outB : List (BitVec 8)}
    (ha : decodeValidQuads a = some outA) (hb : decodeValidQuads b = some outB) :
    decodeValidQuads (a ++ b) = some (outA ++ outB) := by
  match a with
  | [] => simp [decodeValidQuads] at ha; subst ha; simpa using hb
  | [_] | [_, _] | [_, _, _] => simp [decodeValidQuads] at ha
  | c0 :: c1 :: c2 :: c3 :: a' =>
    simp only [decodeValidQuads] at ha
    cases h0 : decode6Bit? c0 with | none => simp [h0] at ha | some v0 =>
    cases h1 : decode6Bit? c1 with | none => simp [h0, h1] at ha | some v1 =>
    cases h2 : decode6Bit? c2 with | none => simp [h0, h1, h2] at ha | some v2 =>
    cases h3 : decode6Bit? c3 with | none => simp [h0, h1, h2, h3] at ha | some v3 =>
    simp only [h0, h1, h2, h3] at ha
    cases hr : decodeValidQuads a' with
    | none => simp [hr] at ha
    | some out' =>
      rw [hr] at ha; injection ha with ha; subst ha
      have ih := decodeValidQuads_append hr hb
      simp only [List.cons_append, decodeValidQuads, h0, h1, h2, h3, ih, Option.map_some,
        List.append_assoc]

/-! ## 3. Shared `FnSpec` Contracts for All 6 Stream Codecs -/

/-- Canonical 6-arg SysV AMD64 calling convention matching `x86-decompile` `cc = "sysv6"`. -/
@[expose] public def base64Sysv6CC : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

/-- 12-byte serialized representation of `struct base64_state { int bytes; int flags; uint8_t carry; }`
    with 3 trailing struct padding bytes. -/
@[expose] public def base64StateBytes (bytes flags : BitVec 32) (carry : BitVec 8)
    (pad : List (BitVec 8)) : List (BitVec 8) :=
  AsmCore.leBytes32 bytes ++ AsmCore.leBytes32 flags ++ [carry] ++ pad

/-- Uniform `FnSpec` satisfied by `base64_stream_encode_{plain,ssse3,avx2}` when invoked from
    freshly initialized `state = { bytes := 0, flags := 0, carry := 0 }` (`stackNeed := 48`). -/
@[expose] public def streamEncodeFnSpec (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64) : FnSpec where
  cc := base64Sysv6CC
  stackNeed := 48
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 5 =
           [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr] ∧
         srcBytes.length < 2 ^ 61 ∧
         outInit.length = encodedLen srcBytes.length ∧
         statePad.length = 3⌝ ∗
        X86.cpuOwn c ∗
        X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        X86.ptsTo outPtr .full outInit ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)
      post := fun _ _ =>
        let pfx := streamEncodePrefix srcBytes
        let rem := streamEncodeRemBytes srcBytes
        X86.cpuOwn c ∗
        (∃ₛ carryAfter : BitVec 8,
          ⌜rem ≠ 0 → carryAfter = streamEncodeCarry srcBytes⌝ ∗
          X86.ptsTo statePtr .full (base64StateBytes (BitVec.ofNat 32 rem) 0#32 carryAfter statePad)) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        (∃ₛ tail : List (BitVec 8),
          ⌜tail.length = outInit.length - pfx.length⌝ ∗
          X86.ptsTo outPtr .full (pfx ++ tail)) ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 pfx.length)) }

/-- Uniform `FnSpec` satisfied by `base64_stream_decode_{plain,ssse3,avx2}` when invoked from
    freshly initialized `state = { bytes := 0, flags := 0, carry := 0 }` (`stackNeed := 176`). -/
@[expose] public def streamDecodeFnSpec (c : X86.CpuProfile)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64) : FnSpec where
  cc := base64Sysv6CC
  stackNeed := 176
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 5 =
           [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
            .int .w64 outPtr, .int .w64 outlenPtr] ∧
         srcBytes.length < 2 ^ 61 ∧
         outInit.length = decodedBufCap srcBytes.length ∧
         statePad.length = 3⌝ ∗
        X86.cpuOwn c ∗
        X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        X86.ptsTo outPtr .full outInit ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit)
      post := fun _ rets =>
        X86.cpuOwn c ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        match decode srcBytes with
        | some decoded =>
          ∃ₛ ret64 : BitVec 64, ∃ₛ flagsAfter : BitVec 32, ∃ₛ carryAfter : BitVec 8,
          ∃ₛ padAfter : List (BitVec 8), ∃ₛ tail : List (BitVec 8),
            ⌜rets = [.int .w64 ret64] ∧ ret64.truncate 32 = 1#32 ∧
             padAfter.length = 3 ∧ tail.length = outInit.length - decoded.length⌝ ∗
            X86.ptsTo statePtr .full (base64StateBytes 0#32 flagsAfter carryAfter padAfter) ∗
            X86.ptsTo outPtr .full (decoded ++ tail) ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 (BitVec.ofNat 64 decoded.length))
        | none =>
          ∃ₛ ret64 : BitVec 64, ∃ₛ bytesAfter flagsAfter : BitVec 32, ∃ₛ carryAfter : BitVec 8,
          ∃ₛ padAfter outAfter : List (BitVec 8), ∃ₛ outlenAfter : BitVec 64,
            ⌜rets = [.int .w64 ret64] ∧
             (ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32) ∧
             padAfter.length = 3 ∧ outAfter.length = outInit.length⌝ ∗
            X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter padAfter) ∗
            X86.ptsTo outPtr .full outAfter ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter) }

end CaseStudies.Base64SimdX86.Proofs
