/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Shared Chunked Flex-Init & Nested-Loop Budget Helpers (`AutoArm64W1S3Chunked`)

Provides:
1. Flex `default`-initialization lemmas from ARM64 `stp`/`str` sequences for
   `PolyDecFlexOwn`, `PolyEncFlexOwn`, `UcCt1SentFlexOwn`, `UcEkSentCt1RecvFlexOwn`,
   `UcHdrSentFlexOwn`, `UcEkSentFlexOwn`, `UcHdrRecvFlexOwn`, and `UcCt1SentEkRecvFlexOwn`.
2. Polymorphic `InnerBudgetU` and generic nested-loop `.linear`/`.canon` combinators shared
   by all 7 inlined `ProtoMergeChunked*` families (`KU`, `NHR`, `C2S`, `KS`, `HS`, `HR`, `ERCS`)
   and `ProtoDecodeState*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_intro_left sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsTo_append length_leBytes64)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep
  decodeVarint_length_lt decodeKey_length_lt mergeLoopBin mergeLoopBin_fuel
  mergeMessageBin mergeMessageBin_eq_proto_mergeMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget loopBudget_step_err
  mergeLoopBin_limit_le_of_some mergeMessage_of_bin_none)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (cst16NicheBytes)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeMsgCanon
  mergeLoopCanon_fuel mergeLoopCanon_to_bin msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopU_step_canon_info loopU_err_of_field loopU_ok_of_field
  maybeZeroCapByteVec_of_words PolyDecFlexOwn PolyEncFlexOwn
  UcEkSentCt1RecvFlexOwn UcCt1SentFlexOwn
  bytesMergeCanonPhys bytesMergeCanonSlots bytesCostP bytesCostS SpqrProtoCodecDepsU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (UcHdrSentFlexOwn UcEkSentFlexOwn
  UcHdrRecvFlexOwn UcCt1SentEkRecvFlexOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (maybeExactNestedByteVec_of_empty_hdr)

/-! ## 1. Flex Default-Initialization Lemmas -/

theorem polyDecFlexOwn_default_of_stps (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pad7 : List (BitVec 8))
    (hb : ptr.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full [0#8] ∗ ptsTo (ptr + 33#64) .full pad7) ⊢
      PolyDecFlexOwn exact block ptr default := by
  have h1 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 8#64) (by decide)
  rw [length_leBytes64] at h1
  have h2 := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show ptr + 16#64 + 8#64 = ptr + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h0_64 : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  have h3 := ptsTo_append (addr := ptr + 24#64) (dq := .full)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  have h28 : (ptr + 24#64) + BitVec.ofNat 64 (leBytes32 0#32).length = ptr + 28#64 := by
    change (ptr + 24#64) + 4#64 = ptr + 28#64; rw [BitVec.add_assoc]; rfl
  rw [h28] at h3
  rw [h1, h2, h0_64, h3]
  unfold PolyDecFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  have hvec := maybeExactNestedByteVec_of_empty_hdr exact block ptr 8#64 (by omega) (by decide) (by decide)
  dsimp only [pbToProtoPolyDecoder, default, Inhabited.default]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    ptsToU32 (ptr + 24#64) .full 0#32 ∗ ptsToU32 (ptr + 28#64) .full 0#32 ∗
    ptsToU8 (ptr + 32#64) .full 0#8 ∗ ptsTo (ptr + 33#64) .full pad7) ?_
  exact sepConj_mono_left _ hvec

theorem polyEncFlexOwn_default_of_stps (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pad4 : List (BitVec 8))
    (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad4.length = 4) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 8#64 ++ leBytes64 0#64) ∗
     ptsToU32 (ptr + 48#64) .full 0#32 ∗ ptsTo (ptr + 52#64) .full pad4) ⊢
      PolyEncFlexOwn exact block ptr default := by
  have h1 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 8#64) (by decide)
  rw [length_leBytes64] at h1
  have h2 := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show ptr + 16#64 + 8#64 = ptr + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h3 := ptsTo_append (addr := ptr + 32#64) (dq := .full) (bs1 := leBytes64 8#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show ptr + 32#64 + 8#64 = ptr + 40#64 by rw [BitVec.add_assoc]; rfl] at h3
  rw [h1, h2, h3]
  unfold PolyEncFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  have hv1 := maybeExactNestedByteVec_of_empty_hdr exact block ptr 8#64 (by omega) (by decide) (by decide)
  have hv2 := maybeExactNestedByteVec_of_empty_hdr exact block (ptr + 24#64) 8#64
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide) (by decide)
  rw [show (ptr + 24#64) + 8#64 = ptr + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 24#64) + 16#64 = ptr + 40#64 by rw [BitVec.add_assoc]; rfl] at hv2
  dsimp only [pbToProtoPolyEncoder, default, Inhabited.default]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    (ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 8#64 ∗ ptsToU64 (ptr + 40#64) .full 0#64) ∗
    ptsToU32 (ptr + 48#64) .full 0#32 ∗ ptsTo (ptr + 52#64) .full pad4) ?_
  exact Entails.trans (sepConj_mono_left _ hv1) (sepConj_mono_right _ (sepConj_mono_left _ hv2))

theorem ucCt1SentFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x40#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 0x50#64) .full tail40 ∗
     ptsToU64 (ptr + 0x78#64) .full 0#64) ⊢
      UcCt1SentFlexOwn (fresh, fresh, fresh) block ptr default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp10 := ptsTo_append (addr := ptr + 0x10#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hp10
  have hp20 := ptsTo_append (addr := ptr + 0x20#64) (dq := .full) (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x20#64) + 8#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hp20
  have hp30 := ptsTo_append (addr := ptr + 0x30#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl] at hp30
  have hp40 := ptsTo_append (addr := ptr + 0x40#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 0x40#64) + 8#64 = ptr + 0x48#64 by rw [BitVec.add_assoc]; rfl] at hp40
  dsimp only [cst16NicheBytes]
  rw [hp0, hp10, hp20, hp30, hp40]
  have hv0 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide)
  have hv18 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x18#64) 1#64
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv18
  have hv30 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x30#64) 1#64
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by rw [BitVec.add_assoc]; rfl] at hv30
  have hauth : (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x48#64) + 8#64 = ptr + 0x50#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UcCt1SentFlexOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsToU64 (ptr + 0x20#64) .full 1#64 ∗ ptsToU64 (ptr + 0x28#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x30#64) .full 0#64 ∗ ptsToU64 (ptr + 0x38#64) .full 1#64 ∗ ptsToU64 (ptr + 0x40#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail40) ∗
    ptsToU64 (ptr + 0x78#64) .full 0#64) ?_
  exact sepConj_mono hv0 (sepConj_mono hv18 (sepConj_mono hv30 (sepConj_mono_left _ hauth)))

theorem ucEkSentCt1RecvFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsToU64 (ptr + 0x20#64) .full 1#64 ∗
     ptsTo (ptr + 0x28#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 0x38#64) .full tail40 ∗
     ptsToU64 (ptr + 0x60#64) .full 0#64) ⊢
      UcEkSentCt1RecvFlexOwn (fresh, fresh) block ptr default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp10 := ptsTo_append (addr := ptr + 0x10#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hp10
  have hp28 := ptsTo_append (addr := ptr + 0x28#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 0x28#64) + 8#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hp28
  dsimp only [cst16NicheBytes]
  rw [hp0, hp10, hp28]
  have hv0 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide)
  have hv18 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x18#64) 1#64
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv18
  have hauth : (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UcEkSentCt1RecvFlexOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsToU64 (ptr + 0x20#64) .full 1#64 ∗ ptsToU64 (ptr + 0x28#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x38#64) .full tail40) ∗
    ptsToU64 (ptr + 0x60#64) .full 0#64) ?_
  exact sepConj_mono hv0 (sepConj_mono hv18 (sepConj_mono_left _ hauth))

theorem ucHdrSentFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 40#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 56#64) .full tail40 ∗
     ptsTo (ptr + 96#64) .full (leBytes64 0#64)) ⊢
      UcHdrSentFlexOwn (fresh, fresh) block ptr default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp16 := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [length_leBytes64, show (ptr + 16#64) + 8#64 = ptr + 24#64 by rw [BitVec.add_assoc]; rfl] at hp16
  have hp40 := ptsTo_append (addr := ptr + 40#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 40#64) + 8#64 = ptr + 48#64 by rw [BitVec.add_assoc]; rfl] at hp40
  dsimp only [cst16NicheBytes]; rw [hp0, hp16, hp40]
  have hv1 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide)
  have hv2 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x18#64) 1#64
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (ptr + 0x18#64) + 16#64 = ptr + 40#64 by rw [BitVec.add_assoc]; rfl] at hv2
  have hauth : (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 56#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x30#64) + 8#64 = ptr + 56#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UcHdrSentFlexOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full 0#64 ∗ ptsToU64 (ptr + 32#64) .full 1#64 ∗ ptsToU64 (ptr + 40#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x30#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 56#64) .full tail40) ∗
    ptsToU64 (ptr + 0x60#64) .full 0#64) ?_
  exact sepConj_mono hv1 (sepConj_mono hv2 (sepConj_mono_left _ hauth))

theorem ucEkSentFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 32#64) .full tail40 ∗
     ptsTo (ptr + 0x48#64) .full (leBytes64 0#64)) ⊢
      UcEkSentFlexOwn fresh block ptr default := by
  have hp0 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  rw [length_leBytes64] at hp0
  have hp16 := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide)
  rw [length_leBytes64, show (ptr + 16#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hp16
  dsimp only [cst16NicheBytes]; rw [hp0, hp16]
  have hv := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide)
  have hauth : (ptsToU64 (ptr + 0x18#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 32#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn block (ptr + 0x18#64) .full none := by
    unfold OptProtoAuthenticatorOwn
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [show (ptr + 0x18#64) + 8#64 = ptr + 32#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ht40⟩ Entails.rfl
  unfold UcEkSentFlexOwn; dsimp only [default, Inhabited.default]
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    (ptsToU64 (ptr + 0x18#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 32#64) .full tail40) ∗
    ptsToU64 (ptr + 0x48#64) .full 0#64) ?_
  exact sepConj_mono hv (sepConj_mono_left _ hauth)

theorem ucHdrRecvFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 32#64) .full tail40 ∗
     ptsTo (ptr + 72#64) .full (leBytes64 0#64)) ⊢
      UcHdrRecvFlexOwn fresh block ptr default := by
  exact ucEkSentFlexOwn_default_of_stps fresh block ptr tail40 hb ht40

theorem ucCt1SentEkRecvFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 48#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 64#64) .full cst16NicheBytes ∗
     ptsTo (ptr + 80#64) .full tail40 ∗
     ptsTo (ptr + 0x78#64) .full (leBytes64 0#64)) ⊢
      UcCt1SentEkRecvFlexOwn (fresh, fresh, fresh) block ptr default := by
  exact ucCt1SentFlexOwn_default_of_stps fresh block ptr tail40 hb ht40

/-! ## 2. Polymorphic Nested-Loop `InnerBudgetU` & Unified Combinators -/

/-- Two-mode budget invariant for an inlined length-delimited inner message loop.
- `.linear`: `curP - Cp * (innerRest0.length - cur_in.length) ≤ pa_in` (exact legacy bound).
- `.canon`: tracks the inner canonical evaluator's total cost `(totP, totS)` and remaining cost
  `(remP, remS)`, maintaining both `remP ≤ pa_in` and `curP - totP + remP ≤ pa_in`. -/
@[expose] def InnerBudgetU {MIn FIn : Type} (mode : BudgetMode)
    (inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8)))
    (inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat))
    (Cp Cs curP curS : Nat) (inF0 : FIn) (inM0 : MIn)
    (innerRest0 : List (BitVec 8)) (innerLimit depthIn : Nat)
    (curF : FIn) (curU : MIn) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) : Prop :=
  match mode with
  | .linear =>
    curP - Cp * (innerRest0.length - cur_in.length) ≤ pa_in ∧
    curS - Cs * (innerRest0.length - cur_in.length) ≤ sa_in
  | .canon =>
    ∃ rf totP totS remP remS,
      mergeLoopCanon inMf inSc (innerRest0.length - innerLimit) inF0 inM0 innerRest0 innerLimit depthIn =
        some (rf, totP, totS) ∧
      mergeLoopCanon inMf inSc (cur_in.length - innerLimit) curF curU cur_in innerLimit depthIn =
        some (rf, remP, remS) ∧
      totP ≤ curP ∧ totS ≤ curS ∧ remP ≤ pa_in ∧ remS ≤ sa_in ∧
      curP - totP + remP ≤ pa_in ∧ curS - totS + remS ≤ sa_in

/-- Generic inner-loop step invariant on `mergeLoopBin`. -/
theorem inner_step_loop_gen {MIn : Type}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {u0 curU nextU : MIn} {innerRest0 cur_in rest_in rest_in' : List (BitVec 8)}
    {innerLimit depthIn : Nat} {tag_in : BitVec 32} {wt_in : WireType}
    (hgt_in : innerLimit < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hok_in : inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, rest_in'))
    (hloop_in : mergeLoopBin inMf (innerRest0.length - innerLimit) u0 innerRest0 innerLimit depthIn =
      mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn) :
    mergeLoopBin inMf (innerRest0.length - innerLimit) u0 innerRest0 innerLimit depthIn =
      mergeLoopBin inMf (rest_in'.length - innerLimit) nextU rest_in' innerLimit depthIn := by
  have hlt1 := decodeKey_length_lt hdk_in
  have hle2 := (hinMf curU tag_in wt_in depthIn).length_le hok_in
  obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  refine hloop_in.trans ?_
  rw [hfi, mergeLoopBin.eq_def]
  simp only [show ¬ (cur_in.length ≤ innerLimit) by omega, ↓reduceIte, hdk_in, hok_in, Except.toOption]
  exact mergeLoopBin_fuel hinMf _ rest_in' _ fi _ nextU depthIn (Nat.le_refl _) (by omega) (Nat.le_refl _)

/-- Generic inner-loop `none` witness from a failing field step. -/
theorem inner_none_of_field_err_gen {MIn : Type}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {curU : MIn} {cur_in rest_in : List (BitVec 8)} {innerLimit depthIn : Nat}
    {tag_in : BitVec 32} {wt_in : WireType} {ef : DecodeErr}
    (hgt_in : innerLimit < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (herr_in : inMf curU tag_in wt_in rest_in depthIn = .error ef) :
    mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by
  obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hfi, mergeLoopBin.eq_def]
  simp [show ¬ (cur_in.length ≤ innerLimit) by omega, hdk_in, herr_in, Except.toOption]

/-- Generic inner-loop `none` witness from a failing `decodeKey`. -/
theorem inner_none_of_dk_err_gen {MIn : Type}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {curU : MIn} {cur_in : List (BitVec 8)} {innerLimit depthIn : Nat}
    (hgt_in : innerLimit < cur_in.length) (hdk_err : (decodeKey cur_in).toOption = none) :
    mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by
  obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hfi, mergeLoopBin.eq_def]
  simp [show ¬ (cur_in.length ≤ innerLimit) by omega, hdk_err]

/-- Generic inner-loop `none` witness from inner EOF overshoot (`cur_in.length < innerLimit`). -/
theorem inner_none_of_eof_gen {MIn : Type}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {curU : MIn} {cur_in : List (BitVec 8)} {innerLimit depthIn : Nat}
    (hle_in : cur_in.length ≤ innerLimit) (hne_in : cur_in.length ≠ innerLimit) :
    mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by
  rw [mergeLoopBin.eq_def]
  simp [hle_in, hne_in]

private theorem outer_some_inner_loop_gen {MOut MIn : Type}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {curM mFin : MOut} {inM0 : MIn} {rest0 cur rest innerRest0 : List (BitVec 8)}
    {len innerLen : BitVec 64} {tagOut : BitVec 32} {depthMid depthIn : Nat}
    (hd : depthMid = depthIn + 1)
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hml : mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid =
      some mFin) :
    rest0.length - len.toNat ≤ innerRest0.length - innerLen.toNat ∧
      ∃ u', mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat))
        inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn = some u' := by
  subst hd
  obtain ⟨fo, hfo⟩ : ∃ fo, cur.length - (rest0.length - len.toNat) = fo + 1 :=
    ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  rw [hfo, mergeLoopBin.eq_def] at hml
  simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk_out, Except.toOption] at hml
  rcases hmf : outMf curM tagOut .lengthDelimited rest (depthIn + 1) with _ | ⟨nextM, rest'⟩
  · simp [hmf] at hml
  · simp only [hmf] at hml
    have hlim_out := mergeLoopBin_limit_le_of_some hml
    obtain ⟨uFin, hmm⟩ := hout_split nextM rest' hmf
    have hbin := mergeMessageBin_eq_proto_mergeMessage hinMf .lengthDelimited inM0 rest depthIn
    rw [hmm, mergeMessageBin_of_loop hdv_in hlen_in] at hbin
    rcases hli : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat))
        inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn with _ | u'
    · simp [hli, Except.toOption] at hbin
    · simp only [hli] at hbin; dsimp only [Except.toOption] at hbin
      injection hbin with hpair; injection hpair with _ hdrop_eq
      have hlen_r : rest'.length = innerRest0.length - innerLen.toNat := by rw [← hdrop_eq, List.length_drop]
      exact ⟨by omega, u', rfl⟩

/-- Generic `.linear` step-availability bound inside an inlined inner loop. -/
theorem inner_has_step_lin {MOut MIn : Type}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {C E kOut avail curP pa_in depthOut depthMid depthIn : Nat}
    {mOut0 curM : MOut} {inM0 : MIn} {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)}
    {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hbp : LoopBudget outMf C E kOut avail mOut0 bs depthOut curM cur (rest0.length - len.toNat) depthMid curP)
    (hpa_in : curP - C * (innerRest0.length - cur_in.length) ≤ pa_in)
    (hd : depthMid = depthIn + 1 := by rfl) :
    C ≤ pa_in := by
  have hlt1 := decodeKey_length_lt hdk_out; have hlt2 := decodeVarint_length_lt hdv_in
  unfold LoopBudget at hbp
  rcases hml : mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid with _ | mFin
  · rw [hml] at hbp
    have hmul := Nat.mul_le_mul_left C (show (innerRest0.length - cur_in.length) + 1 ≤ cur.length by omega)
    rw [Nat.left_distrib, Nat.mul_one] at hmul; omega
  · rw [hml] at hbp
    obtain ⟨hlim, _⟩ := outer_some_inner_loop_gen hinMf hd hgt_out hdk_out hdv_in hlen_in hout_split hml
    have hmul := Nat.mul_le_mul_left C (show (innerRest0.length - cur_in.length) + 1 ≤ cur.length - (rest0.length - len.toNat) by omega)
    rw [Nat.left_distrib, Nat.mul_one] at hmul; omega

/-- Initializes `InnerBudgetU` upon entering an inlined length-delimited sub-message loop. -/
theorem innerBudgetU_init {MOut FOut MIn FIn : Type} {mode : BudgetMode}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    {Cp Ep Cs Es kOut pa sa curP curS depthOut depthMid depthIn : Nat}
    {fOut0 curFOut nextFOut : FOut} {mOut0 curM : MOut} {inF0 : FIn} {inM0 : MIn}
    {bs rest0 cur rest innerRest0 : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcan_sc : mode = .canon → ∀ f' p s, outSc curFOut curM tagOut .lengthDelimited rest = some (f', p, s) →
      f' = nextFOut ∧ ∃ rf, mergeMsgCanon inMf inSc .lengthDelimited inF0 inM0 rest depthMid = some (rf, p, s))
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur
      (rest0.length - len.toNat) depthMid curP curS)
    (hd : depthMid = depthIn + 1 := by rfl) :
    InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn
      inF0 inM0 innerRest0 curP curS := by
  cases mode with
  | linear => exact ⟨by simp, by simp⟩
  | canon =>
    subst hd
    obtain ⟨f', cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt_out hdk_out hb_out
    obtain ⟨_, rf, hmc⟩ := hcan_sc rfl f' cp cs hsc
    unfold mergeMsgCanon at hmc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      hdv_in, Except.toOption, show ¬ (innerRest0.length < innerLen.toNat) by omega, Nat.add_sub_cancel] at hmc
    have hfuel : innerRest0.length - (innerRest0.length - innerLen.toNat) = innerLen.toNat := by omega
    have hmc' : mergeLoopCanon inMf inSc (innerRest0.length - (innerRest0.length - innerLen.toNat))
        inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn = some (rf, cp, cs) := by
      rwa [hfuel]
    exact ⟨rf, cp, cs, cp, cs, hmc', hmc', hcp, hcs, hcp, hcs, by omega, by omega⟩

/-- Derives `deps.varintPhys ≤ pa_in ∧ deps.varintSlots ≤ sa_in` inside an inlined inner loop. -/
theorem innerBudgetU_varint_le {MOut FOut MIn FIn : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat}
    {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hb_out : LoopBudgetU mode outMf outSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots kOut pa sa
      fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc deps.stepPhys deps.stepSlots curP curS inF0 inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in)
    (hd : depthMid = depthIn + 1 := by rfl) :
    deps.varintPhys ≤ pa_in ∧ deps.varintSlots ≤ sa_in := by
  cases mode with
  | linear =>
    obtain ⟨hbp, hbs⟩ := hb_out; obtain ⟨hpa_in, hsa_in⟩ := hb_in
    have h1 := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hout_split hbp hpa_in hd
    have h2 := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hout_split hbs hsa_in hd
    have := deps.stepPhys_bounds; have := deps.stepSlots_bounds
    have := deps.errPhys_bounds; have := deps.errSlots_bounds
    exact ⟨by omega, by omega⟩
  | canon =>
    have ⟨hvp, hvs⟩ := deps.h_canon_varint rfl
    exact ⟨by omega, by omega⟩

/-- Contradicts `.canon` whenever the inner loop evaluates to `none` (EOF overshoot, `decodeVarint`
error, `decodeKey` error, or field error), returning `mode = .linear` and outer error bounds. -/
theorem innerBudgetU_err_of_none {MOut FOut MIn FIn : Type} {mode : BudgetMode}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    (houtMf : ∀ m tag wt d, ProtoPrefixStep (fun bs => outMf m tag wt bs d))
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {Cp Ep Cs Es kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat}
    {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hout_err : ∀ ef, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .error ef →
      outMf curM tagOut .lengthDelimited rest depthMid = .error ef)
    (hnone_in : mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) depthIn = none)
    (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn =
      mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) depthIn)
    (hloop_out : mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0
      (rest0.length - len.toNat) depthMid =
      mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur
      (rest0.length - len.toNat) depthMid)
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur
      (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in)
    (hdOut : depthOut = depthMid + 1 := by rfl) (hdMid : depthMid = depthIn + 1 := by rfl) :
    mode = .linear ∧
    ∃ e, mergeMessage outMf .lengthDelimited mOut0 bs depthOut = .error e ∧
      pa - msgPhysNeedU mode outMf outSc Cp Ep kOut .lengthDelimited fOut0 mOut0 bs depthOut +
        Cp * rest.length + Cp + (kOut + 1) * Ep ≤ curP ∧
      sa - msgSlotsNeedU mode outMf outSc Cs Es kOut .lengthDelimited fOut0 mOut0 bs depthOut +
        Cs * rest.length + Cs + (kOut + 1) * Es ≤ curS := by
  cases mode with
  | canon =>
    rcases hb_in with ⟨rf, _, _, remP, remS, _, hrem, _⟩
    obtain ⟨uFin, hbin⟩ := mergeLoopCanon_to_bin _ _ _ _ _ _ _ _ _ hrem
    rw [hnone_in] at hbin; cases hbin
  | linear =>
    subst hdMid
    have hnone_bin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = none := by
      rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hnone_in]; rfl
    obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none hinMf hnone_bin
    exact loopU_err_of_field houtMf hdv0 hlen_le hgt_out hdk_out (hout_err ef hmm_in) hloop_out hb_out hdOut

/-- Proves `mode = .linear` when `inSc curF curU tag_in wt_in rest_in = none` inside the inner loop. -/
theorem innerBudgetU_step_not_canon {MIn FIn : Type} {mode : BudgetMode}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    {Cp Cs curP curS pa_in sa_in innerLimit depthIn : Nat}
    {inF0 curF : FIn} {inM0 curU : MIn} {innerRest0 cur_in rest_in : List (BitVec 8)}
    {tag_in : BitVec 32} {wt_in : WireType}
    (hgt_in : innerLimit < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hsc_none : inSc curF curU tag_in wt_in rest_in = none)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn
      curF curU cur_in pa_in sa_in) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb_in with ⟨rf, _, _, remP, remS, _, hrem, _⟩
    obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
    rw [hfi, mergeLoopCanon.eq_def] at hrem
    simp [show ¬ (cur_in.length ≤ innerLimit) by omega, hdk_in, hsc_none, Except.toOption] at hrem

/-- Extracts the current step's canonical info from `InnerBudgetU .canon`. -/
theorem innerBudgetU_canon_step_info {MIn FIn : Type}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    {Cp Cs curP curS pa_in sa_in innerLimit depthIn : Nat}
    {inF0 curF : FIn} {inM0 curU : MIn} {innerRest0 cur_in rest_in : List (BitVec 8)}
    {tag_in : BitVec 32} {wt_in : WireType}
    (hgt_in : innerLimit < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hb_in : InnerBudgetU .canon inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn
      curF curU cur_in pa_in sa_in) :
    ∃ nextF cp cs, inSc curF curU tag_in wt_in rest_in = some (nextF, cp, cs) ∧ cp ≤ pa_in ∧ cs ≤ sa_in := by
  rcases hb_in with ⟨rf, totP, totS, remP, remS, _, hrem, _, _, hremP, hremS, _, _⟩
  obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hfi, mergeLoopCanon.eq_def] at hrem
  simp only [show ¬ (cur_in.length ≤ innerLimit) by omega, ↓reduceIte, hdk_in, Except.toOption] at hrem
  rcases hsc : inSc curF curU tag_in wt_in rest_in with _ | ⟨nextF, cp, cs⟩
  · simp [hsc] at hrem
  · rw [hsc] at hrem; dsimp only at hrem
    rcases hstep : inMf curU tag_in wt_in rest_in depthIn with _ | ⟨nextU, rest_in'⟩
    · simp [hstep] at hrem
    · rw [hstep] at hrem; dsimp only at hrem
      rcases hnext : mergeLoopCanon inMf inSc fi nextF nextU rest_in' innerLimit depthIn with _ | ⟨finF, rp, rs⟩
      · simp [hnext] at hrem
      · rw [hnext] at hrem; injection hrem with hpair
        have ⟨_, h1, h2⟩ : finF = rf ∧ cp + rp = remP ∧ cs + rs = remS := by simpa [Prod.mk.injEq] using hpair
        exact ⟨nextF, cp, cs, rfl, by omega, by omega⟩

/-- Advances `mergeLoopBin` and `InnerBudgetU` across any successful inner field step. -/
theorem innerBudgetU_step_ok {MIn FIn : Type} {mode : BudgetMode}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {Cp Cs curP curS pa_in sa_in pa_in' sa_in' costP costS innerLimit depthIn : Nat}
    {inF0 curF nextF : FIn} {inM0 curU nextU : MIn}
    {innerRest0 cur_in rest_in rest_in' : List (BitVec 8)}
    {tag_in : BitVec 32} {wt_in : WireType}
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerLimit < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hok_in : inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, rest_in'))
    (hcost_lin : mode = .linear →
      costP ≤ Cp * (cur_in.length - rest_in'.length) ∧ costS ≤ Cs * (cur_in.length - rest_in'.length))
    (hcan_eq : mode = .canon → inSc curF curU tag_in wt_in rest_in = some (nextF, costP, costS))
    (hpa_sub : pa_in - costP ≤ pa_in') (hsa_sub : sa_in - costS ≤ sa_in')
    (hloop_in : mergeLoopBin inMf (innerRest0.length - innerLimit) inM0 innerRest0 innerLimit depthIn =
      mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn
      curF curU cur_in pa_in sa_in) :
    mergeLoopBin inMf (innerRest0.length - innerLimit) inM0 innerRest0 innerLimit depthIn =
      mergeLoopBin inMf (rest_in'.length - innerLimit) nextU rest_in' innerLimit depthIn ∧
    InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn
      nextF nextU rest_in' pa_in' sa_in' := by
  have hlt1 := decodeKey_length_lt hdk_in
  have hle2 := (hinMf curU tag_in wt_in depthIn).length_le hok_in
  have hloop' := inner_step_loop_gen hinMf hgt_in hdk_in hok_in hloop_in
  refine ⟨hloop', ?_⟩
  cases mode with
  | linear =>
    obtain ⟨hpa, hsa⟩ := hb_in
    obtain ⟨hcP, hcS⟩ := hcost_lin rfl
    have hmulP : Cp * (innerRest0.length - cur_in.length) + Cp * (cur_in.length - rest_in'.length) =
        Cp * (innerRest0.length - rest_in'.length) := by
      rw [← Nat.left_distrib]; congr 1; omega
    have hmulS : Cs * (innerRest0.length - cur_in.length) + Cs * (cur_in.length - rest_in'.length) =
        Cs * (innerRest0.length - rest_in'.length) := by
      rw [← Nat.left_distrib]; congr 1; omega
    exact ⟨by omega, by omega⟩
  | canon =>
    rcases hb_in with ⟨rf, totP, totS, remP, remS, htot, hrem, htP, htS, hremP, hremS, hdP, hdS⟩
    obtain ⟨fi, hfi⟩ : ∃ fi, cur_in.length - innerLimit = fi + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
    rw [hfi, mergeLoopCanon.eq_def] at hrem
    simp only [show ¬ (cur_in.length ≤ innerLimit) by omega, ↓reduceIte, hdk_in, hcan_eq rfl, hok_in, Except.toOption] at hrem
    rcases hnext : mergeLoopCanon inMf inSc fi nextF nextU rest_in' innerLimit depthIn with _ | ⟨finF, rp, rs⟩
    · simp [hnext] at hrem
    · rw [hnext] at hrem; injection hrem with hpair
      have ⟨hfin, h1, h2⟩ : finF = rf ∧ costP + rp = remP ∧ costS + rs = remS := by simpa [Prod.mk.injEq] using hpair
      subst hfin
      rw [mergeLoopCanon_fuel hinMf (rest_in'.length - innerLimit) rest_in' innerLimit fi (rest_in'.length - innerLimit)
        nextF nextU depthIn (Nat.le_refl _) (by omega) (Nat.le_refl _)] at hnext
      exact ⟨finF, totP, totS, rp, rs, htot, hnext, htP, htS, by omega, by omega, by omega, by omega⟩

/-- Extracts `bytes::merge` phys/slots bounds and `.canon` preconditions inside an inlined inner loop. -/
theorem innerBudgetU_bytes_budget {MOut FOut MIn FIn : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat}
    {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF nextF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in rest_in : List (BitVec 8)}
    {len innerLen : BitVec 64} {tagOut tag_in : BitVec 32} {wt_in : WireType}
    (frBit : Bool)
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hsc_eq : inSc curF curU tag_in wt_in rest_in =
      if frBit && (mergeBytes wt_in rest_in).toOption.isSome then
        some (nextF, bytesMergeCanonPhys wt_in rest_in, bytesMergeCanonSlots wt_in rest_in)
      else none)
    (hb_out : LoopBudgetU mode outMf outSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots kOut pa sa
      fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc deps.stepPhys deps.stepSlots curP curS inF0 inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in)
    (hd : depthMid = depthIn + 1 := by rfl) :
    bytesCostP mode deps.bytesPhys wt_in rest_in ≤ pa_in ∧
    bytesCostS mode deps.bytesSlots wt_in rest_in ≤ sa_in ∧
    (mode = .canon → frBit = true ∧ ∃ newBs cur', mergeBytes wt_in rest_in = .ok (newBs, cur')) ∧
    (mode = .canon → inSc curF curU tag_in wt_in rest_in =
      some (nextF, bytesCostP mode deps.bytesPhys wt_in rest_in, bytesCostS mode deps.bytesSlots wt_in rest_in)) := by
  cases mode with
  | linear =>
    obtain ⟨hbp, hbs⟩ := hb_out; obtain ⟨hpa_in, hsa_in⟩ := hb_in
    have h1 := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hout_split hbp hpa_in hd
    have h2 := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hout_split hbs hsa_in hd
    have := deps.stepPhys_bounds; have := deps.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS]
    exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
  | canon =>
    obtain ⟨f', cp, cs, hsc, hcp, hcs⟩ := innerBudgetU_canon_step_info hgt_in hdk_in hb_in
    rw [hsc_eq] at hsc
    cases hfr : frBit with
    | false => simp [hfr] at hsc
    | true =>
      rcases hmb : mergeBytes wt_in rest_in with _ | ⟨newBs, cur'⟩
      · simp [hfr, hmb, Except.toOption] at hsc
      · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩
        exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩, fun _ => by
          rw [hsc_eq]; simp [hfr, hmb, Except.toOption, bytesCostP, bytesCostS]⟩

private theorem inner_sub_msg_budget_lin {MOut MIn SubM : Type}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {C E kOut kSub avail curP pa_in depthOut depthMid depthIn : Nat}
    {mOut0 curM : MOut} {inM0 curU : MIn} {subInit : SubM}
    {bs rest0 cur rest innerRest0 cur_in rest_in : List (BitVec 8)}
    {len innerLen : BitVec 64} {tagOut tag_in : BitVec 32} {wt_in : WireType}
    (hk : kSub ≤ kOut) (hd : depthMid = depthIn + 1)
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hout_err : ∀ ef, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .error ef →
      outMf curM tagOut .lengthDelimited rest depthMid = .error ef)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hin_err : ∀ es, mergeMessage subMf wt_in subInit rest_in depthIn = .error es →
      inMf curU tag_in wt_in rest_in depthIn = .error es)
    (hin_ok : ∀ s' r', mergeMessage subMf wt_in subInit rest_in depthIn = .ok (s', r') →
      ∃ nextU, inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, r'))
    (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn =
      mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) depthIn)
    (hbp : LoopBudget outMf C E kOut avail mOut0 bs depthOut curM cur (rest0.length - len.toNat) depthMid curP)
    (hpa_in : curP - C * (innerRest0.length - cur_in.length) ≤ pa_in) :
    mergePhysNeed subMf C E kSub wt_in subInit rest_in depthIn ≤ pa_in := by
  have hlt_out := decodeKey_length_lt hdk_out; have hlt_dvin := decodeVarint_length_lt hdv_in
  have hlt_dkin := decodeKey_length_lt hdk_in
  unfold mergePhysNeed
  rcases hsub : mergeMessage subMf wt_in subInit rest_in depthIn with es | ⟨s', rest_in'⟩
  · dsimp only
    subst hd
    have hnone_in := inner_none_of_field_err_gen hgt_in hdk_in (hin_err es hsub)
    have hnone_bin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = none := by
      rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hnone_in]; rfl
    obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none hinMf hnone_bin
    have hberr := loopBudget_step_err hgt_out hdk_out (hout_err ef hmm_in) hbp
    have hmul : C * (innerRest0.length - cur_in.length) + C * rest_in.length ≤ C * rest.length := by
      rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left C (by omega)
    have hke : (kSub + 1) * E ≤ (kOut + 1) * E := Nat.mul_le_mul_right E (by omega)
    omega
  · dsimp only
    have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
    obtain ⟨nextU, hmf_in⟩ := hin_ok s' rest_in' hsub
    have hloop_in' := inner_step_loop_gen hinMf hgt_in hdk_in hmf_in hloop_in
    unfold LoopBudget at hbp
    rcases hml : mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur
        (rest0.length - len.toNat) depthMid with _ | mFin
    · rw [hml] at hbp
      have hmul : C * (innerRest0.length - cur_in.length) + C * (rest_in.length - rest_in'.length) ≤ C * cur.length := by
        rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left C (by omega)
      omega
    · rw [hml] at hbp
      obtain ⟨hlim_out, u', hli⟩ := outer_some_inner_loop_gen hinMf hd hgt_out hdk_out hdv_in hlen_in hout_split hml
      rw [hloop_in'] at hli
      have hlim_in := mergeLoopBin_limit_le_of_some hli
      have hmul : C * (innerRest0.length - cur_in.length) + C * (rest_in.length - rest_in'.length) ≤
          C * (cur.length - (rest0.length - len.toNat)) := by
        rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left C (by omega)
      omega

/-- Derives sub-message phys/slots bounds and `.canon` preconditions inside an inlined inner loop
(e.g., `Authenticator::merge` inside any of the 7 inlined `Chunked*` inner loops). -/
theorem innerBudgetU_sub_msg_budget {MOut FOut MIn FIn SubM SubF : Type} {mode : BudgetMode}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)}
    (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {Cp Ep Cs Es kOut kSub pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat}
    {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF nextF : FIn} {inM0 curU : MIn}
    {subF0 : SubF} {subInit : SubM}
    {bs rest0 cur rest innerRest0 cur_in rest_in : List (BitVec 8)}
    {len innerLen : BitVec 64} {tagOut tag_in : BitVec 32} {wt_in : WireType}
    (hk : kSub ≤ kOut)
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hout_err : ∀ ef, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .error ef →
      outMf curM tagOut .lengthDelimited rest depthMid = .error ef)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
      ∃ uFin, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (uFin, rest'))
    (hin_err : ∀ es, mergeMessage subMf wt_in subInit rest_in depthIn = .error es →
      inMf curU tag_in wt_in rest_in depthIn = .error es)
    (hin_ok : ∀ s' r', mergeMessage subMf wt_in subInit rest_in depthIn = .ok (s', r') →
      ∃ nextU, inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, r'))
    (hcan_sc : mode = .canon → ∀ f' p s, inSc curF curU tag_in wt_in rest_in = some (f', p, s) →
      f' = nextF ∧ ∃ rf, mergeMsgCanon subMf subSc wt_in subF0 subInit rest_in depthIn = some (rf, p, s))
    (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn =
      mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in
      (innerRest0.length - innerLen.toNat) depthIn)
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur
      (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in)
    (hd : depthMid = depthIn + 1 := by rfl) :
    msgPhysNeedU mode subMf subSc Cp Ep kSub wt_in subF0 subInit rest_in depthIn ≤ pa_in ∧
    msgSlotsNeedU mode subMf subSc Cs Es kSub wt_in subF0 subInit rest_in depthIn ≤ sa_in ∧
    (mode = .canon → (mergeMsgCanon subMf subSc wt_in subF0 subInit rest_in depthIn).isSome = true) ∧
    (mode = .canon → inSc curF curU tag_in wt_in rest_in =
      some (nextF,
        msgPhysNeedU mode subMf subSc Cp Ep kSub wt_in subF0 subInit rest_in depthIn,
        msgSlotsNeedU mode subMf subSc Cs Es kSub wt_in subF0 subInit rest_in depthIn)) := by
  cases mode with
  | linear =>
    obtain ⟨hbp, hbs⟩ := hb_out; obtain ⟨hpa_in, hsa_in⟩ := hb_in
    exact ⟨inner_sub_msg_budget_lin hinMf hk hd hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hdk_in
        hout_err hout_split hin_err hin_ok hloop_in hbp hpa_in,
      inner_sub_msg_budget_lin hinMf hk hd hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hdk_in
        hout_err hout_split hin_err hin_ok hloop_in hbs hsa_in,
      (fun h => nomatch h), (fun h => nomatch h)⟩
  | canon =>
    obtain ⟨f', cp, cs, hsc, hcp, hcs⟩ := innerBudgetU_canon_step_info hgt_in hdk_in hb_in
    obtain ⟨rfl, rf, hmc⟩ := hcan_sc rfl f' cp cs hsc
    dsimp only [msgPhysNeedU, msgSlotsNeedU]
    rw [hmc]
    exact ⟨hcp, hcs, fun _ => rfl, fun _ => hsc⟩

/-- Advances outer `mergeLoopBin` and outer `LoopBudgetU` upon normal inner-loop exit
(`cur_in.length = innerRest0.length - innerLen.toNat`). -/
theorem innerBudgetU_exit_loopU {MOut FOut MIn FIn : Type} {mode : BudgetMode}
    {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
    {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
    {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
    {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
    (houtMf : ∀ m tag wt d, ProtoPrefixStep (fun bs => outMf m tag wt bs d))
    {Cp Ep Cs Es kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat}
    {fOut0 curFOut nextFOut : FOut} {mOut0 curM nextM : MOut} {inF0 curF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length)
    (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (heq_in : cur_in.length = innerRest0.length - innerLen.toNat)
    (hmf_out : outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, cur_in))
    (hcan_sc : mode = .canon → ∀ f' p s, outSc curFOut curM tagOut .lengthDelimited rest = some (f', p, s) →
      f' = nextFOut ∧ ∃ rf, mergeMsgCanon inMf inSc .lengthDelimited inF0 inM0 rest depthMid = some (rf, p, s))
    (hloop_out : mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0
      (rest0.length - len.toNat) depthMid =
      mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur
      (rest0.length - len.toNat) depthMid)
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur
      (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0
      (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in)
    (hdOut : depthOut = depthMid + 1 := by rfl) (hdMid : depthMid = depthIn + 1 := by rfl) :
    mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0
      (rest0.length - len.toNat) depthMid =
      mergeLoopBin outMf (cur_in.length - (rest0.length - len.toNat)) nextM cur_in
      (rest0.length - len.toNat) depthMid ∧
    LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut nextFOut nextM cur_in
      (rest0.length - len.toNat) depthMid pa_in sa_in := by
  have hlt1 := decodeKey_length_lt hdk_out
  have hlt2 := decodeVarint_length_lt hdv_in
  cases mode with
  | linear =>
    obtain ⟨hpa_in, hsa_in⟩ := hb_in
    exact loopU_ok_of_field houtMf hgt_out hdk_out hmf_out
      (costP := Cp * (innerRest0.length - cur_in.length))
      (costS := Cs * (innerRest0.length - cur_in.length))
      (nextF := nextFOut) (nextPhys := pa_in) (nextSlots := sa_in)
      (fun _ => ⟨Nat.mul_le_mul_left Cp (by omega), Nat.mul_le_mul_left Cs (by omega)⟩)
      (fun h => nomatch h) hpa_in hsa_in hloop_out hb_out hdOut
  | canon =>
    subst hdMid
    rcases hb_in with ⟨rf, totP, totS, remP, remS, htot, hrem, _, _, _, _, hdP, hdS⟩
    rw [mergeLoopCanon.eq_def] at hrem
    simp only [show cur_in.length ≤ innerRest0.length - innerLen.toNat by omega, ↓reduceIte,
      beq_iff_eq.mpr heq_in, Option.some.injEq, Prod.mk.injEq] at hrem
    rcases hrem with ⟨_, hremP0, hremS0⟩
    subst hremP0; subst hremS0
    obtain ⟨f', cp, cs, _, _, hsc, _, _, _⟩ := loopU_step_canon_info hgt_out hdk_out hb_out
    obtain ⟨rfl, rf', hmc⟩ := hcan_sc rfl f' cp cs hsc
    unfold mergeMsgCanon at hmc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      hdv_in, Except.toOption, show ¬ (innerRest0.length < innerLen.toNat) by omega, Nat.add_sub_cancel] at hmc
    have hfuel : innerRest0.length - (innerRest0.length - innerLen.toNat) = innerLen.toNat := by omega
    rw [hfuel, hmc] at htot
    injection htot with hpair
    have ⟨_, hcp_eq, hcs_eq⟩ : rf' = rf ∧ cp = totP ∧ cs = totS := by simpa [Prod.mk.injEq] using hpair
    subst hcp_eq; subst hcs_eq
    exact loopU_ok_of_field houtMf hgt_out hdk_out hmf_out
      (costP := cp) (costS := cs) (nextF := f') (nextPhys := pa_in) (nextSlots := sa_in)
      (fun h => nomatch h) (fun _ => hsc) (by omega) (by omega) hloop_out hb_out hdOut

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked
