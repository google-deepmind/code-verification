/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import

/-!
# Mid-PC Cut-Point Invariants & Epilogue Closure for `spqr::send::<Coins>` (`Cli.SpqrSendCutPoints`)

Defines the shared cut-point predicates decomposing the `3,437`-instruction `spqrSendCoinsAtom`
across four parallel proof shards ([LibsignalBinary](../../../README.md)):
- `SendChainAt0c00` (`0x0c00` post-`States::send` convergence),
- `SendEncodeAt1004` (`0x1004` entry to inlined `PqRatchetState::encode_to_vec`),
- `SendDropStateAt18bc` (`0x18bc` entry to inlined `drop_in_place<PqRatchetState>`),
- `SendDropExitAt11fc` & `SendDropChainAt1204` (`0x11fc` / `0x1204` early & post-drop chain cleanup),
- `SendEpilogueAt121c` (`0x121c..0x123c` register-restore epilogue, proved `0-sorry` here).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendCutPoints

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow
  ptsTo_append sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder EncodingError Chunk ChainPB VersionNegotiationPB EpochSecret
  Message Send V1Send V1State PqRatchetState States
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  spqrDecodeState pqRatchetStateToPb sendAfterStates send sendPanicsPureB MlKem
)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (
  mlkemPk1Sym mlkemPk2Sym mlkemPk1Spec mlkemPk2Spec
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom spqrKeysSampledSendHdrChunkSym spqrCt1SampledSendCt1ChunkSym
  spqrPolyEncoderNextChunkSym spqrPolyEncoderEncodeBytesSym
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn PolyDecoderOwn PolyEncoderErrOwn ChunkOwn OptChainPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own V1StatePBOwn PqRatchetStatePBOwn StatesOwn SendResultOwn
  SpqrSendSampleNttTerminates
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter sendChunkSingleSpec
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  spqrSendNextPtrAfter CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_ptsToU64)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord PolyEncoderBodyOwn StatesBodyOwn relocatable_polyEncoderBodyOwn
)

/-! ## 1. Supplementary `.rodata`, `pk1`/`pk2`, & 64-Bit `PolyEncoderTag64Own` Callee Specs -/

/-- `33`-byte HKDF info slice `"Signal_PQCKA_V1_MLKEM768:SCKA Key"` referenced at `0x062c..0x0630`
of `spqrSendCoinsAtom`. -/
abbrev sckaKeyInfoAtom := lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom

/-- Result envelope of `PolyEncoder::encode_bytes` with 64-bit `PolyEncoderTag64Own` discriminant
(`0#64` / `1#64` vs `Err` `2#64`). -/
@[expose] def PolyEncoderEncodeResTag64Own (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) : SepProp :=
  match res with
  | .ok enc => PolyEncoderTag64Own block ptr .full enc
  | .error (.polynomialError err) => PolyEncoderErrOwn ptr err
  | .error _ => ⌜False⌝

/-- `Relocatable` instance for `0x190`-byte `PolyEncoderTag64Own` (`8`-byte u64 tag + `0x188`-byte body). -/
theorem relocatable_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp) (enc : PolyEncoder) :
    Relocatable 0x190 (fun p => PolyEncoderTag64Own block p .full enc) := by
  let tag : BitVec 64 := match enc.s with | .points _ => 0#64 | .polys _ => 1#64
  refine Relocatable.congr (fun p hp => ⟨?_, ?_⟩)
    (Relocatable.seq (relocatable_ptsToU64 tag) (relocatable_polyEncoderBodyOwn block enc))
  · cases hs : enc.s <;> {
      unfold PolyEncoderTag64Own PolyEncoderBodyOwn
      simp only [tag, hs, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 384#64 = 392#64 from rfl,
        show (8#64 : BitVec 64) + 388#64 = 396#64 from rfl]
      rw [Carbon.sepConj_comm (ptsToU64 p .full _), Carbon.sepExists_sepConj_left]
      apply sepExists_elim; intro pad1
      rw [Carbon.sepConj_assoc]
      apply pure_sepConj_elim_left; intro ⟨_, hp1⟩
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨hp, hp1⟩ (by sep_perm) }
  · cases hs : enc.s <;> {
      unfold PolyEncoderTag64Own PolyEncoderBodyOwn
      simp only [tag, hs, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 384#64 = 392#64 from rfl,
        show (8#64 : BitVec 64) + 388#64 = 396#64 from rfl]
      apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; intro ⟨_, hp1⟩
      have hbnd : (p + 8#64).toNat + 392 ≤ 2 ^ 64 := by bv_omega
      refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepExists_intro _ pad1))
      exact Entails.trans (by sep_perm)
        (sepConj_mono Entails.rfl (pure_sepConj_intro_left ⟨hbnd, hp1⟩ Entails.rfl)) }

/-- `<PolyEncoder as Encoder>::encode_bytes` contract preserving 64-bit `PolyEncoderTag64Own`. -/
@[expose] def polyEncoderEncodeBytesTag64CallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧
      PolyEncoder.encodeBytes msg = .ok res ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x190 ∗
    ptsTo msgPtr dqMsg msg ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyEncoderEncodeResTag64Own block sretPtr res ∗
      ptsTo msgPtr dqMsg msg ∗
      heap physAfter slotsAfter

@[simp] theorem polyEncoderEncodeBytesTag64CallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesTag64CallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderEncodeBytesTag64CallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesTag64CallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyEncoder as Encoder>::next_chunk` contract preserving 64-bit `PolyEncoderTag64Own`. -/
@[expose] def polyEncoderNextChunkTag64PtrSpec (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := nextChunkStack
  pre := fun rb =>
    ⌜rb.x0 = encPtr ∧ rb.x8 = chunkPtr ∧
      encPtr.toNat % 8 = 0 ∧ encPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗
    PolyEncoderTag64Own block encPtr .full enc ∗
    ptsToUninit chunkPtr 0x22 ∗
    extraPre
  post := fun _ _ =>
    PolyEncoderTag64Own block encPtr .full enc' ∗
    ChunkOwn chunkPtr .full chunk ∗
    extraPost

@[simp] theorem polyEncoderNextChunkTag64PtrSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (polyEncoderNextChunkTag64PtrSpec block encPtr chunkPtr enc enc' chunk extraPre extraPost sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderNextChunkTag64PtrSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (polyEncoderNextChunkTag64PtrSpec block encPtr chunkPtr enc enc' chunk extraPre extraPost sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `sendChunkBraidSpec` variant preserving 64-bit `PolyEncoderTag64Own` at offset `0` (`Ct1Sampled`). -/
@[expose] def sendChunkBraidTag64Spec (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := frameSz + nextChunkStack
  pre := fun rb =>
    let stateSz := 0x190 + ucSz + 0x190
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    PolyEncoderTag64Own block selfPtr .full enc ∗
    UcOwn (selfPtr + 0x190#64) ∗
    PolyDecoderOwn block (selfPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗
    extraPre
  post := fun _ _ =>
    let stateSz := 0x190 + ucSz + 0x190
    ptsToUninit selfPtr stateSz ∗
    PolyEncoderTag64Own block sretPtr .full enc' ∗
    UcOwn (sretPtr + 0x190#64) ∗
    PolyDecoderOwn block (sretPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗
    extraPost

@[simp] theorem sendChunkBraidTag64Spec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkBraidTag64Spec block ucSz frameSz UcOwn selfPtr sretPtr enc enc' dec chunk extraPre extraPost sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sendChunkBraidTag64Spec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkBraidTag64Spec block ucSz frameSz UcOwn selfPtr sretPtr enc enc' dec chunk extraPre extraPost sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Supplementary callee hypotheses for `spqr::send::<Coins>` (`sckaKeyInfoAtom`, `pk1`, `pk2`,
`KeysSampled::send_hdr_chunk` at `0x68`, and 64-bit `PolyEncoderTag64Own` preservation). -/
structure CliSpqrSendArmsExtraDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (B : CliSpqrSendBudgets) : Prop where
  ctx_scka_info : ctx ⊢ RODataAtomLoaded sckaKeyInfoAtom pl
  mlkem_pk1_ok : AbiCallOk onExit (pl.symAddr mlkemPk1Sym) ctx mlkemPk1Spec
  mlkem_pk2_ok : AbiCallOk onExit (pl.symAddr mlkemPk2Sym) ctx mlkemPk2Spec
  keys_sampled_send_hdr_chunk_68_ok :
    ∀ (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
      Relocatable 0x68 TailOwn → (∃ len, len ≤ 1152 ∧ EncWF len enc) →
      PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrKeysSampledSendHdrChunkSym) ctx
        (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  ct1_sampled_send_ct1_chunk_tag64_ok :
    ∀ (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat),
      Relocatable 0x80 UcOwn → (∃ len, len ≤ 1152 ∧ EncWF len enc) →
      PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
        (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  poly_encode_bytes_tag64_ok :
    ∀ (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
      (res : Except EncodingError PolyEncoder) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
        (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
          (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)
  poly_next_chunk_tag64_ok :
    ∀ (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
      (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)

/-! ## 2. Callee-Saved SIMD & 96-Byte Saved GPR Frame (`sp0 - 0x60 .. sp0`) -/

/-- AAPCS64 callee-saved lower-64-bit SIMD invariant (`d8..d15` preserved relative to `rb0`). -/
@[expose] def SimdCalleeSaved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem simdCalleeSaved_refl (rb0 : MachineRegs) : SimdCalleeSaved rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCalleeSaved_of_call {rb0 rb1 rb2 : MachineRegs}
    (h1 : SimdCalleeSaved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    SimdCalleeSaved rb0 rb2 :=
  ⟨h2.d8_eq.trans h1.1, h2.d9_eq.trans h1.2.1, h2.d10_eq.trans h1.2.2.1,
   h2.d11_eq.trans h1.2.2.2.1, h2.d12_eq.trans h1.2.2.2.2.1,
   h2.d13_eq.trans h1.2.2.2.2.2.1, h2.d14_eq.trans h1.2.2.2.2.2.2.1,
   h2.d15_eq.trans h1.2.2.2.2.2.2.2⟩

/-- `96`-byte callee-saved GPR + FP/LR save area at `sp1 = rb0.sp - 0x60#64` (`sp + 0x1f20#64`). -/
@[expose] def SavedCalleeRegsOwn (sp1 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 sp1 .full rb0.x29 ∗
  ptsToU64 (sp1 + 0x08#64) .full rb0.x30 ∗
  ptsToU64 (sp1 + 0x10#64) .full rb0.x28 ∗
  ptsToU64 (sp1 + 0x18#64) .full rb0.x27 ∗
  ptsToU64 (sp1 + 0x20#64) .full rb0.x26 ∗
  ptsToU64 (sp1 + 0x28#64) .full rb0.x25 ∗
  ptsToU64 (sp1 + 0x30#64) .full rb0.x24 ∗
  ptsToU64 (sp1 + 0x38#64) .full rb0.x23 ∗
  ptsToU64 (sp1 + 0x40#64) .full rb0.x22 ∗
  ptsToU64 (sp1 + 0x48#64) .full rb0.x21 ∗
  ptsToU64 (sp1 + 0x50#64) .full rb0.x20 ∗
  ptsToU64 (sp1 + 0x58#64) .full rb0.x19

/-- Core postcondition of `spqr::send::<Coins>` before framing `SpqrOnceStorageInv pl`. -/
@[expose] def SendExitPost (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 : MachineRegs) (pc' : BitVec 64) : SepProp :=
  let padded := coinsTapePad tape
  ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SendResultOwn block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
        RustVecU8Own block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        heap physAfter slotsAfter)

@[expose] def SendExitPostOnce (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 : MachineRegs) (pc' : BitVec 64) : SepProp :=
  SendExitPost pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
    stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 pc' ∗
  SpqrOnceStorageInv pl

/-! ## 3. Cut-Points 1–4: Epilogue (`0x121c`), Chain Cleanup (`0x1204`, `0x11fc`), & Drop (`0x18bc`) -/

/-- Cut-point at `0x121c`: result written to `sretPtr`, all `0x1f20` local workspace bytes
uninitialized, ready to execute `add sp, #0x1f20; ldp ...; ret` (`0x121c..0x123c`). -/
@[expose] def SendEpilogueAt121c (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x1f20 ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    SendResultOwn block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap physAfter slotsAfter

/-- Cut-point at `0x1204`: drops `optChain` at `sp + 0x60` (`0x50` B) via `dropPbChainAtom` if
`optChain.isSome`, then falls through to `0x121c`. -/
@[expose] def SendDropChainAt1204 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (optChain : Option ChainPB) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x60 ∗
    OptChainPBOwn block (sp + 0x60#64) .full optChain ∗
    ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    SendResultOwn block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap physAfter slotsAfter

/-- Cut-point at `0x11fc`: `cmn x23, #0x1; b.ne 0x121c` — either `rb.x23 ≠ -1#64` (chain already
moved into `Chain::from_pb`, full `0x1f20` workspace uninitialized) or `rb.x23 = -1#64` with
`OptChainPBOwn ... (sp + 0x60#64) .full none` at `sp + 0x60..0xb0`. -/
@[expose] def SendDropExitAt11fc (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) : SepProp :=
  if rb.x23 = vecNoneNicheWord then
    SendDropChainAt1204 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb none
  else
    SendEpilogueAt121c pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb

/-- Optional `-1`-sentinel ChainPB guard at `sp + 0x60..0xb0` when `x23 == -1`. -/
@[expose] def ChainSlotAt0x60 (block : BitVec 64 → Nat → SepProp) (sp x23 : BitVec 64) : SepProp :=
  if x23 = vecNoneNicheWord then OptChainPBOwn block (sp + 0x60#64) .full none
  else ptsToUninit (sp + 0x60#64) 0x50

/-- Cut-point at `0x18bc`: `SendResultOwn` (`Ok out`) is written to `sretPtr`, empty `msgKey`
deallocated, and `PqRatchetStatePBOwn` (`0x160` B) sits at `sp + 0x1260..0x13c0` ready to be
dropped in place (`0x18bc..0x19c0`, `0x1a3c..0x1e68` -> `0x11fc`). -/
@[expose] def SendDropStateAt18bc (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (newPb : PqRatchetState) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      (rb.x21 = vecNoneNicheWord ∨ rb.x19 = 0#64) ∧
      (rb.x25 = vecNoneNicheWord ↔ newPb.chain = none) ∧
      physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x60 ∗
    ChainSlotAt0x60 block sp rb.x23 ∗
    ptsToUninit (sp + 0xb0#64) (0x1260 - 0xb0) ∗
    PqRatchetStatePBOwn block (sp + 0x1260#64) .full newPb ∗
    ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    SendResultOwn block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap physAfter slotsAfter

/-! ## 4. Cut-Points 5 & 6: State Encode (`0x1004`) & Chain Update (`0x0c00`) -/

/-- Split representation of `OptChainPBOwn` across `x25` (first 8-byte word) and `72` bytes at
`tailPtr` (`sp + 0xd90`), reassembled into `sp + 0x1290..0x12e0` at `0x1010..0x1044`. -/
@[expose] def SplitOptChainPBOwn (block : BitVec 64 → Nat → SepProp)
    (x25 : BitVec 64) (tailPtr : BitVec 64) (opt : Option ChainPB) : SepProp :=
  ∃ₛ (tail : List (BitVec 8)) (H : SepProp),
    ⌜tail.length = 72 ∧ (x25 = vecNoneNicheWord ↔ opt = none) ∧
      (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 x25 ++ tail) ∗ H) ⊢ OptChainPBOwn block dst .full opt)⌝ ∗
    ptsTo tailPtr .full tail ∗ H

/-- Split `Vec<u8>` header + heap ownership (`cap @ capAddr`, `ptr @ ptrAddr`, `len = msgKey.length`
in `x22`), matching `[sp + 0x28]`, `[sp + 0x8]`, and `x22` at `0x1004..0x18bc`. -/
@[expose] def SplitMsgKeyVecOwn (block : BitVec 64 → Nat → SepProp)
    (ptrAddr capAddr x22 : BitVec 64) (msgKey : List (BitVec 8)) : SepProp :=
  ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
    ⌜msgKey.length ≤ cap ∧ cap < 2 ^ 63 ∧ x22 = BitVec.ofNat 64 msgKey.length ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptrAddr .full bufPtr ∗
    ptsToU64 capAddr .full (BitVec.ofNat 64 cap) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full msgKey ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 msgKey.length) (cap - msgKey.length) ∗
       block bufPtr cap)

/-- Cut-point at `0x1004`: `States::into_pb` returned `v1Pb'` at `sp + 0x590..0x670`, `msgOut`
sits at `sp + 0xff0..0x1008`, `msgKey` sits split across `sp + 0x08`, `sp + 0x28`, `x22`,
`vn` sits at `sp + 0x30..0x60`, and `chainPb` sits split across `x25` + `sp + 0xd90..0xdd8`. -/
@[expose] def SendEncodeAt1004 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State)
    (out : Send) (msgKey : List (BitVec 8)) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physMid slotsMid : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x24 = sp + 0x1260#64 ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      (rb.x21 = vecNoneNicheWord ∨ rb.x20 = 0#64) ∧
      newPb.inner = some (.v1 v1Pb') ∧
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb = out.state ∧
      out.state.length < 2 ^ 31 ∧
      out.msg ≠ [] ∧
      out.key = (if msgKey.isEmpty then none else some msgKey) ∧
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .ok out ∧
      encodePhysNeed ≤ physMid ∧ encodeSlotsNeed ≤ slotsMid ∧
      physAvail - physNeed ≤ physMid - encodePhysNeed ∧
      slotsAvail - slotsNeed ≤ slotsMid - encodeSlotsNeed⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x08 ∗
    SplitMsgKeyVecOwn block (sp + 0x08#64) (sp + 0x28#64) rb.x22 msgKey ∗
    ptsToUninit (sp + 0x10#64) 0x18 ∗
    OptVersionNegotiationPBOwn block (sp + 0x30#64) .full newPb.versionNegotiation ∗
    ChainSlotAt0x60 block sp rb.x23 ∗
    ptsToUninit (sp + 0xb0#64) (0x590 - 0xb0) ∗
    V1StatePBOwn block (sp + 0x590#64) .full v1Pb' ∗
    ptsToUninit (sp + 0x670#64) (0xd90 - 0x670) ∗
    SplitOptChainPBOwn block rb.x25 (sp + 0xd90#64) newPb.chain ∗
    ptsToUninit (sp + 0xdd8#64) (0xff0 - 0xdd8) ∗
    SpqrByteVecOwn block (sp + 0xff0#64) .full out.msg ∗
    ptsToUninit (sp + 0x1008#64) (0x1f20 - 0x1008) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap physMid slotsMid

/-- `38`-byte stack slot `[sp + 0x550 .. sp + 0x576)` + `(x22 = epoch, w24 = tag)` representing
`sOut.msg` at `0x0c00`. -/
@[expose] def MsgSlotAt0c00 (sp x22 x24 : BitVec 64) (msg : Message spqrPolyApi) : SepProp :=
  ⌜x22 = msg.epoch⌝ ∗
  match msg.payload with
  | .none => ⌜x24.truncate 8 = 0#8⌝ ∗ ptsToUninit (sp + 0x550#64) 38
  | .hdr c => ⌜x24.truncate 8 = 1#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ek c => ⌜x24.truncate 8 = 2#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ekCt1Ack c =>
    ⌜x24.truncate 8 = 3#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ct1Ack _ => ⌜x24.truncate 8 = 4#8⌝ ∗ ptsToUninit (sp + 0x550#64) 38
  | .ct1 c => ⌜x24.truncate 8 = 5#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4
  | .ct2 c => ⌜x24.truncate 8 = 6#8⌝ ∗ ChunkOwn (sp + 0x550#64) .full c ∗ ptsToUninit (sp + 0x572#64) 4

/-- `16`-byte stack slot `[sp + 0x580 .. sp + 0x590)` + `(x21 = cap or -1, x27 = ptr)` representing
`sOut.key : Option EpochSecret` at `0x0c00`. -/
@[expose] def OptEsSlotAt0c00 (block : BitVec 64 → Nat → SepProp)
    (sp x21 x27 : BitVec 64) (optEs : Option EpochSecret) : SepProp :=
  match optEs with
  | none => ⌜x21 = vecNoneNicheWord⌝ ∗ ptsToUninit (sp + 0x580#64) 16
  | some es =>
    ∃ₛ cap : Nat,
      ⌜x21 = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
        x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sp + 0x580#64) .full (BitVec.ofNat 64 es.secret.length) ∗
      ptsToU64 (sp + 0x588#64) .full es.epoch ∗
      (if cap = 0 then emp
       else ptsTo x27 .full es.secret ∗
         ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
         block x27 cap)

/-- Cut-point at `0x0c00`: all 11 `States::send` arms converge here with `sOut` in
`(x20, sp + 0x590..0x928)` (`sOut.state`), `(x22, w24, sp + 0x550..0x576)` (`sOut.msg`), and
`(x21, x27, sp + 0x580..0x590)` (`sOut.key`), plus `stPb.{versionNegotiation, chain}` at
`sp + 0x30..0xb0`. -/
@[expose] def SendChainAt0c00 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed chainAndEncodePhys chainAndEncodeSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) :
    SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physMid slotsMid : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x25 = sp + 0x550#64 ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      rb.x20 = statesTagWord sOut.state ∧
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 =
        sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
          sOut.msg sOut.key sOut.state ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F)
        stateBs padded = false ∧
      chainAndEncodePhys ≤ physMid ∧ chainAndEncodeSlots ≤ slotsMid ∧
      physAvail - physNeed ≤ physMid - chainAndEncodePhys ∧
      slotsAvail - slotsNeed ≤ slotsMid - chainAndEncodeSlots⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x30 ∗
    OptVersionNegotiationPBOwn block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    OptChainPBOwn block (sp + 0x60#64) .full stPb.chain ∗
    ptsToUninit (sp + 0xb0#64) (0x550 - 0xb0) ∗
    MsgSlotAt0c00 sp rb.x22 rb.x24 sOut.msg ∗
    ptsToUninit (sp + 0x576#64) (0x580 - 0x576) ∗
    OptEsSlotAt0c00 block sp rb.x21 rb.x27 sOut.key ∗
    StatesBodyOwn block (sp + 0x590#64) .full sOut.state ∗
    ptsToUninit (sp + 0x928#64) (0x1f20 - 0x928) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape) ∗
    heap physMid slotsMid

/-- Jump-table target offset (`br x10` at `0x0174`) for each of the 11 runtime `States` variants. -/
@[expose] def armEntryOffset {F : ShaCompress} : States spqrPolyApi (spqrAuthApi F) → BitVec 64
  | .keysUnsampled _ => 0x0178#64
  | .keysSampled _ => 0x04bc#64
  | .headerSent _ => 0x03c4#64
  | .ct1Received _ => 0x0414#64
  | .ekSentCt1Received _ => 0x03a0#64
  | .noHeaderReceived _ => 0x0508#64
  | .headerReceived _ => 0x0524#64
  | .ct1Sampled _ => 0x046c#64
  | .ekReceivedCt1Sampled _ => 0x09a0#64
  | .ct1Acknowledged _ => 0x03bc#64
  | .ct2Sampled _ => 0x0948#64

/-- Post-dispatch cut-point at `pl.atomAddr spqrSendCoinsAtom.id + armEntryOffset st0` (`0x0174`):
`StatesOwn` (`0x3a0` B) sits at `sp + 0x950..0xcf0`, `stPb.{versionNegotiation, chain}` sit at
`sp + 0x30..0xb0`, and `CoinsState pl dqTape nextPtr tape` is untouched. -/
@[expose] def SendArmEntry (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed armChainEncPhys armChainEncSlots calleeStack : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (v1Pb : V1State)
    (st0 : States spqrPolyApi (spqrAuthApi F)) : SepProp :=
  let sp := rb0.sp - 0x1f80#64
  let padded := coinsTapePad tape
  ∃ₛ physMid slotsMid : Nat,
    ⌜rb.sp = sp ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rb ∧
      rb.x19 = sretPtr ∧ rb.x20 = statesTagWord st0 ∧
      rb.x24 = sp + 0x950#64 ∧ rb.x25 = sp + 0x550#64 ∧
      rb.x26 = sp + 0x1260#64 ∧ rb.x28 = sp + 0x1060#64 ∧ rb.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      spqrDecodeState stateBs = .ok stPb ∧
      stPb.inner = some (.v1 v1Pb) ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 ∧
      SpqrSendSampleNttTerminates F stateBs padded ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false ∧
      armChainEncPhys ≤ physMid ∧ armChainEncSlots ≤ slotsMid ∧
      physAvail - physNeed ≤ physMid - armChainEncPhys ∧
      slotsAvail - slotsNeed ≤ slotsMid - armChainEncSlots⌝ ∗
    regsOwn rb ∗
    StackBelow sp calleeStack ∗
    ptsToUninit sp 0x30 ∗
    OptVersionNegotiationPBOwn block (sp + 0x30#64) .full stPb.versionNegotiation ∗
    OptChainPBOwn block (sp + 0x60#64) .full stPb.chain ∗
    ptsToUninit (sp + 0xb0#64) (0x950 - 0xb0) ∗
    StatesOwn block (sp + 0x950#64) .full st0 ∗
    ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗
    heap physMid slotsMid

/-! ## 5. Kernel-Checked Epilogue Proof (`0x121c..0x123c` -> `SendExitPost`) -/

@[local simp] private theorem word64_readSlice_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]

@[local simp] private theorem word64_readSlice_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]

set_option maxHeartbeats 400000 in
/-- Executes the 9-instruction epilogue at `0x121c..0x123c` (`add sp, #0x1000; add sp, #0xf20;
ldp x20, x19 .. ldp x29, x30, [sp], #0x60; ret`), restoring all callee-saved registers and
reuniting `StackBelow rb0.sp (0x1f80 + calleeStack)` (`0-sorry`). -/
theorem send_epilogue_121c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x121c#64)
      (ctx ∗ SendEpilogueAt121c pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb)
      (SendExitPost pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  unfold SendEpilogueAt121c SavedCalleeRegsOwn SendExitPost
  dsimp only
  rw [Carbon.sepConj_comm, Carbon.sepExists_sepConj_left]
  apply Reaches.exists_left; intro physAfter
  rw [Carbon.sepExists_sepConj_left]
  apply Reaches.exists_left; intro slotsAfter
  rw [Carbon.sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp_al, hsp_cap, hsimd, hpa, hsa⟩ => ?_
  have hcode' : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := hcode
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp,
    pstate, fpsr, simd⟩
  dsimp only at hsp_eq hsimd; subst sp
  sym_steps
  simp only [word64_readSlice_pair_0, word64_readSlice_pair_8]
  apply Reaches.bupd_post
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  let rb' : MachineRegs :=
    { x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := x8, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15,
      x16 := x16, x17 := x17, x18 := x18,
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23,
      x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp,
      pstate := pstate, fpsr := fpsr, simd := simd }
  let resOwn := SendResultOwn block sretPtr .full
    (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1
  let coinsOwn := CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
    (spqrSendTapeAfter F K stateBs tape)
  have hfree1 :
      (StackBelow (rb0.sp - 0x1f80#64) calleeStack ∗ ptsToUninit (rb0.sp - 0x1f80#64) 0x1f20) =
        StackBelow (rb0.sp - 0x60#64) (calleeStack + 0x1f20) := by
    have heq : rb0.sp - 0x1f80#64 = (rb0.sp - 0x60#64) - 0x1f20#64 := by bv_omega
    have hf : 0x1f20 ≤ (rb0.sp - 0x60#64).toNat := by bv_omega
    rw [heq]
    exact Carbon.stackBelow_free_uninit hf
  have hsave_eq :
      (ptsToU64 (rb0.sp - 0x60#64) .full rb0.x29 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full rb0.x30 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full rb0.x28 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full rb0.x27 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x20#64) .full rb0.x26 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x28#64) .full rb0.x25 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x30#64) .full rb0.x24 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full rb0.x23 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x40#64) .full rb0.x22 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x48#64) .full rb0.x21 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x50#64) .full rb0.x20 ∗
       ptsToU64 (rb0.sp - 0x60#64 + 0x58#64) .full rb0.x19) ⊢
      |==> ptsToUninit (rb0.sp - 0x60#64) 0x60 := by
    let bs96 := leBytes64 rb0.x29 ++ leBytes64 rb0.x30 ++ leBytes64 rb0.x28 ++ leBytes64 rb0.x27 ++
      leBytes64 rb0.x26 ++ leBytes64 rb0.x25 ++ leBytes64 rb0.x24 ++ leBytes64 rb0.x23 ++
      leBytes64 rb0.x22 ++ leBytes64 rb0.x21 ++ leBytes64 rb0.x20 ++ leBytes64 rb0.x19
    have h96 : bs96.length = 0x60 := by simp [bs96]
    refine Entails.trans ?_ (by rw [← h96]; exact Carbon.ptsTo_uninit_of_full (rb0.sp - 0x60#64) bs96)
    dsimp only [bs96, ptsToU64]
    repeat rw [ptsTo_append (by simp)]
    simp only [List.length_append, Carbon.length_leBytes64]
    sep_perm
  have hcs : CalleeSavedPreserved rb0 rb' :=
    { d8_eq := hsimd.1, d9_eq := hsimd.2.1, d10_eq := hsimd.2.2.1, d11_eq := hsimd.2.2.2.1,
      d12_eq := hsimd.2.2.2.2.1, d13_eq := hsimd.2.2.2.2.2.1,
      d14_eq := hsimd.2.2.2.2.2.2.1, d15_eq := hsimd.2.2.2.2.2.2.2 }
  have hfree2 :
      (StackBelow (rb0.sp - 0x60#64) (calleeStack + 0x1f20) ∗ ptsToUninit (rb0.sp - 0x60#64) 0x60) =
        StackBelow rb0.sp (0x1f80 + calleeStack) := by
    rw [Carbon.stackBelow_free_uninit (by bv_omega), show calleeStack + 0x1f20 + 0x60 = 0x1f80 + calleeStack by omega]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (rb0.sp - 0x60#64) .full rb0.x29 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x08#64) .full rb0.x30 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x10#64) .full rb0.x28 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x18#64) .full rb0.x27 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x20#64) .full rb0.x26 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x28#64) .full rb0.x25 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x30#64) .full rb0.x24 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x38#64) .full rb0.x23 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x40#64) .full rb0.x22 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x48#64) .full rb0.x21 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x50#64) .full rb0.x20 ∗
     ptsToU64 (rb0.sp - 0x60#64 + 0x58#64) .full rb0.x19) ∗
    ((StackBelow (rb0.sp - 0x1f80#64) calleeStack ∗ ptsToUninit (rb0.sp - 0x1f80#64) 0x1f20) ∗
      (regsOwn rb' ∗ resOwn ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
       coinsOwn ∗ heap physAfter slotsAfter ∗ ctx))) ?_
  rw [hfree1]
  refine Entails.trans (Entails.trans (sepConj_mono hsave_eq Entails.rfl) (Carbon.bupd_frame_r _ _)) ?_
  apply Carbon.bupd_mono
  refine Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 0x60#64) (calleeStack + 0x1f20) ∗ ptsToUninit (rb0.sp - 0x60#64) 0x60) ∗
    (regsOwn rb' ∗ resOwn ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
     coinsOwn ∗ heap physAfter slotsAfter ∗ ctx)) ?_
  rw [hfree2]
  apply pure_sepConj_intro_left rfl
  apply Entails.trans _ (sepExists_intro _ rb')
  apply pure_sepConj_intro_left hcs
  refine Entails.trans (by sep_cancel : _ ⊢
    regsOwn rb' ∗ StackBelow rb0.sp (0x1f80 + calleeStack) ∗
    (resOwn ∗ RustVecU8Own block stateHdrPtr dqState stateBs ∗
     coinsOwn ∗ heap physAfter slotsAfter)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
  apply Entails.trans _ (sepExists_intro _ physAfter)
  apply Entails.trans _ (sepExists_intro _ slotsAfter)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.SpqrSendCutPoints
