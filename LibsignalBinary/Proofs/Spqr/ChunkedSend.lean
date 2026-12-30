/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ChunkedSend1Decomp
import GeneratedLean.VDec.SpqrV5ChunkedSend2Decomp
import GeneratedLean.VDec.SpqrV5ChunkedSend3Decomp
import GeneratedLean.VDec.SpqrV5ChunkedSend4Decomp
import GeneratedLean.VDec.SpqrV5ChunkedSend5Decomp

/-!
# SPQR v1.6.0 Chunked Send Transitions (`LibsignalBinary.Proofs.Spqr.ChunkedSend`)

Verifies all 6 exported chunked braid `send_*_chunk` functions in `SpqrAtoms`
([LibsignalBinary](../../../README.md)) via ProofLib V5 (`MidProg` + verified AArch64 decompile
certificates):
1. `Ct2Sampled::send_ct2_chunk` (`0x1c8 = 456` B state, `56` B `uc`),
2. `KeysSampled::send_hdr_chunk` (`0x1f8 = 504` B state, `104` B `uc`, ICF-shared atom),
3. `Ct1Received::send_ek_chunk` (`0x1f8 = 504` B state, `104` B `uc`, ICF-shared atom),
4. `EkReceivedCt1Sampled::send_ct1_chunk` (`0x210 = 528` B state, `128` B `uc`),
5. `HeaderSent::send_ek_chunk` (`0x370 = 880` B state, `80` B `uc` + `400` B `PolyDecoder`),
6. `Ct1Sampled::send_ct1_chunk` (`0x3a0 = 928` B state, `128` B `uc` + `400` B `PolyDecoder`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedSend

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit emp
  ptsTo_append sepConj_mono sepConj_mono_right sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_relocs)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrCt2SampledSendCt2ChunkSym spqrKeysSampledSendHdrChunkSym
  spqrCt1RecvSendEkChunkSym spqrEkRecvCt1SampledSendCt1ChunkSym
  spqrHeaderSentSendEkChunkSym spqrCt1SampledSendCt1ChunkSym
  spqrPolyEncoderNextChunkSym extMemcpySym
  PolyEncoderOwn PolyDecoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  ptsToUninit_split2
)
open LibsignalBinary.Generated.Spqr (
  rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunkAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunkAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunkAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunkAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunkAtom
)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith Arm64EnvCtx Arm64Loc
  FrameChunk FrameChunksAbLayout
  arm64V4Arch callConvToCallSig? readCallConvArgs readCallConvRets
)
open ProofLib.Core.V5 (MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall abiCallOk_seam_fnSpecAt
  arm64ProgLinked_empty arm64ProgLinked_add
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1_bupd
)
open GeneratedLean.VDec.SpqrV5ChunkedSend1Decomp (
  spqrChunkedSend1_cc spqrChunkedSend1_ccTable spqrChunkedSend1_hints spqrChunkedSend1_l2
  spqrChunkedSend1_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5ChunkedSend2Decomp (
  spqrChunkedSend2_hints spqrChunkedSend2_l2 spqrChunkedSend2_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5ChunkedSend3Decomp (
  spqrChunkedSend3_hints spqrChunkedSend3_l2 spqrChunkedSend3_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5ChunkedSend4Decomp (
  spqrChunkedSend4_hints spqrChunkedSend4_l2 spqrChunkedSend4_lowerSoundWith
)
open GeneratedLean.VDec.SpqrV5ChunkedSend5Decomp (
  spqrChunkedSend5_hints spqrChunkedSend5_l2 spqrChunkedSend5_lowerSoundWith
)

/-! ## 1. Atoms, Placement Bundle, & Code Context -/

abbrev ct2SampledSendCt2ChunkAtom :=
  rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunkAtom
abbrev ct1RecvSendEkChunkAtom :=
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunkAtom
abbrev ekRecvCt1SampledSendCt1ChunkAtom :=
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunkAtom
abbrev headerSentSendEkChunkAtom :=
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunkAtom
abbrev ct1SampledSendCt1ChunkAtom :=
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunkAtom

/-- Symbol-binding and veneer invariants for the 6 exported `send_*_chunk` functions. -/
structure SpqrChunkedSendPlacement (pl : LinkPlacement) : Prop where
  sym_ct2Sampled :
    pl.symAddr spqrCt2SampledSendCt2ChunkSym = pl.atomAddr ct2SampledSendCt2ChunkAtom.id := by decide
  sym_keysSampled :
    pl.symAddr spqrKeysSampledSendHdrChunkSym = pl.atomAddr ct1RecvSendEkChunkAtom.id := by decide
  sym_ct1Recv :
    pl.symAddr spqrCt1RecvSendEkChunkSym = pl.atomAddr ct1RecvSendEkChunkAtom.id := by decide
  sym_ekRecvCt1Sampled :
    pl.symAddr spqrEkRecvCt1SampledSendCt1ChunkSym =
      pl.atomAddr ekRecvCt1SampledSendCt1ChunkAtom.id := by decide
  sym_headerSent :
    pl.symAddr spqrHeaderSentSendEkChunkSym = pl.atomAddr headerSentSendEkChunkAtom.id := by decide
  sym_ct1Sampled :
    pl.symAddr spqrCt1SampledSendCt1ChunkSym = pl.atomAddr ct1SampledSendCt1ChunkAtom.id := by decide
  ven_ct2_mc1 : pl.veneerAt ct2SampledSendCt2ChunkAtom.id 0x48 = none := by decide
  ven_ct2_nc  : pl.veneerAt ct2SampledSendCt2ChunkAtom.id 0x54 = none := by decide
  ven_ct2_mc2 : pl.veneerAt ct2SampledSendCt2ChunkAtom.id 0x64 = none := by decide
  ven_ct2_mc3 : pl.veneerAt ct2SampledSendCt2ChunkAtom.id 0x74 = none := by decide
  ven_ct1r_mc1 : pl.veneerAt ct1RecvSendEkChunkAtom.id 0x64 = none := by decide
  ven_ct1r_nc  : pl.veneerAt ct1RecvSendEkChunkAtom.id 0x70 = none := by decide
  ven_ct1r_mc2 : pl.veneerAt ct1RecvSendEkChunkAtom.id 0x80 = none := by decide
  ven_ct1r_mc3 : pl.veneerAt ct1RecvSendEkChunkAtom.id 0x90 = none := by decide
  ven_ekct1_mc1 : pl.veneerAt ekRecvCt1SampledSendCt1ChunkAtom.id 0x40 = none := by decide
  ven_ekct1_nc  : pl.veneerAt ekRecvCt1SampledSendCt1ChunkAtom.id 0x4c = none := by decide
  ven_ekct1_mc2 : pl.veneerAt ekRecvCt1SampledSendCt1ChunkAtom.id 0x5c = none := by decide
  ven_ekct1_mc3 : pl.veneerAt ekRecvCt1SampledSendCt1ChunkAtom.id 0x6c = none := by decide
  ven_hs_mc1 : pl.veneerAt headerSentSendEkChunkAtom.id 0x44 = none := by decide
  ven_hs_mc2 : pl.veneerAt headerSentSendEkChunkAtom.id 0x58 = none := by decide
  ven_hs_nc  : pl.veneerAt headerSentSendEkChunkAtom.id 0x64 = none := by decide
  ven_hs_mc3 : pl.veneerAt headerSentSendEkChunkAtom.id 0x74 = none := by decide
  ven_hs_mc4 : pl.veneerAt headerSentSendEkChunkAtom.id 0x84 = none := by decide
  ven_ct1s_mc1 : pl.veneerAt ct1SampledSendCt1ChunkAtom.id 0x4c = none := by decide
  ven_ct1s_mc2 : pl.veneerAt ct1SampledSendCt1ChunkAtom.id 0x60 = none := by decide
  ven_ct1s_nc  : pl.veneerAt ct1SampledSendCt1ChunkAtom.id 0x6c = none := by decide
  ven_ct1s_mc3 : pl.veneerAt ct1SampledSendCt1ChunkAtom.id 0x7c = none := by decide
  ven_ct1s_mc4 : pl.veneerAt ct1SampledSendCt1ChunkAtom.id 0x8c = none := by decide

/-- Persistent code-atom bundle for the 5 `send_*_chunk` `CodeAtom`s. -/
@[expose] def SpqrChunkedSendCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ct2SampledSendCt2ChunkAtom pl ∗
  CodeAtomLoaded ct1RecvSendEkChunkAtom pl ∗
  CodeAtomLoaded ekRecvCt1SampledSendCt1ChunkAtom pl ∗
  CodeAtomLoaded headerSentSendEkChunkAtom pl ∗
  CodeAtomLoaded ct1SampledSendCt1ChunkAtom pl

instance instSepPersistentSpqrChunkedSendCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrChunkedSendCodeCtx pl) := by
  unfold SpqrChunkedSendCodeCtx
  infer_instance

/-! ## 2. Generic `PolyEncoder::next_chunk` & `send_*_chunk` ABI Contracts -/

/-- Generic encoder-ownership variant of `polyEncoderNextChunkPtrSpec`. -/
@[expose] def polyEncoderNextChunkPtrSpecOf (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := nextChunkStack
  pre := fun rb =>
    ⌜rb.x0 = encPtr ∧ rb.x8 = chunkPtr⌝ ∗
    EncOwn encPtr enc ∗
    ptsToUninit chunkPtr 0x22 ∗
    extraPre
  post := fun _ _ =>
    EncOwn encPtr enc' ∗
    ChunkOwn chunkPtr .full chunk ∗
    extraPost

#derive_abi_frames polyEncoderNextChunkPtrSpecOf

/-- Pointer-indexed ABI contract shape for `<PolyEncoder as Encoder>::next_chunk`
(`x0 = encPtr`, `x8 = chunkPtr`). -/
@[expose] def polyEncoderNextChunkPtrSpec (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := nextChunkStack
  pre := fun rb =>
    ⌜rb.x0 = encPtr ∧ rb.x8 = chunkPtr⌝ ∗
    PolyEncoderOwn block encPtr .full enc ∗
    ptsToUninit chunkPtr 0x22 ∗
    extraPre
  post := fun _ _ =>
    PolyEncoderOwn block encPtr .full enc' ∗
    ChunkOwn chunkPtr .full chunk ∗
    extraPost

#derive_abi_frames polyEncoderNextChunkPtrSpec

/-- ABI contract for single-encoder `send_*_chunk` transitions (`Ct2Sampled`, `KeysSampled`,
`Ct1Received`, `EkReceivedCt1Sampled`). -/
@[expose] def sendChunkSingleSpec (block : BitVec 64 → Nat → SepProp)
    (tailSz frameSz : Nat) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := frameSz + nextChunkStack
  pre := fun rb =>
    let stateSz := 0x190 + tailSz
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    PolyEncoderOwn block selfPtr .full enc ∗
    TailOwn (selfPtr + 0x190#64) ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗
    extraPre
  post := fun _ _ =>
    let stateSz := 0x190 + tailSz
    ptsToUninit selfPtr stateSz ∗
    PolyEncoderOwn block sretPtr .full enc' ∗
    TailOwn (sretPtr + 0x190#64) ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗
    extraPost

/-- Generic encoder-ownership variant of `sendChunkBraidSpec`. -/
@[expose] def sendChunkBraidSpecOf (block : BitVec 64 → Nat → SepProp)
    (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := frameSz + nextChunkStack
  pre := fun rb =>
    let stateSz := 0x190 + ucSz + 0x190
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    EncOwn selfPtr enc ∗
    UcOwn (selfPtr + 0x190#64) ∗
    PolyDecoderOwn block (selfPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗
    extraPre
  post := fun _ _ =>
    let stateSz := 0x190 + ucSz + 0x190
    ptsToUninit selfPtr stateSz ∗
    EncOwn sretPtr enc' ∗
    UcOwn (sretPtr + 0x190#64) ∗
    PolyDecoderOwn block (sretPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗
    extraPost

/-- ABI contract for encoder+decoder `send_*_chunk` transitions (`HeaderSent`, `Ct1Sampled`). -/
@[expose] def sendChunkBraidSpec (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := frameSz + nextChunkStack
  pre := fun rb =>
    let stateSz := 0x190 + ucSz + 0x190
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    PolyEncoderOwn block selfPtr .full enc ∗
    UcOwn (selfPtr + 0x190#64) ∗
    PolyDecoderOwn block (selfPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗
    extraPre
  post := fun _ _ =>
    let stateSz := 0x190 + ucSz + 0x190
    ptsToUninit selfPtr stateSz ∗
    PolyEncoderOwn block sretPtr .full enc' ∗
    UcOwn (sretPtr + 0x190#64) ∗
    PolyDecoderOwn block (sretPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗
    extraPost

/-! ## 3. Shared ProofLib V5 Environment, Linking, & Pure/SL Helpers -/

private def memcpyV4Spec (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun | [dst, src, sz] =>
            ⌜bs.length = sz.toNat ∧ dst.toNat + sz.toNat ≤ 2 ^ 64 ∧ src.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst sz.toNat ∗ ptsTo src .full bs
         | _ => ⌜False⌝)
    (fun | [dst, src, _], [r0] => ⌜r0 = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src .full bs
         | _, _ => ⌜False⌝)

private def nextChunkV4Spec (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 0
    (fun | [ePtr, cPtr] =>
            ⌜ePtr = encPtr ∧ cPtr = chunkPtr⌝ ∗
            EncOwn encPtr enc ∗ ptsToUninit chunkPtr 0x22 ∗ extraPre
         | _ => ⌜False⌝)
    (fun _ _ => EncOwn encPtr enc' ∗ ChunkOwn chunkPtr .full chunk ∗ extraPost)

private def chunkedSendExt (pl : LinkPlacement) (selfAddr : BitVec 64)
    (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) : Arm64EnvCtx where
  symAddr := fun s =>
    if s = 0 then pl.symAddr extMemcpySym
    else if s = 1 then pl.symAddr spqrPolyEncoderNextChunkSym
    else selfAddr
  calls := fun s ccId sp =>
    (s = 0 ∧ ccId = 1 ∧ ∃ bs : List (BitVec 8), sp = memcpyV4Spec bs) ∨
    (s = 1 ∧ ccId = 2 ∧ ∃ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ encPtr.toNat % 8 = 0 ∧
      chunkPtr ≠ 0#64 ∧ chunkPtr.toNat + 0x22 ≤ 2 ^ 64 ∧ chunkPtr.toNat % 2 = 0 ∧
      sp = nextChunkV4Spec EncOwn encPtr chunkPtr enc enc' chunk extraPre extraPost)
  callsInd := fun _ _ _ => False
  callConvs := spqrChunkedSend1_ccTable

private def chunkedSendStackOf (frameSz nextChunkStack : Nat) : SymId → Nat :=
  fun s => if s = 0 then 0 else if s = 1 then nextChunkStack else frameSz + nextChunkStack

private def chunkedSendCalleeStack (nextChunkStack : Nat) : Arm64AtomCalleeDesc → Nat :=
  fun d => if d.sym = 0 then 0 else nextChunkStack

private theorem chunkedSendExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfAddr : BitVec 64) (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (frameSz nextChunkStack : Nat)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpecOf EncOwn encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    Arm64ExtSound onExit ctx
      (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost)
      (chunkedSendStackOf frameSz nextChunkStack) .sysv := by
  intro s ccId cc sig sp hCalls hLookup hSig
  rcases hCalls with ⟨rfl, rfl, bs, rfl⟩ | ⟨rfl, rfl, encPtr, chunkPtr, h1, h2, h3, h4, h5, rfl⟩
  · dsimp [chunkedSendExt, spqrChunkedSend1_ccTable,
      GeneratedLean.VDec.SpqrV5ChunkedSend1Decomp.spqrChunkedSend1_ccEntries,
      ProofLib.V4.CallConvTable.lookup] at hLookup
    injection hLookup with hcc; subst hcc
    exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 0)
      (fun rb => by
        dsimp [memcpyV4Spec, mkV4GprSpec, matchGprList, readCallConvArgs, List.map,
          Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, memcpyUninitSpec]
        sep_perm)
      (fun rb rb' => by
        dsimp [memcpyV4Spec, mkV4GprSpec, matchGprList, readCallConvArgs, readCallConvRets, List.map,
          Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, memcpyUninitSpec]
        sep_perm)
      (hmemcpy bs)
  · dsimp [chunkedSendExt, spqrChunkedSend1_ccTable,
      GeneratedLean.VDec.SpqrV5ChunkedSend1Decomp.spqrChunkedSend1_ccEntries,
      ProofLib.V4.CallConvTable.lookup] at hLookup
    injection hLookup with hcc; subst hcc
    exact abiCallOk_seam_fnSpecAt hSig (Nat.le_refl nextChunkStack)
      (fun rb => by
        dsimp [nextChunkV4Spec, mkV4GprSpec, matchGprList, readCallConvArgs, List.map,
          Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x8, polyEncoderNextChunkPtrSpecOf]
        sep_perm)
      (fun rb rb' => by
        dsimp [nextChunkV4Spec, mkV4GprSpec, matchGprList, readCallConvArgs, readCallConvRets,
          List.map, Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x8,
          polyEncoderNextChunkPtrSpecOf]
        sep_perm)
      (hnext encPtr chunkPtr h1 h2 h3 h4 h5)

private def entryV4Spec (preFn postFn : BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 0
  pre := fun | [.int .w64 sret, .int .w64 self] => preFn self sret | _ => ⌜False⌝
  post := fun
    | [.int .w64 sret, .int .w64 self] => fun | [] => postFn self sret | _ => ⌜False⌝
    | _ => fun _ => ⌜False⌝

private theorem pure_false_entails (Q : SepProp) : (⌜False⌝ : SepProp) ⊢ Q :=
  Entails.trans (by sep_perm : (⌜False⌝ : SepProp) ⊢ ⌜False⌝ ∗ emp) (pure_sepConj_elim_left False.elim)

private theorem entails_pure_right {A B Q : SepProp} {φ : Prop}
    (hk : φ → A ∗ B ⊢ Q) : A ∗ ⌜φ⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left hk)

private theorem entryV4Spec_wp {P : MidProg} {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {preFn postFn : BitVec 64 → BitVec 64 → SepProp}
    (h : ∀ self sret : BitVec 64,
      preFn self sret ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
          [.int .w64 sret, .int .w64 self]
          (fun | [] => postFn self sret | _ => ⌜False⌝)) :
    ∀ args : List Val,
      (entryV4Spec preFn postFn).pre args ⊢
        wpProgCall arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
          args ((entryV4Spec preFn postFn).post args) := by
  intro args
  dsimp [entryV4Spec]
  split
  · exact h _ _
  · exact pure_false_entails _

private theorem ctx_atomVeneersLoaded {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt atom.id r.offset = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_relocs hno)

private theorem chunkedSend_callees_stack {callees : List Arm64AtomCalleeDesc}
    (hEq : callees = spqrChunkedSend1_hints.callees) (nextChunkStack : Nat) :
    ∀ d ∈ callees, chunkedSendCalleeStack nextChunkStack d ≤ nextChunkStack := by
  rw [hEq]; intro d hd
  simp only [spqrChunkedSend1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> dsimp [chunkedSendCalleeStack] <;> omega

private theorem chunkedSend_callees_calls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {selfAddr : BitVec 64} {EncOwn : BitVec 64 → PolyEncoder → SepProp}
    {enc enc' : PolyEncoder} {chunk : Chunk} {extraPre extraPost : SepProp}
    {frameSz nextChunkStack : Nat} {envCtx : Arm64EnvCtx} {callees : List Arm64AtomCalleeDesc}
    (hEq : callees = spqrChunkedSend1_hints.callees)
    (hCalls : ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
        (sp : V4CallSpec SepProp),
      (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).callConvs.lookup cId =
        some c →
      callConvToCallSig? c (chunkedSendStackOf frameSz nextChunkStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit
        ((chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).symAddr s)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) :
    ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
        (spec : V4CallSpec SepProp),
      desc ∈ callees → spqrChunkedSend1_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (chunkedSendCalleeStack nextChunkStack desc) desc.flavor =
        some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
  rw [hEq]; intro desc calleeCc sig spec hd hLk hSg hC
  simp only [spqrChunkedSend1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  rcases hd with rfl | rfl
  · refine ⟨rfl, ?_⟩
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, hz, BitVec.add_zero]
    exact hCalls 0 1 calleeCc sig spec (by dsimp [chunkedSendExt]; exact hLk) hSg hC
  · refine ⟨rfl, ?_⟩
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
      AtomSep.ObjLink.LinkPlacement.targetBase, hz, BitVec.add_zero]
    exact hCalls 1 2 calleeCc sig spec (by dsimp [chunkedSendExt]; exact hLk) hSg hC

private theorem reloc_elim {sz : Nat} {Own : BitVec 64 → SepProp}
    (hRel : Relocatable sz Own) {p : BitVec 64} (hbnd : p.toNat + sz ≤ 2 ^ 64) {F Q : SepProp}
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ q : BitVec 64, q.toNat + sz ≤ 2 ^ 64 → ptsTo q .full bs ∗ H ⊢ Own q) →
      ptsTo p .full bs ∗ H ∗ F ⊢ Q) :
    Own p ∗ F ⊢ Q := by
  refine Entails.trans (AtomSep.sepConj_mono_left F (hRel p hbnd)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [AtomSep.sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨hlen, hrec⟩ => Entails.trans (by sep_perm) (hk bs H hlen hrec)

private theorem ab_add_bnd_al8 {ab0 : BitVec 64} {total off sz : Nat}
    (hmod16 : ab0.toNat % 16 = 0) (hbnd : ab0.toNat + total ≤ 2 ^ 64)
    (hhi : off + sz ≤ total) (hsz : 0 < sz) (ho8 : off % 8 = 0) :
    (ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      (ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := ab0.isLt
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : (ab0 + BitVec.ofNat 64 off).toNat = ab0.toNat + off := by
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem frameChunksAbLayout_mod16 {frameSize sz : Nat} {rest : List FrameChunk}
    {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout frameSize (.localAlloca 0 sz :: rest) ab)
    (hf16 : frameSize % 16 = 0) (hf64 : frameSize < 2 ^ 64) :
    (ab 0).toNat % 16 = 0 := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 frameSize (.localAlloca 0 sz :: rest) 0 =
      sp0 - BitVec.ofNat 64 frameSize := by
    simp [ProofLib.Arm64.V4.frameChunksAb, ProofLib.Arm64.V4.frameChunkAllocaOffAux,
      ProofLib.V4.L1.intToBv64, BitVec.sub_eq_add_neg, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [h0, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf64]
  have hlt := sp0.isLt; omega

private theorem sret_chk_props {sret : BitVec 64} {stateSz : Nat}
    (hsret_al : sret.toNat % 8 = 0) (hsret_bnd : sret.toNat + (stateSz + 0x22) ≤ 2 ^ 64)
    (hpos : 0 < stateSz) (hsz2 : stateSz % 2 = 0) :
    sret + BitVec.ofNat 64 stateSz ≠ 0#64 ∧
      (sret + BitVec.ofNat 64 stateSz).toNat + 0x22 ≤ 2 ^ 64 ∧
      (sret + BitVec.ofNat 64 stateSz).toNat % 2 = 0 := by
  have hoff : (BitVec.ofNat 64 stateSz).toNat = stateSz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : (sret + BitVec.ofNat 64 stateSz).toNat = sret.toNat + stateSz := by
    rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hz => ?_, by omega, by omega⟩
  have h0 : (sret + BitVec.ofNat 64 stateSz).toNat = 0 := by rw [hz]; rfl
  omega

private theorem ptsTo_split16 (base : BitVec 64) {bs : List (BitVec 8)}
    (hlen : 16 ≤ bs.length) (hbnd : bs.length < 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 16) ∗ ptsTo (base + 16#64) .full (bs.drop 16)) := by
  have hlen1 : (bs.take 16).length = 16 := by simp [List.length_take, Nat.min_eq_left hlen]
  have h := ptsTo_append (addr := base) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [List.take_append_drop, hlen1] at h; exact h

private theorem ptsTo_merge_pair (base : BitVec 64) {bs1 bs2 : List (BitVec 8)} {n1 : Nat}
    (hlen1 : bs1.length = n1) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo base .full bs1 ∗ ptsTo (base + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo base .full (bs1 ++ bs2) := by
  subst hlen1; exact (ptsTo_append (addr := base) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd).symm

private theorem bupd_ptsTo_to_uninit_len (addr : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen; exact AtomSep.ptsTo_uninit_of_full addr bs

private theorem step_memcpy_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} (bs : List (BitVec 8)) (dst src : BitVec 64) (sz : Nat)
    (hExt : ext.calls 0 1 (memcpyV4Spec bs))
    (hlen : bs.length = sz) (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64)
    (hPre : Pre ⊢ |==> (ptsToUninit dst sz ∗ ptsTo src .full bs ∗ F))
    (hNone : P.fns 0 = none := by rfl)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 sz)] := by rfl)
    (hsz64 : sz < 2 ^ 64 := by decide)
    (hCont : ∀ r0 : BitVec 64,
      (ptsTo dst .full bs ∗ ptsTo src .full bs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  have hsz : (BitVec.ofNat 64 sz).toNat = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  refine wpProgOps_call_ext_gpr1_bupd (P := P) (ext := ext) (xs := [dst, src, BitVec.ofNat 64 sz])
    (F := F) hNone hExt hArgs rfl ?_ fun r0 => ?_
  · dsimp only; rw [hsz]
    exact Entails.trans hPre (bupd_mono (Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_left F (pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ (Entails.refl _)))))
  · dsimp only; rw [AtomSep.sepConj_assoc]
    exact pure_sepConj_elim_left fun _ => Entails.trans (by sep_perm) (hCont r0)

private theorem step_memcpy {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} (bs : List (BitVec 8)) (dst src : BitVec 64) (sz : Nat)
    (hExt : ext.calls 0 1 (memcpyV4Spec bs))
    (hlen : bs.length = sz) (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit dst sz ∗ ptsTo src .full bs ∗ F)
    (hNone : P.fns 0 = none := by rfl)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 sz)] := by rfl)
    (hsz64 : sz < 2 ^ 64 := by decide)
    (hCont : ∀ r0 : BitVec 64,
      (ptsTo dst .full bs ∗ ptsTo src .full bs ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k :=
  step_memcpy_bupd bs dst src sz hExt hlen hdst hsrc
    (Entails.trans hPre (AtomSep.bupd_intro _)) hNone hArgs hsz64 hCont

private theorem step_next_chunk {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp)
    (hExt : ext.calls 1 2 (nextChunkV4Spec EncOwn encPtr chunkPtr enc enc' chunk extraPre extraPost))
    (hPre : Pre ⊢ EncOwn encPtr enc ∗ ptsToUninit chunkPtr 0x22 ∗ extraPre ∗ F)
    (hNone : P.fns 1 = none := by rfl)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 encPtr, .int .w64 chunkPtr] := by rfl)
    (hCont : (EncOwn encPtr enc' ∗ ChunkOwn chunkPtr .full chunk ∗ extraPost ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0 (P := P) (ext := ext) (xs := [encPtr, chunkPtr]) (F := F)
    hNone hExt hArgs rfl
    (Entails.trans hPre (Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_left F (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)))))
    (Entails.trans (by sep_perm) hCont)

private theorem bupd_uninit_w64_merge {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = 8) (hsum : 8 + n ≤ 2 ^ 64) :
    (ptsTo addr .full bs ∗ ptsToUninit (addr + 8#64) n) ⊢ |==> ptsToUninit addr (8 + n) := by
  refine Entails.trans (AtomSep.sepConj_mono_left _ (bupd_ptsTo_to_uninit_len addr hlen))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [← ptsToUninit_split2 addr 8 n (by omega)]; exact Entails.refl _

private theorem finish_single_pad8_post {ab0 self sret : BitVec 64}
    {tailSz : Nat} {block : BitVec 64 → Nat → SepProp}
    {TailOwn : BitVec 64 → SepProp} {enc' : PolyEncoder} {chunk : Chunk}
    {extraPost Henc' Huc : SepProp} {encBs encBs' ucBs : List (BitVec 8)}
    (hab_bnd : ab0.toNat + (408 + (400 + tailSz)) ≤ 2 ^ 64)
    (henc : encBs.length = 400) (henc' : encBs'.length = 400) (huc : ucBs.length = tailSz)
    (hsum : 408 + (400 + tailSz) < 2 ^ 64)
    (hEncOut : ptsTo sret .full encBs' ∗ Henc' ⊢ PolyEncoderOwn block sret .full enc')
    (hUcOut : ptsTo (sret + 400#64) .full ucBs ∗ Huc ⊢ TailOwn (sret + 400#64)) :
    ptsTo sret .full (encBs' ++ ucBs) ∗ ptsTo (ab0 + 408#64) .full (encBs' ++ ucBs) ∗
      ptsTo (ab0 + 8#64) .full encBs' ∗ Henc' ∗
      ChunkOwn (sret + BitVec.ofNat 64 (400 + tailSz)) .full chunk ∗ extraPost ∗
      ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ ptsToUninit ab0 8 ⊢
    |==> ((⌜ab0.toNat + (408 + (400 + tailSz)) ≤ 2 ^ 64⌝ ∗
      ptsToUninit ab0 (408 + (400 + tailSz)) ∗ emp) ∗
      ptsToUninit self (400 + tailSz) ∗ PolyEncoderOwn block sret .full enc' ∗
      TailOwn (sret + 400#64) ∗ ChunkOwn (sret + BitVec.ofNat 64 (400 + tailSz)) .full chunk ∗
      extraPost) := by
  have hstack : (ptsToUninit ab0 8 ∗ ptsTo (ab0 + 8#64) .full encBs' ∗
      ptsTo (ab0 + 408#64) .full (encBs' ++ ucBs)) ⊢ |==> ptsToUninit ab0 (408 + (400 + tailSz)) := by
    have h12 := AtomSep.bupd_sep_pair (bupd_ptsTo_to_uninit_len (ab0 + 8#64) henc')
      (bupd_ptsTo_to_uninit_len (ab0 + 408#64) (by simp [henc', huc] : (encBs' ++ ucBs).length = 400 + tailSz))
    have hm1 := (ptsToUninit_split2 (ab0 + 8#64) 400 (400 + tailSz) (by omega)).symm
    have h408 : ab0 + 8#64 + 400#64 = ab0 + 408#64 := by rw [BitVec.add_assoc]; rfl
    rw [h408] at hm1
    have hm2 := (ptsToUninit_split2 ab0 8 (400 + (400 + tailSz)) (by omega)).symm
    have hadd : 8 + (400 + (400 + tailSz)) = 408 + (400 + tailSz) := by omega
    rw [hadd] at hm2
    refine Entails.trans (sepConj_mono_right _ h12)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (by rw [hm1, hm2]; exact Entails.refl _)))
  have hself : (ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs) ⊢
      |==> ptsToUninit self (400 + tailSz) := by
    rw [ptsTo_merge_pair self henc (by omega)]
    exact bupd_ptsTo_to_uninit_len self (by simp [henc, huc])
  rw [ptsTo_append (addr := sret) (bs1 := encBs') (bs2 := ucBs) (by omega), henc']
  refine Entails.trans (by sep_perm)
    (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.bupd_sep_pair hstack hself))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  exact Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _))
      (sepConj_mono_right (ptsToUninit self (400 + tailSz))
        (sepConj_mono hEncOut (sepConj_mono hUcOut (Entails.refl _)))))

private theorem finish_single_0_post {ab0 self sret : BitVec 64}
    {tailSz : Nat} {block : BitVec 64 → Nat → SepProp}
    {TailOwn : BitVec 64 → SepProp} {enc' : PolyEncoder} {chunk : Chunk}
    {extraPost Henc' Huc : SepProp} {encBs encBs' ucBs : List (BitVec 8)}
    (hab_bnd : ab0.toNat + (400 + (400 + tailSz)) ≤ 2 ^ 64)
    (henc : encBs.length = 400) (henc' : encBs'.length = 400) (huc : ucBs.length = tailSz)
    (hsum : 400 + (400 + tailSz) < 2 ^ 64)
    (hEncOut : ptsTo sret .full encBs' ∗ Henc' ⊢ PolyEncoderOwn block sret .full enc')
    (hUcOut : ptsTo (sret + 400#64) .full ucBs ∗ Huc ⊢ TailOwn (sret + 400#64)) :
    ptsTo sret .full (encBs' ++ ucBs) ∗ ptsTo (ab0 + 400#64) .full (encBs' ++ ucBs) ∗
      ptsTo ab0 .full encBs' ∗ Henc' ∗
      ChunkOwn (sret + BitVec.ofNat 64 (400 + tailSz)) .full chunk ∗ extraPost ∗
      ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ⊢
    |==> ((⌜ab0.toNat + (400 + (400 + tailSz)) ≤ 2 ^ 64⌝ ∗
      ptsToUninit ab0 (400 + (400 + tailSz)) ∗ emp) ∗
      ptsToUninit self (400 + tailSz) ∗ PolyEncoderOwn block sret .full enc' ∗
      TailOwn (sret + 400#64) ∗ ChunkOwn (sret + BitVec.ofNat 64 (400 + tailSz)) .full chunk ∗
      extraPost) := by
  have hstack : (ptsTo ab0 .full encBs' ∗ ptsTo (ab0 + 400#64) .full (encBs' ++ ucBs)) ⊢
      |==> ptsToUninit ab0 (400 + (400 + tailSz)) := by
    refine Entails.trans (AtomSep.bupd_sep_pair (bupd_ptsTo_to_uninit_len ab0 henc')
      (bupd_ptsTo_to_uninit_len (ab0 + 400#64) (by simp [henc', huc] : (encBs' ++ ucBs).length = 400 + tailSz)))
      (bupd_mono (by rw [← ptsToUninit_split2 ab0 400 (400 + tailSz) (by omega)]; exact Entails.refl _))
  have hself : (ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs) ⊢
      |==> ptsToUninit self (400 + tailSz) := by
    rw [ptsTo_merge_pair self henc (by omega)]
    exact bupd_ptsTo_to_uninit_len self (by simp [henc, huc])
  rw [ptsTo_append (addr := sret) (bs1 := encBs') (bs2 := ucBs) (by omega), henc']
  refine Entails.trans (by sep_perm)
    (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.bupd_sep_pair hstack hself))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  exact Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _))
      (sepConj_mono_right (ptsToUninit self (400 + tailSz))
        (sepConj_mono hEncOut (sepConj_mono hUcOut (Entails.refl _)))))

private theorem stack_reclaim_0 (ab0 : BitVec 64) {encBs' outBs : List (BitVec 8)} {stateSz : Nat}
    (henc' : encBs'.length = 400) (hout : outBs.length = stateSz) (hsum : 400 + stateSz < 2 ^ 64) :
    (ptsTo ab0 .full encBs' ∗ ptsTo (ab0 + 400#64) .full outBs) ⊢
    |==> ptsToUninit ab0 (400 + stateSz) := by
  refine Entails.trans
    (AtomSep.bupd_sep_pair (bupd_ptsTo_to_uninit_len ab0 henc')
      (bupd_ptsTo_to_uninit_len (ab0 + 400#64) hout))
    (bupd_mono ?_)
  rw [← ptsToUninit_split2 ab0 400 stateSz (by omega)]
  exact Entails.refl _

private theorem finish_braid_0_post {ab0 self sret : BitVec 64}
    {ucSz : Nat} {block : BitVec 64 → Nat → SepProp}
    {EncOwn : BitVec 64 → PolyEncoder → SepProp} {UcOwn : BitVec 64 → SepProp}
    {enc' : PolyEncoder} {dec : PolyDecoder} {chunk : Chunk}
    {extraPost Henc' Huc Hdec : SepProp} {encBs encBs' ucBs decBs : List (BitVec 8)}
    (hab_bnd : ab0.toNat + (400 + (400 + ucSz + 400)) ≤ 2 ^ 64)
    (henc : encBs.length = 400) (henc' : encBs'.length = 400)
    (huc : ucBs.length = ucSz) (hdec : decBs.length = 400)
    (hsum : 400 + (400 + ucSz + 400) < 2 ^ 64)
    (hEncOut : ptsTo sret .full encBs' ∗ Henc' ⊢ EncOwn sret enc')
    (hUcOut : ptsTo (sret + 400#64) .full ucBs ∗ Huc ⊢ UcOwn (sret + 400#64))
    (hDecOut : ptsTo (sret + BitVec.ofNat 64 (400 + ucSz)) .full decBs ∗ Hdec ⊢
      PolyDecoderOwn block (sret + BitVec.ofNat 64 (400 + ucSz)) .full dec) :
    ptsTo sret .full (encBs' ++ (ucBs ++ decBs)) ∗
      ptsTo (ab0 + 400#64) .full (encBs' ++ (ucBs ++ decBs)) ∗
      ptsTo ab0 .full encBs' ∗ Henc' ∗
      ChunkOwn (sret + BitVec.ofNat 64 (400 + ucSz + 400)) .full chunk ∗ extraPost ∗
      ptsTo (self + BitVec.ofNat 64 (400 + ucSz)) .full decBs ∗ ptsTo self .full encBs ∗ Hdec ∗
      ptsTo (self + 400#64) .full ucBs ∗ Huc ⊢
    |==> ((⌜ab0.toNat + (400 + (400 + ucSz + 400)) ≤ 2 ^ 64⌝ ∗
      ptsToUninit ab0 (400 + (400 + ucSz + 400)) ∗ emp) ∗
      ptsToUninit self (400 + ucSz + 400) ∗ EncOwn sret enc' ∗ UcOwn (sret + 400#64) ∗
      PolyDecoderOwn block (sret + BitVec.ofNat 64 (400 + ucSz)) .full dec ∗
      ChunkOwn (sret + BitVec.ofNat 64 (400 + ucSz + 400)) .full chunk ∗ extraPost) := by
  have hsum_st : 400 + (ucSz + 400) ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by rw [← Nat.add_assoc]; exact Nat.le_add_left _ 400) hsum)
  have hsum_ud : ucSz + 400 ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ 400) hsum_st
  have hstack := stack_reclaim_0 (stateSz := 400 + ucSz + 400) (outBs := encBs' ++ (ucBs ++ decBs))
    ab0 henc' (by rw [List.length_append, List.length_append, henc', huc, hdec, Nat.add_assoc]) hsum
  have hself : (ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗
      ptsTo (self + BitVec.ofNat 64 (400 + ucSz)) .full decBs) ⊢
      |==> ptsToUninit self (400 + ucSz + 400) := by
    have htail := ptsTo_merge_pair (self + 400#64) huc (bs2 := decBs) (by rw [huc, hdec]; exact hsum_ud)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at htail
    rw [htail, ptsTo_merge_pair self henc
      (by rw [henc, List.length_append, huc, hdec]; exact hsum_st)]
    exact bupd_ptsTo_to_uninit_len self
      (by rw [List.length_append, List.length_append, henc, huc, hdec, Nat.add_assoc])
  rw [ptsTo_append (addr := sret) (bs1 := encBs') (bs2 := ucBs ++ decBs)
        (by rw [henc', List.length_append, huc, hdec]; exact hsum_st),
      henc', ptsTo_append (addr := sret + 400#64) (bs1 := ucBs) (bs2 := decBs)
        (by rw [huc, hdec]; exact hsum_ud), huc]
  have hadd : sret + 400#64 + BitVec.ofNat 64 ucSz = sret + BitVec.ofNat 64 (400 + ucSz) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadd]
  refine Entails.trans (by sep_perm)
    (Entails.trans (AtomSep.sepConj_mono_left _ (AtomSep.bupd_sep_pair hstack hself))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  exact Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _))
      (sepConj_mono_right (ptsToUninit self (400 + ucSz + 400))
        (sepConj_mono hEncOut (sepConj_mono hUcOut (sepConj_mono hDecOut (Entails.refl _))))))

private theorem ptsTo_56_chunks (base : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 56) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 16) ∗ ptsTo (base + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (base + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (base + 48#64) .full (bs.drop 48)) := by
  rw [ptsTo_split16 base (by omega) (by omega),
      ptsTo_split16 (base + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_split16 (base + 16#64 + 16#64) (by simp [hlen]) (by simp [hlen])]
  simp only [List.drop_drop, BitVec.add_assoc]; rfl

private theorem ptsTo_80_chunks (base : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 80) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 16) ∗ ptsTo (base + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (base + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (base + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (base + 64#64) .full (bs.drop 64)) := by
  rw [ptsTo_split16 base (by omega) (by omega),
      ptsTo_split16 (base + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_split16 (base + 16#64 + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_split16 (base + 16#64 + 16#64 + 16#64) (by simp [hlen]) (by simp [hlen])]
  simp only [List.drop_drop, BitVec.add_assoc]; rfl

private theorem ptsTo_104_chunks (base : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 104) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 16) ∗ ptsTo (base + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (base + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (base + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (base + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (base + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (base + 96#64) .full (bs.drop 96)) := by
  rw [ptsTo_split16 base (by omega) (by omega),
      ptsTo_split16 (base + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_split16 (base + 16#64 + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_56_chunks (base + 16#64 + 16#64 + 16#64) (by simp [hlen])]
  simp only [List.drop_drop, BitVec.add_assoc]; rfl

private theorem ptsTo_128_chunks (base : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 16) ∗ ptsTo (base + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (base + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (base + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (base + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (base + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (base + 96#64) .full ((bs.drop 96).take 16) ∗ ptsTo (base + 112#64) .full (bs.drop 112)) := by
  rw [ptsTo_split16 base (by omega) (by omega),
      ptsTo_split16 (base + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_split16 (base + 16#64 + 16#64) (by simp [hlen]) (by simp [hlen]),
      ptsTo_80_chunks (base + 16#64 + 16#64 + 16#64) (by simp [hlen])]
  simp only [List.drop_drop, BitVec.add_assoc]; rfl

private theorem len_chunks_56 {bs : List (BitVec 8)} (h : bs.length = 56) :
    (bs.take 16).length = 16 ∧ ((bs.drop 16).take 16).length = 16 ∧
    ((bs.drop 32).take 16).length = 16 ∧ (bs.drop 48).length = 8 := by simp [h]

private theorem len_chunks_80 {bs : List (BitVec 8)} (h : bs.length = 80) :
    (bs.take 16).length = 16 ∧ ((bs.drop 16).take 16).length = 16 ∧
    ((bs.drop 32).take 16).length = 16 ∧ ((bs.drop 48).take 16).length = 16 ∧
    (bs.drop 64).length = 16 := by simp [h]

private theorem len_chunks_104 {bs : List (BitVec 8)} (h : bs.length = 104) :
    (bs.take 16).length = 16 ∧ ((bs.drop 16).take 16).length = 16 ∧
    ((bs.drop 32).take 16).length = 16 ∧ ((bs.drop 48).take 16).length = 16 ∧
    ((bs.drop 64).take 16).length = 16 ∧ ((bs.drop 80).take 16).length = 16 ∧
    (bs.drop 96).length = 8 := by simp [h]

private theorem len_chunks_128 {bs : List (BitVec 8)} (h : bs.length = 128) :
    (bs.take 16).length = 16 ∧ ((bs.drop 16).take 16).length = 16 ∧
    ((bs.drop 32).take 16).length = 16 ∧ ((bs.drop 48).take 16).length = 16 ∧
    ((bs.drop 64).take 16).length = 16 ∧ ((bs.drop 80).take 16).length = 16 ∧
    ((bs.drop 96).take 16).length = 16 ∧ (bs.drop 112).length = 16 := by simp [h]

private abbrev ChunkedSendLowerHyp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (selfAddr : BitVec 64) (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (enc enc' : PolyEncoder) (chunk : Chunk) (extraPre extraPost : SepProp)
    (frameSz nextChunkStack : Nat) (fn : V4Fn) (abPred : (AllocaId → BitVec 64) → Prop) : Prop :=
  ∀ (envCtx : Arm64EnvCtx),
    envCtx.symAddr = (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).symAddr →
    envCtx.callsInd = (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).callsInd →
    envCtx.callConvs = (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).callConvs →
    (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : AtomSep.ABI.V2.CallSig)
        (sp : V4CallSpec SepProp),
      (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).callConvs.lookup cId =
        some c →
      callConvToCallSig? c (chunkedSendStackOf frameSz nextChunkStack s) .sysv = some sig →
      envCtx.calls s cId sp →
      ctx ⊢ FnSpecAt onExit
        ((chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost).symAddr s)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
    Arm64AbiLowerSoundTermNoTpidrWith onExit selfAddr ctx envCtx spqrChunkedSend1_cc
      (frameSz + nextChunkStack) .sysv abPred fn

/-- Shared single-encoder V5 bridge (`Ct2Sampled`, `Ct1Received`/`KeysSampled`, `EkReceivedCt1Sampled`). -/
private theorem chunkedSend_single_bridge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tailSz frameSz : Nat) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (selfAddr : BitVec 64) (fn : V4Fn) (abPred : (AllocaId → BitVec 64) → Prop)
    (hTail : Relocatable tailSz TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack))
    (hLower : ChunkedSendLowerHyp onExit pl ctx selfAddr (fun p e => PolyEncoderOwn block p .full e)
      enc enc' chunk extraPre extraPost frameSz nextChunkStack fn abPred)
    (hWp :
      ∀ (self sret : BitVec 64),
        self.toNat + (0x190 + tailSz) ≤ 2 ^ 64 →
        sret.toNat % 8 = 0 → sret.toNat + (0x190 + tailSz + 0x22) ≤ 2 ^ 64 →
        ∀ (encBs : List (BitVec 8)) (Henc : SepProp), encBs.length = 0x190 →
          (∀ q : BitVec 64, q.toNat + 0x190 ≤ 2 ^ 64 →
            ptsTo q .full encBs ∗ Henc ⊢ PolyEncoderOwn block q .full enc) →
        ∀ (ucBs : List (BitVec 8)) (Huc : SepProp), ucBs.length = tailSz →
          (∀ q : BitVec 64, q.toNat + tailSz ≤ 2 ^ 64 → ptsTo q .full ucBs ∗ Huc ⊢ TailOwn q) →
        (ptsTo (self + 0x190#64) .full ucBs ∗ Huc ∗ ptsTo self .full encBs ∗ Henc ∗
          ptsToUninit sret (0x190 + tailSz + 0x22) ∗ extraPre) ⊢
        wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 2 { fn, cc := 0, abPred })
          (chunkedSendExt pl selfAddr (fun p e => PolyEncoderOwn block p .full e) enc enc' chunk
            extraPre extraPost)
          { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 [.int .w64 sret, .int .w64 self]
          (fun | [] =>
                  ptsToUninit self (0x190 + tailSz) ∗ PolyEncoderOwn block sret .full enc' ∗
                  TailOwn (sret + 0x190#64) ∗
                  ChunkOwn (sret + BitVec.ofNat 64 (0x190 + tailSz)) .full chunk ∗ extraPost
               | _ => ⌜False⌝)) :
    AbiCallOk onExit selfAddr ctx
      (sendChunkSingleSpec block tailSz frameSz TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  let EncOwn := fun p e => PolyEncoderOwn block p .full e
  let ext := chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost
  let stackOf := chunkedSendStackOf frameSz nextChunkStack
  let P : MidProg := MidProg.add MidProg.empty 2 { fn, cc := 0, abPred }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty
      (chunkedSendExt_sound selfAddr EncOwn enc enc' chunk extraPre extraPost frameSz nextChunkStack
        hmemcpy hnext)) rfl hLower
  let preFn (self sret : BitVec 64) : SepProp :=
    ⌜self = selfPtr ∧ sret = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + (0x190 + tailSz) ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (0x190 + tailSz + 0x22) ≤ 2 ^ 64⌝ ∗
    EncOwn selfPtr enc ∗ TailOwn (selfPtr + 0x190#64) ∗
    ptsToUninit sretPtr (0x190 + tailSz + 0x22) ∗ extraPre
  let postFn (_ _ : BitVec 64) : SepProp :=
    ptsToUninit selfPtr (0x190 + tailSz) ∗ EncOwn sretPtr enc' ∗
    TailOwn (sretPtr + 0x190#64) ∗ ChunkOwn (sretPtr + BitVec.ofNat 64 (0x190 + tailSz)) .full chunk ∗
    extraPost
  have hV4 : AbiCallOk onExit (ext.symAddr 2) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrChunkedSend1_cc (stackOf 2)
        (entryV4Spec preFn postFn)) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 2) (ccId := 0) hLinked rfl rfl
      (entryV4Spec_wp fun self sret => ?_)
    dsimp only [preFn, postFn]
    refine pure_sepConj_elim_left fun ⟨rfl, rfl, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
    refine reloc_elim (relocatable_polyEncoderOwn block enc)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hself_bnd)
      fun encBs Henc henc_len henc_rec => ?_
    refine Entails.trans (by sep_perm) (reloc_elim hTail
      (add_ofNat_bound (n1 := 0x190) (n2 := tailSz) hself_bnd)
      fun ucBs Huc huc_len huc_rec => ?_)
    exact hWp self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hV4
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, entryV4Spec, preFn, sendChunkSingleSpec,
      readCallConvArgs, List.map, Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x8,
      spqrChunkedSend1_cc, EncOwn]
    sep_perm
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, entryV4Spec, postFn, sendChunkSingleSpec,
      readCallConvArgs, readCallConvRets, List.map, Arm64Loc.readMachineRegs, Arm64Loc.x0,
      Arm64Loc.x8, spqrChunkedSend1_cc, EncOwn]
    sep_perm

/-- Shared encoder+decoder braid V5 bridge (`HeaderSent`, `Ct1Sampled`). -/
private theorem chunkedSend_braid_bridge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (selfAddr : BitVec 64) (fn : V4Fn) (abPred : (AllocaId → BitVec 64) → Prop)
    (hEnc : ∀ e, Relocatable 0x190 (fun p => EncOwn p e))
    (hUc : Relocatable ucSz UcOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpecOf EncOwn encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack))
    (hLower : ChunkedSendLowerHyp onExit pl ctx selfAddr EncOwn enc enc' chunk extraPre extraPost
      frameSz nextChunkStack fn abPred)
    (hWp :
      ∀ (self sret : BitVec 64),
        self.toNat + (0x190 + ucSz + 0x190) ≤ 2 ^ 64 →
        sret.toNat % 8 = 0 → sret.toNat + (0x190 + ucSz + 0x190 + 0x22) ≤ 2 ^ 64 →
        ∀ (encBs : List (BitVec 8)) (Henc : SepProp), encBs.length = 0x190 →
          (∀ q : BitVec 64, q.toNat + 0x190 ≤ 2 ^ 64 → ptsTo q .full encBs ∗ Henc ⊢ EncOwn q enc) →
        ∀ (ucBs : List (BitVec 8)) (Huc : SepProp), ucBs.length = ucSz →
          (∀ q : BitVec 64, q.toNat + ucSz ≤ 2 ^ 64 → ptsTo q .full ucBs ∗ Huc ⊢ UcOwn q) →
        ∀ (decBs : List (BitVec 8)) (Hdec : SepProp), decBs.length = 0x190 →
          (∀ q : BitVec 64, q.toNat + 0x190 ≤ 2 ^ 64 →
            ptsTo q .full decBs ∗ Hdec ⊢ PolyDecoderOwn block q .full dec) →
        (ptsTo (self + BitVec.ofNat 64 (0x190 + ucSz)) .full decBs ∗ Hdec ∗
          ptsTo (self + 0x190#64) .full ucBs ∗ Huc ∗ ptsTo self .full encBs ∗ Henc ∗
          ptsToUninit sret (0x190 + ucSz + 0x190 + 0x22) ∗ extraPre) ⊢
        wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 2 { fn, cc := 0, abPred })
          (chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost)
          { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 [.int .w64 sret, .int .w64 self]
          (fun | [] =>
                  ptsToUninit self (0x190 + ucSz + 0x190) ∗ EncOwn sret enc' ∗ UcOwn (sret + 0x190#64) ∗
                  PolyDecoderOwn block (sret + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
                  ChunkOwn (sret + BitVec.ofNat 64 (0x190 + ucSz + 0x190)) .full chunk ∗ extraPost
               | _ => ⌜False⌝)) :
    AbiCallOk onExit selfAddr ctx
      (sendChunkBraidSpecOf block EncOwn ucSz frameSz UcOwn selfPtr sretPtr enc enc' dec chunk
        extraPre extraPost nextChunkStack) := by
  let ext := chunkedSendExt pl selfAddr EncOwn enc enc' chunk extraPre extraPost
  let stackOf := chunkedSendStackOf frameSz nextChunkStack
  let P : MidProg := MidProg.add MidProg.empty 2 { fn, cc := 0, abPred }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty
      (chunkedSendExt_sound selfAddr EncOwn enc enc' chunk extraPre extraPost frameSz nextChunkStack
        hmemcpy hnext)) rfl hLower
  let stateSz := 0x190 + ucSz + 0x190
  let preFn (self sret : BitVec 64) : SepProp :=
    ⌜self = selfPtr ∧ sret = sretPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + stateSz ≤ 2 ^ 64 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + (stateSz + 0x22) ≤ 2 ^ 64⌝ ∗
    EncOwn selfPtr enc ∗ UcOwn (selfPtr + 0x190#64) ∗
    PolyDecoderOwn block (selfPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ptsToUninit sretPtr (stateSz + 0x22) ∗ extraPre
  let postFn (_ _ : BitVec 64) : SepProp :=
    ptsToUninit selfPtr stateSz ∗ EncOwn sretPtr enc' ∗ UcOwn (sretPtr + 0x190#64) ∗
    PolyDecoderOwn block (sretPtr + BitVec.ofNat 64 (0x190 + ucSz)) .full dec ∗
    ChunkOwn (sretPtr + BitVec.ofNat 64 stateSz) .full chunk ∗ extraPost
  have hV4 : AbiCallOk onExit (ext.symAddr 2) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrChunkedSend1_cc (stackOf 2)
        (entryV4Spec preFn postFn)) .sysv := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (sym := 2) (ccId := 0) hLinked rfl rfl
      (entryV4Spec_wp fun self sret => ?_)
    dsimp only [preFn, postFn, stateSz]
    refine pure_sepConj_elim_left fun ⟨rfl, rfl, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
    have hself_eu : self.toNat + (0x190 + ucSz) ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hself_bnd
    have hself_enc : self.toNat + 0x190 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hself_eu
    refine reloc_elim (Own := fun p => EncOwn p enc) (hEnc enc) hself_enc
      fun encBs Henc henc_len henc_rec => ?_
    refine Entails.trans (by sep_perm) (reloc_elim hUc
      (add_ofNat_bound (n1 := 0x190) (n2 := ucSz) hself_eu)
      fun ucBs Huc huc_len huc_rec => ?_)
    refine Entails.trans (by sep_perm) (reloc_elim (relocatable_polyDecoderOwn block dec)
      (add_ofNat_bound (n1 := 0x190 + ucSz) (n2 := 0x190) hself_bnd)
      fun decBs Hdec hdec_len hdec_rec => ?_)
    exact Entails.trans (by sep_perm)
      (hWp self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
        ucBs Huc huc_len huc_rec decBs Hdec hdec_len hdec_rec)
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hV4
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, entryV4Spec, preFn, sendChunkBraidSpecOf,
      readCallConvArgs, List.map, Arm64Loc.readMachineRegs, Arm64Loc.x0, Arm64Loc.x8,
      spqrChunkedSend1_cc, stateSz]
    sep_perm
  · dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, entryV4Spec, postFn, sendChunkBraidSpecOf,
      readCallConvArgs, readCallConvRets, List.map, Arm64Loc.readMachineRegs, Arm64Loc.x0,
      Arm64Loc.x8, spqrChunkedSend1_cc, stateSz]
    sep_perm

/-! ## 4. Proofs of All 6 Exported `send_*_chunk` Functions -/

/-- `Ct2Sampled::send_ct2_chunk` (`0x1c8 = 456` B state, `56` B `uc`, `frame = 0x380 = 896` B). -/
theorem ct2Sampled_send_ct2_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct2SampledSendCt2ChunkAtom pl)
    (hTail : Relocatable 0x38 TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrCt2SampledSendCt2ChunkSym) ctx
      (sendChunkSingleSpec block 0x38 0x380 TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_ct2Sampled]
  have hVen : ctx ⊢ AtomVeneersLoaded ct2SampledSendCt2ChunkAtom pl := by
    refine ctx_atomVeneersLoaded fun r hr _ => ?_
    simp only [ct2SampledSendCt2ChunkAtom,
      rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunkAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hpl.ven_ct2_mc1
    · exact hpl.ven_ct2_nc
    · exact hpl.ven_ct2_mc2
    · exact hpl.ven_ct2_mc3
  refine chunkedSend_single_bridge block 0x38 0x380 TailOwn selfPtr sretPtr enc enc' chunk
    extraPre extraPost nextChunkStack (pl.atomAddr ct2SampledSendCt2ChunkAtom.id)
    spqrChunkedSend5_l2
    (FrameChunksAbLayout spqrChunkedSend5_hints.frameSize spqrChunkedSend5_hints.chunks)
    hTail hmemcpy hnext ?_ ?_
  · intro envCtx _ _ _ hCalls
    exact spqrChunkedSend5_lowerSoundWith onExit pl ctx envCtx nextChunkStack
      (chunkedSendCalleeStack nextChunkStack) hcode hVen
      (chunkedSend_callees_stack rfl nextChunkStack) (chunkedSend_callees_calls rfl hCalls)
  · intro self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec
    prog_inline; intro ab hAb
    have hmod16 : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_mod16 hAb (by decide) (by decide)
    have h56 : ptsTo (self + 400#64) .full ucBs =
        (ptsTo (self + 400#64) .full (ucBs.take 16) ∗
         ptsTo (self + 416#64) .full ((ucBs.drop 16).take 16) ∗
         ptsTo (self + 432#64) .full ((ucBs.drop 32).take 16) ∗
         ptsTo (self + 448#64) .full (ucBs.drop 48)) := by
      rw [ptsTo_56_chunks (self + 400#64) huc_len]; simp only [BitVec.add_assoc]; rfl
    rw [h56]
    obtain ⟨h0, h1, h2, h3⟩ := len_chunks_56 huc_len
    have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChunkedSend5_l2.allocas ab =
        (⌜(ab 0).toNat + 864 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 864 ∗ emp) := rfl
    conv_lhs => rw [halloca]
    refine entails_pure_right fun hab_bnd => ?_
    prog_alloca_split (ab 0) into [8, 400, 400, 16, 16, 16, 8]
    prog_enter; prog_steps
    simp only [List.drop_zero, List.take_take, Nat.min_self, ProofLib.V4.MemW.bytes,
      List.take_of_length_le (Nat.le_of_eq h3)]
    rw [Val.encodeLE_decodeLE .w128 h0, Val.encodeLE_decodeLE .w128 h1,
        Val.encodeLE_decodeLE .w128 h2, Val.encodeLE_decodeLE .w64 h3, ← h56]
    obtain ⟨hab_enc_bnd, hab_enc_al⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 8) (sz := 400) (by decide) (by decide) (by decide)
    obtain ⟨hab_out_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 408) (sz := 456) (by decide) (by decide) (by decide)
    let F_uc : SepProp :=
      ptsTo (ab 0 + 856#64) .full (ucBs.drop 48) ∗ ptsTo (ab 0 + 840#64) .full ((ucBs.drop 32).take 16) ∗
      ptsTo (ab 0 + 824#64) .full ((ucBs.drop 16).take 16) ∗ ptsTo (ab 0 + 808#64) .full (ucBs.take 16)
    refine step_memcpy encBs (ab 0 + 8#64) self 400 (Or.inl ⟨rfl, rfl, encBs, rfl⟩) henc_len
      hab_enc_bnd (by omega)
      (F := F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ Henc ∗
        ptsToUninit sret 490 ∗ extraPre ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 408#64) 400)
      (by dsimp only [F_uc]; sep_perm) (hCont := fun _ => ?_)
    prog_steps
    rw [ptsToUninit_split2 sret 456 34 (by decide)]
    obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
      sret_chk_props (stateSz := 456) hsret_al hsret_bnd (by decide) (by decide)
    refine step_next_chunk (fun p e => PolyEncoderOwn block p .full e) (ab 0 + 8#64) (sret + 456#64)
      enc enc' chunk extraPre extraPost
      (Or.inr ⟨rfl, rfl, ab 0 + 8#64, sret + 456#64, hab_enc_bnd, hab_enc_al, hchk_nz, hchk_bnd, hchk_al, rfl⟩)
      (F := ptsTo self .full encBs ∗ F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 456 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 408#64) 400)
      (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (henc_rec (ab 0 + 8#64) hab_enc_bnd)))
      (hCont := ?_)
    refine reloc_elim (relocatable_polyEncoderOwn block enc') hab_enc_bnd
      fun encBs' Henc' henc'_len henc'_rec => ?_
    prog_steps
    refine step_memcpy encBs' (ab 0 + 408#64) (ab 0 + 8#64) 400 (Or.inl ⟨rfl, rfl, encBs', rfl⟩)
      henc'_len (by omega) hab_enc_bnd
      (F := Henc' ∗ ChunkOwn (sret + 456#64) .full chunk ∗ extraPost ∗ ptsTo self .full encBs ∗
        F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ ptsToUninit sret 456 ∗ ptsToUninit (ab 0) 8)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    have huc_stack : F_uc ⊢ ptsTo (ab 0 + 808#64) .full ucBs := by
      have h := (ptsTo_56_chunks (ab 0 + 808#64) huc_len).symm
      simp only [BitVec.add_assoc] at h
      exact Entails.trans (by dsimp only [F_uc]; sep_perm) (Entails.of_eq h)
    have hout_stack := ptsTo_merge_pair (ab 0 + 408#64) henc'_len (bs2 := ucBs) (by omega)
    simp only [BitVec.add_assoc] at hout_stack
    refine step_memcpy (encBs' ++ ucBs) sret (ab 0 + 408#64) 456
      (Or.inl ⟨rfl, rfl, encBs' ++ ucBs, rfl⟩) (by simp [henc'_len, huc_len]) (by omega) hab_out_bnd
      (F := ptsTo (ab 0 + 8#64) .full encBs' ∗ Henc' ∗ ChunkOwn (sret + 456#64) .full chunk ∗
        extraPost ∗ ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit (ab 0) 8)
      (Entails.trans (by sep_perm) (sepConj_mono_right (ptsToUninit sret 456)
        (Entails.trans (AtomSep.sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _ huc_stack) (Entails.of_eq hout_stack))) (by sep_perm))))
      (hCont := fun _ => ?_)
    prog_steps; rw [halloca]
    exact finish_single_pad8_post (tailSz := 56) hab_bnd henc_len henc'_len huc_len (by decide)
      (henc'_rec sret (by omega))
      (huc_rec (sret + 400#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x38) (by omega)))

/-- Shared atom proof for `ct1RecvSendEkChunkAtom` (`0x1f8 = 504` B state, `104` B `uc`,
`frame = 0x3b0 = 944` B), shared by `KeysSampled::send_hdr_chunk` and
`Ct1Received::send_ek_chunk` via ICF. -/
theorem ct1Recv_send_ek_chunk_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct1RecvSendEkChunkAtom pl)
    (hTail : Relocatable 0x68 TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.atomAddr ct1RecvSendEkChunkAtom.id) ctx
      (sendChunkSingleSpec block 0x68 0x3b0 TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  have hVen : ctx ⊢ AtomVeneersLoaded ct1RecvSendEkChunkAtom pl := by
    refine ctx_atomVeneersLoaded fun r hr _ => ?_
    simp only [ct1RecvSendEkChunkAtom,
      rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunkAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hpl.ven_ct1r_mc1
    · exact hpl.ven_ct1r_nc
    · exact hpl.ven_ct1r_mc2
    · exact hpl.ven_ct1r_mc3
  refine chunkedSend_single_bridge block 0x68 0x3b0 TailOwn selfPtr sretPtr enc enc' chunk
    extraPre extraPost nextChunkStack (pl.atomAddr ct1RecvSendEkChunkAtom.id)
    spqrChunkedSend4_l2
    (FrameChunksAbLayout spqrChunkedSend4_hints.frameSize spqrChunkedSend4_hints.chunks)
    hTail hmemcpy hnext ?_ ?_
  · intro envCtx _ _ _ hCalls
    exact spqrChunkedSend4_lowerSoundWith onExit pl ctx envCtx nextChunkStack
      (chunkedSendCalleeStack nextChunkStack) hcode hVen
      (chunkedSend_callees_stack rfl nextChunkStack) (chunkedSend_callees_calls rfl hCalls)
  · intro self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec
    prog_inline; intro ab hAb
    have hmod16 : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_mod16 hAb (by decide) (by decide)
    have h104 : ptsTo (self + 400#64) .full ucBs =
        (ptsTo (self + 400#64) .full (ucBs.take 16) ∗
         ptsTo (self + 416#64) .full ((ucBs.drop 16).take 16) ∗
         ptsTo (self + 432#64) .full ((ucBs.drop 32).take 16) ∗
         ptsTo (self + 448#64) .full ((ucBs.drop 48).take 16) ∗
         ptsTo (self + 464#64) .full ((ucBs.drop 64).take 16) ∗
         ptsTo (self + 480#64) .full ((ucBs.drop 80).take 16) ∗
         ptsTo (self + 496#64) .full (ucBs.drop 96)) := by
      rw [ptsTo_104_chunks (self + 400#64) huc_len]; simp only [BitVec.add_assoc]; rfl
    rw [h104]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := len_chunks_104 huc_len
    have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChunkedSend4_l2.allocas ab =
        (⌜(ab 0).toNat + 912 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 912 ∗ emp) := rfl
    conv_lhs => rw [halloca]
    refine entails_pure_right fun hab_bnd => ?_
    prog_alloca_split (ab 0) into [8, 400, 400, 16, 16, 16, 16, 16, 16, 8]
    prog_enter; prog_steps 20; prog_steps 20
    simp only [List.drop_zero, List.take_take, Nat.min_self, ProofLib.V4.MemW.bytes,
      List.take_of_length_le (Nat.le_of_eq h6)]
    rw [Val.encodeLE_decodeLE .w128 h0, Val.encodeLE_decodeLE .w128 h1,
        Val.encodeLE_decodeLE .w128 h2, Val.encodeLE_decodeLE .w128 h3,
        Val.encodeLE_decodeLE .w128 h4, Val.encodeLE_decodeLE .w128 h5,
        Val.encodeLE_decodeLE .w64 h6, ← h104]
    obtain ⟨hab_enc_bnd, hab_enc_al⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 8) (sz := 400) (by decide) (by decide) (by decide)
    obtain ⟨hab_out_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 408) (sz := 504) (by decide) (by decide) (by decide)
    let F_uc : SepProp :=
      ptsTo (ab 0 + 904#64) .full (ucBs.drop 96) ∗ ptsTo (ab 0 + 888#64) .full ((ucBs.drop 80).take 16) ∗
      ptsTo (ab 0 + 872#64) .full ((ucBs.drop 64).take 16) ∗ ptsTo (ab 0 + 856#64) .full ((ucBs.drop 48).take 16) ∗
      ptsTo (ab 0 + 840#64) .full ((ucBs.drop 32).take 16) ∗ ptsTo (ab 0 + 824#64) .full ((ucBs.drop 16).take 16) ∗
      ptsTo (ab 0 + 808#64) .full (ucBs.take 16)
    refine step_memcpy encBs (ab 0 + 8#64) self 400 (Or.inl ⟨rfl, rfl, encBs, rfl⟩) henc_len
      hab_enc_bnd (by omega)
      (F := F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ Henc ∗
        ptsToUninit sret 538 ∗ extraPre ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 408#64) 400)
      (by dsimp only [F_uc]; sep_perm) (hCont := fun _ => ?_)
    prog_steps
    rw [ptsToUninit_split2 sret 504 34 (by decide)]
    obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
      sret_chk_props (stateSz := 504) hsret_al hsret_bnd (by decide) (by decide)
    refine step_next_chunk (fun p e => PolyEncoderOwn block p .full e) (ab 0 + 8#64) (sret + 504#64)
      enc enc' chunk extraPre extraPost
      (Or.inr ⟨rfl, rfl, ab 0 + 8#64, sret + 504#64, hab_enc_bnd, hab_enc_al, hchk_nz, hchk_bnd, hchk_al, rfl⟩)
      (F := ptsTo self .full encBs ∗ F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 504 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 408#64) 400)
      (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (henc_rec (ab 0 + 8#64) hab_enc_bnd)))
      (hCont := ?_)
    refine reloc_elim (relocatable_polyEncoderOwn block enc') hab_enc_bnd
      fun encBs' Henc' henc'_len henc'_rec => ?_
    prog_steps
    refine step_memcpy encBs' (ab 0 + 408#64) (ab 0 + 8#64) 400 (Or.inl ⟨rfl, rfl, encBs', rfl⟩)
      henc'_len (by omega) hab_enc_bnd
      (F := Henc' ∗ ChunkOwn (sret + 504#64) .full chunk ∗ extraPost ∗ ptsTo self .full encBs ∗
        F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ ptsToUninit sret 504 ∗ ptsToUninit (ab 0) 8)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    have huc_stack : F_uc ⊢ ptsTo (ab 0 + 808#64) .full ucBs := by
      have h := (ptsTo_104_chunks (ab 0 + 808#64) huc_len).symm
      simp only [BitVec.add_assoc] at h
      exact Entails.trans (by dsimp only [F_uc]; sep_perm) (Entails.of_eq h)
    have hout_stack := ptsTo_merge_pair (ab 0 + 408#64) henc'_len (bs2 := ucBs) (by omega)
    simp only [BitVec.add_assoc] at hout_stack
    refine step_memcpy (encBs' ++ ucBs) sret (ab 0 + 408#64) 504
      (Or.inl ⟨rfl, rfl, encBs' ++ ucBs, rfl⟩) (by simp [henc'_len, huc_len]) (by omega) hab_out_bnd
      (F := ptsTo (ab 0 + 8#64) .full encBs' ∗ Henc' ∗ ChunkOwn (sret + 504#64) .full chunk ∗
        extraPost ∗ ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit (ab 0) 8)
      (Entails.trans (by sep_perm) (sepConj_mono_right (ptsToUninit sret 504)
        (Entails.trans (AtomSep.sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _ huc_stack) (Entails.of_eq hout_stack))) (by sep_perm))))
      (hCont := fun _ => ?_)
    prog_steps; rw [halloca]
    exact finish_single_pad8_post (tailSz := 104) hab_bnd henc_len henc'_len huc_len (by decide)
      (henc'_rec sret (by omega))
      (huc_rec (sret + 400#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x68) (by omega)))

/-- `KeysSampled::send_hdr_chunk` (`0x1f8 = 504` B state, ICF-aliased to `ct1RecvSendEkChunkAtom`). -/
theorem keysSampled_send_hdr_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct1RecvSendEkChunkAtom pl)
    (hTail : Relocatable 0x68 TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrKeysSampledSendHdrChunkSym) ctx
      (sendChunkSingleSpec block 0x68 0x3b0 TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_keysSampled]
  exact ct1Recv_send_ek_chunk_atom_ok block TailOwn selfPtr sretPtr enc enc' chunk
    extraPre extraPost nextChunkStack hpl hcode hTail hmemcpy hnext

/-- `Ct1Received::send_ek_chunk` (`0x1f8 = 504` B state). -/
theorem ct1Recv_send_ek_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct1RecvSendEkChunkAtom pl)
    (hTail : Relocatable 0x68 TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrCt1RecvSendEkChunkSym) ctx
      (sendChunkSingleSpec block 0x68 0x3b0 TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_ct1Recv]
  exact ct1Recv_send_ek_chunk_atom_ok block TailOwn selfPtr sretPtr enc enc' chunk
    extraPre extraPost nextChunkStack hpl hcode hTail hmemcpy hnext

/-- `EkReceivedCt1Sampled::send_ct1_chunk` (`0x210 = 528` B state, `128` B `uc`, `frame = 0x3c0`). -/
theorem ekRecvCt1Sampled_send_ct1_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekRecvCt1SampledSendCt1ChunkAtom pl)
    (hTail : Relocatable 0x80 TailOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrEkRecvCt1SampledSendCt1ChunkSym) ctx
      (sendChunkSingleSpec block 0x80 0x3c0 TailOwn selfPtr sretPtr enc enc' chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_ekRecvCt1Sampled]
  have hVen : ctx ⊢ AtomVeneersLoaded ekRecvCt1SampledSendCt1ChunkAtom pl := by
    refine ctx_atomVeneersLoaded fun r hr _ => ?_
    simp only [ekRecvCt1SampledSendCt1ChunkAtom,
      rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunkAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hpl.ven_ekct1_mc1
    · exact hpl.ven_ekct1_nc
    · exact hpl.ven_ekct1_mc2
    · exact hpl.ven_ekct1_mc3
  refine chunkedSend_single_bridge block 0x80 0x3c0 TailOwn selfPtr sretPtr enc enc' chunk
    extraPre extraPost nextChunkStack (pl.atomAddr ekRecvCt1SampledSendCt1ChunkAtom.id)
    spqrChunkedSend3_l2
    (FrameChunksAbLayout spqrChunkedSend3_hints.frameSize spqrChunkedSend3_hints.chunks)
    hTail hmemcpy hnext ?_ ?_
  · intro envCtx _ _ _ hCalls
    exact spqrChunkedSend3_lowerSoundWith onExit pl ctx envCtx nextChunkStack
      (chunkedSendCalleeStack nextChunkStack) hcode hVen
      (chunkedSend_callees_stack rfl nextChunkStack) (chunkedSend_callees_calls rfl hCalls)
  · intro self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec
    prog_inline; intro ab hAb
    have hmod16 : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_mod16 hAb (by decide) (by decide)
    have h128 : ptsTo (self + 400#64) .full ucBs =
        (ptsTo (self + 400#64) .full (ucBs.take 16) ∗
         ptsTo (self + 416#64) .full ((ucBs.drop 16).take 16) ∗
         ptsTo (self + 432#64) .full ((ucBs.drop 32).take 16) ∗
         ptsTo (self + 448#64) .full ((ucBs.drop 48).take 16) ∗
         ptsTo (self + 464#64) .full ((ucBs.drop 64).take 16) ∗
         ptsTo (self + 480#64) .full ((ucBs.drop 80).take 16) ∗
         ptsTo (self + 496#64) .full ((ucBs.drop 96).take 16) ∗
         ptsTo (self + 512#64) .full (ucBs.drop 112)) := by
      rw [ptsTo_128_chunks (self + 400#64) huc_len]; simp only [BitVec.add_assoc]; rfl
    rw [h128]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := len_chunks_128 huc_len
    have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChunkedSend3_l2.allocas ab =
        (⌜(ab 0).toNat + 928 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 928 ∗ emp) := rfl
    conv_lhs => rw [halloca]
    refine entails_pure_right fun hab_bnd => ?_
    prog_alloca_split (ab 0) into [400, 400, 16, 16, 16, 16, 16, 16, 16, 16]
    prog_enter; prog_steps 20; prog_steps 20
    simp only [List.drop_zero, List.take_take, Nat.min_self, ProofLib.V4.MemW.bytes,
      List.take_of_length_le (Nat.le_of_eq h7)]
    rw [Val.encodeLE_decodeLE .w128 h0, Val.encodeLE_decodeLE .w128 h1,
        Val.encodeLE_decodeLE .w128 h2, Val.encodeLE_decodeLE .w128 h3,
        Val.encodeLE_decodeLE .w128 h4, Val.encodeLE_decodeLE .w128 h5,
        Val.encodeLE_decodeLE .w128 h6, Val.encodeLE_decodeLE .w128 h7, ← h128]
    obtain ⟨hab_out_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 400) (sz := 528) (by decide) (by decide) (by decide)
    let F_uc : SepProp :=
      ptsTo (ab 0 + 912#64) .full (ucBs.drop 112) ∗ ptsTo (ab 0 + 896#64) .full ((ucBs.drop 96).take 16) ∗
      ptsTo (ab 0 + 880#64) .full ((ucBs.drop 80).take 16) ∗ ptsTo (ab 0 + 864#64) .full ((ucBs.drop 64).take 16) ∗
      ptsTo (ab 0 + 848#64) .full ((ucBs.drop 48).take 16) ∗ ptsTo (ab 0 + 832#64) .full ((ucBs.drop 32).take 16) ∗
      ptsTo (ab 0 + 816#64) .full ((ucBs.drop 16).take 16) ∗ ptsTo (ab 0 + 800#64) .full (ucBs.take 16)
    refine step_memcpy encBs (ab 0) self 400 (Or.inl ⟨rfl, rfl, encBs, rfl⟩) henc_len
      (by omega) (by omega)
      (F := F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ Henc ∗
        ptsToUninit sret 562 ∗ extraPre ∗ ptsToUninit (ab 0 + 400#64) 400)
      (by dsimp only [F_uc]; sep_perm) (hCont := fun _ => ?_)
    prog_steps
    rw [ptsToUninit_split2 sret 528 34 (by decide)]
    obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
      sret_chk_props (stateSz := 528) hsret_al hsret_bnd (by decide) (by decide)
    refine step_next_chunk (fun p e => PolyEncoderOwn block p .full e) (ab 0) (sret + 528#64)
      enc enc' chunk extraPre extraPost
      (Or.inr ⟨rfl, rfl, ab 0, sret + 528#64, by omega, by omega, hchk_nz, hchk_bnd, hchk_al, rfl⟩)
      (F := ptsTo self .full encBs ∗ F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 528 ∗ ptsToUninit (ab 0 + 400#64) 400)
      (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (henc_rec (ab 0) (by omega))))
      (hCont := ?_)
    refine reloc_elim (relocatable_polyEncoderOwn block enc') (by omega)
      fun encBs' Henc' henc'_len henc'_rec => ?_
    prog_steps
    refine step_memcpy encBs' (ab 0 + 400#64) (ab 0) 400 (Or.inl ⟨rfl, rfl, encBs', rfl⟩)
      henc'_len (by omega) (by omega)
      (F := Henc' ∗ ChunkOwn (sret + 528#64) .full chunk ∗ extraPost ∗ ptsTo self .full encBs ∗
        F_uc ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ ptsToUninit sret 528)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    have huc_stack : F_uc ⊢ ptsTo (ab 0 + 800#64) .full ucBs := by
      have h := (ptsTo_128_chunks (ab 0 + 800#64) huc_len).symm
      simp only [BitVec.add_assoc] at h
      exact Entails.trans (by dsimp only [F_uc]; sep_perm) (Entails.of_eq h)
    have hout_stack := ptsTo_merge_pair (ab 0 + 400#64) henc'_len (bs2 := ucBs) (by omega)
    simp only [BitVec.add_assoc] at hout_stack
    refine step_memcpy (encBs' ++ ucBs) sret (ab 0 + 400#64) 528
      (Or.inl ⟨rfl, rfl, encBs' ++ ucBs, rfl⟩) (by simp [henc'_len, huc_len]) (by omega) hab_out_bnd
      (F := ptsTo (ab 0) .full encBs' ∗ Henc' ∗ ChunkOwn (sret + 528#64) .full chunk ∗ extraPost ∗
        ptsTo self .full encBs ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc)
      (Entails.trans (by sep_perm) (sepConj_mono_right (ptsToUninit sret 528)
        (Entails.trans (AtomSep.sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _ huc_stack) (Entails.of_eq hout_stack))) (by sep_perm))))
      (hCont := fun _ => ?_)
    prog_steps; rw [halloca]
    exact finish_single_0_post (tailSz := 128) hab_bnd henc_len henc'_len huc_len (by decide)
      (henc'_rec sret (by omega))
      (huc_rec (sret + 400#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)))

/-- `HeaderSent::send_ek_chunk` (`0x370 = 880` B state, `80` B `uc` + `400` B `PolyDecoder`,
`frame = 0x530 = 1328` B). -/
theorem headerSent_send_ek_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded headerSentSendEkChunkAtom pl)
    (hUc : Relocatable 0x50 UcOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrHeaderSentSendEkChunkSym) ctx
      (sendChunkBraidSpec block 0x50 0x530 UcOwn selfPtr sretPtr enc enc' dec chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_headerSent]
  have hVen : ctx ⊢ AtomVeneersLoaded headerSentSendEkChunkAtom pl := by
    refine ctx_atomVeneersLoaded fun r hr _ => ?_
    simp only [headerSentSendEkChunkAtom,
      rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunkAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_hs_mc1
    · exact hpl.ven_hs_mc2
    · exact hpl.ven_hs_nc
    · exact hpl.ven_hs_mc3
    · exact hpl.ven_hs_mc4
  refine chunkedSend_braid_bridge block (fun p e => PolyEncoderOwn block p .full e) 0x50 0x530
    UcOwn selfPtr sretPtr enc enc' dec chunk extraPre extraPost nextChunkStack
    (pl.atomAddr headerSentSendEkChunkAtom.id) spqrChunkedSend2_l2
    (FrameChunksAbLayout spqrChunkedSend2_hints.frameSize spqrChunkedSend2_hints.chunks)
    (relocatable_polyEncoderOwn block) hUc hmemcpy hnext ?_ ?_
  · intro envCtx _ _ _ hCalls
    exact spqrChunkedSend2_lowerSoundWith onExit pl ctx envCtx nextChunkStack
      (chunkedSendCalleeStack nextChunkStack) hcode hVen
      (chunkedSend_callees_stack rfl nextChunkStack) (chunkedSend_callees_calls rfl hCalls)
  · intro self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec decBs Hdec hdec_len hdec_rec
    prog_inline; intro ab hAb
    have hmod16 : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_mod16 hAb (by decide) (by decide)
    have h80 : ptsTo (self + 400#64) .full ucBs =
        (ptsTo (self + 400#64) .full (ucBs.take 16) ∗
         ptsTo (self + 416#64) .full ((ucBs.drop 16).take 16) ∗
         ptsTo (self + 432#64) .full ((ucBs.drop 32).take 16) ∗
         ptsTo (self + 448#64) .full ((ucBs.drop 48).take 16) ∗
         ptsTo (self + 464#64) .full (ucBs.drop 64)) := by
      rw [ptsTo_80_chunks (self + 400#64) huc_len]; simp only [BitVec.add_assoc]; rfl
    rw [h80]
    obtain ⟨h0, h1, h2, h3, h4⟩ := len_chunks_80 huc_len
    have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChunkedSend2_l2.allocas ab =
        (⌜(ab 0).toNat + 1280 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1280 ∗ emp) := rfl
    conv_lhs => rw [halloca]
    refine entails_pure_right fun hab_bnd => ?_
    prog_alloca_split (ab 0) into [8, 392, 400, 16, 16, 16, 16, 16, 400]
    prog_enter; prog_steps 20; prog_steps 20
    simp only [List.drop_zero, List.take_take, Nat.min_self, ProofLib.V4.MemW.bytes,
      List.take_of_length_le (Nat.le_of_eq h4)]
    rw [Val.encodeLE_decodeLE .w128 h0, Val.encodeLE_decodeLE .w128 h1,
        Val.encodeLE_decodeLE .w128 h2, Val.encodeLE_decodeLE .w128 h3,
        Val.encodeLE_decodeLE .w128 h4, ← h80]
    obtain ⟨hab_out_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 400) (sz := 880) (by decide) (by decide) (by decide)
    obtain ⟨hab_dec_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 880) (sz := 400) (by decide) (by decide) (by decide)
    have hself_dec_bnd := add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hself_bnd
    let F_uc : SepProp :=
      ptsTo (ab 0 + 864#64) .full (ucBs.drop 64) ∗ ptsTo (ab 0 + 848#64) .full ((ucBs.drop 48).take 16) ∗
      ptsTo (ab 0 + 832#64) .full ((ucBs.drop 32).take 16) ∗ ptsTo (ab 0 + 816#64) .full ((ucBs.drop 16).take 16) ∗
      ptsTo (ab 0 + 800#64) .full (ucBs.take 16)
    have hzero_merge : (ptsTo (ab 0) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsToUninit (ab 0 + 8#64) 392) ⊢ |==> ptsToUninit (ab 0) 400 :=
      bupd_uninit_w64_merge (n := 392) (by decide) (by decide)
    refine step_memcpy_bupd encBs (ab 0) self 400 (Or.inl ⟨rfl, rfl, encBs, rfl⟩) henc_len
      (by omega) (by omega)
      (F := F_uc ∗ ptsTo (self + 480#64) .full decBs ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗
        Huc ∗ Henc ∗ ptsToUninit sret 914 ∗ extraPre ∗
        ptsToUninit (ab 0 + 400#64) 400 ∗ ptsToUninit (ab 0 + 880#64) 400)
      (Entails.trans (by dsimp only [F_uc]; sep_perm)
        (Entails.trans (AtomSep.sepConj_mono_left _ hzero_merge) (bupd_frame_r _ _)))
      (hCont := fun _ => ?_)
    prog_steps
    refine step_memcpy decBs (ab 0 + 880#64) (self + 480#64) 400 (Or.inl ⟨rfl, rfl, decBs, rfl⟩)
      hdec_len hab_dec_bnd hself_dec_bnd
      (F := ptsTo (ab 0) .full encBs ∗ ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗
        ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ Henc ∗
        ptsToUninit sret 914 ∗ extraPre ∗ ptsToUninit (ab 0 + 400#64) 400)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    rw [ptsToUninit_split2 sret 880 34 (by decide)]
    obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
      sret_chk_props (stateSz := 880) hsret_al hsret_bnd (by decide) (by decide)
    refine step_next_chunk (fun p e => PolyEncoderOwn block p .full e) (ab 0) (sret + 880#64)
      enc enc' chunk extraPre extraPost
      (Or.inr ⟨rfl, rfl, ab 0, sret + 880#64, by omega, by omega, hchk_nz, hchk_bnd, hchk_al, rfl⟩)
      (F := ptsTo (ab 0 + 880#64) .full decBs ∗ ptsTo (self + 480#64) .full decBs ∗
        ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 880 ∗ ptsToUninit (ab 0 + 400#64) 400)
      (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (henc_rec (ab 0) (by omega))))
      (hCont := ?_)
    refine reloc_elim (relocatable_polyEncoderOwn block enc') (by omega)
      fun encBs' Henc' henc'_len henc'_rec => ?_
    prog_steps
    refine step_memcpy encBs' (ab 0 + 400#64) (ab 0) 400 (Or.inl ⟨rfl, rfl, encBs', rfl⟩)
      henc'_len (by omega) (by omega)
      (F := Henc' ∗ ChunkOwn (sret + 880#64) .full chunk ∗ extraPost ∗
        ptsTo (ab 0 + 880#64) .full decBs ∗ ptsTo (self + 480#64) .full decBs ∗
        ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 880)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    have huc_stack : F_uc ⊢ ptsTo (ab 0 + 800#64) .full ucBs := by
      have h := (ptsTo_80_chunks (ab 0 + 800#64) huc_len).symm
      simp only [BitVec.add_assoc] at h
      exact Entails.trans (by dsimp only [F_uc]; sep_perm) (Entails.of_eq h)
    have htail_stack := ptsTo_merge_pair (ab 0 + 800#64) huc_len (bs2 := decBs) (by omega)
    simp only [BitVec.add_assoc] at htail_stack
    have hout_stack := ptsTo_merge_pair (ab 0 + 400#64) henc'_len (bs2 := ucBs ++ decBs)
      (by simp [henc'_len, huc_len, hdec_len])
    simp only [BitVec.add_assoc] at hout_stack
    refine step_memcpy (encBs' ++ (ucBs ++ decBs)) sret (ab 0 + 400#64) 880
      (Or.inl ⟨rfl, rfl, encBs' ++ (ucBs ++ decBs), rfl⟩)
      (by simp [henc'_len, huc_len, hdec_len]) (by omega) hab_out_bnd
      (F := ptsTo (ab 0) .full encBs' ∗ Henc' ∗ ChunkOwn (sret + 880#64) .full chunk ∗ extraPost ∗
        ptsTo (self + 480#64) .full decBs ∗ ptsTo self .full encBs ∗ Hdec ∗
        ptsTo (self + 400#64) .full ucBs ∗ Huc)
      (Entails.trans (by sep_perm) (sepConj_mono_right (ptsToUninit sret 880)
        (Entails.trans (AtomSep.sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _
            (Entails.trans (AtomSep.sepConj_mono_left _ huc_stack) (Entails.of_eq htail_stack)))
            (Entails.of_eq hout_stack))) (by sep_perm))))
      (hCont := fun _ => ?_)
    prog_steps; rw [halloca]
    exact finish_braid_0_post (EncOwn := fun p e => PolyEncoderOwn block p .full e) (ucSz := 80)
      hab_bnd henc_len henc'_len huc_len hdec_len (by decide) (henc'_rec sret (by omega))
      (huc_rec (sret + 400#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x50) (by omega)))
      (hdec_rec (sret + 480#64) (add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) (by omega)))

/-- Generic encoder-ownership `Ct1Sampled::send_ct1_chunk` contract (`0x3a0 = 928` B state). -/
theorem ct1Sampled_send_ct1_chunk_sym_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct1SampledSendCt1ChunkAtom pl)
    (hEnc : ∀ e, Relocatable 0x190 (fun p => EncOwn p e))
    (hUc : Relocatable 0x80 UcOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpecOf EncOwn encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
      (sendChunkBraidSpecOf block EncOwn 0x80 0x560 UcOwn selfPtr sretPtr enc enc' dec chunk
        extraPre extraPost nextChunkStack) := by
  rw [hpl.sym_ct1Sampled]
  have hVen : ctx ⊢ AtomVeneersLoaded ct1SampledSendCt1ChunkAtom pl := by
    refine ctx_atomVeneersLoaded fun r hr _ => ?_
    simp only [ct1SampledSendCt1ChunkAtom,
      rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunkAtom,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpl.ven_ct1s_mc1
    · exact hpl.ven_ct1s_mc2
    · exact hpl.ven_ct1s_nc
    · exact hpl.ven_ct1s_mc3
    · exact hpl.ven_ct1s_mc4
  refine chunkedSend_braid_bridge block EncOwn 0x80 0x560
    UcOwn selfPtr sretPtr enc enc' dec chunk extraPre extraPost nextChunkStack
    (pl.atomAddr ct1SampledSendCt1ChunkAtom.id) spqrChunkedSend1_l2
    (FrameChunksAbLayout spqrChunkedSend1_hints.frameSize spqrChunkedSend1_hints.chunks)
    hEnc hUc hmemcpy hnext ?_ ?_
  · intro envCtx _ _ _ hCalls
    exact spqrChunkedSend1_lowerSoundWith onExit pl ctx envCtx nextChunkStack
      (chunkedSendCalleeStack nextChunkStack) hcode hVen
      (chunkedSend_callees_stack rfl nextChunkStack) (chunkedSend_callees_calls rfl hCalls)
  · intro self sret hself_bnd hsret_al hsret_bnd encBs Henc henc_len henc_rec
      ucBs Huc huc_len huc_rec decBs Hdec hdec_len hdec_rec
    prog_inline; intro ab hAb
    have hmod16 : (ab 0).toNat % 16 = 0 := frameChunksAbLayout_mod16 hAb (by decide) (by decide)
    have h128 : ptsTo (self + 400#64) .full ucBs =
        (ptsTo (self + 400#64) .full (ucBs.take 16) ∗
         ptsTo (self + 416#64) .full ((ucBs.drop 16).take 16) ∗
         ptsTo (self + 432#64) .full ((ucBs.drop 32).take 16) ∗
         ptsTo (self + 448#64) .full ((ucBs.drop 48).take 16) ∗
         ptsTo (self + 464#64) .full ((ucBs.drop 64).take 16) ∗
         ptsTo (self + 480#64) .full ((ucBs.drop 80).take 16) ∗
         ptsTo (self + 496#64) .full ((ucBs.drop 96).take 16) ∗
         ptsTo (self + 512#64) .full (ucBs.drop 112)) := by
      rw [ptsTo_128_chunks (self + 400#64) huc_len]; simp only [BitVec.add_assoc]; rfl
    rw [h128]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := len_chunks_128 huc_len
    have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrChunkedSend1_l2.allocas ab =
        (⌜(ab 0).toNat + 1328 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1328 ∗ emp) := rfl
    conv_lhs => rw [halloca]
    refine entails_pure_right fun hab_bnd => ?_
    prog_alloca_split (ab 0) into [8, 392, 400, 16, 16, 16, 16, 16, 16, 16, 16, 400]
    prog_enter; prog_steps 20; prog_steps 20
    simp only [List.drop_zero, List.take_take, Nat.min_self, ProofLib.V4.MemW.bytes,
      List.take_of_length_le (Nat.le_of_eq h7)]
    rw [Val.encodeLE_decodeLE .w128 h0, Val.encodeLE_decodeLE .w128 h1,
        Val.encodeLE_decodeLE .w128 h2, Val.encodeLE_decodeLE .w128 h3,
        Val.encodeLE_decodeLE .w128 h4, Val.encodeLE_decodeLE .w128 h5,
        Val.encodeLE_decodeLE .w128 h6, Val.encodeLE_decodeLE .w128 h7, ← h128]
    obtain ⟨hab_out_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 400) (sz := 928) (by decide) (by decide) (by decide)
    obtain ⟨hab_dec_bnd, _⟩ :=
      ab_add_bnd_al8 hmod16 hab_bnd (off := 928) (sz := 400) (by decide) (by decide) (by decide)
    have hself_dec_bnd := add_ofNat_bound (n1 := 0x210) (n2 := 0x190) hself_bnd
    let F_uc : SepProp :=
      ptsTo (ab 0 + 912#64) .full (ucBs.drop 112) ∗ ptsTo (ab 0 + 896#64) .full ((ucBs.drop 96).take 16) ∗
      ptsTo (ab 0 + 880#64) .full ((ucBs.drop 80).take 16) ∗ ptsTo (ab 0 + 864#64) .full ((ucBs.drop 64).take 16) ∗
      ptsTo (ab 0 + 848#64) .full ((ucBs.drop 48).take 16) ∗ ptsTo (ab 0 + 832#64) .full ((ucBs.drop 32).take 16) ∗
      ptsTo (ab 0 + 816#64) .full ((ucBs.drop 16).take 16) ∗ ptsTo (ab 0 + 800#64) .full (ucBs.take 16)
    have hzero_merge : (ptsTo (ab 0) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsToUninit (ab 0 + 8#64) 392) ⊢ |==> ptsToUninit (ab 0) 400 :=
      bupd_uninit_w64_merge (n := 392) (by decide) (by decide)
    refine step_memcpy_bupd encBs (ab 0) self 400 (Or.inl ⟨rfl, rfl, encBs, rfl⟩) henc_len
      (by omega) (by omega)
      (F := F_uc ∗ ptsTo (self + 528#64) .full decBs ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗
        Huc ∗ Henc ∗ ptsToUninit sret 962 ∗ extraPre ∗
        ptsToUninit (ab 0 + 400#64) 400 ∗ ptsToUninit (ab 0 + 928#64) 400)
      (Entails.trans (by dsimp only [F_uc]; sep_perm)
        (Entails.trans (AtomSep.sepConj_mono_left _ hzero_merge) (bupd_frame_r _ _)))
      (hCont := fun _ => ?_)
    prog_steps
    refine step_memcpy decBs (ab 0 + 928#64) (self + 528#64) 400 (Or.inl ⟨rfl, rfl, decBs, rfl⟩)
      hdec_len hab_dec_bnd hself_dec_bnd
      (F := ptsTo (ab 0) .full encBs ∗ ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗
        ptsTo (self + 400#64) .full ucBs ∗ Huc ∗ Henc ∗
        ptsToUninit sret 962 ∗ extraPre ∗ ptsToUninit (ab 0 + 400#64) 400)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    rw [ptsToUninit_split2 sret 928 34 (by decide)]
    obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
      sret_chk_props (stateSz := 928) hsret_al hsret_bnd (by decide) (by decide)
    refine step_next_chunk EncOwn (ab 0) (sret + 928#64) enc enc' chunk extraPre extraPost
      (Or.inr ⟨rfl, rfl, ab 0, sret + 928#64, by omega, by omega, hchk_nz, hchk_bnd, hchk_al, rfl⟩)
      (F := ptsTo (ab 0 + 928#64) .full decBs ∗ ptsTo (self + 528#64) .full decBs ∗
        ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 928 ∗ ptsToUninit (ab 0 + 400#64) 400)
      (Entails.trans (by sep_perm) (AtomSep.sepConj_mono_left _ (henc_rec (ab 0) (by omega))))
      (hCont := ?_)
    refine reloc_elim (Own := fun p => EncOwn p enc') (hEnc enc') (by omega)
      fun encBs' Henc' henc'_len henc'_rec => ?_
    prog_steps
    refine step_memcpy encBs' (ab 0 + 400#64) (ab 0) 400 (Or.inl ⟨rfl, rfl, encBs', rfl⟩)
      henc'_len (by omega) (by omega)
      (F := Henc' ∗ ChunkOwn (sret + 928#64) .full chunk ∗ extraPost ∗
        ptsTo (ab 0 + 928#64) .full decBs ∗ ptsTo (self + 528#64) .full decBs ∗
        ptsTo self .full encBs ∗ F_uc ∗ Hdec ∗ ptsTo (self + 400#64) .full ucBs ∗ Huc ∗
        ptsToUninit sret 928)
      (by sep_perm) (hCont := fun _ => ?_)
    prog_steps
    have huc_stack : F_uc ⊢ ptsTo (ab 0 + 800#64) .full ucBs := by
      have h := (ptsTo_128_chunks (ab 0 + 800#64) huc_len).symm
      simp only [BitVec.add_assoc] at h
      exact Entails.trans (by dsimp only [F_uc]; sep_perm) (Entails.of_eq h)
    have htail_stack := ptsTo_merge_pair (ab 0 + 800#64) huc_len (bs2 := decBs) (by omega)
    simp only [BitVec.add_assoc] at htail_stack
    have hout_stack := ptsTo_merge_pair (ab 0 + 400#64) henc'_len (bs2 := ucBs ++ decBs)
      (by simp [henc'_len, huc_len, hdec_len])
    simp only [BitVec.add_assoc] at hout_stack
    refine step_memcpy (encBs' ++ (ucBs ++ decBs)) sret (ab 0 + 400#64) 928
      (Or.inl ⟨rfl, rfl, encBs' ++ (ucBs ++ decBs), rfl⟩)
      (by simp [henc'_len, huc_len, hdec_len]) (by omega) hab_out_bnd
      (F := ptsTo (ab 0) .full encBs' ∗ Henc' ∗ ChunkOwn (sret + 928#64) .full chunk ∗ extraPost ∗
        ptsTo (self + 528#64) .full decBs ∗ ptsTo self .full encBs ∗ Hdec ∗
        ptsTo (self + 400#64) .full ucBs ∗ Huc)
      (Entails.trans (by sep_perm) (sepConj_mono_right (ptsToUninit sret 928)
        (Entails.trans (AtomSep.sepConj_mono_left _
          (Entails.trans (sepConj_mono_right _
            (Entails.trans (AtomSep.sepConj_mono_left _ huc_stack) (Entails.of_eq htail_stack)))
            (Entails.of_eq hout_stack))) (by sep_perm))))
      (hCont := fun _ => ?_)
    prog_steps; rw [halloca]
    exact finish_braid_0_post (ucSz := 128) hab_bnd henc_len henc'_len huc_len hdec_len (by decide)
      (henc'_rec sret (by omega))
      (huc_rec (sret + 400#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)))
      (hdec_rec (sret + 528#64) (add_ofNat_bound (n1 := 0x210) (n2 := 0x190) (by omega)))

/-- `Ct1Sampled::send_ct1_chunk` (`0x3a0 = 928` B state, `128` B `uc` + `400` B `PolyDecoder`). -/
theorem ct1Sampled_send_ct1_chunk_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat)
    (hpl : SpqrChunkedSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ct1SampledSendCt1ChunkAtom pl)
    (hUc : Relocatable 0x80 UcOwn)
    (hmemcpy : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs))
    (hnext : ∀ (encPtr chunkPtr : BitVec 64),
      encPtr.toNat + 0x190 ≤ 2 ^ 64 → encPtr.toNat % 8 = 0 →
      chunkPtr ≠ 0#64 → chunkPtr.toNat + 0x22 ≤ 2 ^ 64 → chunkPtr.toNat % 2 = 0 →
      AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
        (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
          extraPre extraPost nextChunkStack)) :
    AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
      (sendChunkBraidSpec block 0x80 0x560 UcOwn selfPtr sretPtr enc enc' dec chunk
        extraPre extraPost nextChunkStack) :=
  ct1Sampled_send_ct1_chunk_sym_gen_ok block (fun p e => PolyEncoderOwn block p .full e) UcOwn
    selfPtr sretPtr enc enc' dec chunk extraPre extraPost nextChunkStack
    hpl hcode (relocatable_polyEncoderOwn block) hUc hmemcpy hnext

end LibsignalBinary.Proofs.Spqr.ChunkedSend
