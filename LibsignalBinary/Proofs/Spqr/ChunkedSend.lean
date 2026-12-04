/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Chunked Send Transitions (`LibsignalBinary.Proofs.Spqr.ChunkedSend`)

Verifies all 6 exported chunked braid `send_*_chunk` functions in `SpqrAtoms`
([LibsignalBinary](../../../README.md)):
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
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp
  ptsTo_append sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_mono bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrCt2SampledSendCt2ChunkSym
  spqrKeysSampledSendHdrChunkSym
  spqrCt1RecvSendEkChunkSym
  spqrEkRecvCt1SampledSendCt1ChunkSym
  spqrHeaderSentSendEkChunkSym
  spqrCt1SampledSendCt1ChunkSym
  spqrPolyEncoderNextChunkSym
  extMemcpySym
  PolyEncoderOwn PolyDecoderOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  ptsToUninit_split2 reaches_reloc_4th reaches_reloc_5th
  ptsTo_56_split ptsTo_80_split ptsTo_104_split ptsTo_128_split
  ptsTo_56_split_add ptsTo_80_split_add ptsTo_104_split_add ptsTo_128_split_add
)
open LibsignalBinary.Generated.Spqr (
  rNvMs3_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct2Sampled14send_ct2_chunkAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_11Ct1Received13send_ek_chunkAtom
  rNvMs1_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_20EkReceivedCt1Sampled14send_ct1_chunkAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ekNtB5_10HeaderSent13send_ek_chunkAtom
  rNvMs0_NtNtNtCs9vWyNfiRYgx_4spqr2v17chunked7send_ctNtB5_10Ct1Sampled14send_ct1_chunkAtom
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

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

@[simp]
theorem polyEncoderNextChunkPtrSpecOf_frameX16 (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) :
    (polyEncoderNextChunkPtrSpecOf EncOwn encPtr chunkPtr enc enc' chunk
      extraPre extraPost nextChunkStack).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyEncoderNextChunkPtrSpecOf_frameX30 (EncOwn : BitVec 64 → PolyEncoder → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) :
    (polyEncoderNextChunkPtrSpecOf EncOwn encPtr chunkPtr enc enc' chunk
      extraPre extraPost nextChunkStack).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

@[simp]
theorem polyEncoderNextChunkPtrSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) :
    (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
      extraPre extraPost nextChunkStack).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem polyEncoderNextChunkPtrSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) :
    (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk
      extraPre extraPost nextChunkStack).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

/-! ## 3. Shared Stack, NEON Slice, & Return-Pointer Helpers -/

private theorem movw_400 : BitVec.zeroExtend 64 (BitVec.truncate 32 400#64) = 400#64 := rfl
private theorem movw_456 : BitVec.zeroExtend 64 (BitVec.truncate 32 456#64) = 456#64 := rfl
private theorem movw_504 : BitVec.zeroExtend 64 (BitVec.truncate 32 504#64) = 504#64 := rfl
private theorem movw_528 : BitVec.zeroExtend 64 (BitVec.truncate 32 528#64) = 528#64 := rfl
private theorem movw_880 : BitVec.zeroExtend 64 (BitVec.truncate 32 880#64) = 880#64 := rfl
private theorem movw_928 : BitVec.zeroExtend 64 (BitVec.truncate 32 928#64) = 928#64 := rfl

@[local simp] private theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    Carbon.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  simp [Carbon.Pure.readSlice]

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre ?_ (Reaches.pure_left hk)
  sep_perm

private theorem reaches_forget_3rd {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B rest : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (len : Nat)
    {post : BitVec 64 → SepProp}
    (hlen : bs.length = len)
    (hk : Reaches onExit pc (A ∗ B ∗ ptsToUninit addr len ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ ptsTo addr .full bs ∗ rest) post := by
  subst hlen
  refine Reaches.bupd_left (Q := A ∗ B ∗ ptsToUninit addr bs.length ∗ rest) ?_ hk
  exact Entails.trans
    (sepConj_mono_right A (sepConj_mono_right B
      (Entails.trans (Carbon.sepConj_mono_left rest (Carbon.ptsTo_uninit_of_full addr bs))
        (bupd_frame_r _ rest))))
    (Entails.trans (sepConj_mono_right A (bupd_frame_l B _)) (bupd_frame_l A _))

private theorem sp_sub_toNat {sp : BitVec 64} {frame : Nat}
    (hframe : frame ≤ sp.toNat) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
  have hmod : (BitVec.ofNat 64 frame).toNat = frame := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmod]; exact hframe), hmod]

private theorem sp_sub_add_bnd_al8 {sp : BitVec 64} {frame off sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : off + sz ≤ frame) (hf8 : frame % 8 = 0) (ho8 : off % 8 = 0) (h64 : frame < 2 ^ 64) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub := sp_sub_toNat hframe h64
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, hoff, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega⟩

private theorem sp_sub_bnd_al8 {sp : BitVec 64} {frame sz : Nat}
    (hsp16 : sp.toNat % 16 = 0) (hframe : frame ≤ sp.toNat)
    (hhi : sz ≤ frame) (hf8 : frame % 8 = 0) (h64 : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame).toNat + sz ≤ 2 ^ 64 ∧
      (sp - BitVec.ofNat 64 frame).toNat % 8 = 0 := by
  have hlt := sp.isLt
  have hsub := sp_sub_toNat hframe h64
  exact ⟨by omega, by omega⟩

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

private theorem memcpy_pure (bs : List (BitVec 8)) (dst src szBv : BitVec 64) (sz : Nat)
    (hsz : szBv.toNat = sz) (hlen : bs.length = sz)
    (hdst : dst.toNat + sz ≤ 2 ^ 64) (hsrc : src.toNat + sz ≤ 2 ^ 64) :
    bs.length = szBv.toNat ∧ dst.toNat + szBv.toNat ≤ 2 ^ 64 ∧ src.toNat + szBv.toNat ≤ 2 ^ 64 := by
  rw [hsz]; exact ⟨hlen, hdst, hsrc⟩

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
  have hven1 := hpl.ven_ct2_mc1; have hven2 := hpl.ven_ct2_nc
  have hven3 := hpl.ven_ct2_mc2; have hven4 := hpl.ven_ct2_mc3
  rw [hpl.sym_ct2Sampled]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendChunkSingleSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  refine reaches_reloc_4th (relocatable_polyEncoderOwn block enc) (by omega)
    fun encBs Henc henc_len henc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x380 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗ Henc ∗
      (TailOwn (rb.x0 + 0x190#64) ∗ ptsToUninit rb.x8 (0x1c8 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x380 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      TailOwn (rb.x0 + 0x190#64) ∗ (Henc ∗ ptsToUninit rb.x8 (0x1c8 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x38) hTail (add_ofNat_bound (n1 := 0x190) (n2 := 0x38) hself_bnd)
    fun ucBs Huc huc_len huc_rec => ?_
  rw [ptsTo_56_split (rb.x0 + 0x190#64) huc_len]; sym_stack_alloc 0x380; sym_steps
  have hsp_eq : rb.sp - 32#64 - 864#64 = rb.sp - 0x380#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq, movw_400]
  rw [Carbon.ptsToUninit_split_three (base := rb.sp - 0x380#64) (totalLen := 808)
        (off := 8) (width := 400) (by decide) (by decide)]
  obtain ⟨hsp_enc_bnd, hsp_enc_al⟩ := sp_sub_add_bnd_al8 (frame := 0x380) (off := 8) (sz := 0x190)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_out_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x380) (off := 0x198) (sz := 0x1c8)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hpure_mc1 := memcpy_pure encBs ((rb.sp - 0x380#64) + 8#64) rb.x0 400#64 400
    rfl henc_len hsp_enc_bnd (by omega)
  have hmc1 := hmemcpy encBs; sym_call hmc1
  rw [ptsToUninit_split2 rb.x8 0x1c8 0x22 (by decide)]; sym_steps
  obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
    sret_chk_props (stateSz := 0x1c8) hsret_al hsret_bnd (by decide) (by decide)
  have hnc := hnext ((rb.sp - 0x380#64) + 8#64) (rb.x8 + 0x1c8#64)
    hsp_enc_bnd hsp_enc_al hchk_nz hchk_bnd hchk_al
  sep_rw [henc_rec ((rb.sp - 0x380#64) + 8#64) hsp_enc_bnd]
  sym_call hnc
  refine reaches_reloc_4th (sz := 0x190) (relocatable_polyEncoderOwn block enc') hsp_enc_bnd
    fun encBs' Henc' henc'_len henc'_rec => ?_
  sym_steps; simp only [movw_400]
  have hpure_mc2 := memcpy_pure encBs' ((rb.sp - 0x380#64) + 408#64) ((rb.sp - 0x380#64) + 8#64)
    400#64 400 rfl henc'_len (by omega) hsp_enc_bnd
  have hmc2 := hmemcpy encBs'; sym_call hmc2
  sym_steps; simp only [movw_456, BitVec.add_assoc]
  have huc_merge := (ptsTo_56_split_add (rb.sp - 0x380#64) 0x328#64 huc_len).symm
  have hout_merge : ptsTo ((rb.sp - 0x380#64) + 0x198#64) .full (encBs' ++ ucBs) =
      (ptsTo ((rb.sp - 0x380#64) + 0x198#64) .full encBs' ∗
       ptsTo ((rb.sp - 0x380#64) + 0x328#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc'_len]; simp only [BitVec.add_assoc]; rfl
  sep_rw [huc_merge, ← hout_merge]
  have hpure_mc3 := memcpy_pure (encBs' ++ ucBs) rb.x8 ((rb.sp - 0x380#64) + 0x198#64) 456#64 456
    rfl (by simp [henc'_len, huc_len]) (by omega) hsp_out_bnd
  have hmc3 := hmemcpy (encBs' ++ ucBs); sym_call hmc3
  rw [ptsTo_append (addr := rb.x8) (bs1 := encBs') (bs2 := ucBs) (by omega), henc'_len, hout_merge]
  have hself_uc_merge := (ptsTo_56_split_add rb.x0 0x190#64 huc_len).symm
  have hself_merge : ptsTo rb.x0 .full (encBs ++ ucBs) =
      (ptsTo rb.x0 .full encBs ∗ ptsTo (rb.x0 + 0x190#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc_len]
  have hlen_self : (encBs ++ ucBs).length = 0x1c8 := by simp [henc_len, huc_len]
  sym_steps; sym_stack_free
  sep_rw [hself_uc_merge, ← hself_merge, henc'_rec rb.x8 (by omega),
    huc_rec (rb.x8 + 0x190#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x38) (by omega))]
  sym_ret

/-- Shared atom proof for `ct1RecvSendEkChunkAtom` (`0x1f8 = 504` B state, `104` B `uc`,
`frame = 0x3b0 = 944` B), backing `KeysSampled::send_hdr_chunk` and `Ct1Received::send_ek_chunk`. -/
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
  have hven1 := hpl.ven_ct1r_mc1; have hven2 := hpl.ven_ct1r_nc
  have hven3 := hpl.ven_ct1r_mc2; have hven4 := hpl.ven_ct1r_mc3
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendChunkSingleSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  refine reaches_reloc_4th (relocatable_polyEncoderOwn block enc) (by omega)
    fun encBs Henc henc_len henc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x3b0 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗ Henc ∗
      (TailOwn (rb.x0 + 0x190#64) ∗ ptsToUninit rb.x8 (0x1f8 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x3b0 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      TailOwn (rb.x0 + 0x190#64) ∗ (Henc ∗ ptsToUninit rb.x8 (0x1f8 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x68) hTail (add_ofNat_bound (n1 := 0x190) (n2 := 0x68) hself_bnd)
    fun ucBs Huc huc_len huc_rec => ?_
  rw [ptsTo_104_split (rb.x0 + 0x190#64) huc_len]; sym_stack_alloc 0x3b0; sym_steps
  have hsp_eq : rb.sp - 32#64 - 912#64 = rb.sp - 0x3b0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq, movw_400, Nat.reduceAdd, readSlice_leBytes128_pair,
    Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen,
    Carbon.word128OfBytesLE_leBytes128]
  rw [Carbon.ptsToUninit_split_three (base := rb.sp - 0x3b0#64) (totalLen := 808)
        (off := 8) (width := 400) (by decide) (by decide)]
  obtain ⟨hsp_enc_bnd, hsp_enc_al⟩ := sp_sub_add_bnd_al8 (frame := 0x3b0) (off := 8) (sz := 0x190)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_out_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x3b0) (off := 0x198) (sz := 0x1f8)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hpure_mc1 := memcpy_pure encBs ((rb.sp - 0x3b0#64) + 8#64) rb.x0 400#64 400
    rfl henc_len hsp_enc_bnd (by omega)
  have hmc1 := hmemcpy encBs; sym_call hmc1
  rw [ptsToUninit_split2 rb.x8 0x1f8 0x22 (by decide)]; sym_steps
  obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
    sret_chk_props (stateSz := 0x1f8) hsret_al hsret_bnd (by decide) (by decide)
  have hnc := hnext ((rb.sp - 0x3b0#64) + 8#64) (rb.x8 + 0x1f8#64)
    hsp_enc_bnd hsp_enc_al hchk_nz hchk_bnd hchk_al
  sep_rw [henc_rec ((rb.sp - 0x3b0#64) + 8#64) hsp_enc_bnd]
  sym_call hnc
  refine reaches_reloc_4th (sz := 0x190) (relocatable_polyEncoderOwn block enc') hsp_enc_bnd
    fun encBs' Henc' henc'_len henc'_rec => ?_
  sym_steps; simp only [movw_400]
  have hpure_mc2 := memcpy_pure encBs' ((rb.sp - 0x3b0#64) + 408#64) ((rb.sp - 0x3b0#64) + 8#64)
    400#64 400 rfl henc'_len (by omega) hsp_enc_bnd
  have hmc2 := hmemcpy encBs'; sym_call hmc2
  sym_steps; simp only [movw_504, BitVec.add_assoc]
  have huc_merge := (ptsTo_104_split_add (rb.sp - 0x3b0#64) 0x328#64 huc_len).symm
  have hout_merge : ptsTo ((rb.sp - 0x3b0#64) + 0x198#64) .full (encBs' ++ ucBs) =
      (ptsTo ((rb.sp - 0x3b0#64) + 0x198#64) .full encBs' ∗
       ptsTo ((rb.sp - 0x3b0#64) + 0x328#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc'_len]; simp only [BitVec.add_assoc]; rfl
  sep_rw [huc_merge, ← hout_merge]
  have hpure_mc3 := memcpy_pure (encBs' ++ ucBs) rb.x8 ((rb.sp - 0x3b0#64) + 0x198#64) 504#64 504
    rfl (by simp [henc'_len, huc_len]) (by omega) hsp_out_bnd
  have hmc3 := hmemcpy (encBs' ++ ucBs); sym_call hmc3
  rw [ptsTo_append (addr := rb.x8) (bs1 := encBs') (bs2 := ucBs) (by omega), henc'_len, hout_merge]
  have hself_uc_merge := (ptsTo_104_split_add rb.x0 0x190#64 huc_len).symm
  have hself_merge : ptsTo rb.x0 .full (encBs ++ ucBs) =
      (ptsTo rb.x0 .full encBs ∗ ptsTo (rb.x0 + 0x190#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc_len]
  have hlen_self : (encBs ++ ucBs).length = 0x1f8 := by simp [henc_len, huc_len]
  sym_steps; sym_stack_free
  sep_rw [hself_uc_merge, ← hself_merge, henc'_rec rb.x8 (by omega),
    huc_rec (rb.x8 + 0x190#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x68) (by omega))]
  sym_ret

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
  have hven1 := hpl.ven_ekct1_mc1; have hven2 := hpl.ven_ekct1_nc
  have hven3 := hpl.ven_ekct1_mc2; have hven4 := hpl.ven_ekct1_mc3
  rw [hpl.sym_ekRecvCt1Sampled]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendChunkSingleSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  refine reaches_reloc_4th (relocatable_polyEncoderOwn block enc) (by omega)
    fun encBs Henc henc_len henc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x3c0 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗ Henc ∗
      (TailOwn (rb.x0 + 0x190#64) ∗ ptsToUninit rb.x8 (0x210 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x3c0 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      TailOwn (rb.x0 + 0x190#64) ∗ (Henc ∗ ptsToUninit rb.x8 (0x210 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x80) hTail (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) hself_bnd)
    fun ucBs Huc huc_len huc_rec => ?_
  rw [ptsTo_128_split (rb.x0 + 0x190#64) huc_len]; sym_stack_alloc 0x3c0; sym_steps
  have hsp_eq : rb.sp - 32#64 - 928#64 = rb.sp - 0x3c0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq, movw_400, readSlice_leBytes128_pair,
    Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen,
    Carbon.word128OfBytesLE_leBytes128]
  rw [ptsToUninit_split2 (rb.sp - 0x3c0#64) 400 400 (by decide)]
  obtain ⟨hsp_enc_bnd, hsp_enc_al⟩ :=
    sp_sub_bnd_al8 (frame := 0x3c0) (sz := 0x190) hsp hsp_bound (by decide) (by decide) (by decide)
  obtain ⟨hsp_out_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x3c0) (off := 0x190) (sz := 0x210)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hpure_mc1 := memcpy_pure encBs (rb.sp - 0x3c0#64) rb.x0 400#64 400
    rfl henc_len hsp_enc_bnd (by omega)
  have hmc1 := hmemcpy encBs; sym_call hmc1
  rw [ptsToUninit_split2 rb.x8 0x210 0x22 (by decide)]; sym_steps
  obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
    sret_chk_props (stateSz := 0x210) hsret_al hsret_bnd (by decide) (by decide)
  have hnc := hnext (rb.sp - 0x3c0#64) (rb.x8 + 0x210#64)
    hsp_enc_bnd hsp_enc_al hchk_nz hchk_bnd hchk_al
  sep_rw [henc_rec (rb.sp - 0x3c0#64) hsp_enc_bnd]
  sym_call hnc
  refine reaches_reloc_4th (sz := 0x190) (relocatable_polyEncoderOwn block enc') hsp_enc_bnd
    fun encBs' Henc' henc'_len henc'_rec => ?_
  sym_steps; simp only [movw_400]
  have hpure_mc2 := memcpy_pure encBs' ((rb.sp - 0x3c0#64) + 400#64) (rb.sp - 0x3c0#64)
    400#64 400 rfl henc'_len (by omega) hsp_enc_bnd
  have hmc2 := hmemcpy encBs'; sym_call hmc2
  sym_steps; simp only [movw_528]
  rw [ptsTo_append (addr := (rb.sp - 0x3c0#64) + 800#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x3c0#64) + 832#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x3c0#64) + 864#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x3c0#64) + 896#64) (by simp)]
  simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc]
  have huc_merge := (ptsTo_128_split_add (rb.sp - 0x3c0#64) 0x320#64 huc_len).symm
  have hout_merge : ptsTo ((rb.sp - 0x3c0#64) + 0x190#64) .full (encBs' ++ ucBs) =
      (ptsTo ((rb.sp - 0x3c0#64) + 0x190#64) .full encBs' ∗
       ptsTo ((rb.sp - 0x3c0#64) + 0x320#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc'_len]; simp only [BitVec.add_assoc]; rfl
  sep_rw [huc_merge, ← hout_merge]
  have hpure_mc3 := memcpy_pure (encBs' ++ ucBs) rb.x8 ((rb.sp - 0x3c0#64) + 0x190#64) 528#64 528
    rfl (by simp [henc'_len, huc_len]) (by omega) hsp_out_bnd
  have hmc3 := hmemcpy (encBs' ++ ucBs); sym_call hmc3
  rw [ptsTo_append (addr := rb.x8) (bs1 := encBs') (bs2 := ucBs) (by omega), henc'_len, hout_merge]
  have hself_uc_merge := (ptsTo_128_split_add rb.x0 0x190#64 huc_len).symm
  have hself_merge : ptsTo rb.x0 .full (encBs ++ ucBs) =
      (ptsTo rb.x0 .full encBs ∗ ptsTo (rb.x0 + 0x190#64) .full ucBs) := by
    rw [ptsTo_append (by omega), henc_len]
  have hlen_self : (encBs ++ ucBs).length = 0x210 := by simp [henc_len, huc_len]
  sym_steps; sym_stack_free
  sep_rw [hself_uc_merge, ← hself_merge, henc'_rec rb.x8 (by omega),
    huc_rec (rb.x8 + 0x190#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega))]
  sym_ret

/-- `HeaderSent::send_ek_chunk` (`0x370 = 880` B state, `80` B `uc` + `400` B `PolyDecoder`). -/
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
  have hven1 := hpl.ven_hs_mc1; have hven2 := hpl.ven_hs_mc2
  have hven3 := hpl.ven_hs_nc;  have hven4 := hpl.ven_hs_mc3; have hven5 := hpl.ven_hs_mc4
  rw [hpl.sym_headerSent]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendChunkBraidSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  refine reaches_reloc_4th (relocatable_polyEncoderOwn block enc) (by omega)
    fun encBs Henc henc_len henc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x530 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗ Henc ∗
      (UcOwn (rb.x0 + 0x190#64) ∗ PolyDecoderOwn block (rb.x0 + 0x1e0#64) .full dec ∗
        ptsToUninit rb.x8 (0x370 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x530 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      UcOwn (rb.x0 + 0x190#64) ∗ (PolyDecoderOwn block (rb.x0 + 0x1e0#64) .full dec ∗
        Henc ∗ ptsToUninit rb.x8 (0x370 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x50) hUc (add_ofNat_bound (n1 := 0x190) (n2 := 0x50) (by omega))
    fun ucBs Huc huc_len huc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x530 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ Huc ∗
      (PolyDecoderOwn block (rb.x0 + 0x1e0#64) .full dec ∗ Henc ∗
        ptsToUninit rb.x8 (0x370 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x530 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      PolyDecoderOwn block (rb.x0 + 0x1e0#64) .full dec ∗
      (ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ Henc ∗ Huc ∗
        ptsToUninit rb.x8 (0x370 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x190) (relocatable_polyDecoderOwn block dec)
    (add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hself_bnd)
    fun decBs Hdec hdec_len hdec_rec => ?_
  rw [ptsTo_80_split (rb.x0 + 0x190#64) huc_len]; sym_stack_alloc 0x530; sym_steps 6
  have hsp_eq : rb.sp - 48#64 - 1280#64 = rb.sp - 0x530#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]
  refine reaches_forget_3rd (rb.sp - 0x530#64) 8 rfl ?_
  sep_rw [Entails.of_eq (ptsToUninit_split2 (rb.sp - 0x530#64) 8 1272 (by decide)).symm]
  sym_steps
  simp only [movw_400, readSlice_leBytes128_pair,
    Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen,
    Carbon.word128OfBytesLE_leBytes128]
  rw [ptsToUninit_split2 (rb.sp - 0x530#64) 400 400 (by decide)]
  obtain ⟨hsp_enc_bnd, hsp_enc_al⟩ :=
    sp_sub_bnd_al8 (frame := 0x530) (sz := 0x190) hsp hsp_bound (by decide) (by decide) (by decide)
  obtain ⟨hsp_out_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x530) (off := 0x190) (sz := 0x370)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_dec_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x530) (off := 0x370) (sz := 0x190)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hself_dec_bnd := add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) hself_bnd
  have hpure_mc1 := memcpy_pure encBs (rb.sp - 0x530#64) rb.x0 400#64 400
    rfl henc_len hsp_enc_bnd (by omega)
  have hmc1 := hmemcpy encBs; sym_call hmc1
  sym_steps; simp only [movw_400, BitVec.add_assoc]
  have hpure_mc2 := memcpy_pure decBs ((rb.sp - 0x530#64) + 880#64) (rb.x0 + 480#64) 400#64 400
    rfl hdec_len hsp_dec_bnd hself_dec_bnd
  have hmc2 := hmemcpy decBs; sym_call hmc2
  rw [ptsToUninit_split2 rb.x8 0x370 0x22 (by decide)]; sym_steps
  obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
    sret_chk_props (stateSz := 0x370) hsret_al hsret_bnd (by decide) (by decide)
  have hnc := hnext (rb.sp - 0x530#64) (rb.x8 + 0x370#64)
    hsp_enc_bnd hsp_enc_al hchk_nz hchk_bnd hchk_al
  sep_rw [henc_rec (rb.sp - 0x530#64) hsp_enc_bnd]
  sym_call hnc
  refine reaches_reloc_4th (sz := 0x190) (relocatable_polyEncoderOwn block enc') hsp_enc_bnd
    fun encBs' Henc' henc'_len henc'_rec => ?_
  sym_steps; simp only [movw_400]
  have hpure_mc3 := memcpy_pure encBs' ((rb.sp - 0x530#64) + 400#64) (rb.sp - 0x530#64)
    400#64 400 rfl henc'_len (by omega) hsp_enc_bnd
  have hmc3 := hmemcpy encBs'; sym_call hmc3
  sym_steps; simp only [movw_880]
  rw [ptsTo_append (addr := (rb.sp - 0x530#64) + 800#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x530#64) + 832#64) (by simp)]
  simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc]
  have huc_merge := (ptsTo_80_split_add (rb.sp - 0x530#64) 0x320#64 huc_len).symm
  have htail_merge : ptsTo ((rb.sp - 0x530#64) + 0x320#64) .full (ucBs ++ decBs) =
      (ptsTo ((rb.sp - 0x530#64) + 0x320#64) .full ucBs ∗
       ptsTo ((rb.sp - 0x530#64) + 0x370#64) .full decBs) := by
    rw [ptsTo_append (by omega), huc_len]; simp only [BitVec.add_assoc]; rfl
  have hout_merge : ptsTo ((rb.sp - 0x530#64) + 0x190#64) .full (encBs' ++ (ucBs ++ decBs)) =
      (ptsTo ((rb.sp - 0x530#64) + 0x190#64) .full encBs' ∗
       ptsTo ((rb.sp - 0x530#64) + 0x320#64) .full (ucBs ++ decBs)) := by
    rw [ptsTo_append (by simp [henc'_len, huc_len, hdec_len]), henc'_len]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [huc_merge, ← htail_merge, ← hout_merge]
  have hpure_mc4 := memcpy_pure (encBs' ++ (ucBs ++ decBs)) rb.x8 ((rb.sp - 0x530#64) + 0x190#64)
    880#64 880 rfl (by simp [henc'_len, huc_len, hdec_len]) (by omega) hsp_out_bnd
  have hmc4 := hmemcpy (encBs' ++ (ucBs ++ decBs)); sym_call hmc4
  rw [ptsTo_append (addr := rb.x8) (bs1 := encBs') (bs2 := ucBs ++ decBs)
        (by simp [henc'_len, huc_len, hdec_len]), henc'_len]
  rw [ptsTo_append (addr := rb.x8 + 0x190#64) (bs1 := ucBs) (bs2 := decBs) (by omega), huc_len]
  simp only [BitVec.add_assoc]; rw [hout_merge, htail_merge]
  have hself_uc_merge := (ptsTo_80_split_add rb.x0 0x190#64 huc_len).symm
  have hself_tail_merge : ptsTo (rb.x0 + 0x190#64) .full (ucBs ++ decBs) =
      (ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ ptsTo (rb.x0 + 0x1e0#64) .full decBs) := by
    rw [ptsTo_append (by omega), huc_len]; simp only [BitVec.add_assoc]; rfl
  have hself_merge : ptsTo rb.x0 .full (encBs ++ (ucBs ++ decBs)) =
      (ptsTo rb.x0 .full encBs ∗ ptsTo (rb.x0 + 0x190#64) .full (ucBs ++ decBs)) := by
    rw [ptsTo_append (by simp [henc_len, huc_len, hdec_len]), henc_len]
  have hlen_self : (encBs ++ (ucBs ++ decBs)).length = 0x370 := by simp [henc_len, huc_len, hdec_len]
  sym_steps; sym_stack_free
  sep_rw [hself_uc_merge, ← hself_tail_merge, ← hself_merge, henc'_rec rb.x8 (by omega),
    huc_rec (rb.x8 + 0x190#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x50) (by omega)),
    hdec_rec (rb.x8 + 0x1e0#64) (add_ofNat_bound (n1 := 0x1e0) (n2 := 0x190) (by omega))]
  sym_ret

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
  have hven1 := hpl.ven_ct1s_mc1; have hven2 := hpl.ven_ct1s_mc2
  have hven3 := hpl.ven_ct1s_nc;  have hven4 := hpl.ven_ct1s_mc3; have hven5 := hpl.ven_ct1s_mc4
  rw [hpl.sym_ct1Sampled]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [sendChunkBraidSpecOf]
  refine reaches_pure_4th fun ⟨hx0, hx8, _, _, hself_bnd, _, hsret_al, hsret_bnd⟩ => ?_
  subst hx0 hx8
  refine reaches_reloc_4th (hEnc enc) (by omega)
    fun encBs Henc henc_len henc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x560 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗ Henc ∗
      (UcOwn (rb.x0 + 0x190#64) ∗ PolyDecoderOwn block (rb.x0 + 0x210#64) .full dec ∗
        ptsToUninit rb.x8 (0x3a0 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x560 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      UcOwn (rb.x0 + 0x190#64) ∗ (PolyDecoderOwn block (rb.x0 + 0x210#64) .full dec ∗
        Henc ∗ ptsToUninit rb.x8 (0x3a0 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x80) hUc (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega))
    fun ucBs Huc huc_len huc_rec => ?_
  refine Reaches.mono_pre (by sep_perm :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x560 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ Huc ∗
      (PolyDecoderOwn block (rb.x0 + 0x210#64) .full dec ∗ Henc ∗
        ptsToUninit rb.x8 (0x3a0 + 0x22) ∗ extraPre)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x560 + nextChunkStack) ∗ ptsTo rb.x0 .full encBs ∗
      PolyDecoderOwn block (rb.x0 + 0x210#64) .full dec ∗
      (ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ Henc ∗ Huc ∗
        ptsToUninit rb.x8 (0x3a0 + 0x22) ∗ extraPre))) ?_
  refine reaches_reloc_5th (sz := 0x190) (relocatable_polyDecoderOwn block dec)
    (add_ofNat_bound (n1 := 0x210) (n2 := 0x190) hself_bnd)
    fun decBs Hdec hdec_len hdec_rec => ?_
  rw [ptsTo_128_split (rb.x0 + 0x190#64) huc_len]; sym_stack_alloc 0x560; sym_steps 6
  have hsp_eq : rb.sp - 48#64 - 1328#64 = rb.sp - 0x560#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]
  refine reaches_forget_3rd (rb.sp - 0x560#64) 8 rfl ?_
  sep_rw [Entails.of_eq (ptsToUninit_split2 (rb.sp - 0x560#64) 8 1320 (by decide)).symm]
  sym_steps
  simp only [movw_400, readSlice_leBytes128_pair,
    Carbon.word128OfBytesLE_append_leBytes128_zero,
    Carbon.word128OfBytesLE_append_leBytes128_sixteen,
    Carbon.word128OfBytesLE_leBytes128]
  rw [ptsToUninit_split2 (rb.sp - 0x560#64) 400 400 (by decide)]
  obtain ⟨hsp_enc_bnd, hsp_enc_al⟩ :=
    sp_sub_bnd_al8 (frame := 0x560) (sz := 0x190) hsp hsp_bound (by decide) (by decide) (by decide)
  obtain ⟨hsp_out_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x560) (off := 0x190) (sz := 0x3a0)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_dec_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x560) (off := 0x3a0) (sz := 0x190)
    hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  have hself_dec_bnd := add_ofNat_bound (n1 := 0x210) (n2 := 0x190) hself_bnd
  have hpure_mc1 := memcpy_pure encBs (rb.sp - 0x560#64) rb.x0 400#64 400
    rfl henc_len hsp_enc_bnd (by omega)
  have hmc1 := hmemcpy encBs; sym_call hmc1
  sym_steps; simp only [movw_400, BitVec.add_assoc]
  have hpure_mc2 := memcpy_pure decBs ((rb.sp - 0x560#64) + 928#64) (rb.x0 + 528#64) 400#64 400
    rfl hdec_len hsp_dec_bnd hself_dec_bnd
  have hmc2 := hmemcpy decBs; sym_call hmc2
  rw [ptsToUninit_split2 rb.x8 0x3a0 0x22 (by decide)]; sym_steps
  obtain ⟨hchk_nz, hchk_bnd, hchk_al⟩ :=
    sret_chk_props (stateSz := 0x3a0) hsret_al hsret_bnd (by decide) (by decide)
  have hnc := hnext (rb.sp - 0x560#64) (rb.x8 + 0x3a0#64)
    hsp_enc_bnd hsp_enc_al hchk_nz hchk_bnd hchk_al
  sep_rw [henc_rec (rb.sp - 0x560#64) hsp_enc_bnd]
  sym_call hnc
  refine reaches_reloc_4th (sz := 0x190) (hEnc enc') hsp_enc_bnd
    fun encBs' Henc' henc'_len henc'_rec => ?_
  sym_steps; simp only [movw_400]
  have hpure_mc3 := memcpy_pure encBs' ((rb.sp - 0x560#64) + 400#64) (rb.sp - 0x560#64)
    400#64 400 rfl henc'_len (by omega) hsp_enc_bnd
  have hmc3 := hmemcpy encBs'; sym_call hmc3
  sym_steps; simp only [movw_928]
  rw [ptsTo_append (addr := (rb.sp - 0x560#64) + 800#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x560#64) + 832#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x560#64) + 864#64) (by simp),
      ptsTo_append (addr := (rb.sp - 0x560#64) + 896#64) (by simp)]
  simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc]
  have huc_merge := (ptsTo_128_split_add (rb.sp - 0x560#64) 0x320#64 huc_len).symm
  have htail_merge : ptsTo ((rb.sp - 0x560#64) + 0x320#64) .full (ucBs ++ decBs) =
      (ptsTo ((rb.sp - 0x560#64) + 0x320#64) .full ucBs ∗
       ptsTo ((rb.sp - 0x560#64) + 0x3a0#64) .full decBs) := by
    rw [ptsTo_append (by omega), huc_len]; simp only [BitVec.add_assoc]; rfl
  have hout_merge : ptsTo ((rb.sp - 0x560#64) + 0x190#64) .full (encBs' ++ (ucBs ++ decBs)) =
      (ptsTo ((rb.sp - 0x560#64) + 0x190#64) .full encBs' ∗
       ptsTo ((rb.sp - 0x560#64) + 0x320#64) .full (ucBs ++ decBs)) := by
    rw [ptsTo_append (by simp [henc'_len, huc_len, hdec_len]), henc'_len]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [huc_merge, ← htail_merge, ← hout_merge]
  have hpure_mc4 := memcpy_pure (encBs' ++ (ucBs ++ decBs)) rb.x8 ((rb.sp - 0x560#64) + 0x190#64)
    928#64 928 rfl (by simp [henc'_len, huc_len, hdec_len]) (by omega) hsp_out_bnd
  have hmc4 := hmemcpy (encBs' ++ (ucBs ++ decBs)); sym_call hmc4
  rw [ptsTo_append (addr := rb.x8) (bs1 := encBs') (bs2 := ucBs ++ decBs)
        (by simp [henc'_len, huc_len, hdec_len]), henc'_len]
  rw [ptsTo_append (addr := rb.x8 + 0x190#64) (bs1 := ucBs) (bs2 := decBs) (by omega), huc_len]
  simp only [BitVec.add_assoc]; rw [hout_merge, htail_merge]
  have hself_uc_merge := (ptsTo_128_split_add rb.x0 0x190#64 huc_len).symm
  have hself_tail_merge : ptsTo (rb.x0 + 0x190#64) .full (ucBs ++ decBs) =
      (ptsTo (rb.x0 + 0x190#64) .full ucBs ∗ ptsTo (rb.x0 + 0x210#64) .full decBs) := by
    rw [ptsTo_append (by omega), huc_len]; simp only [BitVec.add_assoc]; rfl
  have hself_merge : ptsTo rb.x0 .full (encBs ++ (ucBs ++ decBs)) =
      (ptsTo rb.x0 .full encBs ∗ ptsTo (rb.x0 + 0x190#64) .full (ucBs ++ decBs)) := by
    rw [ptsTo_append (by simp [henc_len, huc_len, hdec_len]), henc_len]
  have hlen_self : (encBs ++ (ucBs ++ decBs)).length = 0x3a0 := by simp [henc_len, huc_len, hdec_len]
  sym_steps; sym_stack_free
  sep_rw [hself_uc_merge, ← hself_tail_merge, ← hself_merge, henc'_rec rb.x8 (by omega),
    huc_rec (rb.x8 + 0x190#64) (add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)),
    hdec_rec (rb.x8 + 0x210#64) (add_ofNat_bound (n1 := 0x210) (n2 := 0x190) (by omega))]
  sym_ret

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
