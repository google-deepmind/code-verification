/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import

/-!
# SPQR External Callee `AbiSpec`s, `Coins` Tape Helpers, & 1-Step `BL` Entry (`Cli.SpqrSendExtSpqrSpecs`)

Defines zero-padded `Coins` tape alignment (`coinsTapePad`, `spqrSendTapeAfter`), the 1-step
relocated `BL` entry helper (`step_atom_call26_enter`), and the `AbiSpec` shapes for external
`Spqr` exports (`rfl`-matched to `Spqr/*`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec
  ptsTo ptsToUninit codeAt regsOwn Reaches
  sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepExists_mono sepExists_sepConj_left
  extract_pers evalPureInstr?_branch_bl decode_branchWord_bl
)
open Arm64.Obj (RelocKind)
open Carbon.ObjLink (
  LinkPlacement CodeAtom RelocSite SingleRelocProp CodeAtomLoaded
  relocSiteAt isStandaloneRelocOffset singleRelocRealizesWord
  singleRelocRealizesWord_iff branchInRangeBV_iff
  isStandaloneRelocOffset_of_kind codeAtomLoaded_word_singleReloc
)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Authenticator PolyEncoder PolyDecoder EncodingError
  Chunk Chain ChainPB VersionNegotiationPB EpochSecret Message Error V1State
  States spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith spqrDecodeState
  chainFromVersionNegotiation send MlKem
)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyDecoderOwn ChunkOwn
  ChainOwn ChainPBOwn VersionNegotiationPBOwn EpochSecretOwn MessageOwn
  ChainResultOwn SendKeyResultOwn PolyEncoderEncodeResOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  V1StatePBOwn PqRatchetStateResultOwn StatesOwn StatesResultOwn
)

/-! ## 1. Zero-Padded `Coins` Tape Helpers & 1-Step `BL` Entry Rule -/

/-- Pads `tape` with 64 trailing zero bytes so pure `spqr::send` (`List.take 32` / `List.take 64`)
agrees unconditionally with `signal_session_coins_fill` (`coinsDraw`, which zero-pads short tapes),
while agreeing identically with `tape` whenever `64 ≤ tape.length`. -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

@[expose] def coinsTapePad (tape : List (BitVec 8)) : List (BitVec 8) :=
  tape ++ List.replicate 64 0#8

@[simp] theorem length_coinsTapePad (tape : List (BitVec 8)) :
    (coinsTapePad tape).length = tape.length + 64 := by
  simp [coinsTapePad]

/-- For every `n ≤ 64`, `(coinsTapePad tape).take n` equals `(coinsDraw tape n).1`. -/
theorem coinsTapePad_take_eq_coinsDraw_fst (tape : List (BitVec 8)) {n : Nat} (hn : n ≤ 64) :
    (coinsTapePad tape).take n = (coinsDraw tape n).1 := by
  unfold coinsTapePad coinsDraw
  dsimp only
  by_cases hlt : tape.length ≤ n
  · have hmin : min tape.length n = tape.length := Nat.min_eq_left hlt
    rw [hmin, List.take_append, List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le hlt, List.take_replicate, Nat.min_eq_left (by omega)]
  · have hmin : min tape.length n = n := Nat.min_eq_right (by omega)
    rw [hmin, List.take_append_of_le_length (by omega)]
    have h0 : n - n = 0 := Nat.sub_self n
    rw [h0, List.replicate_zero, List.append_nil]

/-- Remaining global `Coins` tape after `spqr::send`: drops the exact number of bytes (`0`, `32`, or
`64`) consumed from `coinsTapePad tape` by pure `send`. -/
@[expose] def spqrSendTapeAfter (F : ShaCompress) (K : MlKem)
    (stateBs tape : List (BitVec 8)) : List (BitVec 8) :=
  let padded := coinsTapePad tape
  let rem := (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).2
  tape.drop (padded.length - rem.length)

theorem coinsDraw_snd_eq_drop (tape : List (BitVec 8)) (n : Nat) :
    (coinsDraw tape n).2 = tape.drop n := by
  unfold coinsDraw
  dsimp only
  by_cases hlt : tape.length ≤ n
  · rw [Nat.min_eq_left hlt, List.drop_length, List.drop_eq_nil_of_le hlt]
  · rw [Nat.min_eq_right (by omega)]

theorem spqrSendTapeAfter_eq_drop_of_rem {F : ShaCompress} {K : MlKem}
    {stateBs tape : List (BitVec 8)} {k : Nat} (hk : k ≤ 64)
    (hrem : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).2 =
      (coinsTapePad tape).drop k) :
    spqrSendTapeAfter F K stateBs tape = tape.drop k := by
  unfold spqrSendTapeAfter
  dsimp only
  rw [hrem, List.length_drop, length_coinsTapePad]
  have hsub : tape.length + 64 - (tape.length + 64 - k) = k := by omega
  rw [hsub]

/-- Single-instruction `BL` entry rule on a non-veneered `.call26` relocation (`r.addend = 0`):
steps from `pc = pl.atomAddr atom.id + off` directly to `pl.targetBase r.target` with
`x30 := pc + 4#64`, used to propagate `SampleNTT` divergence (`SampleNttStuckPost pl`) into
`mlkemFromSeedSym`, `mlkemEncaps1Sym`, and `spqrSendCoinsAtom`. -/
theorem step_atom_call26_enter {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = RelocKind.call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false := by decide)
    (hven : pl.veneerAt atom.id off = none)
    (hw0 : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hcont : Reaches onExit (pl.targetBase r.target)
      (ctx ∗ regsOwn { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let entry := pl.targetBase r.target
  have hstand : isStandaloneRelocOffset atom off = true :=
    isStandaloneRelocOffset_of_kind hrel
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
      (by rw [hkind]; decide) (by rw [hkind]; decide)
  have hword : ctx ⊢
      ∃ₛ wElf,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 wElf) :=
    Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hstand halign_atom)
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢
      ∃ₛ wElf,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗
        ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ R) := by
    have hc := extract_pers (Entails.trans (sepConj_elim_left ctx (regsOwn rb ∗ R)) hword)
    refine Entails.trans hc ?_
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun wElf => ?_
    rw [sepConj_assoc, ← sepConj_assoc (codeAt pc (leBytes32 wElf)) ctx (regsOwn rb ∗ R)]
    exact Entails.rfl
  refine Reaches.mono_pre hdup (Reaches.exists_left fun wElf => Reaches.pure_left fun ⟨hprop, hal⟩ => ?_)
  have hsr : singleRelocRealizesWord atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r = true :=
    (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
  have hres0 : pl.resolveTarget r.target r.addend = entry := by
    simp [LinkPlacement.resolveTarget, hadd, entry]
  simp only [singleRelocRealizesWord, hkind, hndef, hven, hres0, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hrange, rfl⟩
  refine Reaches.step_pure_in_ctx
    (ctx := codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc entry)) ∗ ctx)
    (sepConj_elim_left _ ctx) hal (decode_branchWord_bl hw0 hrange)
    (evalPureInstr?_branch_bl pc entry rb) ?_
  exact Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont

/-! ## 2. External `Spqr` Callee `AbiSpec` Contracts (`rfl`-Matched to `Spqr/*`) -/

/-- `spqr::decode_state(vecHdrPtr @ x0, sretPtr @ x8)` (`spqrDecodeStateSym`). -/
@[expose] def spqrDecodeStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧
      vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecHdrPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      bs.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x160 ∗
    SpqrByteVecOwn block vecHdrPtr dq bs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      heap physAfter slotsAfter

@[simp] theorem spqrDecodeStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa pn sln sn : Nat) :
    (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrDecodeStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa pn sln sn : Nat) :
    (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `States::from_pb(pbPtr @ x0, sretPtr @ x8)` (`spqrStatesFromPbSym`). -/
@[expose] def statesFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧
      pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x3a0 ∗
    V1StatePBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗
      heap physAfter slotsAfter

@[simp] theorem statesFromPbSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa pn sln sn : Nat) :
    (statesFromPbSpec F heap block pbPtr sretPtr pb pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem statesFromPbSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa pn sln sn : Nat) :
    (statesFromPbSpec F heap block pbPtr sretPtr pb pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `States::into_pb(selfPtr @ x0, sretPtr @ x8)` (`spqrStatesIntoPbSym`). -/
@[expose] def statesIntoPbSpec {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0xe0 ∗
    StatesOwn block selfPtr .full st ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      V1StatePBOwn block sretPtr .full st.into_pb ∗
      ptsToUninit selfPtr 0x3a0 ∗
      heap physAfter slotsAfter

@[simp] theorem statesIntoPbSpec_frameX16 {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (statesIntoPbSpec heap block selfPtr sretPtr st pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem statesIntoPbSpec_frameX30 {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (statesIntoPbSpec heap block selfPtr sretPtr st pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyEncoder as Encoder>::next_chunk(encPtr @ x0, chunkPtr @ x8)` (`spqrPolyEncoderNextChunkSym`). -/
@[expose] def polyEncoderNextChunkPtrSpec (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (nextChunkStack : Nat) : AbiSpec where
  stackNeed := nextChunkStack
  pre := fun rb =>
    ⌜rb.x0 = encPtr ∧ rb.x8 = chunkPtr ∧
      encPtr.toNat % 8 = 0 ∧ encPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 0x22 ≤ 2 ^ 64⌝ ∗
    PolyEncoderOwn block encPtr .full enc ∗
    ptsToUninit chunkPtr 0x22 ∗
    extraPre
  post := fun _ _ =>
    PolyEncoderOwn block encPtr .full enc' ∗
    ChunkOwn chunkPtr .full chunk ∗
    extraPost

@[simp] theorem polyEncoderNextChunkPtrSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk extraPre extraPost sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderNextChunkPtrSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (polyEncoderNextChunkPtrSpec block encPtr chunkPtr enc enc' chunk extraPre extraPost sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Single-encoder `send_*_chunk` transition (`Ct2Sampled`, `KeysSampled`, `Ct1Received`,
`EkReceivedCt1Sampled`), identical to `Spqr.ChunkedSend.sendChunkSingleSpec`. -/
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

@[simp] theorem sendChunkSingleSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (tailSz frameSz : Nat) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkSingleSpec block tailSz frameSz TailOwn selfPtr sretPtr enc enc' chunk
      extraPre extraPost sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sendChunkSingleSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (tailSz frameSz : Nat) (TailOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkSingleSpec block tailSz frameSz TailOwn selfPtr sretPtr enc enc' chunk
      extraPre extraPost sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Encoder+decoder `send_*_chunk` transition (`HeaderSent`, `Ct1Sampled`), identical to
`Spqr.ChunkedSend.sendChunkBraidSpec`. -/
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

@[simp] theorem sendChunkBraidSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkBraidSpec block ucSz frameSz UcOwn selfPtr sretPtr enc enc' dec chunk
      extraPre extraPost sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sendChunkBraidSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (ucSz frameSz : Nat) (UcOwn : BitVec 64 → SepProp)
    (selfPtr sretPtr : BitVec 64) (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk)
    (extraPre extraPost : SepProp) (sn : Nat) :
    (sendChunkBraidSpec block ucSz frameSz UcOwn selfPtr sretPtr enc enc' dec chunk
      extraPre extraPost sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Authenticator::update(&mut self @ x0, ep @ x1, k @ x2/x3)` (`spqrAuthUpdateSym`). -/
@[expose] def authUpdateCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = kPtr ∧ rb.x3 = BitVec.ofNat 64 k.length ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      kPtr.toNat + k.length ≤ 2 ^ 64 ∧
      auth.rootKey.length + k.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    AuthenticatorOwn block selfPtr .full auth ∗
    ptsTo kPtr dqK k ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      AuthenticatorOwn block selfPtr .full (auth.update F ep k) ∗
      ptsTo kPtr dqK k ∗
      heap physAfter slotsAfter

@[simp] theorem authUpdateCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateCallSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authUpdateCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac)
    (auth : Authenticator) (ep : Epoch) (k : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authUpdateCallSpec F heap block selfPtr kPtr dqK auth ep k pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Authenticator::mac_hdr(&self @ x0, ep @ x1, hdr @ x2/x3, sret @ x8)` (`spqrAuthMacHdrSym`). -/
@[expose] def authMacHdrCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x2 = hdrPtr ∧ rb.x3 = BitVec.ofNat 64 hdr.length ∧
      rb.x8 = sretPtr ∧
      auth.macHdr F ep hdr = .ok mac ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      41 + hdr.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    AuthenticatorOwn block selfPtr dqSelf auth ∗
    ptsTo hdrPtr dqHdr hdr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full mac ∗
      AuthenticatorOwn block selfPtr dqSelf auth ∗
      ptsTo hdrPtr dqHdr hdr ∗
      heap physAfter slotsAfter

@[simp] theorem authMacHdrCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrCallSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem authMacHdrCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (authMacHdrCallSpec F heap block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
      pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `<PolyEncoder as Encoder>::encode_bytes(msg @ x0/x1, sret @ x8)` (`spqrPolyEncoderEncodeBytesSym`). -/
@[expose] def polyEncoderEncodeBytesCallSpec (heap : Nat → Nat → SepProp)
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
      PolyEncoderEncodeResOwn block sretPtr res ∗
      ptsTo msgPtr dqMsg msg ∗
      heap physAfter slotsAfter

@[simp] theorem polyEncoderEncodeBytesCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesCallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem polyEncoderEncodeBytesCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (msg : List (BitVec 8)) (res : Except EncodingError PolyEncoder) (pa sa pn sln sn : Nat) :
    (polyEncoderEncodeBytesCallSpec heap block sretPtr msgPtr dqMsg msg res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `spqr::kdf::hkdf_to_vec(salt @ x0/x1, ikm @ x2/x3, info @ x4/x5, okmLen @ x6, sret @ x8)`
(`spqrHkdfToVecSym`). -/
@[expose] def hkdfToVecCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen : Nat)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = saltPtr ∧ rb.x1 = BitVec.ofNat 64 salt.length ∧
      rb.x2 = ikmPtr ∧ rb.x3 = BitVec.ofNat 64 ikm.length ∧
      rb.x4 = infoPtr ∧ rb.x5 = BitVec.ofNat 64 info.length ∧
      rb.x6 = BitVec.ofNat 64 okmLen ∧ rb.x8 = sretPtr ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧
      infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      okmLen ≤ 255 * 32 ∧ okmLen ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo saltPtr dqSalt salt ∗
    ptsTo ikmPtr dqIkm ikm ∗
    ptsTo infoPtr dqInfo info ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full (spqrHkdfWith F salt ikm info okmLen) ∗
      ptsTo saltPtr dqSalt salt ∗
      ptsTo ikmPtr dqIkm ikm ∗
      ptsTo infoPtr dqInfo info ∗
      heap physAfter slotsAfter

@[simp] theorem hkdfToVecCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecCallSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem hkdfToVecCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa pn sln sn : Nat) :
    (hkdfToVecCallSpec F heap block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
      salt ikm info okmLen pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Chain::from_pb(pbPtr @ x0, sretPtr @ x8)` (`spqrChainFromPbSym`), identical to
`Spqr.ChainFromPbAfter.chainFromPbSpec`. -/
@[expose] def chainFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ChainPBOwn block pbPtr .full pb ∗
    ptsToUninit sretPtr 88 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 80 ∗
    ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗
    heap physAvail slotsAvail

@[simp] theorem chainFromPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (pa sa fs : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb pa sa fs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainFromPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (pa sa fs : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb pa sa fs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Chain::into_pb(selfPtr @ x0, sretPtr @ x8)` (`spqrChainIntoPbSym`), identical to
`Spqr.ChainIntoPbLoop.chainIntoPbSpec`. -/
@[expose] def chainIntoPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 352 + allocStackNeed + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat + 0x50 ≤ 2 ^ 64 ∧
      112 * ch.links.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (112 * ch.links.length) ≤ physAvail ∧
      optAllocSlotsCost (112 * ch.links.length) ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x50 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit selfPtr 0x58 ∗
    ChainPBOwn block sretPtr .full ch.intoPb ∗
    heap (physAvail - optAllocPhysCost (112 * ch.links.length))
      (slotsAvail - optAllocSlotsCost (112 * ch.links.length))

@[simp] theorem chainIntoPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (pa sa asn fsn : Nat) :
    (chainIntoPbSpec heap block selfPtr sretPtr ch pa sa asn fsn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainIntoPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (pa sa asn fsn : Nat) :
    (chainIntoPbSpec heap block selfPtr sretPtr ch pa sa asn fsn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `spqr::chain_from_version_negotiation(&vn @ x0, sret @ x8)` (`spqrChainFromVnSym`):
borrows `VersionNegotiationPB` at `vnPtr` without consuming its `authKey` buffer. -/
@[expose] def chainFromVnCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vnPtr sretPtr : BitVec 64) (dqVn : Dfrac) (vn : VersionNegotiationPB)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vnPtr ∧ rb.x8 = sretPtr ∧
      vnPtr.toNat % 8 = 0 ∧ vnPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    VersionNegotiationPBOwn block vnPtr dqVn vn ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainResultOwn block sretPtr .full (chainFromVersionNegotiation (spqrHkdfWith F) vn) ∗
      VersionNegotiationPBOwn block vnPtr dqVn vn ∗
      heap physAfter slotsAfter

@[simp] theorem chainFromVnCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vnPtr sretPtr : BitVec 64) (dqVn : Dfrac) (vn : VersionNegotiationPB)
    (pa sa pn sln sn : Nat) :
    (chainFromVnCallSpec F heap block vnPtr sretPtr dqVn vn pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainFromVnCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vnPtr sretPtr : BitVec 64) (dqVn : Dfrac) (vn : VersionNegotiationPB)
    (pa sa pn sln sn : Nat) :
    (chainFromVnCallSpec F heap block vnPtr sretPtr dqVn vn pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Chain::add_epoch(&mut self @ x0, epoch_secret @ x1)` (`spqrChainAddEpochSym`):
consumes `EpochSecret` at `esPtr` by value (deallocating `es.secret` inside `add_epoch`). -/
@[expose] def chainAddEpochCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = esPtr ∧
      Chain.addEpoch (spqrHkdfWith F) ch es = .ok ch' ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      esPtr.toNat % 8 = 0 ∧ esPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      112 * (ch.links.length + 1) ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    EpochSecretOwn block esPtr .full es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainOwn block selfPtr .full ch' ∗
      ptsToUninit esPtr 0x20 ∗
      heap physAfter slotsAfter

@[simp] theorem chainAddEpochCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (pa sa pn sln sn : Nat) :
    (chainAddEpochCallSpec F heap block selfPtr esPtr ch ch' es pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainAddEpochCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (pa sa pn sln sn : Nat) :
    (chainAddEpochCallSpec F heap block selfPtr esPtr ch ch' es pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Chain::send_key(&mut self @ x0, ep @ x1, sret @ x8)` (`spqrChainSendKeySym`). -/
@[expose] def chainSendKeyCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch ch' : Chain) (ep : Epoch)
    (res : Except Error (BitVec 32 × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x8 = sretPtr ∧
      (match Chain.sendKey (spqrHkdfWith F) ch ep with
       | .ok (c1, out) => ch' = c1 ∧ res = .ok out
       | .error (.err e) => ch' = ch ∧ res = .error e
       | .error (.panic _) => False) ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x28 ∗
    ChainOwn block selfPtr .full ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainOwn block selfPtr .full ch' ∗
      SendKeyResultOwn block sretPtr .full res ∗
      heap physAfter slotsAfter

@[simp] theorem chainSendKeyCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch ch' : Chain) (ep : Epoch)
    (res : Except Error (BitVec 32 × List (BitVec 8))) (pa sa pn sln sn : Nat) :
    (chainSendKeyCallSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainSendKeyCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch ch' : Chain) (ep : Epoch)
    (res : Except Error (BitVec 32 × List (BitVec 8))) (pa sa pn sln sn : Nat) :
    (chainSendKeyCallSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `Message::serialize(&self @ x0, index @ w1, sret @ x8)` (`spqrMessageSerializeSym`). -/
@[expose] def messageSerializeCallSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1.truncate 32 = index ∧ rb.x8 = sretPtr ∧
      msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    MessageOwn msgPtr dqMsg msg ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full (msg.serialize index) ∗
      MessageOwn msgPtr dqMsg msg ∗
      heap physAfter slotsAfter

@[simp] theorem messageSerializeCallSpec_frameX16
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa sa pn sln sn : Nat) :
    (messageSerializeCallSpec heap block msgPtr sretPtr dqMsg msg index pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem messageSerializeCallSpec_frameX30
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi) (index : BitVec 32)
    (pa sa pn sln sn : Nat) :
    (messageSerializeCallSpec heap block msgPtr sretPtr dqMsg msg index pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩


end LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
