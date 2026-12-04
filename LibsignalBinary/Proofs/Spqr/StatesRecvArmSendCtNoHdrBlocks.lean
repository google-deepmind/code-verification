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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack -- proof-setup: allow-public-import
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::recv` `noHeaderReceived` Sub-Atoms & Exit Blocks (`StatesRecvArmSendCtNoHdrBlocks`)

Sub-atom windows and factored leaf/epilogue blocks (`0x179c`, `0x2c58`, `0x23e8`, `0x0628`) for
`States.noHeaderReceived` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  StackBelow CodeAtomLoaded
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_assoc sepConj_emp sepConj_mono sepExists_intro bupd_intro
)
open Carbon.ObjLink (AtomId CodeAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error MlKem States spqrAuthApi spqrPolyApi)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym extMemcpySym vecNoneNicheWord
  AuthenticatorOwn PolyDecoderOwn SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedHeaderReceivedOwn UnchunkedNoHeaderReceivedOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  dropGlueSortedSet16Atom noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  DropVecSlot
  bupd_uninit_join_off bupd_uninit_join_zero bupd_uninit_ptsTo bupd_uninit_u64
  extractLsb'_append64_hi extractLsb'_append64_lo
  leBytes64_length leBytes128_append64_simp
  pack_epochOutOfRange_result ptsTo_merge_off
  reaches_bupd_focus reaches_open_exists reaches_prep_epochOutOfRange_out
  reaches_pure_focus spqrByteVecOwn_to_dropVecSlot
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  checkSubCodeAtom reaches_with_subAtom shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_symAddr_apply shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn SavedRegsOwn
  epilogueStateBytes_length spF_mod16 states_recv_apply_ret states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  WordsOwn epilogue_take_456 epilogue_take_480 logFilter_lt3
  polyDecoderOwn_drop_prep ptsTo_eq_wordsOwn_zero readSlice_pair64
  wordsBytes wordsBytes_eq_zero wordsOwn_bupd_uninit_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack (
  HdrRecvTy NoHdrTy pack_hdrRecv_state_none pack_noHdr_state_none
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

private theorem readSlice_pair64_append (a b : BitVec 64) (rest : List (BitVec 8)) :
    Carbon.Pure.readSlice (leBytes64 a ++ (leBytes64 b ++ rest)) 0 16 =
      leBytes64 a ++ leBytes64 b := by
  unfold Carbon.Pure.readSlice Arm64.leBytes64; rfl

attribute [local simp] readSlice_pair64_append

/-- `k` contiguous `32`-byte (`2 × leBytes128`) `ptsTo` cells starting at `base + off`, enabling
`O(1)` `Stepper` lookup and decoding on `ldp q, q` blocks. -/
@[expose] def QuadsOwn (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : Nat → SepProp
  | 0 => Carbon.emp
  | k + 1 =>
    ptsTo (base + BitVec.ofNat 64 off) .full
      (leBytes128 (word64OfBytesLE bs (off + 8) ++ word64OfBytesLE bs off) ++
       leBytes128 (word64OfBytesLE bs (off + 24) ++ word64OfBytesLE bs (off + 16))) ∗
    QuadsOwn base bs (off + 32) k

theorem wordsOwn_split (base : BitVec 64) (bs : List (BitVec 8)) :
    ∀ (off m n : Nat),
      WordsOwn base bs off (m + n) =
        (WordsOwn base bs off m ∗ WordsOwn base bs (off + 8 * m) n)
  | off, 0, n => by simp [WordsOwn, emp_sepConj]
  | off, m + 1, 0 => by simp [WordsOwn, sepConj_emp]
  | off, 1, n + 1 => by
    have hm : 1 + (n + 1) = n + 2 := by omega
    have ho : off + 8 * 1 = off + 8 := by omega
    rw [hm, ho]; rfl
  | off, m + 2, n + 1 => by
    have ih := wordsOwn_split base bs (off + 8) (m + 1) (n + 1)
    have hm : (m + 2) + (n + 1) = (m + 1 + n) + 2 := by omega
    have hm2 : (m + 1) + (n + 1) = m + 1 + n + 1 := by omega
    have ho : off + 8 + 8 * (m + 1) = off + 8 * (m + 2) := by omega
    rw [ho, hm2] at ih
    rw [hm]; dsimp only [WordsOwn]; simp only [ih, sepConj_assoc]

private theorem four_u64_eq_quad (base : BitVec 64) (off : Nat) (a b c d : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full a ∗
     (ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full b ∗
      (ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full c ∗
       ptsToU64 (base + BitVec.ofNat 64 (off + 24)) .full d))) =
    ptsTo (base + BitVec.ofNat 64 off) .full
      (leBytes128 (b ++ a) ++ leBytes128 (d ++ c)) := by
  dsimp only [ptsToU64]
  have h23 := ptsTo_merge_off base (off + 16) (off + 24) (leBytes64 c) (leBytes64 d)
    (by simp only [leBytes64_length]) (by simp only [leBytes64_length]; omega)
  have h123 := ptsTo_merge_off base (off + 8) (off + 16) (leBytes64 b) (leBytes64 c ++ leBytes64 d)
    (by simp only [leBytes64_length])
    (by simp only [List.length_append, leBytes64_length]; omega)
  have h0123 := ptsTo_merge_off base off (off + 8) (leBytes64 a)
    (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))
    (by simp only [leBytes64_length])
    (by simp only [List.length_append, leBytes64_length]; omega)
  rw [h23, h123, h0123, ← List.append_assoc (leBytes64 a) (leBytes64 b),
      ← leBytes128_append64_simp, ← leBytes128_append64_simp]

theorem wordsOwn_to_quads (base : BitVec 64) (bs : List (BitVec 8)) :
    ∀ (off k : Nat), WordsOwn base bs off (4 * k) = QuadsOwn base bs off k
  | _, 0 => rfl
  | off, k + 1 => by
    have h4 : 4 * (k + 1) = 4 + 4 * k := by omega
    rw [h4, wordsOwn_split base bs off 4 (4 * k), wordsOwn_to_quads base bs (off + 32) k]
    dsimp only [WordsOwn, QuadsOwn, Nat.add_zero]
    try rw [sepConj_emp]
    simp only [Nat.add_assoc, Nat.reduceAdd, ← sepConj_assoc]
    have hq := four_u64_eq_quad base off
      (word64OfBytesLE bs off) (word64OfBytesLE bs (off + 8))
      (word64OfBytesLE bs (off + 16)) (word64OfBytesLE bs (off + 24))
    simp only [← sepConj_assoc] at hq
    rw [hq]

/-- Pull persistent `ctx` to the front of `Pall` and focus onto `subAtom` via `reaches_with_subAtom`. -/
theorem reaches_subAtom_focus {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hok : checkSubCodeAtom atom subAtom startOff = true := by decide)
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

/-! ## 1. Sub-Atom Windows -/

@[expose] def subNoHdrEntry : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 1 }
    align := 4
    bytes := [
      0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0x21#8, 0x20#8, 0x00#8, 0x91#8, 0x02#8, 0x39#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf0#8, 0x63#8, 0x45#8, 0xf9#8, 0xf4#8, 0x02#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x10#8, 0xeb#8,
      0xe8#8, 0x97#8, 0x9f#8, 0x1a#8, 0x08#8, 0x21#8, 0x9f#8, 0x5a#8, 0x08#8, 0x1d#8, 0x00#8, 0x72#8, 0x00#8, 0x89#8, 0x00#8, 0x54#8,
      0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x8b#8, 0x00#8, 0x54#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x4b#8, 0x45#8, 0xf9#8,
      0x74#8, 0x0a#8, 0x00#8, 0xf9#8, 0x68#8, 0x22#8, 0x00#8, 0x39#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8,
      0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x4f#8, 0x45#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe1#8, 0x57#8, 0x45#8, 0xf9#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x5b#8, 0x45#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x43#8, 0x2a#8, 0x91#8, 0x00#8, 0xe1#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xc5#8, 0x09#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x5c, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x70, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x7c, kind := .call26, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subNoHdrEntry_ok :
    checkSubCodeAtom statesRecvAtom subNoHdrEntry 0x5f0 = true := by decide

@[expose] def subNoHdrMid : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 2 }
    align := 4
    bytes := [
      0xe8#8, 0x22#8, 0x40#8, 0x39#8, 0x1f#8, 0x05#8, 0x00#8, 0x71#8, 0xc1#8, 0x02#8, 0x00#8, 0x54#8, 0xe0#8, 0x83#8, 0x0e#8, 0x91#8,
      0xa1#8, 0x22#8, 0x00#8, 0x91#8, 0x02#8, 0x39#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x1c#8, 0x91#8,
      0xe1#8, 0x83#8, 0x0e#8, 0x91#8, 0xe3#8, 0x2a#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xf4#8, 0x8b#8, 0x43#8, 0xf9#8, 0xef#8, 0x8f#8, 0x43#8, 0xf9#8, 0xe8#8, 0x93#8, 0x43#8, 0xf9#8, 0xee#8, 0x97#8, 0x43#8, 0xf9#8,
      0x9f#8, 0x0a#8, 0x00#8, 0xb1#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0x81#8, 0x62#8, 0x00#8, 0x54#8, 0xe8#8, 0xe7#8, 0x40#8, 0xf9#8,
      0x68#8, 0x3a#8, 0x01#8, 0xa9#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x3e#8, 0x00#8, 0xa9#8, 0x7b#8, 0x05#8, 0x00#8, 0x14#8,
      0xe8#8, 0x4f#8, 0x45#8, 0xf9#8, 0xef#8, 0x4b#8, 0x45#8, 0xf9#8, 0xf5#8, 0x00#8, 0x80#8, 0x52#8, 0xee#8, 0x53#8, 0x45#8, 0xf9#8,
      0xf1#8, 0x57#8, 0x45#8, 0xf9#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xe8#8, 0xe7#8, 0x00#8, 0xf9#8, 0xe8#8, 0x6f#8, 0x45#8, 0xf9#8,
      0x16#8, 0x00#8, 0x80#8, 0x92#8, 0xe9#8, 0xaf#8, 0xc2#8, 0x3d#8, 0x6a#8, 0x83#8, 0xc3#8, 0x3c#8, 0xeb#8, 0xbb#8, 0xc2#8, 0x3d#8,
      0xe8#8, 0xdf#8, 0x00#8, 0xf9#8, 0xe8#8, 0x2b#8, 0x46#8, 0xf9#8, 0x6c#8, 0x83#8, 0xc6#8, 0x3c#8, 0xf2#8, 0x7b#8, 0x45#8, 0xf9#8,
      0xfa#8, 0x87#8, 0x45#8, 0xf9#8, 0xed#8, 0xc7#8, 0xc2#8, 0x3d#8, 0xee#8, 0xcb#8, 0xc2#8, 0x3d#8, 0xef#8, 0xcf#8, 0xc2#8, 0x3d#8,
      0xe8#8, 0xd3#8, 0xc2#8, 0x3d#8, 0xf4#8, 0xd7#8, 0xc2#8, 0x3d#8, 0xf5#8, 0xdb#8, 0xc2#8, 0x3d#8, 0xf6#8, 0xdf#8, 0xc2#8, 0x3d#8,
      0xf7#8, 0xe3#8, 0xc2#8, 0x3d#8, 0xf0#8, 0xeb#8, 0xc2#8, 0x3d#8, 0xfa#8, 0xe7#8, 0xc2#8, 0x3d#8, 0xf1#8, 0xf3#8, 0xc2#8, 0x3d#8,
      0xfb#8, 0xef#8, 0xc2#8, 0x3d#8, 0xf2#8, 0xfb#8, 0xc2#8, 0x3d#8, 0xfc#8, 0xf7#8, 0xc2#8, 0x3d#8, 0xf3#8, 0x03#8, 0xc3#8, 0x3d#8,
      0xfd#8, 0xff#8, 0xc2#8, 0x3d#8, 0xe2#8, 0x0b#8, 0xc3#8, 0x3d#8, 0xfe#8, 0x07#8, 0xc3#8, 0x3d#8, 0xe3#8, 0x13#8, 0xc3#8, 0x3d#8,
      0xff#8, 0x0f#8, 0xc3#8, 0x3d#8, 0xe8#8, 0xe3#8, 0x00#8, 0xf9#8, 0x26#8, 0x05#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x18, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .atom noHdrRecvHdrChunkAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subNoHdrMid_ok :
    checkSubCodeAtom statesRecvAtom subNoHdrMid 0x173c = true := by decide

@[expose] def subNoHdrDone : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 3 }
    align := 4
    bytes := [
      0xe8#8, 0x6f#8, 0x44#8, 0xf9#8, 0x9f#8, 0x06#8, 0x00#8, 0xb1#8, 0x6c#8, 0x22#8, 0x04#8, 0x91#8, 0xe8#8, 0xdb#8, 0x00#8, 0xf9#8,
      0xa0#8, 0x43#8, 0x00#8, 0x54#8, 0xe8#8, 0xaf#8, 0x43#8, 0xf9#8, 0xe9#8, 0x6b#8, 0x44#8, 0xf9#8, 0xe9#8, 0xcf#8, 0xc1#8, 0x3d#8,
      0xca#8, 0x82#8, 0xc3#8, 0x3c#8, 0xf0#8, 0xa3#8, 0x43#8, 0xf9#8, 0xeb#8, 0xdb#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xa7#8, 0x1b#8, 0xa9#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0xcc#8, 0x82#8, 0xc6#8, 0x3c#8, 0xf2#8, 0xbb#8, 0x43#8, 0xf9#8, 0xfa#8, 0xc7#8, 0x43#8, 0xf9#8,
      0xed#8, 0xe7#8, 0xc1#8, 0x3d#8, 0xee#8, 0xeb#8, 0xc1#8, 0x3d#8, 0xef#8, 0xef#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xf3#8, 0xc1#8, 0x3d#8,
      0xf4#8, 0xf7#8, 0xc1#8, 0x3d#8, 0xf5#8, 0xfb#8, 0xc1#8, 0x3d#8, 0xf6#8, 0xff#8, 0xc1#8, 0x3d#8, 0xf7#8, 0x03#8, 0xc2#8, 0x3d#8,
      0xf0#8, 0x0b#8, 0xc2#8, 0x3d#8, 0xfa#8, 0x07#8, 0xc2#8, 0x3d#8, 0xf1#8, 0x13#8, 0xc2#8, 0x3d#8, 0xfb#8, 0x0f#8, 0xc2#8, 0x3d#8,
      0xf2#8, 0x1b#8, 0xc2#8, 0x3d#8, 0xfc#8, 0x17#8, 0xc2#8, 0x3d#8, 0xf3#8, 0x23#8, 0xc2#8, 0x3d#8, 0xfd#8, 0x1f#8, 0xc2#8, 0x3d#8,
      0xe2#8, 0x2b#8, 0xc2#8, 0x3d#8, 0xfe#8, 0x27#8, 0xc2#8, 0x3d#8, 0xe3#8, 0x33#8, 0xc2#8, 0x3d#8, 0xff#8, 0x2f#8, 0xc2#8, 0x3d#8,
      0xfc#8, 0x73#8, 0x44#8, 0xf9#8, 0xf9#8, 0x77#8, 0x44#8, 0xf9#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x1f#8, 0x0d#8, 0x00#8, 0xf1#8,
      0x03#8, 0x4a#8, 0x00#8, 0x54#8
    ]
    relocs := [
      { offset := 0x30, kind := .adrpHi21, target := .sym extMaxLogLevelFilterSym false, addend := 0 },
      { offset := 0x98, kind := .ldst64Lo12, target := .sym extMaxLogLevelFilterSym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem subNoHdrDone_ok :
    checkSubCodeAtom statesRecvAtom subNoHdrDone 0x23d4 = true := by decide

private def subNoHdrStill : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 4 }
    align := 4
    bytes := [
      0xe8#8, 0xb3#8, 0x43#8, 0xf9#8, 0x5a#8, 0x43#8, 0x40#8, 0xad#8, 0x5b#8, 0x47#8, 0x41#8, 0xad#8, 0xf5#8, 0x00#8, 0x80#8, 0x52#8,
      0xe8#8, 0xdf#8, 0x00#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x43#8, 0xf9#8, 0xc9#8, 0x82#8, 0xc2#8, 0x3c#8, 0xf1#8, 0x9b#8, 0x43#8, 0xf9#8,
      0xf0#8, 0xa7#8, 0x43#8, 0xf9#8, 0xea#8, 0xd7#8, 0xc1#8, 0x3d#8, 0xcb#8, 0x82#8, 0xc5#8, 0x3c#8, 0xf2#8, 0xbf#8, 0x43#8, 0xf9#8,
      0xec#8, 0xe3#8, 0xc1#8, 0x3d#8, 0xcd#8, 0x82#8, 0xc8#8, 0x3c#8, 0xce#8, 0x82#8, 0xc9#8, 0x3c#8, 0xcf#8, 0x82#8, 0xca#8, 0x3c#8,
      0xc8#8, 0x82#8, 0xcb#8, 0x3c#8, 0xd4#8, 0x82#8, 0xcc#8, 0x3c#8, 0xd5#8, 0x82#8, 0xcd#8, 0x3c#8, 0xd6#8, 0x82#8, 0xce#8, 0x3c#8,
      0xd7#8, 0x82#8, 0xcf#8, 0x3c#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x5c#8, 0x4b#8, 0x42#8, 0xad#8, 0x5d#8, 0x4f#8, 0x43#8, 0xad#8,
      0x5e#8, 0x0b#8, 0x44#8, 0xad#8, 0x5f#8, 0x0f#8, 0x45#8, 0xad#8, 0xfa#8, 0x03#8, 0x08#8, 0xaa#8, 0xe8#8, 0xdb#8, 0x40#8, 0xf9#8,
      0xe8#8, 0xe3#8, 0x00#8, 0xf9#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem subNoHdrStill_ok :
    checkSubCodeAtom statesRecvAtom subNoHdrStill 0x2c58 = true := by decide

private def subNoHdrTail : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 5 }
    align := 4
    bytes := [
      0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xee#8, 0xe7#8, 0x40#8, 0xf9#8, 0x15#8, 0x01#8, 0x80#8, 0x52#8, 0xef#8, 0xe7#8, 0x00#8, 0xf9#8,
      0xef#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x03#8, 0x19#8, 0xaa#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x44#8, 0xf7#8, 0xff#8, 0x17#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem subNoHdrTail_ok :
    checkSubCodeAtom statesRecvAtom subNoHdrTail 0x2db4 = true := by decide

private def subJmp2ccc : CodeAtom :=
  { id := { unit := "__states_recv_sub_nohdr", idx := 6 }
    align := 4
    bytes := [0x7b#8, 0x08#8, 0x00#8, 0x14#8]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem subJmp2ccc_ok :
    checkSubCodeAtom statesRecvAtom subJmp2ccc 0xae0 = true := by decide

/-! ## 2. Factored Exit Blocks (`0x179c`, `0x2c58`, `0x23e8`, `0x0628`) -/

set_option maxHeartbeats 400000 in
theorem noHdr_self_179c {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (s : NoHdrTy F) (fullBs : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr)
    (hx27 : r.x27 = (rb.sp - 0x10a0#64) + 0xa90#64) (hx16 : r.x16 = word64OfBytesLE fullBs 48)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 456)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .noHeaderReceived s }) ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x179c#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x6f0 ∗
       ptsTo (spF + 0xa90#64) .full fullBs ∗ ptsToUninit (spF + 0xc58#64) 0x3a8 ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r =
      { r with sp := spF, x19 := outPtr, x27 := spF + 0xa90#64, x16 := word64OfBytesLE fullBs 48 } := by
    cases r; dsimp [spF] at hrsp hx19 hx27 hx16 ⊢; simp [hrsp, hx19, hx27, hx16]
  rw [hr_eq, ptsTo_eq_wordsOwn_zero (spF + 0xa90#64) 57 (by decide) hfull]
  dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
  simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_with_subAtom statesRecvAtom subNoHdrMid 0x173c 0x60 hcode rfl subNoHdrMid_ok
    fun hsub _ _ => ?_
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hrecl_a90 := bupd_uninit_join_off (o1 := 0xa90) (o2 := 0xc58) (n1 := 456) (n2 := 0x3a8)
    (n := 0x570) spF (wordsOwn_bupd_uninit_zero (spF + 0xa90#64) 57 (by decide) hfull)
    (bupd_intro (ptsToUninit (spF + 0xc58#64) 0x3a8))
  have hrecl_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0xa90) (n1 := 0x6f0) (n2 := 0x570)
    (n := 0xc60) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x6f0)) hrecl_a90
  refine reaches_bupd_focus hrecl_3a0 ?_ (hperm := by
    dsimp only [WordsOwn, Nat.reduceAdd]
    simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by dsimp only [EpilogueStageOwn]; sep_cancel)
    (states_recv_ok_epilogue (rest := Hrec ∗ rest) deps rb _ stackNeed outPtr
      w1b0 (word64OfBytesLE fullBs 72) (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1d0 b1e0 w200 b210 b390
      hsp16 hsp_bnd hstk rfl rfl rfl hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_)
  refine Entails.trans ?_ (bupd_intro postOut)
  refine Entails.trans ?_ hpost
  refine pack_noHdr_state_none m.Block outPtr _ s _ fullBs b1d0 Hrec rest
    hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210 hb390) hfull hb1d0 ?_ hrec
  exact epilogue_take_456 _ fullBs 7#64
    w1b0 (word64OfBytesLE fullBs 72) (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
    b1e0 w200 b210 b390 hfull
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
theorem noHdr_still_2c58 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (s' : NoHdrTy F) (fullBs tail16 : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b8 w1c0 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64) (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hx15 : r.x15 = word64OfBytesLE fullBs 0) (hx14 : r.x14 = word64OfBytesLE fullBs 16)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 456) (htail16 : tail16.length = 16)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s'.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s'.receiving_hdr)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .noHeaderReceived s' }) ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2c58#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF (word64OfBytesLE fullBs 448) w1b8 w1c0 (word64OfBytesLE fullBs 8)
         b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToU64 (spF + 0x710#64) .full vecNoneNicheWord ∗
       ptsTo (spF + 0x718#64) .full fullBs ∗
       ptsTo (spF + 0x8e0#64) .full tail16 ∗ ptsToUninit (spF + 0x8f0#64) 0x710 ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x12 := outPtr + 0x108#64, x22 := spF + 0x710#64,
        x26 := spF + 0x818#64, x15 := word64OfBytesLE fullBs 0, x14 := word64OfBytesLE fullBs 16 } := by
    cases r; dsimp [spF] at hrsp hx19 hx12 hx22 hx26 hx15 hx14 ⊢
    simp [hrsp, hx19, hx12, hx22, hx26, hx15, hx14]
  have hsplit57 :
      ptsTo (spF + 0x718#64) .full fullBs =
        (WordsOwn (spF + 0x718#64) fullBs 0 32 ∗
         QuadsOwn (spF + 0x718#64) fullBs 256 6 ∗
         WordsOwn (spF + 0x718#64) fullBs 448 1) := by
    rw [ptsTo_eq_wordsOwn_zero (spF + 0x718#64) 57 (by decide) hfull,
        show (57 : Nat) = 32 + (4 * 6 + 1) from rfl,
        wordsOwn_split _ _ 0 32 (4 * 6 + 1),
        wordsOwn_split _ _ 256 (4 * 6) 1,
        wordsOwn_to_quads _ _ 256 6]
    try simp only [Nat.reduceMul, Nat.reduceAdd, sepConj_assoc]
  rw [hr_eq, hsplit57]
  dsimp only [WordsOwn, QuadsOwn, EpilogueStageOwn, Nat.reduceAdd]
  simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_with_subAtom statesRecvAtom subNoHdrStill 0x2c58 0 hcode rfl subNoHdrStill_ok
    fun hsub _ _ => ?_
  sym_steps 10; try simp only [Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 9
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hrecl_8e0 := bupd_uninit_join_off (o1 := 0x8e0) (o2 := 0x8f0) (n1 := 16) (n2 := 0x710)
    (n := 0x720) spF (bupd_uninit_ptsTo (spF + 0x8e0#64) tail16 htail16)
    (bupd_intro (ptsToUninit (spF + 0x8f0#64) 0x710))
  have hrecl_718_own :
      (WordsOwn (spF + 0x718#64) fullBs 0 32 ∗
       QuadsOwn (spF + 0x718#64) fullBs 256 6 ∗
       WordsOwn (spF + 0x718#64) fullBs 448 1) ⊢
        |==> ptsToUninit (spF + 0x718#64) 456 := by
    rw [← hsplit57]; exact bupd_uninit_ptsTo (spF + 0x718#64) fullBs hfull
  have hrecl_718 := bupd_uninit_join_off (o1 := 0x718) (o2 := 0x8e0) (n1 := 456) (n2 := 0x720)
    (n := 0x8e8) spF hrecl_718_own hrecl_8e0
  have hrecl_710 := bupd_uninit_join_off (o1 := 0x710) (o2 := 0x718) (n1 := 8) (n2 := 0x8e8)
    (n := 0x8f0) spF (bupd_uninit_u64 (spF + 0x710#64) vecNoneNicheWord) hrecl_718
  have hrecl_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0)
    (n := 0xc60) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370)) hrecl_710
  refine reaches_bupd_focus hrecl_3a0 ?_ (hperm := by
    dsimp only [WordsOwn, QuadsOwn, Nat.reduceAdd]
    simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by dsimp only [EpilogueStageOwn]; sep_cancel)
    (states_recv_ok_epilogue (rest := Hrec ∗ rest) deps rb _ stackNeed outPtr
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 72)
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1d0 b1e0 w200 b210 b390
      hsp16 hsp_bnd hstk rfl rfl rfl hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_)
  refine Entails.trans ?_ (bupd_intro postOut)
  refine Entails.trans ?_ hpost
  refine pack_noHdr_state_none m.Block outPtr _ s' _ fullBs b1d0 Hrec rest
    hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210 hb390) hfull hb1d0 ?_ hrec
  exact epilogue_take_456 _ fullBs 7#64
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 72)
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
    b1e0 w200 b210 b390 hfull
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
theorem noHdr_done_23e8 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (hr : HdrRecvTy F) (fullBs : List (BitVec 8)) (Hrec rest postOut : SepProp)
    (w1b8 w1c0 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx12 : r.x12 = outPtr + 0x108#64)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx20 : r.x20 = word64OfBytesLE fullBs 0) (hx15 : r.x15 = word64OfBytesLE fullBs 8)
    (hx14 : r.x14 = word64OfBytesLE fullBs 24)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hfull : fullBs.length = 480) (hlog : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedHeaderReceivedOwn m.Block dst .full hr.uc ∗
        PolyDecoderOwn m.Block (dst + 0x50#64) .full hr.receiving_ek)
    (hpost : (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.ok { key := none, state := .headerReceived hr }) ∗
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x23e8#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF (word64OfBytesLE fullBs 456) w1b8 w1c0 (word64OfBytesLE fullBs 16)
         b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗ ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       WordsOwn (spF + 0x710#64) fullBs 0 60 ∗ ptsToUninit (spF + 0x8f0#64) 0x710 ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
       FrameSavedOwn rb stackNeed ∗ Hrec ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hlog_lt3 := logFilter_lt3 hlog
  have hr_eq : r =
      { r with
        sp := spF, x19 := outPtr, x12 := outPtr + 0x108#64, x22 := spF + 0x710#64,
        x20 := word64OfBytesLE fullBs 0, x15 := word64OfBytesLE fullBs 8,
        x14 := word64OfBytesLE fullBs 24 } := by
    cases r; dsimp [spF] at hrsp hx19 hx12 hx22 hx20 hx15 hx14 ⊢
    simp [hrsp, hx19, hx12, hx22, hx20, hx15, hx14]
  rw [hr_eq, ← shiftAtomPl_symAddr_apply pl statesRecvAtom.id subNoHdrDone.id 0x23d4 extMaxLogLevelFilterSym]
  dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
  simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_with_subAtom statesRecvAtom subNoHdrDone 0x23d4 0x14 hcode rfl subNoHdrDone_ok
    fun hsub _ _ => ?_
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 10; try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 6
  rw [shiftAtomPl_symAddr_apply pl statesRecvAtom.id subNoHdrDone.id 0x23d4 extMaxLogLevelFilterSym]
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_subAtom_focus statesRecvAtom subNoHdrTail 0x2db4 0 hcode rfl subNoHdrTail_ok
    (fun hsub2 _ _ => ?_)
  sym_steps 8
  rw [shiftAtomPl_atomAddr_self]
  have hpc_ae0 : pl.atomAddr statesRecvAtom.id + 11700#64 - 8916#64 =
      pl.atomAddr statesRecvAtom.id + 0x0ae0#64 := by bv_omega
  rw [hpc_ae0]
  refine reaches_subAtom_focus statesRecvAtom subJmp2ccc 0x0ae0 0 hcode rfl subJmp2ccc_ok
    (fun hsub3 _ _ => ?_)
  sym_steps 1
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  have hrecl_710 := bupd_uninit_join_off (o1 := 0x710) (o2 := 0x8f0) (n1 := 480) (n2 := 0x710)
    (n := 0x8f0) spF (wordsOwn_bupd_uninit_zero (spF + 0x710#64) 60 (by decide) hfull)
    (bupd_intro (ptsToUninit (spF + 0x8f0#64) 0x710))
  have hrecl_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0)
    (n := 0xc60) spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370)) hrecl_710
  refine reaches_bupd_focus hrecl_3a0 ?_ (hperm := by
    dsimp only [WordsOwn, Nat.reduceAdd]
    simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by dsimp only [EpilogueStageOwn]; sep_cancel)
    (states_recv_ok_epilogue
      (rest := Hrec ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest)
      deps rb _ stackNeed outPtr
      (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
      (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
      b1d0 b1e0 w200 b210 b390
      hsp16 hsp_bnd hstk rfl rfl rfl hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode hven2d5c ?_)
  refine Entails.trans ?_ (bupd_intro postOut)
  refine Entails.trans ?_ hpost
  refine pack_hdrRecv_state_none m.Block outPtr _ hr _ fullBs b1d0 Hrec
    (ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ rest)
    hout_bnd (epilogueStateBytes_length _ _ _ _ _ _ _ _ _ hb1e0 hb210 hb390) hfull hb1d0 ?_ hrec
  exact epilogue_take_480 _ fullBs 8#64
    (word64OfBytesLE fullBs 456) (word64OfBytesLE fullBs 72)
    (word64OfBytesLE fullBs 448) (word64OfBytesLE fullBs 8)
    b1e0 w200 b210 b390 hfull
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 400000 in
theorem noHdr_epoch_gt {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr epMsg : BitVec 64)
    (s : NoHdrTy F) (physAvail slotsAvail : Nat) (rest postOut : SepProp)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hsn_dealloc : deps.deallocSN ≤ stackNeed - 0x10a0)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackNeed - 0x10a0)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx20 : r.x20 = epMsg)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hven64c : pl.veneerAt statesRecvAtom.id 0x64c = none)
    (hven660 : pl.veneerAt statesRecvAtom.id 0x660 = none)
    (hven66c : pl.veneerAt statesRecvAtom.id 0x66c = none)
    (hpost : ∀ pa' : Nat, physAvail ≤ pa' →
      (StatesRecvResultOwn (F := F) m.Block outPtr .full
        (.error (.err (.epochOutOfRange epMsg))) ∗
       m.Heap pa' slotsAvail ∗ rest) ⊢ postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0628#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0xa90 ∗
       AuthenticatorOwn m.Block (spF + 0xa90#64) .full s.uc.auth ∗
       ptsToUninit (spF + 0xac0#64) 8 ∗
       PolyDecoderOwn m.Block (spF + 0xac8#64) .full s.receiving_hdr ∗
       ptsToUninit (spF + 0xc58#64) 0x3a8 ∗
       FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have hr_eq : r = { r with sp := spF, x19 := outPtr, x20 := epMsg } := by
    cases r; dsimp [spF] at hrsp hx19 hx20 ⊢; simp [hrsp, hx19, hx20]
  have hfs : FrameSavedOwn rb stackNeed = (SavedRegsOwn rb ∗ StackBelow spF (stackNeed - 0x10a0)) := rfl
  rw [hr_eq, hfs]
  unfold AuthenticatorOwn
  refine reaches_pure_focus (φ := (spF + 0xa90#64).toNat + 48 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0xa90#64) s.uc.auth.rootKey)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr1 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  have hadj_mk : (spF + 0xa90#64) + 24#64 = spF + 0xaa8#64 := by
    simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadj_mk]
  refine reaches_bupd_focus (spqrByteVecOwn_to_dropVecSlot m.Block (spF + 0xaa8#64) s.uc.auth.macKey)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun cap2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_open_exists (fun ptr2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (polyDecoderOwn_drop_prep m.Block (spF + 0xac8#64) s.receiving_hdr)
    ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := s.receiving_hdr.pts.length = 16 ∧ (spF + 0xac8#64).toNat + 0x190 ≤ 2 ^ 64)
    (fun ⟨hpts16, hbnd_dec⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_prep_epochOutOfRange_out outPtr (fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_subAtom_focus statesRecvAtom subNoHdrEntry 0x05f0 0x38 hcode rfl subNoHdrEntry_ok
    (fun hsub liftSym liftAtom => ?_)
  have hv5c : (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).veneerAt
      subNoHdrEntry.id 0x5c = none := shiftAtomPl_veneer_none rfl hven64c
  have hv70 : (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).veneerAt
      subNoHdrEntry.id 0x70 = none := shiftAtomPl_veneer_none rfl hven660
  have hv7c : (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).veneerAt
      subNoHdrEntry.id 0x7c = none := shiftAtomPl_veneer_none rfl hven66c
  sym_steps 6
  have h4_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#8 := rfl
  rw [h4_eq]
  let fTail : SepProp :=
    ptsToUninit (spF + 0xaa0#64) 8 ∗
    ptsToUninit (spF + 0xab8#64) 8 ∗ ptsToUninit (spF + 0xac0#64) 8 ∗
    SortedSetSliceOwn m.Block (spF + 0xac8#64) .full s.receiving_hdr.pts ∗
    ptsToUninit (spF + 0xc48#64) 16 ∗ ptsToUninit (spF + 0xc58#64) 0x3a8 ∗
    ptsToUninit spF 0xa90 ∗ SavedRegsOwn rb ∗
    ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (outPtr + 8#64) .full [4#8] ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsTo (outPtr + 0x10#64) .full (leBytes64 epMsg) ∗
    ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928 ∗ rest
  suffices hjoin1 : ∀ {P : SepProp} {r1 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subNoHdrEntry (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0) ∗ ctx) ∗
           regsOwn r1 ∗ StackBelow spF (stackNeed - 0x10a0) ∗
           ptsToU64 (spF + 0xa90#64) .full cap1 ∗ ptsToU64 (spF + 0xa98#64) .full ptr1 ∗
           ptsToU64 (spF + 0xaa8#64) .full cap2 ∗ ptsToU64 (spF + 0xab0#64) .full ptr2 ∗
           DropVecSlot m.Block cap2 ptr2 ∗ m.Heap physAvail slotsAvail ∗ fTail) →
      r1.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).atomAddr
          subNoHdrEntry.id + 0x60#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc1 : cap1 = 0#64
    · have h1 := @hjoin1; rw [hc1] at h1 ⊢
      have hd1 : DropVecSlot m.Block 0#64 ptr1 = Carbon.emp := rfl
      rw [hd1]
      sym_steps 1
      exact h1 (by dsimp only [fTail]; sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc1, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr1 ≠ 0#64) (fun hp1_nz => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subNoHdrEntry (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq1 : (cap1 == 0#64) = false := beq_false_of_ne hc1
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr1 cap1.toNat physAvail slotsAvail))
      exact hjoin1 (by dsimp only [fTail, DropVecSlot]; sep_frame; try sep_cancel) rfl
  intro P1 r1 hperm1 hr1
  refine Reaches.mono_pre hperm1 ?_
  have hr1_eq : r1 = { r1 with sp := spF } := by cases r1; dsimp at hr1 ⊢; simp [hr1]
  rw [hr1_eq]
  sym_steps 1
  suffices hjoin2 : ∀ {P : SepProp} {r2 : MachineRegs},
      (P ⊢ (CodeAtomLoaded subNoHdrEntry (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0) ∗ ctx) ∗
           regsOwn r2 ∗ StackBelow spF (stackNeed - 0x10a0) ∗
           ptsToU64 (spF + 0xa90#64) .full cap1 ∗ ptsToU64 (spF + 0xa98#64) .full ptr1 ∗
           ptsToU64 (spF + 0xaa8#64) .full cap2 ∗ ptsToU64 (spF + 0xab0#64) .full ptr2 ∗
           m.Heap physAvail slotsAvail ∗ fTail) →
      r2.sp = spF →
      Reaches onExit ((shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0).atomAddr
          subNoHdrEntry.id + 0x74#64) P
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) by
    by_cases hc2 : cap2 = 0#64
    · have h2 := @hjoin2; rw [hc2] at h2 ⊢
      have hd2 : DropVecSlot m.Block 0#64 ptr2 = Carbon.emp := rfl
      rw [hd2]
      sym_steps 1
      exact h2 (by sep_frame; try sep_cancel) rfl
    · simp only [DropVecSlot, hc2, ↓reduceIte]
      refine reaches_pure_focus (φ := ptr2 ≠ 0#64) (fun hp2_nz => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre
        (show _ ⊢ (CodeAtomLoaded subNoHdrEntry (shiftAtomPl pl statesRecvAtom.id subNoHdrEntry.id 0x05f0) ∗ ctx) ∗ _
          by sep_frame; try exact Entails.rfl) ?_
      have hbeq2 : (cap2 == 0#64) = false := beq_false_of_ne hc2
      sym_steps 3
      sym_call (liftSym (deps.dealloc_no_refund_ok ptr2 cap2.toNat physAvail slotsAvail))
      exact hjoin2 (by sep_frame; try sep_cancel) rfl
  intro P2 r2 hperm2 hr2
  refine Reaches.mono_pre hperm2 ?_
  have hr2_eq : r2 = { r2 with sp := spF } := by cases r2; dsimp at hr2 ⊢; simp [hr2]
  rw [hr2_eq]
  dsimp only [fTail]
  sym_steps 2
  have hdec_bnd180 : (spF + 0xac8#64).toNat + 0x180 ≤ 2 ^ 64 := by omega
  sym_call (liftAtom (deps.drop_sorted_set16_ok (spF + 0xac8#64) s.receiving_hdr.pts
    physAvail slotsAvail hpts16) (by decide))
  sym_steps 1
  rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_open_exists (fun pa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := physAvail ≤ pa') (fun hpa' => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hu_rk := bupd_uninit_join_off (o1 := 0xa90) (o2 := 0xa98) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0xa90#64) cap1)
    (bupd_uninit_join_off (o1 := 0xa98) (o2 := 0xaa0) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0xa98#64) ptr1) (bupd_intro (ptsToUninit (spF + 0xaa0#64) 8)))
  have hu_mk := bupd_uninit_join_off (o1 := 0xaa8) (o2 := 0xab0) (n1 := 8) (n2 := 16) (n := 24) spF
    (bupd_uninit_u64 (spF + 0xaa8#64) cap2)
    (bupd_uninit_join_off (o1 := 0xab0) (o2 := 0xab8) (n1 := 8) (n2 := 8) (n := 16) spF
      (bupd_uninit_u64 (spF + 0xab0#64) ptr2) (bupd_intro (ptsToUninit (spF + 0xab8#64) 8)))
  have hu_dec := bupd_uninit_join_off (o1 := 0xac8) (o2 := 0xc48) (n1 := 0x180) (n2 := 0x3b8)
    (n := 0x538) spF (bupd_intro (ptsToUninit (spF + 0xac8#64) 0x180))
    (bupd_uninit_join_off (o1 := 0xc48) (o2 := 0xc58) (n1 := 16) (n2 := 0x3a8) (n := 0x3b8) spF
      (bupd_intro (ptsToUninit (spF + 0xc48#64) 16))
      (bupd_intro (ptsToUninit (spF + 0xc58#64) 0x3a8)))
  have hu_a90 := bupd_uninit_join_off (o1 := 0xa90) (o2 := 0xaa8) (n1 := 24) (n2 := 0x558)
    (n := 0x570) spF hu_rk
    (bupd_uninit_join_off (o1 := 0xaa8) (o2 := 0xac0) (n1 := 24) (n2 := 0x540) (n := 0x558) spF
      hu_mk (bupd_uninit_join_off (o1 := 0xac0) (o2 := 0xac8) (n1 := 8) (n2 := 0x538) (n := 0x540)
        spF (bupd_intro (ptsToUninit (spF + 0xac0#64) 8)) hu_dec))
  have hu_all := bupd_uninit_join_zero (n1 := 0xa90) (n2 := 0x570) (n := 0x1000) spF
    (bupd_intro (ptsToUninit spF 0xa90)) hu_a90
  refine reaches_bupd_focus hu_all ?_ (hperm := by sep_frame; try exact Entails.rfl)
  have hout_pack := pack_epochOutOfRange_result (F := F) m.Block outPtr epMsg pad7 pad8 tail928
    hout_bnd hp7 hp8 ht928
  dsimp only [ptsToU64, ptsToU8, vecNoneNicheWord] at hout_pack
  have hpost' := hpost pa' hpa'
  exact states_recv_apply_ret rb stackNeed hsp16 hsp_bnd hstk hcode
    (by
      dsimp only [FrameSavedOwn]
      refine Entails.trans ?_
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hpost'))))
      refine Entails.trans ?_
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono hout_pack Entails.rfl)))))
      sep_frame; try sep_cancel) rfl

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks
