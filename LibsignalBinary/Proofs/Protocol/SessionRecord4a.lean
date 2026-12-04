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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c

/-!
# `PreviousSessionStates::next` Spec & Epilogues (`P063`, `Protocol.SessionRecord4a`)

Defines `PrevIterNextOutOwn` and `previousSessionStatesNextSpec`, and proves
`pack_empty_session_structure` plus the `P063` error and EOF epilogues for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  CodeAtomLoaded RODataAtomLoaded
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepExists_intro
  sepImp_mp_symm
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustVecU8SliceOwn VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step
  pure_eq_emp pack_rustVecU8Src ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSessionStructureAt
  varintErrPhys varintErrSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn prostDecodeErrLe_to_box4 prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeSubStack chainMergeSubStack_bounds
  reaches_materialize_any reaches_forget_any uninit_split
  prostDecodeErrLe_of_inner0
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  pack_empty_vec_u8 ptsTo_pair64_split
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionStatesNextAtom prevSessionDecodePhys prevSessionDecodeSlots
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] chainMergeSubStack

/-! ## 1. `P063` Output Representation, Budgets, & `AbiSpec` -/

/-- Niche word `-2` (`0xfffffffffffffffe`) encoding `Option::None` for
`Option<Result<SessionState, InvalidSessionError>>` (`344` B). -/
@[expose] def prevIterNoneWord : BitVec 64 := 0xfffffffffffffffe#64

/-- `344`-byte output of `PreviousSessionStates::next` at `outPtr`:
- `none`: iterator exhausted (`[outPtr] = -2`).
- `some (some sd)`: `Some(Ok(SessionState(sd)))` (`SessionStructureOwn` at `outPtr`).
- `some none`: `Some(Err(InvalidSessionError(&'static str)))` (`[outPtr] = -1`, non-null static
  `&str` at `[outPtr + 8 .. +24]`, plus `320` B trailing bytes). -/
@[expose] def PrevIterNextOutOwn (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) : Option (Option ProtoSessionData) → SepProp
  | none =>
    ptsToU64 outPtr .full prevIterNoneWord ∗
    ptsToUninit (outPtr + 8#64) 336
  | some (some sd) =>
    SessionStructureOwn block outPtr .full sd
  | some none =>
    ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8), ∃ₛ tail320 : List (BitVec 8),
      ⌜sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64 ∧
        tail320.length = 320⌝ ∗
      ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU64 (outPtr + 8#64) .full sPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (outPtr + 24#64) .full tail320 ∗
      ptsTo sPtr .discarded sBs

@[expose] def prevNextPhys : List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: _ => prevSessionDecodePhys raw

@[expose] def prevNextSlots : List (List (BitVec 8)) → Nat
  | [] => 0
  | raw :: _ => prevSessionDecodeSlots raw

@[expose] def PrevNextBounded : List (List (BitVec 8)) → Prop
  | [] => True
  | raw :: _ => raw.length ≤ PROTO_LEN_CAP

@[expose] def prevNextSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  512 + chainMergeSubStack 100 m

@[expose] def prevNextStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  752 + prevNextSubStack m

theorem prevNextSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    80 + 32 + m.mallocStackNeed ≤ prevNextSubStack m ∧
    96 + m.mallocStackNeed ≤ prevNextSubStack m ∧
    32 + m.mallocStackNeed ≤ prevNextSubStack m ∧
    128 + m.freeStackNeed ≤ prevNextSubStack m ∧
    32 + m.freeStackNeed ≤ prevNextSubStack m := by
  have hb := chainMergeSubStack_bounds 100 m (by decide)
  have h1 := hb.1; have h2 := hb.2.1; have h9 := hb.2.2.2.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.2
  unfold prevNextSubStack
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- `AbiSpec` for `P063` `PreviousSessionStates::next(outPtr @ x0, iterPtr @ x1)`. -/
@[expose] def previousSessionStatesNextSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (slice : List (List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := prevNextStackNeed m
  pre := fun rb =>
    let endPtr := curPtr + BitVec.ofNat 64 (24 * slice.length)
    ⌜rb.x0 = outPtr ∧ rb.x1 = iterPtr ∧
      outPtr.toNat + 344 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64 ∧
      24 * slice.length < 2 ^ 63 ∧ curPtr.toNat + 24 * slice.length ≤ 2 ^ 64 ∧
      PrevNextBounded slice ∧
      prevNextPhys slice ≤ physAvail ∧ prevNextSlots slice ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 344 ∗
    ptsToU64 iterPtr .full curPtr ∗
    ptsToU64 (iterPtr + 8#64) .full endPtr ∗
    RustVecU8SliceOwn m.Block curPtr dqSlice slice ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let endPtr := curPtr + BitVec.ofNat 64 (24 * slice.length)
    let nextCur := match slice with | [] => curPtr | _ :: _ => curPtr + 24#64
    let res := match slice with | [] => none | raw :: _ => some (decodeSessionStructureAt 100 raw)
    ∃ₛ pa sa : Nat,
      ⌜physAvail - prevNextPhys slice ≤ pa ∧ slotsAvail - prevNextSlots slice ≤ sa⌝ ∗
      PrevIterNextOutOwn m.Block outPtr res ∗
      ptsToU64 iterPtr .full nextCur ∗
      ptsToU64 (iterPtr + 8#64) .full endPtr ∗
      RustVecU8SliceOwn m.Block curPtr dqSlice slice ∗
      m.Heap pa sa

@[simp] theorem previousSessionStatesNextSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (outPtr iterPtr curPtr : BitVec 64)
    (dqSlice : Dfrac) (slice : List (List (BitVec 8))) (pa sa : Nat) :
    (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem previousSessionStatesNextSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (outPtr iterPtr curPtr : BitVec 64)
    (dqSlice : Dfrac) (slice : List (List (BitVec 8))) (pa sa : Nat) :
    (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Reusable `emptySessionData` Packing & `.rodata` Helpers -/

theorem cst16_off4e0_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off4e0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off4e0AtomId) .discarded cst16_off4e0Atom.bytes :=
  Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off4e0_le128 :
    leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
  decide

theorem lanon_169_extract (pl : LinkPlacement) :
    RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ⊢
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes :=
  Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem lanon_169_len :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes.length = 42 := by
  decide

theorem lanon_169_bound (pl : LinkPlacement) :
    RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ⊢
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId).toNat + 42 ≤ 2 ^ 64⌝ := by
  refine Entails.trans (Carbon.ObjLink.roDataAtomLoaded_bounds _ pl) ?_
  rw [← sepConj_emp ⌜_⌝]
  refine pure_sepConj_elim_left fun ⟨_, hb⟩ => ?_
  have hsize : lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.size = 42 := by decide
  have hid : lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id =
      lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId := rfl
  rw [hsize, hid] at hb
  rw [pure_eq_emp (by omega)]; exact Entails.rfl

theorem pack_empty_vec_chain (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hbd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 8#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      VecProtoChainOwn block p .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ bp, _) 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  simp only [↓reduceIte, List.length_nil, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl _, by decide, by decide,
    by decide, by decide, by decide⟩ (by sep_frame)

theorem ptsToU64_zero_to_u32_pair (p : BitVec 64) (_hbd : p.toNat + 8 ≤ 2 ^ 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have heq : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  dsimp only [ptsToU64, ptsToU32]
  rw [heq, ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by simp)]
  rfl

/-- Packs raw stack-initialized empty fields at `p` (`344` B) into
`SessionStructureOwn block p .full emptySessionData` (shared by `P063` and `P055`). -/
theorem pack_empty_session_structure (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tail96 tail40 tail24 : List (BitVec 8))
    (hp344 : p.toNat + 344 ≤ 2 ^ 64)
    (ht96 : tail96.length = 96) (ht40 : tail40.length = 40) (ht24 : tail24.length = 24) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
      ptsToU64 (p + 24#64) .full 0#64 ∗ ptsToU64 (p + 32#64) .full 1#64 ∗
      ptsToU64 (p + 40#64) .full 0#64 ∗
      ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU64 (p + 56#64) .full 1#64 ∗
      ptsToU64 (p + 64#64) .full 0#64 ∗
      ptsToU64 (p + 72#64) .full 0#64 ∗ ptsToU64 (p + 80#64) .full 8#64 ∗
      ptsToU64 (p + 88#64) .full 0#64 ∗
      ptsToU64 (p + 96#64) .full 0#64 ∗ ptsToU64 (p + 104#64) .full 1#64 ∗
      ptsToU64 (p + 112#64) .full 0#64 ∗
      ptsToU64 (p + 120#64) .full 0#64 ∗ ptsToU64 (p + 128#64) .full 1#64 ∗
      ptsToU64 (p + 136#64) .full 0#64 ∗
      ptsToU64 (p + 144#64) .full vecNoneNicheWord ∗ ptsTo (p + 152#64) .full tail96 ∗
      ptsToU64 (p + 248#64) .full vecNoneNicheWord ∗ ptsTo (p + 256#64) .full tail40 ∗
      ptsToU64 (p + 296#64) .full vecNoneNicheWord ∗ ptsTo (p + 304#64) .full tail24 ∗
      ptsToU64 (p + 328#64) .full 0#64 ∗ ptsToU64 (p + 336#64) .full 0#64) ⊢
    SessionStructureOwn block p .full emptySessionData := by
  have hb_off : ∀ k : Nat, k ≤ 336 → (p + BitVec.ofNat 64 k).toNat = p.toNat + k := fun k hk => by
    have hk64 : k < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
  have hv0 := pack_empty_vec_u8 block p (by omega)
  have hv1 := pack_empty_vec_u8 block (p + 24#64) (by have := hb_off 24 (by decide); omega)
  have hv2 := pack_empty_vec_u8 block (p + 48#64) (by have := hb_off 48 (by decide); omega)
  have hvc := pack_empty_vec_chain block (p + 72#64) (by have := hb_off 72 (by decide); omega)
  have hv4 := pack_empty_vec_u8 block (p + 96#64) (by have := hb_off 96 (by decide); omega)
  have hv5 := pack_empty_vec_u8 block (p + 120#64) (by have := hb_off 120 (by decide); omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hvc hv4 hv5
  have hu1 := ptsToU64_zero_to_u32_pair (p + 328#64) (by have := hb_off 328 (by decide); omega)
  have hu2 := ptsToU64_zero_to_u32_pair (p + 336#64) (by have := hb_off 336 (by decide); omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu1 hu2
  rw [hu1, hu2]
  sep_rw [hv0]; sep_rw [hv1]; sep_rw [hv2]; sep_rw [hvc]; sep_rw [hv4]; sep_rw [hv5]
  have hsc : (ptsToU64 (p + 144#64) .full vecNoneNicheWord ∗ ptsTo (p + 152#64) .full tail96) ⊢
      OptProtoChainOwn block (p + 144#64) .full none := by
    dsimp only [OptProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail96)
    rw [pure_eq_emp ⟨by have := hb_off 144 (by decide); omega, ht96⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hppk : (ptsToU64 (p + 248#64) .full vecNoneNicheWord ∗ ptsTo (p + 256#64) .full tail40) ⊢
      OptPendingPreKeyOwn block (p + 248#64) .full none := by
    dsimp only [OptPendingPreKeyOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    rw [pure_eq_emp ⟨by have := hb_off 248 (by decide); omega, ht40⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hpk : (ptsToU64 (p + 296#64) .full vecNoneNicheWord ∗ ptsTo (p + 304#64) .full tail24) ⊢
      OptPendingKyberOwn block (p + 296#64) .full none := by
    dsimp only [OptPendingKyberOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail24)
    rw [pure_eq_emp ⟨by have := hb_off 296 (by decide); omega, ht24⟩, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hsc]; sep_rw [hppk]; sep_rw [hpk]
  dsimp only [SessionStructureOwn, emptySessionData]
  rw [pure_eq_emp hp344, emp_sepConj]; sep_frame

/-! ## 3. `P063` Frame Invariant & Error / EOF / Key-Validation Stepping -/

@[expose] def P063SavedRegs (rb0 r : MachineRegs) : Prop :=
  r.sp = rb0.sp - 752#64 ∧ r.x29 = (rb0.sp - 752#64) + 688#64 ∧
  r.x19 = rb0.x0 ∧
  r.x23 = rb0.x23 ∧ r.x24 = rb0.x24 ∧ r.x25 = rb0.x25 ∧
  r.x26 = rb0.x26 ∧ r.x27 = rb0.x27 ∧ SimdCsEq rb0 r

theorem p063SavedRegs_upd (r' : MachineRegs) {rb0 r : MachineRegs}
    (hs : P063SavedRegs rb0 r)
    (hsp : r'.sp = rb0.sp - 752#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 752#64) + 688#64 := by rfl)
    (hx19 : r'.x19 = r.x19 := by rfl)
    (hx23 : r'.x23 = r.x23 := by rfl) (hx24 : r'.x24 = r.x24 := by rfl)
    (hx25 : r'.x25 = r.x25 := by rfl) (hx26 : r'.x26 = r.x26 := by rfl)
    (hx27 : r'.x27 = r.x27 := by rfl)
    (hsimd : r.simd = r'.simd := by rfl) :
    P063SavedRegs rb0 r' :=
  ⟨hsp, hx29, hx19.trans hs.2.2.1, hx23.trans hs.2.2.2.1, hx24.trans hs.2.2.2.2.1,
    hx25.trans hs.2.2.2.2.2.1, hx26.trans hs.2.2.2.2.2.2.1,
    hx27.trans hs.2.2.2.2.2.2.2.1, simdCsEq_upd hs.2.2.2.2.2.2.2.2 hsimd⟩

theorem p063SavedRegs_call {rb0 r r' rRet : MachineRegs}
    (hs : P063SavedRegs rb0 r) (hcs : CalleeSavedPreserved r' rRet)
    (hsp : r'.sp = rb0.sp - 752#64 := by rfl)
    (hx29 : r'.x29 = (rb0.sp - 752#64) + 688#64 := by rfl)
    (hx19 : r'.x19 = rb0.x0 := by rfl)
    (hx23 : r'.x23 = r.x23 := by rfl) (hx24 : r'.x24 = r.x24 := by rfl)
    (hx25 : r'.x25 = r.x25 := by rfl) (hx26 : r'.x26 = r.x26 := by rfl)
    (hx27 : r'.x27 = r.x27 := by rfl)
    (hsim_in : r.simd = r'.simd := by rfl) :
    P063SavedRegs rb0 { rRet with
      x19 := r'.x19, x20 := r'.x20, x21 := r'.x21, x22 := r'.x22,
      x23 := r'.x23, x24 := r'.x24, x25 := r'.x25, x26 := r'.x26,
      x27 := r'.x27, x28 := r'.x28, x29 := r'.x29, sp := r'.sp } :=
  ⟨hsp, hx29, hx19, hx23.trans hs.2.2.2.1, hx24.trans hs.2.2.2.2.1,
    hx25.trans hs.2.2.2.2.2.1, hx26.trans hs.2.2.2.2.2.2.1,
    hx27.trans hs.2.2.2.2.2.2.2.1,
    simdCsEq_upd (simdCsEq_step hs.2.2.2.2.2.2.2.2 hcs hsim_in) rfl⟩

@[expose] def P063SavedArea {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (iterPtr curPtr endPtr : BitVec 64) (dqSlice : Dfrac)
    (rest : List (List (BitVec 8))) (eCap : Nat) (rawBuf : BitVec 64)
    (rawLen : Nat) : SepProp :=
  StackBelow (rb0.sp - 752#64) (prevNextSubStack m) ∗
  ptsTo ((rb0.sp - 752#64) + 688#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo ((rb0.sp - 752#64) + 704#64) .full (leBytes64 rb0.x28) ∗
  ptsToUninit ((rb0.sp - 752#64) + 712#64) 8 ∗
  ptsTo ((rb0.sp - 752#64) + 720#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo ((rb0.sp - 752#64) + 736#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
  ptsToU64 iterPtr .full (curPtr + 24#64) ∗
  ptsToU64 (iterPtr + 8#64) .full endPtr ∗
  ptsToU64 curPtr dqSlice (BitVec.ofNat 64 eCap) ∗
  ptsToU64 (curPtr + 8#64) dqSlice rawBuf ∗
  ptsToU64 (curPtr + 16#64) dqSlice (BitVec.ofNat 64 rawLen) ∗
  (if eCap = 0 then emp
   else if dqSlice = .full then
     ptsToUninit (rawBuf + BitVec.ofNat 64 rawLen) (eCap - rawLen) ∗ m.Block rawBuf eCap
   else emp) ∗
  RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest

@[expose] def P063Post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (physOut slotsOut : Nat) : BitVec 64 → SepProp := fun pc' =>
  let slice := raw :: rest
  let endPtr := curPtr + BitVec.ofNat 64 (24 * slice.length)
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp (prevNextStackNeed m) ∗
    (∃ₛ pa sa : Nat,
      ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
      PrevIterNextOutOwn m.Block rb0.x0 (some (decodeSessionStructureAt 100 raw)) ∗
      ptsToU64 iterPtr .full (curPtr + 24#64) ∗
      ptsToU64 (iterPtr + 8#64) .full endPtr ∗
      RustVecU8SliceOwn m.Block curPtr dqSlice slice ∗
      m.Heap pa sa)

theorem p063_repack_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (curPtr rawBuf : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64) :
    (ptsToU64 curPtr dqSlice (BitVec.ofNat 64 eCap) ∗
      ptsToU64 (curPtr + 8#64) dqSlice rawBuf ∗
      ptsToU64 (curPtr + 16#64) dqSlice (BitVec.ofNat 64 raw.length) ∗
      ptsTo rawBuf dqSlice raw ∗
      (if eCap = 0 then emp
       else if dqSlice = .full then
         ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap
       else emp) ∗
      RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest) ⊢
    RustVecU8SliceOwn m.Block curPtr dqSlice (raw :: rest) := by
  dsimp only [RustVecU8SliceOwn, RustVecU8Own]
  simp only [← sepConj_assoc]
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) eCap)
  refine Entails.trans ?_ (sepExists_intro _ rawBuf)
  rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj]
  by_cases hc0 : eCap = 0
  · have hr0 : raw = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hr0; simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc0, ↓reduceIte, sepConj_assoc]; sep_frame

theorem p063_sp_facts {rb0 : MachineRegs} {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {m : MallocngIface onExit pl} (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat) :
    (rb0.sp - 752#64).toNat % 16 = 0 ∧ (rb0.sp - 752#64).toNat + 752 ≤ 2 ^ 64 := by
  have hle : 752#64 ≤ rb0.sp := by rw [BitVec.le_def]; change 752 ≤ rb0.sp.toNat; omega
  have hsub := BitVec.toNat_sub_of_le hle
  have hlt := rb0.sp.isLt
  change (rb0.sp - 752#64).toNat = rb0.sp.toNat - 752 at hsub
  exact ⟨by omega, by omega⟩

private theorem pack_prevIterNextOut_err (block : BitVec 64 → Nat → SepProp)
    (outPtr sPtr : BitVec 64) (sBs tail320 : List (BitVec 8))
    (hout16 : outPtr.toNat + 16 ≤ 2 ^ 64)
    (hsnz : sPtr ≠ 0#64) (hslen : sBs.length = 42)
    (hsbnd : sPtr.toNat + 42 ≤ 2 ^ 64) (ht320 : tail320.length = 320) :
    (ptsTo outPtr .full (leBytes64 vecNoneNicheWord ++ leBytes64 sPtr) ∗
      ptsTo (outPtr + 16#64) .full (leBytes64 42#64) ∗
      ptsTo (outPtr + 24#64) .full tail320 ∗
      ptsTo sPtr .discarded sBs) ⊢
    PrevIterNextOutOwn block outPtr (some none) := by
  rw [ptsTo_pair64_split outPtr vecNoneNicheWord sPtr hout16]
  dsimp only [PrevIterNextOutOwn]
  refine Entails.trans ?_ (sepExists_intro (fun sp => ∃ₛ sb, ∃ₛ tl, _) sPtr)
  refine Entails.trans ?_ (sepExists_intro (fun sb => ∃ₛ tl, _) sBs)
  refine Entails.trans ?_ (sepExists_intro _ tail320)
  rw [hslen]
  rw [pure_eq_emp ⟨hsnz, by decide, hsbnd, ht320⟩, emp_sepConj]
  sep_frame

set_option maxHeartbeats 400000 in
/-- Error cleanup epilogue at `+0x1dc..+0x22c`: drops stack `SessionStructure` and `DecodeError`,
writes `(-1, addr_169, 42)` + `320` B uninit into `outPtr`, restores frame, and returns. -/
theorem p063_err_drop_at_1dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (iterPtr curPtr rawBuf errPtr : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (sdErr : ProtoSessionData) (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat)
    (hout344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hres : decodeSessionStructureAt 100 raw = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : P063SavedRegs rb0 r) (hx0 : r.x0 = errPtr) :
    let endPtr := curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length)
    Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x1dc#64)
      (ctx ∗ regsOwn r ∗ P063SavedArea m rb0 iterPtr curPtr endPtr dqSlice rest eCap rawBuf raw.length ∗
        ptsToUninit (rb0.sp - 752#64) 320 ∗
        ptsToUninit (rb0.sp - 752#64 + 320#64) 16 ∗
        SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sdErr ∗
        ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
        ptsToUninit rb0.x0 344 ∗
        ptsTo rawBuf dqSlice raw ∗
        ProstDecodeErrLeOwn m.Block 3 errPtr ∗
        m.Heap paCur saCur)
      (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
  intro endPtr
  have hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl :=
    Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  refine Reaches.assert_pure
    (Entails.trans (by sep_cancel) (Entails.trans hro169 (lanon_169_bound pl)))
    fun hbnd169 => ?_
  obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
  have hst := prevNextSubStack_bounds m
  have hst_ss := hst.2.2.2.1; have hst_de := hst.2.2.2.2
  have hv1e4 := hpl.no_veneers prevSessionStatesNextAtom.id 0x1e4
  have hv1ec := hpl.no_veneers prevSessionStatesNextAtom.id 0x1ec
  have hv214 := hpl.no_veneers prevSessionStatesNextAtom.id 0x214
  have hbox := prostDecodeErrLe_to_box4 m.Block 3 errPtr
  sep_rw [hbox]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x0 := errPtr, x19 := rb0.x0, x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx19_r hx0; subst hsp_r hx29_r hx19_r hx0; rfl
  rw [hr_eq]; dsimp only [P063SavedArea]
  sym_steps to 0x1e4
  sym_call (drop_glue_session_structure_atom_ok m (rb0.sp - 752#64 + 336#64) sdErr
    paCur saCur hpl halloc hrt hm)
  have hs1 := p063SavedRegs_call hs ‹CalleeSavedPreserved _ _›
  sym_steps to 0x1ec
  sym_call (drop_glue_decode_error_box_atom_ok m errPtr 4 paCur saCur hpl halloc hrt hm)
  have hs2 := p063SavedRegs_call hs1 ‹CalleeSavedPreserved _ _›
  rw [show ptsToUninit (rb0.sp - 752#64 + 336#64) 344 =
        ptsToUninit (rb0.sp - 752#64 + 336#64) 320 ∗ ptsToUninit (rb0.sp - 752#64 + 656#64) 24 from
        uninit_split (rb0.sp - 752#64) 336 320 680 (by decide) (by omega),
      show ptsToUninit rb0.x0 344 =
        ptsToUninit rb0.x0 16 ∗ ptsToUninit (rb0.x0 + 16#64) 8 ∗ ptsToUninit (rb0.x0 + 24#64) 320 by
        rw [ptsToUninit_add (addr := rb0.x0) (m := 24) (n := 320) (by omega),
            ptsToUninit_add (addr := rb0.x0) (m := 16) (n := 8) (by omega), sepConj_assoc]]
  refine reaches_materialize_any (rb0.sp - 752#64 + 336#64) 320 (by sep_frame; exact Entails.rfl)
    fun u320 hu320 => ?_
  sym_steps to 0x214
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full u320) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full u320 hpl.runtime.sym_memcpy)
  have hpure_mc : u320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
      (rb0.x0 + 24#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
      (rb0.sp - 752#64 + 336#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
    change u320.length = 320 ∧ (rb0.x0 + 24#64).toNat + 320 ≤ 2 ^ 64 ∧
      (rb0.sp - 752#64 + 336#64).toNat + 320 ≤ 2 ^ 64
    refine ⟨hu320, ?_, ?_⟩
    · rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_add, show (336#64 : BitVec 64).toNat = 336 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sym_call hmemcpy
  have hs3 := p063SavedRegs_call hs2 ‹CalleeSavedPreserved _ _›
  rcases hs3 with ⟨_, _, _, hx23, hx24, hx25, hx26, hx27, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_steps to 0x22c
  rw [show prevNextSubStack m = prevNextStackNeed m - 752 by unfold prevNextStackNeed; omega]
  unfold P063Post; rw [hres]
  sym_stack_free; sym_ret
  have hrepack := p063_repack_slice m curPtr rawBuf dqSlice eCap raw rest hhdr hle hc63 hne hbnd
  sep_rw [hrepack]
  have hex169 : ctx ⊢ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId) .discarded
      lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes :=
    Entails.trans hro169 (lanon_169_extract pl)
  sep_rw [hex169]
  have hpack_out := pack_prevIterNextOut_err m.Block rb0.x0
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId)
    lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes u320
    (by omega) h169_nz lanon_169_len hbnd169 hu320
  sep_rw [hpack_out]
  sym_pack_post [paCur, saCur]

set_option maxHeartbeats 400000 in
/-- `+0x1d0..+0x22c`: stores non-owning `DecodeErrorKind` word `r.x8` at `sp`, calls
`DecodeError::from`, and runs `p063_err_drop_at_1dc`. -/
theorem p063_err_word_at_1d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (k : Nat)
    (iterPtr curPtr rawBuf kindWord : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (sdErr : ProtoSessionData) (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat)
    (hout344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hres : decodeSessionStructureAt 100 raw = none)
    (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa_out : physOut ≤ paCur - varintErrPhys) (hsa_out : slotsOut ≤ saCur - varintErrSlots)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : P063SavedRegs rb0 r) (hx8 : r.x8 = kindWord) :
    let endPtr := curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length)
    Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn r ∗ P063SavedArea m rb0 iterPtr curPtr endPtr dqSlice rest eCap rawBuf raw.length ∗
        ptsToUninit (rb0.sp - 752#64) 320 ∗
        ptsToUninit (rb0.sp - 752#64 + 320#64) 16 ∗
        SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sdErr ∗
        ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
        ptsToUninit rb0.x0 344 ∗
        ptsTo rawBuf dqSlice raw ∗
        m.Heap paCur saCur)
      (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
  intro endPtr
  obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
  have hst_from := (prevNextSubStack_bounds m).2.1
  have hv1d8 := hpl.no_veneers prevSessionStatesNextAtom.id 0x1d8
  have hu320 : ptsToUninit (rb0.sp - 752#64) 320 =
      (ptsToUninit (rb0.sp - 752#64) 8 ∗
       ptsToUninit (rb0.sp - 752#64 + 8#64) 40 ∗
       ptsToUninit (rb0.sp - 752#64 + 48#64) 272) := by
    rw [ptsToUninit_add (addr := rb0.sp - 752#64) (m := 48) (n := 272) (by omega),
        ptsToUninit_add (addr := rb0.sp - 752#64) (m := 8) (n := 40) (by omega), sepConj_assoc]
  rw [hu320]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x8 := kindWord, x19 := rb0.x0, x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx19_r hx8; subst hsp_r hx29_r hx19_r hx8; rfl
  rw [hr_eq]; dsimp only [P063SavedArea]
  sym_steps to 0x1d8
  refine reaches_materialize_any (rb0.sp - 752#64 + 8#64) 40 (by sep_frame; exact Entails.rfl)
    fun tail40 htail40 => ?_
  have hcomb : (ptsTo (rb0.sp - 752#64) .full (leBytes64 kindWord) ∗
      ptsTo (rb0.sp - 752#64 + 8#64) .full tail40) =
      ptsTo (rb0.sp - 752#64) .full (leBytes64 kindWord ++ tail40) := by
    have h := (ptsTo_append (addr := rb0.sp - 752#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [leBytes64, htail40])).symm
    rwa [show (leBytes64 kindWord).length = 8 by simp] at h
  sep_rw [Entails.of_eq hcomb]
  have hkind := prostKindNonOwning_of_word tail40 htail40 hk11 hkw
  unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
  have hpure_fr : rb0.sp - 752#64 = rb0.sp - 752#64 ∧
      (rb0.sp - 752#64).toNat + 48 ≤ 2 ^ 64 ∧
      (leBytes64 kindWord ++ tail40).length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, by omega, hkind.1, by omega, by omega⟩
  sym_call (hext.prost_err_from_ok (rb0.sp - 752#64) .full (leBytes64 kindWord ++ tail40) paCur saCur)
  have hs1 := p063SavedRegs_call hs ‹CalleeSavedPreserved _ _›
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 3 rb_ret.x0 (leBytes64 kindWord ++ tail40) hkind]
  refine reaches_forget_any (rb0.sp - 752#64) (leBytes64 kindWord ++ tail40) 48 hkind.1
    (by sep_frame; exact Entails.rfl) ?_
  have hu320' : (ptsToUninit (rb0.sp - 752#64) 48 ∗ ptsToUninit (rb0.sp - 752#64 + 48#64) 272) =
      ptsToUninit (rb0.sp - 752#64) 320 :=
    (ptsToUninit_add (addr := rb0.sp - 752#64) (m := 48) (n := 272) (by omega)).symm
  sym_bind_regs rDrop
  refine Reaches.mono_pre (by dsimp only [P063SavedArea]; sep_rw [Entails.of_eq hu320']; sep_frame)
    (p063_err_drop_at_1dc (r := rDrop) m rb0 iterPtr curPtr rawBuf rb_ret.x0 dqSlice eCap raw rest
      sdErr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
      hsp0 hsp752 hout344 hhdr hle hc63 hne hbnd hres (by omega) (by omega) h169_nz
      hpl hcode halloc hfmt hrt hm (p063SavedRegs_upd rDrop hs1) rfl)

private theorem forget_head24_tail320 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (sp0 w0 w1 w2 : BitVec 64) (tail320 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hsp0 : sp0.toNat + 752 ≤ 2 ^ 64) (ht320 : tail320.length = 320)
    (hex : P ⊢ ptsToU64 (sp0 + 336#64) .full w0 ∗ ptsToU64 (sp0 + 344#64) .full w1 ∗
      ptsToU64 (sp0 + 352#64) .full w2 ∗ ptsTo (sp0 + 360#64) .full tail320 ∗ F)
    (hk : Reaches onExit pc
      (ptsToUninit (sp0 + 336#64) 320 ∗ ptsToUninit (sp0 + 656#64) 24 ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hex ?_
  change Reaches onExit pc (ptsTo (sp0 + 336#64) .full (leBytes64 w0) ∗
    ptsTo (sp0 + 344#64) .full (leBytes64 w1) ∗ ptsTo (sp0 + 352#64) .full (leBytes64 w2) ∗
    ptsTo (sp0 + 360#64) .full tail320 ∗ F) post
  refine reaches_forget_any (sp0 + 336#64) (leBytes64 w0) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 344#64) (leBytes64 w1) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 352#64) (leBytes64 w2) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 360#64) tail320 320 ht320
    (by sep_frame; exact Entails.rfl) ?_
  have hmerge : (ptsToUninit (sp0 + 336#64) 8 ∗ ptsToUninit (sp0 + 344#64) 8 ∗
      ptsToUninit (sp0 + 352#64) 8 ∗ ptsToUninit (sp0 + 360#64) 320) =
      (ptsToUninit (sp0 + 336#64) 320 ∗ ptsToUninit (sp0 + 656#64) 24) := by
    rw [← uninit_split sp0 336 320 680 (by decide) (by omega),
        uninit_split sp0 336 24 680 (by decide) (by omega),
        uninit_split sp0 336 8 360 (by decide) (by omega),
        uninit_split sp0 344 8 360 (by decide) (by omega)]
    simp only [sepConj_assoc]
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hmerge]; sep_frame) hk

set_option maxHeartbeats 400000 in
/-- EOF success epilogue at `+0x170..+0x1a4 -> +0x200..+0x22c`: copies `SessionStructureOwn` into
`outPtr`, restores frame, and returns `PrevIterNextOutOwn m.Block rb0.x0 (some (some sd))`. -/
theorem p063_eof_at_170 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac)
    (eCap : Nat) (raw : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (sd : ProtoSessionData) (paCur saCur physOut slotsOut : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp752 : 752 + prevNextSubStack m ≤ rb0.sp.toNat)
    (hout344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hhdr : curPtr.toNat + 24 ≤ 2 ^ 64) (hle : raw.length ≤ eCap) (hc63 : eCap < 2 ^ 63)
    (hne : rawBuf ≠ 0#64) (hbnd : rawBuf.toNat + eCap ≤ 2 ^ 64)
    (hres : decodeSessionStructureAt 100 raw = some sd)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : P063SavedRegs rb0 r) :
    let endPtr := curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length)
    Reaches onExit (pl.atomAddr prevSessionStatesNextAtom.id + 0x170#64)
      (ctx ∗ regsOwn r ∗ P063SavedArea m rb0 iterPtr curPtr endPtr dqSlice rest eCap rawBuf raw.length ∗
        ptsToUninit (rb0.sp - 752#64) 320 ∗
        ptsToUninit (rb0.sp - 752#64 + 320#64) 16 ∗
        SessionStructureOwn m.Block (rb0.sp - 752#64 + 336#64) .full sd ∗
        ptsToU64 (rb0.sp - 752#64 + 680#64) .full (rb0.sp - 752#64 + 320#64) ∗
        ptsToUninit rb0.x0 344 ∗
        ptsTo rawBuf dqSlice raw ∗
        m.Heap paCur saCur)
      (P063Post m rb0 iterPtr curPtr dqSlice raw rest physOut slotsOut) := by
  intro endPtr
  obtain ⟨hsp_al, hf752⟩ := p063_sp_facts hsp0 hsp752
  have hv188 := hpl.no_veneers prevSessionStatesNextAtom.id 0x188
  have hv1a0 := hpl.no_veneers prevSessionStatesNextAtom.id 0x1a0
  have hv214 := hpl.no_veneers prevSessionStatesNextAtom.id 0x214
  have hst320 : 32 ≤ prevNextSubStack m := by have := (prevNextSubStack_bounds m).1; omega
  have hout24_320 : (rb0.x0 + 24#64).toNat + 320 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [sessionStructure_eq_head_tail320 m.Block (rb0.sp - 752#64 + 336#64) .full sd,
      show (rb0.sp - 752#64 + 336#64) + 0x18#64 = rb0.sp - 752#64 + 360#64 by bv_omega]
  sym_open_inv [RustVecU8Own] as ⟨sCap, sBuf, _, _, hsLe, hs63, hsNe, hsBnd⟩
  have hrel := reloc_sessionTail320 m.Block .full sd
    (rb0.sp - 752#64 + 360#64) (rb0.x0 + 24#64) hout24_320
  dsimp only at hrel
  sep_rw [hrel]
  sym_open_inv as ⟨tail320, htail320⟩
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full tail320) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok .full tail320 hpl.runtime.sym_memcpy)
  have hb336 : (rb0.sp - 752#64 + 336#64).toNat + 320 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (336#64 : BitVec 64).toNat = 336 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb360 : (rb0.sp - 752#64 + 360#64).toNat + 320 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (360#64 : BitVec 64).toNat = 360 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  have hr_eq : r = { r with
      x19 := rb0.x0, x29 := (rb0.sp - 752#64) + 688#64, sp := rb0.sp - 752#64 } := by
    cases r; dsimp only at hsp_r hx29_r hx19_r; subst hsp_r hx29_r hx19_r; rfl
  rw [hr_eq]; dsimp only [P063SavedArea]
  sym_steps to 0x188
  have hpure_mc1 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
      (rb0.sp - 752#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
      (rb0.sp - 752#64 + 360#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
    change tail320.length = 320 ∧ (rb0.sp - 752#64).toNat + 320 ≤ 2 ^ 64 ∧
      (rb0.sp - 752#64 + 360#64).toNat + 320 ≤ 2 ^ 64
    exact ⟨htail320, by omega, hb360⟩
  sym_call hmemcpy
  have hs1 := p063SavedRegs_call hs ‹CalleeSavedPreserved _ _›
  sym_steps to 0x190; sym_branch hcmn
  · exfalso; rw [ofNat64_add_one_ne_zero hs63] at hcmn; cases hcmn
  · refine forget_head24_tail320 (rb0.sp - 752#64) (BitVec.ofNat 64 sCap) sBuf
      (BitVec.ofNat 64 sd.localIdentityPublic.length) tail320 hf752 htail320
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1a0
    have hpure_mc2 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
        (rb0.sp - 752#64 + 336#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
        (rb0.sp - 752#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
      change tail320.length = 320 ∧ (rb0.sp - 752#64 + 336#64).toNat + 320 ≤ 2 ^ 64 ∧
        (rb0.sp - 752#64).toNat + 320 ≤ 2 ^ 64
      exact ⟨htail320, hb336, by omega⟩
    sym_call hmemcpy
    have hs2 := p063SavedRegs_call hs1 ‹CalleeSavedPreserved _ _›
    rw [show ptsToUninit rb0.x0 344 =
          ptsToUninit rb0.x0 16 ∗ ptsToUninit (rb0.x0 + 16#64) 8 ∗ ptsToUninit (rb0.x0 + 24#64) 320 by
          rw [ptsToUninit_add (addr := rb0.x0) (m := 24) (n := 320) (by omega),
              ptsToUninit_add (addr := rb0.x0) (m := 16) (n := 8) (by omega), sepConj_assoc]]
    sym_steps to 0x214
    have hpure_mc3 : tail320.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ∧
        (rb0.x0 + 24#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 ∧
        (rb0.sp - 752#64 + 336#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 320#64)).toNat ≤ 2 ^ 64 := by
      change tail320.length = 320 ∧ (rb0.x0 + 24#64).toNat + 320 ≤ 2 ^ 64 ∧
        (rb0.sp - 752#64 + 336#64).toNat + 320 ≤ 2 ^ 64
      exact ⟨htail320, hout24_320, hb336⟩
    sym_call hmemcpy
    have hs3 := p063SavedRegs_call hs2 ‹CalleeSavedPreserved _ _›
    rcases hs3 with ⟨_, _, _, hx23, hx24, hx25, hx26, hx27, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    sym_steps to 0x22c
    rw [show prevNextSubStack m = prevNextStackNeed m - 752 by unfold prevNextStackNeed; omega]
    unfold P063Post; rw [hres]
    sym_stack_free; sym_ret
    have hrepack := p063_repack_slice m curPtr rawBuf dqSlice eCap raw rest hhdr hle hc63 hne hbnd
    sep_rw [hrepack]
    have hwand : (ptsTo (rb0.x0 + 24#64) .full tail320 ∗
        (ptsTo (rb0.x0 + 24#64) .full tail320 -∗ SessionTail320Own m.Block (rb0.x0 + 24#64) .full sd)) ⊢
        SessionTail320Own m.Block (rb0.x0 + 0x18#64) .full sd :=
      sepImp_mp_symm _ _
    sep_rw [hwand]
    rw [ptsTo_pair64_split rb0.x0 (BitVec.ofNat 64 sCap) sBuf (by omega),
        show ptsTo (rb0.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) from rfl]
    have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := rb0.x0) (bufPtr := sBuf)
      (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic)
      ⟨by omega, hsLe, hs63, hsNe, hsBnd⟩
    sep_rw [hpack_li]
    dsimp only [PrevIterNextOutOwn]
    rw [sessionStructure_eq_head_tail320 m.Block rb0.x0 .full sd]
    sym_pack_post [paCur, saCur]

end LibsignalBinary.Proofs.Protocol.SessionRecord4a
