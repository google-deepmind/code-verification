/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-!
# `PreviousSessionStates::next` Spec & Empty-Session Packer (`P063`, `Protocol.SessionRecord4a`)

Defines `PrevIterNextOutOwn` and `previousSessionStatesNextSpec`, and proves
`pack_empty_session_structure` plus `.rodata` helpers for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec Dfrac SepProp Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  RODataAtomLoaded
  ptsTo_append
  sepExists_intro
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_emp emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8SliceOwn VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSessionStructureAt
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack chainMergeSubStack_bounds
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (pack_empty_vec_u8)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionDecodePhys prevSessionDecodeSlots
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId
)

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

#derive_abi_frames previousSessionStatesNextSpec

/-! ## 2. Reusable `emptySessionData` Packing & `.rodata` Helpers -/

theorem cst16_off4e0_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off4e0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off4e0AtomId) .discarded cst16_off4e0Atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off4e0_le128 :
    leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 vecNoneNicheWord := by
  decide

theorem lanon_169_extract (pl : LinkPlacement) :
    RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ⊢
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId) .discarded
        lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes :=
  AtomSep.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem lanon_169_len :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes.length = 42 := by
  decide

theorem lanon_169_bound (pl : LinkPlacement) :
    RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl ⊢
      ⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId).toNat + 42 ≤ 2 ^ 64⌝ := by
  refine Entails.trans (AtomSep.ObjLink.roDataAtomLoaded_bounds _ pl) ?_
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

end LibsignalBinary.Proofs.Protocol.SessionRecord4a
