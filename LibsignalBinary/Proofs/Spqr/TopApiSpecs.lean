/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` Placement & Internal Callee `AbiSpec` Contracts (`TopApiSpecs`)

Placement invariants, persistent code/`.rodata` context, saved frame representation, and internal
`Message::deserialize` / `Chain` callee `AbiSpec` contracts for **Export 32** (`spqr::recv`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiSpecs

open Arm64
open Carbon (
  AbiSpec SepProp SepPersistent Dfrac MachineRegs
  ptsTo ptsToU8 ptsToUninit StackBelow
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Direction Epoch EpochSecret ChainParamsPB ChainPB Chain
  VersionNegotiationPB Message Error SpqrApiResult
  spqrPolyApi spqrHkdfWith chainFrom
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrRecvSym extMaxLogLevelFilterSym
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn
  MessageOwn SpqrErrorOwn ChainResultOwn ByteVecResultOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom)
open LibsignalBinary.Generated.Spqr (
  cst16_offa0Atom cst16_offb0Atom
  rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message11deserializeAtom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom
)

/-! ## 1. Atom Abbreviations, Placement (`SpqrTopApiPlacement`), & Persistent Code Context -/

abbrev msgDeserializeAtom :=
  rNvMs2_NtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB7_7Message11deserializeAtom

abbrev dropGluePbInnerStateAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6option6OptionNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state10InnerStateEEB14Atom

abbrev dropGlueStatesAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states6StatesEBIAtom

/-- Symbol-binding, global-alignment, and veneer invariants for `spqr::recv` (`spqrRecvAtom`). -/
structure SpqrTopApiPlacement (pl : LinkPlacement) : Prop where
  sym_recv : pl.symAddr spqrRecvSym = pl.atomAddr spqrRecvAtom.id := by decide
  max_log_align : (pl.symAddr extMaxLogLevelFilterSym).toNat % 8 = 0 := by decide
  max_log_bound : (pl.symAddr extMaxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 48 := by decide
  ven_0x144 : pl.veneerAt spqrRecvAtom.id 0x144 = none := by decide
  ven_0x194 : pl.veneerAt spqrRecvAtom.id 0x194 = none := by decide
  ven_0x208 : pl.veneerAt spqrRecvAtom.id 0x208 = none := by decide
  ven_0x2a4 : pl.veneerAt spqrRecvAtom.id 0x2a4 = none := by decide
  ven_0x2e0 : pl.veneerAt spqrRecvAtom.id 0x2e0 = none := by decide
  ven_0x324 : pl.veneerAt spqrRecvAtom.id 0x324 = none := by decide
  ven_0x360 : pl.veneerAt spqrRecvAtom.id 0x360 = none := by decide
  ven_0x36c : pl.veneerAt spqrRecvAtom.id 0x36c = none := by decide
  ven_0x3bc : pl.veneerAt spqrRecvAtom.id 0x3bc = none := by decide
  ven_0x3d4 : pl.veneerAt spqrRecvAtom.id 0x3d4 = none := by decide
  ven_0x3ec : pl.veneerAt spqrRecvAtom.id 0x3ec = none := by decide
  ven_0x400 : pl.veneerAt spqrRecvAtom.id 0x400 = none := by decide
  ven_0x414 : pl.veneerAt spqrRecvAtom.id 0x414 = none := by decide
  ven_0x518 : pl.veneerAt spqrRecvAtom.id 0x518 = none := by decide
  ven_0x52c : pl.veneerAt spqrRecvAtom.id 0x52c = none := by decide
  ven_0x594 : pl.veneerAt spqrRecvAtom.id 0x594 = none := by decide
  ven_0x618 : pl.veneerAt spqrRecvAtom.id 0x618 = none := by decide
  ven_0x66c : pl.veneerAt spqrRecvAtom.id 0x66c = none := by decide
  ven_0x6a8 : pl.veneerAt spqrRecvAtom.id 0x6a8 = none := by decide
  ven_0x6d0 : pl.veneerAt spqrRecvAtom.id 0x6d0 = none := by decide
  ven_0x700 : pl.veneerAt spqrRecvAtom.id 0x700 = none := by decide
  ven_0x748 : pl.veneerAt spqrRecvAtom.id 0x748 = none := by decide
  ven_0x7bc : pl.veneerAt spqrRecvAtom.id 0x7bc = none := by decide
  ven_0x7d4 : pl.veneerAt spqrRecvAtom.id 0x7d4 = none := by decide
  ven_0x804 : pl.veneerAt spqrRecvAtom.id 0x804 = none := by decide
  ven_0x80c : pl.veneerAt spqrRecvAtom.id 0x80c = none := by decide
  ven_0x83c : pl.veneerAt spqrRecvAtom.id 0x83c = none := by decide
  ven_0x8a8 : pl.veneerAt spqrRecvAtom.id 0x8a8 = none := by decide
  ven_0x924 : pl.veneerAt spqrRecvAtom.id 0x924 = none := by decide
  ven_0x950 : pl.veneerAt spqrRecvAtom.id 0x950 = none := by decide
  ven_0x9a8 : pl.veneerAt spqrRecvAtom.id 0x9a8 = none := by decide
  ven_0x9e0 : pl.veneerAt spqrRecvAtom.id 0x9e0 = none := by decide
  ven_0x9ec : pl.veneerAt spqrRecvAtom.id 0x9ec = none := by decide
  ven_0xa08 : pl.veneerAt spqrRecvAtom.id 0xa08 = none := by decide
  ven_0xa2c : pl.veneerAt spqrRecvAtom.id 0xa2c = none := by decide
  ven_0xa4c : pl.veneerAt spqrRecvAtom.id 0xa4c = none := by decide
  ven_0xa64 : pl.veneerAt spqrRecvAtom.id 0xa64 = none := by decide
  ven_0xa78 : pl.veneerAt spqrRecvAtom.id 0xa78 = none := by decide
  ven_0xa84 : pl.veneerAt spqrRecvAtom.id 0xa84 = none := by decide
  ven_0xb08 : pl.veneerAt spqrRecvAtom.id 0xb08 = none := by decide
  ven_0xb48 : pl.veneerAt spqrRecvAtom.id 0xb48 = none := by decide
  ven_0xb50 : pl.veneerAt spqrRecvAtom.id 0xb50 = none := by decide
  ven_0xb68 : pl.veneerAt spqrRecvAtom.id 0xb68 = none := by decide
  ven_0xb7c : pl.veneerAt spqrRecvAtom.id 0xb7c = none := by decide

/-- Persistent `.text` + `.rodata` bundle directly owned by `TopApi` (`spqr::recv`). -/
@[expose] def SpqrTopApiCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded spqrRecvAtom pl ∗
  RODataAtomLoaded cst16_offa0Atom pl ∗
  RODataAtomLoaded cst16_offb0Atom pl

instance instSepPersistentSpqrTopApiCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrTopApiCodeCtx pl) := by
  unfold SpqrTopApiCodeCtx
  infer_instance

/-- Saved callee-saved GPR frame at `[spF + 0x1320 .. spF + 0x1380)` (`spF = rb.sp - 0x1380`)
plus `StackBelow spF (stackNeed - 0x1380)` for `spqr::recv`. -/
@[expose] def RecvFrameSavedOwn (rb : MachineRegs) (stackNeed : Nat) : SepProp :=
  ptsTo (rb.sp - 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 0x50#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 0x40#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 0x30#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 0x20#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 0x10#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  StackBelow (rb.sp - 0x1380#64) (stackNeed - 0x1380)

/-! ## 2. Internal `Message::deserialize` & `Chain` Callee `AbiSpec` Contracts -/

/-- `Result<Message, spqr::Error>` (`0x30 = 48` B at `outPtr`, align `8`) returned at `x0` by
`Message::deserialize`. -/
@[expose] def MessageDeserializeOutOwn (outPtr : BitVec 64) (dq : Dfrac)
    (res : Except Error (Message spqrPolyApi)) : SepProp :=
  match res with
  | .ok msg => MessageOwn outPtr dq msg
  | .error err =>
    ∃ₛ p0 p1 p2 : List (BitVec 8),
      ⌜outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ p0.length = 8 ∧ p1.length = 7 ∧ p2.length = 8⌝ ∗
      ptsTo outPtr dq p0 ∗
      ptsToU8 (outPtr + 8#64) dq 0xff#8 ∗
      ptsTo (outPtr + 9#64) dq p1 ∗
      SpqrErrorOwn (outPtr + 0x10#64) dq err ∗
      ptsTo (outPtr + 0x28#64) dq p2

/-- ABI contract for `Message::deserialize(outPtr @ x0, epoch @ x1, remPtr @ x2, remLen @ x3)`. -/
@[expose] def messageDeserializeSpec (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = epoch ∧ rb.x2 = remPtr ∧ rb.x3 = BitVec.ofNat 64 rem.length ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      rem.length < 2 ^ 63 ∧
      (rem ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64) ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x30 ∗
    ptsTo remPtr dqRem rem ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      MessageDeserializeOutOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗
      ptsTo remPtr dqRem rem ∗
      heap physAfter slotsAfter

@[simp]
theorem messageDeserializeSpec_frameX16 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa sa pn sn stn : Nat) :
    (messageDeserializeSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem messageDeserializeSpec_frameX30 (heap : Nat → Nat → SepProp)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa sa pn sn stn : Nat) :
    (messageDeserializeSpec heap outPtr remPtr dqRem epoch rem pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `Chain::from_pb(pbPtr @ x0, sretPtr @ x8)` (`spqrChainFromPbSym`). -/
@[expose] def chainFromPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = pbPtr ∧ rb.x8 = sretPtr ∧
      pbPtr.toNat + 0x50 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ChainPBOwn block pbPtr .full pb ∗
    ptsToUninit sretPtr 0x58 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗
      ptsToUninit pbPtr 0x50 ∗
      heap physAfter slotsAfter

@[simp]
theorem chainFromPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (pa sa pn sn stn : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainFromPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pbPtr sretPtr : BitVec 64) (pb : ChainPB)
    (pa sa pn sn stn : Nat) :
    (chainFromPbSpec heap block pbPtr sretPtr pb pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `Chain::new(sretPtr @ x0, akPtr @ x1, akLen @ x2, dir @ w3, mj @ w4, mo @ w5)`. -/
@[expose] def chainNewSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
    (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = akPtr ∧ rb.x2 = BitVec.ofNat 64 ak.length ∧
      BitVec.truncate 32 rb.x3 = dir.toI32 ∧
      BitVec.truncate 32 rb.x4 = cp.maxJump ∧
      BitVec.truncate 32 rb.x5 = cp.maxOooKeys ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      akPtr ≠ 0#64 ∧ ak.length < 2 ^ 63 ∧ akPtr.toNat + ak.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    ptsTo akPtr dqAk ak ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainResultOwn block sretPtr .full (Chain.new (spqrHkdfWith F) ak dir cp) ∗
      ptsTo akPtr dqAk ak ∗
      heap physAfter slotsAfter

@[simp]
theorem chainNewSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
    (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB)
    (pa sa pn sn stn : Nat) :
    (chainNewSpec F heap block sretPtr akPtr dqAk ak dir cp pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainNewSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr akPtr : BitVec 64) (dqAk : Dfrac)
    (ak : List (BitVec 8)) (dir : Direction) (cp : ChainParamsPB)
    (pa sa pn sn stn : Nat) :
    (chainNewSpec F heap block sretPtr akPtr dqAk ak dir cp pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Optional borrowed `VersionNegotiationPB` reference passed via `optVnPtr @ x2` to `chain_from`. -/
@[expose] def OptVnRefOwn (block : BitVec 64 → Nat → SepProp)
    (optVnPtr : BitVec 64) (dqVn : Dfrac) (optVn : Option VersionNegotiationPB) : SepProp :=
  match optVn with
  | none => ⌜optVnPtr = 0#64⌝
  | some vn =>
    ⌜optVnPtr ≠ 0#64 ∧ optVnPtr.toNat % 8 = 0⌝ ∗
    VersionNegotiationPBOwn block optVnPtr dqVn vn

/-- ABI contract for `spqr::chain_from(sretPtr @ x0, optChainPtr @ x1, optVnPtr @ x2)`. -/
@[expose] def chainFromSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
    (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = optChainPtr ∧ rb.x2 = optVnPtr ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      optChainPtr ≠ 0#64 ∧ optChainPtr.toNat % 8 = 0 ∧ optChainPtr.toNat + 0x50 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    OptChainPBOwn block optChainPtr .full optChain ∗
    OptVnRefOwn block optVnPtr dqVn optVn ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainResultOwn block sretPtr .full (chainFrom (spqrHkdfWith F) optChain optVn) ∗
      ptsToUninit optChainPtr 0x50 ∗
      OptVnRefOwn block optVnPtr dqVn optVn ∗
      heap physAfter slotsAfter

@[simp]
theorem chainFromSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
    (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (pa sa pn sn stn : Nat) :
    (chainFromSpec F heap block sretPtr optChainPtr optVnPtr dqVn optChain optVn
      pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainFromSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr optChainPtr optVnPtr : BitVec 64) (dqVn : Dfrac)
    (optChain : Option ChainPB) (optVn : Option VersionNegotiationPB)
    (pa sa pn sn stn : Nat) :
    (chainFromSpec F heap block sretPtr optChainPtr optVnPtr dqVn optChain optVn
      pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `Chain::into_pb(selfPtr @ x0, sretPtr @ x8)` (`spqrChainIntoPbSym`),
compatible via `AbiCallOk.conseq` with `ChainIntoPbLoop.chainIntoPbSpec`. -/
@[expose] def chainIntoPbCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x50 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      112 * ch.links.length ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ChainOwn block selfPtr .full ch ∗
    ptsToUninit sretPtr 0x50 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainPBOwn block sretPtr .full ch.intoPb ∗
      ptsToUninit selfPtr 0x58 ∗
      heap physAfter slotsAfter

@[simp]
theorem chainIntoPbCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (pa sa pn sn stn : Nat) :
    (chainIntoPbCallSpec heap block selfPtr sretPtr ch pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainIntoPbCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain)
    (pa sa pn sn stn : Nat) :
    (chainIntoPbCallSpec heap block selfPtr sretPtr ch pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- ABI contract for `Chain::add_epoch(selfPtr @ x0, esPtr @ x1)` (`spqrChainAddEpochSym`). -/
@[expose] def chainAddEpochSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = esPtr ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      esPtr ≠ 0#64 ∧ esPtr.toNat % 8 = 0 ∧ esPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      ch.addEpoch (spqrHkdfWith F) es = .ok ch' ∧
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

@[simp]
theorem chainAddEpochSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (pa sa pn sn stn : Nat) :
    (chainAddEpochSpec F heap block selfPtr esPtr ch ch' es pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainAddEpochSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret)
    (pa sa pn sn stn : Nat) :
    (chainAddEpochSpec F heap block selfPtr esPtr ch ch' es pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Combined postcondition of `Chain::recv_key(sretPtr @ x0, selfPtr @ x1, epoch @ x2, idx @ w3)`. -/
@[expose] def ChainRecvKeyPostOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64)
    (res : SpqrApiResult (Chain × List (BitVec 8))) : SepProp :=
  match res with
  | .ok (ch', rawKey) =>
    ByteVecResultOwn block sretPtr .full (.ok rawKey) ∗
    ChainOwn block selfPtr .full ch'
  | .error (.err err) =>
    ∃ₛ chErr : Chain,
      ByteVecResultOwn block sretPtr .full (.error err) ∗
      ChainOwn block selfPtr .full chErr
  | .error (.panic _) => ⌜False⌝

/-- ABI contract for `Chain::recv_key(sretPtr @ x0, selfPtr @ x1, epoch @ x2, index @ w3)`. -/
@[expose] def chainRecvKeySpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : Epoch) (index : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let res := SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) epoch index)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧
      BitVec.truncate 32 rb.x3 = index ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      !res.isPanic ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x20 ∗
    ChainOwn block selfPtr .full ch ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChainRecvKeyPostOwn block sretPtr selfPtr
        (SpqrApiResult.ofChainResult (ch.recvKey (spqrHkdfWith F) epoch index)) ∗
      heap physAfter slotsAfter

@[simp]
theorem chainRecvKeySpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : Epoch) (index : BitVec 32)
    (pa sa pn sn stn : Nat) :
    (chainRecvKeySpec F heap block sretPtr selfPtr ch epoch index pa sa pn sn stn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem chainRecvKeySpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (ch : Chain) (epoch : Epoch) (index : BitVec 32)
    (pa sa pn sn stn : Nat) :
    (chainRecvKeySpec F heap block sretPtr selfPtr ch epoch index pa sa pn sn stn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Spqr.TopApiSpecs
