/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::into_pb` Placement, Budgets, & Callee Interface (`StatesIntoPbBase`)

Shared placement bundle, persistent `.text`/`.rodata` context, heap/stack budget definitions,
`ct1` bound predicate, and callee dependency bundle for `States::into_pb` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesIntoPbBase

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (spqrStatesIntoPbSym extMemcpySym)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyEncoderIntoPbCallSpec polyDecoderIntoPbCallSpec)
open LibsignalBinary.Generated.Spqr (
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom
)

/-! ## 1. Atom Abbreviations, Placement Bundle, & Persistent Code/Jump-Table Context -/

abbrev statesIntoPbAtom :=
  rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom

abbrev statesIntoPbJtAtom :=
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7into_pbAtom

abbrev polyEncoderIntoPbAtom :=
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7into_pbAtom

abbrev polyDecoderIntoPbAtom :=
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7into_pbAtom

/-- Placement and veneer invariants for `States::into_pb` (`spqrStatesIntoPbSym`). -/
structure SpqrStatesIntoPbPlacement (pl : LinkPlacement) : Prop where
  sym_states_into_pb :
    pl.symAddr spqrStatesIntoPbSym = pl.atomAddr statesIntoPbAtom.id := by decide
  ven_09c : pl.veneerAt statesIntoPbAtom.id 0x09c = none := by decide
  ven_0f8 : pl.veneerAt statesIntoPbAtom.id 0x0f8 = none := by decide
  ven_174 : pl.veneerAt statesIntoPbAtom.id 0x174 = none := by decide
  ven_1ac : pl.veneerAt statesIntoPbAtom.id 0x1ac = none := by decide
  ven_1bc : pl.veneerAt statesIntoPbAtom.id 0x1bc = none := by decide
  ven_1d0 : pl.veneerAt statesIntoPbAtom.id 0x1d0 = none := by decide
  ven_1f0 : pl.veneerAt statesIntoPbAtom.id 0x1f0 = none := by decide
  ven_24c : pl.veneerAt statesIntoPbAtom.id 0x24c = none := by decide
  ven_258 : pl.veneerAt statesIntoPbAtom.id 0x258 = none := by decide
  ven_328 : pl.veneerAt statesIntoPbAtom.id 0x328 = none := by decide
  ven_37c : pl.veneerAt statesIntoPbAtom.id 0x37c = none := by decide
  ven_3e4 : pl.veneerAt statesIntoPbAtom.id 0x3e4 = none := by decide
  ven_464 : pl.veneerAt statesIntoPbAtom.id 0x464 = none := by decide
  ven_494 : pl.veneerAt statesIntoPbAtom.id 0x494 = none := by decide
  ven_4e8 : pl.veneerAt statesIntoPbAtom.id 0x4e8 = none := by decide
  ven_53c : pl.veneerAt statesIntoPbAtom.id 0x53c = none := by decide
  ven_5c4 : pl.veneerAt statesIntoPbAtom.id 0x5c4 = none := by decide
  ven_6ac : pl.veneerAt statesIntoPbAtom.id 0x6ac = none := by decide
  ven_6b4 : pl.veneerAt statesIntoPbAtom.id 0x6b4 = none := by decide
  ven_6c4 : pl.veneerAt statesIntoPbAtom.id 0x6c4 = none := by decide
  ven_6d8 : pl.veneerAt statesIntoPbAtom.id 0x6d8 = none := by decide
  ven_6e4 : pl.veneerAt statesIntoPbAtom.id 0x6e4 = none := by decide
  ven_6f4 : pl.veneerAt statesIntoPbAtom.id 0x6f4 = none := by decide
  ven_708 : pl.veneerAt statesIntoPbAtom.id 0x708 = none := by decide
  ven_758 : pl.veneerAt statesIntoPbAtom.id 0x758 = none := by decide
  ven_76c : pl.veneerAt statesIntoPbAtom.id 0x76c = none := by decide
  ven_830 : pl.veneerAt statesIntoPbAtom.id 0x830 = none := by decide
  ven_840 : pl.veneerAt statesIntoPbAtom.id 0x840 = none := by decide
  ven_84c : pl.veneerAt statesIntoPbAtom.id 0x84c = none := by decide
  ven_910 : pl.veneerAt statesIntoPbAtom.id 0x910 = none := by decide
  ven_920 : pl.veneerAt statesIntoPbAtom.id 0x920 = none := by decide

/-- Persistent `.text` + `.rodata` jump-table context for `States::into_pb`. -/
@[expose] def SpqrStatesIntoPbCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded statesIntoPbAtom pl ∗
  RODataAtomLoaded statesIntoPbJtAtom pl

instance instSepPersistentSpqrStatesIntoPbCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrStatesIntoPbCodeCtx pl) := by
  unfold SpqrStatesIntoPbCodeCtx
  infer_instance

/-! ## 2. Heap/Stack Budgets, `ct1` Bound, & Callee Dependency Bundle -/

/-- Physical heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

/-- Exact per-variant physical heap requirement of `States::into_pb`. -/
@[expose] def statesIntoPbPhysNeed {F : ShaCompress}
    (encPhys : PolyEncoder → Nat) (decPhys : PolyDecoder → Nat)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .keysUnsampled _ => 0
  | .keysSampled s => encPhys s.sending_hdr
  | .headerSent s => encPhys s.sending_ek + decPhys s.receiving_ct1
  | .ct1Received s => encPhys s.sending_ek
  | .ekSentCt1Received s => decPhys s.receiving_ct2
  | .noHeaderReceived s => decPhys s.receiving_hdr
  | .headerReceived s => decPhys s.receiving_ek
  | .ct1Sampled s =>
    optAllocPhysCost s.uc.ct1.length + encPhys s.sending_ct1 + decPhys s.receiving_ek
  | .ekReceivedCt1Sampled s =>
    optAllocPhysCost s.uc.ct1.length + encPhys s.sending_ct1
  | .ct1Acknowledged s =>
    optAllocPhysCost s.uc.ct1.length + decPhys s.receiving_ek
  | .ct2Sampled s => encPhys s.sending_ct2

/-- Exact per-variant VMA-slot requirement of `States::into_pb`. -/
@[expose] def statesIntoPbSlotsNeed {F : ShaCompress}
    (encSlots : PolyEncoder → Nat) (decSlots : PolyDecoder → Nat)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .keysUnsampled _ => 0
  | .keysSampled s => encSlots s.sending_hdr
  | .headerSent s => encSlots s.sending_ek + decSlots s.receiving_ct1
  | .ct1Received s => encSlots s.sending_ek
  | .ekSentCt1Received s => decSlots s.receiving_ct2
  | .noHeaderReceived s => decSlots s.receiving_hdr
  | .headerReceived s => decSlots s.receiving_ek
  | .ct1Sampled s =>
    optAllocSlotsCost s.uc.ct1.length + encSlots s.sending_ct1 + decSlots s.receiving_ek
  | .ekReceivedCt1Sampled s =>
    optAllocSlotsCost s.uc.ct1.length + encSlots s.sending_ct1
  | .ct1Acknowledged s =>
    optAllocSlotsCost s.uc.ct1.length + decSlots s.receiving_ek
  | .ct2Sampled s => encSlots s.sending_ct2

/-- Stack requirement of `States::into_pb` (`0x5f0 = 1520` B frame + max callee stack). -/
@[expose] def statesIntoPbStackNeed
    (encStackNeed decStackNeed allocStackNeed deallocStackNeed : Nat) : Nat :=
  0x5f0 + Nat.max 16
    (Nat.max (Nat.max encStackNeed decStackNeed)
      (Nat.max allocStackNeed deallocStackNeed))

/-- Allocation bound on `ct1` in the three `SendCt` variants where `States::into_pb` reallocates
`ct1` (`CIPHERTEXT1_SIZE = 960 ≤ MAX_MALLOC_REQ` on all protocol states). -/
@[expose] def statesIntoPbCt1Bounded {F : ShaCompress}
    (st : States spqrPolyApi (spqrAuthApi F)) : Prop :=
  match st with
  | .ct1Sampled s => s.uc.ct1.length ≤ MAX_MALLOC_REQ
  | .ekReceivedCt1Sampled s => s.uc.ct1.length ≤ MAX_MALLOC_REQ
  | .ct1Acknowledged s => s.uc.ct1.length ≤ MAX_MALLOC_REQ
  | _ => True

/-- Callee contract bundle for `States::into_pb`. -/
structure StatesIntoPbDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  encPhys : PolyEncoder → Nat
  encSlots : PolyEncoder → Nat
  decPhys : PolyDecoder → Nat
  decSlots : PolyDecoder → Nat
  encStackNeed : Nat
  decStackNeed : Nat
  allocStackNeed : Nat
  deallocStackNeed : Nat
  memcpy_ok : ∀ bs : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec .full bs)
  shim_ok :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ physAvail slotsAvail : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)
  dealloc_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail deallocStackNeed)
  enc_into_pb_ok : ∀ (outPtr selfPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat),
    outPtr.toNat + 0x38 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    selfPtr.toNat + 0x190 ≤ 2 ^ 64 → selfPtr.toNat % 8 = 0 →
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr enc
        pa sa (encPhys enc) (encSlots enc) encStackNeed)
  dec_into_pb_ok : ∀ (outPtr selfPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat),
    outPtr.toNat + 0x28 ≤ 2 ^ 64 → outPtr.toNat % 8 = 0 →
    selfPtr.toNat + 0x190 ≤ 2 ^ 64 → selfPtr.toNat % 8 = 0 →
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbCallSpec m.Heap m.Block outPtr selfPtr dec
        pa sa (decPhys dec) (decSlots dec) decStackNeed)

end LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
