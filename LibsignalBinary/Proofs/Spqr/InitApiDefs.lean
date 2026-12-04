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
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize

/-!
# SPQR v1.6.0 `InitApi` Shared Definitions, Budgets, & Packing Bridges (`InitApiDefs`)

Defines placement, persistent `.text`/`.rodata`/logger contexts, callee dependency bundles,
resource budgets, pure size/refinement bridges, and separation-logic packing lemmas for
`spqr::init_inner` and `spqr::initial_state` in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.InitApiDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_zero
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec
  rustAllocSym rdlAllocSpec
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version Direction Params
  Authenticator SortedSetPt PolyDecoder States PqRatchetState
  spqrPolyApi spqrAuthApi spqrDeps
  initInner
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1.Top.StateSize (
  rawPqState rawPqInner optRaw encodeState_length_le_rawPqState initInner_spqrDeps_raw_le
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrInitialStateSym spqrStatesIntoPbSym
  extMemcpySym extMaxLogLevelFilterSym
  SpqrFlatVecOwn SpqrByteVecOwn AuthenticatorOwn SortedSetPtOwn SortedSetSliceOwn PolyDecoderOwn
  ptListLeBytes
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec statesIntoPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  spqrInitInnerAtom spqrInitialStateAtom
  initInnerPbVal initialStateRes
)
open LibsignalBinary.Generated.Spqr (
  cst8_off10Atom
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator3newAtom
  rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom
)

/-! ## 1. Atom Abbreviations, Placement, Context, & `Authenticator::new` Contract -/

abbrev authNewAtom :=
  rNvMs1_NtCs9vWyNfiRYgx_4spqr13authenticatorNtB5_13Authenticator3newAtom

abbrev pqRatchetEncodeToVecAtom :=
  rNvYNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateNtNtCslxaXlBbp2xk_5prost7message7Message13encode_to_vecB8Atom

abbrev dropGluePqRatchetStatePbAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet14PqRatchetStateEBGAtom

/-- Preservation of AAPCS64 callee-saved SIMD low halves `D8..D15` relative to `rb`. -/
structure SimdD8To15Eq (rb rbMid : MachineRegs) : Prop where
  d8_eq  : rbMid.simd.v8.truncate 64  = rb.simd.v8.truncate 64  := by rfl
  d9_eq  : rbMid.simd.v9.truncate 64  = rb.simd.v9.truncate 64  := by rfl
  d10_eq : rbMid.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl
  d11_eq : rbMid.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl
  d12_eq : rbMid.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl
  d13_eq : rbMid.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl
  d14_eq : rbMid.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl
  d15_eq : rbMid.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl

theorem SimdD8To15Eq.of_call {rb rb1 rb2 : MachineRegs}
    (h1 : SimdD8To15Eq rb rb1) (hcs : CalleeSavedPreserved rb1 rb2) :
    SimdD8To15Eq rb rb2 :=
  ⟨hcs.d8_eq.trans h1.d8_eq, hcs.d9_eq.trans h1.d9_eq,
   hcs.d10_eq.trans h1.d10_eq, hcs.d11_eq.trans h1.d11_eq,
   hcs.d12_eq.trans h1.d12_eq, hcs.d13_eq.trans h1.d13_eq,
   hcs.d14_eq.trans h1.d14_eq, hcs.d15_eq.trans h1.d15_eq⟩

/-- Symbol-binding, global-alignment, and veneer invariants for `spqr::init_inner` and
`spqr::initial_state`. -/
structure SpqrInitApiPlacement (pl : LinkPlacement) : Prop where
  sym_initial_state :
    pl.symAddr spqrInitialStateSym = pl.atomAddr spqrInitialStateAtom.id := by decide
  max_log_align : (pl.symAddr extMaxLogLevelFilterSym).toNat % 8 = 0 := by decide
  max_log_bound : (pl.symAddr extMaxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 48 := by decide
  ven_ii_shim1 : pl.veneerAt spqrInitInnerAtom.id 0x030 = none := by decide
  ven_ii_alloc1 : pl.veneerAt spqrInitInnerAtom.id 0x03c = none := by decide
  ven_ii_memcpy1 : pl.veneerAt spqrInitInnerAtom.id 0x050 = none := by decide
  ven_ii_shim2 : pl.veneerAt spqrInitInnerAtom.id 0x080 = none := by decide
  ven_ii_alloc2 : pl.veneerAt spqrInitInnerAtom.id 0x08c = none := by decide
  ven_ii_memcpy2 : pl.veneerAt spqrInitInnerAtom.id 0x0a0 = none := by decide
  ven_ii_auth1 : pl.veneerAt spqrInitInnerAtom.id 0x0c0 = none := by decide
  ven_ii_auth2 : pl.veneerAt spqrInitInnerAtom.id 0x16c = none := by decide
  ven_ii_into_pb : pl.veneerAt spqrInitInnerAtom.id 0x19c = none := by decide
  ven_is_shim : pl.veneerAt spqrInitialStateAtom.id 0x0f8 = none := by decide
  ven_is_alloc : pl.veneerAt spqrInitialStateAtom.id 0x108 = none := by decide
  ven_is_memcpy : pl.veneerAt spqrInitialStateAtom.id 0x11c = none := by decide
  ven_is_init_inner : pl.veneerAt spqrInitialStateAtom.id 0x15c = none := by decide
  ven_is_encode : pl.veneerAt spqrInitialStateAtom.id 0x184 = none := by decide
  ven_is_drop : pl.veneerAt spqrInitialStateAtom.id 0x190 = none := by decide

/-- Persistent `.text` + `.rodata` bundle directly owned by `InitApi`. -/
@[expose] def SpqrInitApiCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded spqrInitInnerAtom pl ∗
  CodeAtomLoaded spqrInitialStateAtom pl ∗
  RODataAtomLoaded cst8_off10Atom pl

instance instSepPersistentSpqrInitApiCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrInitApiCodeCtx pl) := by
  unfold SpqrInitApiCodeCtx
  infer_instance

/-- Persistent `log::MAX_LOG_LEVEL_FILTER == 0` (`LevelFilter::Off`) invariant. -/
@[expose] def SpqrMaxLogOffCtx (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) .discarded 0#64

instance instSepPersistentSpqrMaxLogOffCtx (pl : LinkPlacement) :
    SepPersistent (SpqrMaxLogOffCtx pl) := by
  unfold SpqrMaxLogOffCtx
  infer_instance

/-- ABI contract for `Authenticator::new(outPtr @ x0, rootKeyVecPtr @ x1)` (`authNewAtom`),
consuming `SpqrByteVecOwn` at `x1` and writing `AuthenticatorOwn` (`ep = 1`) at `x0`. -/
@[expose] def authNewSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr rootKeyVecPtr : BitVec 64) (rootKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = rootKeyVecPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 48 ≤ 2 ^ 64 ∧
      rootKeyVecPtr ≠ 0#64 ∧ rootKeyVecPtr.toNat % 8 = 0 ∧ rootKeyVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rootKey.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 48 ∗
    SpqrByteVecOwn block rootKeyVecPtr .full rootKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      AuthenticatorOwn block outPtr .full (Authenticator.new F rootKey 1#64) ∗
      ptsToUninit rootKeyVecPtr 24 ∗
      heap physAfter slotsAfter

@[simp]
theorem authNewSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr rootKeyVecPtr : BitVec 64) (rootKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (authNewSpec F heap block outPtr rootKeyVecPtr rootKey
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem authNewSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr rootKeyVecPtr : BitVec 64) (rootKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (authNewSpec F heap block outPtr rootKeyVecPtr rootKey
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Budgets & Pure Refinement Bridges -/

/-- Physical heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocPhysCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocPhysCost req

/-- Slot heap cost of allocating `req` bytes when `req > 0` (`0` when `req = 0`). -/
@[expose] def optAllocSlotsCost (req : Nat) : Nat :=
  if req = 0 then 0 else mallocSlotsCost req

/-- Runtime `States` constructed by `spqr::init_inner` on `Version.v1`. -/
@[expose] def initInnerInitState (F : ShaCompress) (d : Direction)
    (authKey : List (BitVec 8)) : States spqrPolyApi (spqrAuthApi F) :=
  match d with
  | .a2b =>
    .keysUnsampled { uc := { epoch := 1#64, auth := Authenticator.new F authKey 1#64 } }
  | .b2a =>
    .noHeaderReceived
      { uc := { epoch := 1#64, auth := Authenticator.new F authKey 1#64 }
        receiving_hdr :=
          { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false } }

/-- Physical heap budget of `spqr::init_inner`. -/
@[expose] def initInnerPhysNeed (F : ShaCompress)
    (authNewPhys : List (BitVec 8) → Nat)
    (intoPbPhys : States spqrPolyApi (spqrAuthApi F) → Nat)
    (v : Version) (d : Direction) (authKey : List (BitVec 8)) : Nat :=
  match v with
  | .v0 => 0
  | .v1 =>
    optAllocPhysCost authKey.length +
      authNewPhys authKey +
      intoPbPhys (initInnerInitState F d authKey)

/-- VMA-slot budget of `spqr::init_inner`. -/
@[expose] def initInnerSlotsNeed (F : ShaCompress)
    (authNewSlots : List (BitVec 8) → Nat)
    (intoPbSlots : States spqrPolyApi (spqrAuthApi F) → Nat)
    (v : Version) (d : Direction) (authKey : List (BitVec 8)) : Nat :=
  match v with
  | .v0 => 0
  | .v1 =>
    optAllocSlotsCost authKey.length +
      authNewSlots authKey +
      intoPbSlots (initInnerInitState F d authKey)

/-- Stack budget of `spqr::init_inner` (`0x410 = 1040` B frame + max callee stack). -/
@[expose] def initInnerStackNeed (allocSN authNewSN intoPbSN : Nat) : Nat :=
  0x410 + max 16 (max allocSN (max authNewSN intoPbSN))

/-- `PqRatchetState` constructed on the stack by `spqr::initial_state` when `params.version = .v1`. -/
@[expose] def initPqRatchetState (F : ShaCompress) (K : MlKem) (params : Params) :
    PqRatchetState :=
  { inner := initInnerPbVal F K .v1 params.direction params.authKey
    versionNegotiation :=
      some { authKey := params.authKey
             direction := params.direction.toI32
             minVersion := params.minVersion.toI32
             chainParams := some params.chainParams.intoPb }
    chain := none }

/-- Physical heap budget of `spqr::initial_state`. -/
@[expose] def initialStatePhysNeed (F : ShaCompress) (K : MlKem)
    (authNewPhys : List (BitVec 8) → Nat)
    (intoPbPhys : States spqrPolyApi (spqrAuthApi F) → Nat)
    (encPhys : PqRatchetState → Nat)
    (params : Params) : Nat :=
  match params.version with
  | .v0 => 0
  | .v1 =>
    optAllocPhysCost params.authKey.length +
      initInnerPhysNeed F authNewPhys intoPbPhys .v1 params.direction params.authKey +
      encPhys (initPqRatchetState F K params)

/-- VMA-slot budget of `spqr::initial_state`. -/
@[expose] def initialStateSlotsNeed (F : ShaCompress) (K : MlKem)
    (authNewSlots : List (BitVec 8) → Nat)
    (intoPbSlots : States spqrPolyApi (spqrAuthApi F) → Nat)
    (encSlots : PqRatchetState → Nat)
    (params : Params) : Nat :=
  match params.version with
  | .v0 => 0
  | .v1 =>
    optAllocSlotsCost params.authKey.length +
      initInnerSlotsNeed F authNewSlots intoPbSlots .v1 params.direction params.authKey +
      encSlots (initPqRatchetState F K params)

/-- Stack budget of `spqr::initial_state` (`0x1e0 = 480` B frame + max callee stack). -/
@[expose] def initialStateStackNeed
    (allocSN authNewSN intoPbSN encSN dropPqSN : Nat) : Nat :=
  0x1e0 + max 16
    (max allocSN
      (max (initInnerStackNeed allocSN authNewSN intoPbSN)
        (max encSN dropPqSN)))

/-- Callee dependency bundle for `InitApi` (`spqr::init_inner` & `spqr::initial_state`). -/
structure SpqrInitApiDeps (F : ShaCompress)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  allocSN : Nat
  authNewSN : Nat
  intoPbSN : Nat
  encSN : Nat
  dropPqSN : Nat
  authNewPhys : List (BitVec 8) → Nat
  authNewSlots : List (BitVec 8) → Nat
  intoPbPhys : States spqrPolyApi (spqrAuthApi F) → Nat
  intoPbSlots : States spqrPolyApi (spqrAuthApi F) → Nat
  encPhys : PqRatchetState → Nat
  encSlots : PqRatchetState → Nat
  shim_ok :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  alloc_ok : ∀ pa sa : Nat,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa allocSN)
  memcpy_ok : ∀ (dq : Dfrac) (src : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  auth_new_ok : ∀ (outPtr vecPtr : BitVec 64) (rk : List (BitVec 8)) (pa sa : Nat),
    outPtr ≠ 0#64 → outPtr.toNat % 8 = 0 → outPtr.toNat + 48 ≤ 2 ^ 64 →
    vecPtr ≠ 0#64 → vecPtr.toNat % 8 = 0 → vecPtr.toNat + 24 ≤ 2 ^ 64 →
    AbiCallOk onExit (pl.atomAddr authNewAtom.id) ctx
      (authNewSpec F m.Heap m.Block outPtr vecPtr rk
        pa sa (authNewPhys rk) (authNewSlots rk) authNewSN)
  states_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64)
      (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
    selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 → selfPtr.toNat % 8 = 0 →
    sretPtr.toNat + 0xe0 ≤ 2 ^ 64 → sretPtr.toNat % 8 = 0 →
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st
        pa sa (intoPbPhys st) (intoPbSlots st) intoPbSN)
  encode_to_vec_ok : ∀ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac)
      (st : PqRatchetState) (pa sa : Nat),
    outVecPtr.toNat + 24 ≤ 2 ^ 64 → outVecPtr.toNat % 8 = 0 →
    selfPtr.toNat + 0x160 ≤ 2 ^ 64 → selfPtr.toNat % 8 = 0 →
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st
        pa sa (encPhys st) (encSlots st) encSN)
  drop_pq_state_ok : ∀ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
    ptr.toNat + 0x160 ≤ 2 ^ 64 → ptr.toNat % 8 = 0 →
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st)
        pa sa dropPqSN)

theorem initInnerPbVal_v1 (F : ShaCompress) (K : MlKem)
    (d : Direction) (authKey : List (BitVec 8)) :
    initInnerPbVal F K .v1 d authKey =
      some (.v1 (initInnerInitState F d authKey).into_pb) := by
  cases d <;> rfl

theorem initialStateRes_v0 (F : ShaCompress) (K : MlKem) (params : Params)
    (hv : params.version = .v0) :
    initialStateRes F K params = .ok [] := by
  rcases params with ⟨dir, ver, minVer, ak, cp⟩
  subst hv; rfl

theorem initialStateRes_v1 (F : ShaCompress) (K : MlKem) (params : Params)
    (hv : params.version = .v1) :
    initialStateRes F K params = .ok (encodeState (initPqRatchetState F K params)) := by
  rcases params with ⟨dir, ver, minVer, ak, cp⟩
  subst hv
  cases dir <;> rfl

theorem initPqRatchetState_encode_len_lt (F : ShaCompress) (K : MlKem) (params : Params)
    (hak : params.authKey.length < 2 ^ 61) :
    (encodeState (initPqRatchetState F K params)).length < 2 ^ 62 := by
  have hinit : initInner (spqrDeps F K) .v1 params.direction params.authKey =
      .ok (some (initInnerInitState F params.direction params.authKey).into_pb) := by
    cases params.direction <;> rfl
  have hinner_le := initInner_spqrDeps_raw_le hinit
  have hlen := encodeState_length_le_rawPqState (initPqRatchetState F K params)
  have hraw : rawPqState (initPqRatchetState F K params) =
      params.authKey.length + 0 +
        optRaw rawPqInner (initInnerPbVal F K .v1 params.direction params.authKey) := rfl
  rw [initInnerPbVal_v1] at hraw
  simp only [Option.map] at hinner_le
  omega

theorem req_le_max_of_phys_avail {req physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost
    by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost
      omega

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen : (leBytes64 a).length = 8 := rfl
  have hlen2 : (leBytes64 b).length = 8 := rfl
  unfold ptsToU64
  rw [ptsTo_append (addr := addr) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen, hlen2]; decide), hlen]

theorem pack_cloned_byteVec (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen63 : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64)
    (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      (if bs.length = 0 then emp else ptsTo bufPtr .full bs ∗ block bufPtr bs.length)) ⊢
    SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hne, hbnd⟩ ?_
  by_cases hz : bs.length = 0
  · simp only [hz, ↓reduceIte]; sep_cancel
  · simp only [hz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel

theorem sp_off_props (sp : BitVec 64) (frame off sz : Nat)
    (hsp_al : sp.toNat % 16 = 0) (hsp_ge : frame ≤ sp.toNat)
    (hf16 : frame % 16 = 0) (hf64 : frame < 2 ^ 64)
    (hoff_pos : 0 < off) (hoff8 : off % 8 = 0) (hos : off + sz ≤ frame) :
    let p := (sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off
    p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + sz ≤ 2 ^ 64 := by
  have hsub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    have hf : (BitVec.ofNat 64 frame).toNat = frame := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf64]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hf]; exact hsp_ge), hf]
  have hoff_nat : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hp_nat : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat =
      sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, hoff_nat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hz => ?_, by rw [hp_nat]; omega, by rw [hp_nat]; omega⟩
  have h0 : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = 0 := by rw [hz]; rfl
  omega

theorem ofNat64_ne_zero_of_pos {n : Nat} (hn : n ≠ 0) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have h0 : (BitVec.ofNat 64 n).toNat = 0 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
  exact hn h0

private theorem bytes_48_eq {bs : List (BitVec 8)} (h : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++
          leBytes128 (word128OfBytesLE bs 32)) := by
  rw [leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega)]
  have h2 : (bs.drop 16).take 16 ++ (bs.drop 32).take 16 = (bs.drop 16).take 32 := by
    rw [show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], ← List.take_add]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 32 = bs.take 48 := by
    rw [List.drop_zero, ← List.take_add]
  rw [h2, h1, List.take_of_length_le (by omega)]

theorem ptsTo_48_split_add (b o : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo (b + o) .full bs =
      (ptsTo (b + o) .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (b + (o + 16#64)) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (b + (o + 32#64)) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  conv_lhs => rw [bytes_48_eq h]
  rw [ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [Carbon.Pure.leBytes128_length, BitVec.add_assoc]
  rfl

private theorem pack_empty_sortedSetPt (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hbnd : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗
      ptsToU64 (ptr + 8#64) .full 2#64 ∗
      ptsToU64 (ptr + 16#64) .full 0#64) ⊢
    SortedSetPtOwn block ptr .full SortedSetPt.new := by
  unfold SortedSetPtOwn SpqrFlatVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  have hnil : ptListLeBytes SortedSetPt.new.vec = [] := rfl
  rw [hnil]
  refine pure_sepConj_intro_left
    ⟨hbnd, rfl, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩ ?_
  simp only [List.length_nil, Nat.zero_div, ↓reduceIte]
  sep_cancel

private theorem ptsToU64_pair_off (b o o8 x y : BitVec 64)
    (ho : o + 8#64 = o8 := by decide) :
    ptsTo (b + o) .full (leBytes64 x ++ leBytes64 y) =
      (ptsToU64 (b + o) .full x ∗ ptsToU64 (b + o8) .full y) := by
  rw [← ptsToU64_pair_eq (b + o) x y, BitVec.add_assoc, ho]

private theorem sortedSetSliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List SortedSetPt) (ptr : BitVec 64),
      (SortedSetSliceOwn block ptr dq xs ∗
        SortedSetSliceOwn block (ptr + BitVec.ofNat 64 (xs.length * 24)) dq ys) =
      SortedSetSliceOwn block ptr dq (xs ++ ys)
  | [], ys, ptr => by
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, SortedSetSliceOwn,
      BitVec.add_zero, emp_sepConj]
  | x :: xs, ys, ptr => by
    have ih := sortedSetSliceOwn_append block dq xs ys (ptr + 24#64)
    have hbv : (ptr + 24#64) + BitVec.ofNat 64 (xs.length * 24) =
        ptr + BitVec.ofNat 64 ((xs.length + 1) * 24) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hbv] at ih
    dsimp only [List.cons_append, SortedSetSliceOwn, List.length_cons]
    rw [Carbon.sepConj_assoc, ih]

private theorem pack_sortedSetPt_pair_at (block : BitVec 64 → Nat → SepProp)
    (b o o8 o24 o40 : BitVec 64)
    (hbnd : (b + o).toNat + 48 ≤ 2 ^ 64)
    (h8 : o + 8#64 = o8 := by decide)
    (h24 : o + 24#64 = o24 := by decide)
    (h40 : o + 40#64 = o40 := by decide) :
    (ptsToU64 (b + o) .full 0#64 ∗
      ptsTo (b + o8) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (b + o24) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsToU64 (b + o40) .full 0#64) ⊢
    SortedSetSliceOwn block (b + o) .full (List.replicate 2 SortedSetPt.new) := by
  subst h8 h24 h40
  rw [ptsToU64_pair_off b (o + 8#64) (o + 8#64 + 8#64) 2#64 0#64 rfl,
      ptsToU64_pair_off b (o + 24#64) (o + 24#64 + 8#64) 0#64 2#64 rfl]
  have ha8 : b + (o + 8#64) = (b + o) + 8#64 := (BitVec.add_assoc _ _ _).symm
  have ha16 : b + (o + 8#64 + 8#64) = (b + o) + 16#64 := by simp [BitVec.add_assoc]
  have ha24 : b + (o + 24#64) = (b + o) + 24#64 := (BitVec.add_assoc _ _ _).symm
  have ha32 : b + (o + 24#64 + 8#64) = ((b + o) + 24#64) + 8#64 := by simp [BitVec.add_assoc]
  have ha40 : b + (o + 40#64) = ((b + o) + 24#64) + 16#64 := by simp [BitVec.add_assoc]
  rw [ha8, ha16, ha24, ha32, ha40]
  have hb0 : (b + o).toNat + 24 ≤ 2 ^ 64 := by omega
  have hb1 : ((b + o) + 24#64).toNat + 24 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 24) hbnd
  have hp0 := pack_empty_sortedSetPt block (b + o) hb0
  have hp1 := pack_empty_sortedSetPt block ((b + o) + 24#64) hb1
  sep_rw [hp0]; sep_rw [hp1]
  dsimp only [List.replicate, SortedSetSliceOwn]
  rw [sepConj_emp]
  sep_cancel

private theorem join_rep_k_2 (block : BitVec 64 → Nat → SepProp) (k m : Nat) (b o o2 : BitVec 64)
    (hm : k + 2 = m := by rfl)
    (ho : o + BitVec.ofNat 64 (k * 24) = o2 := by decide) :
    (SortedSetSliceOwn block (b + o) .full (List.replicate k SortedSetPt.new) ∗
      SortedSetSliceOwn block (b + o2) .full (List.replicate 2 SortedSetPt.new)) =
    SortedSetSliceOwn block (b + o) .full (List.replicate m SortedSetPt.new) := by
  subst hm ho
  have h := sortedSetSliceOwn_append block .full
    (List.replicate k SortedSetPt.new) (List.replicate 2 SortedSetPt.new) (b + o)
  rw [List.length_replicate, ← List.replicate_add, BitVec.add_assoc] at h
  exact h

private theorem step_pair_map {P1 P2 P3 P4 Q Rest Mid : SepProp}
    (h14 : (P1 ∗ P2 ∗ P3 ∗ P4) ⊢ Q)
    (htail : Rest ⊢ Mid) :
    (P1 ∗ P2 ∗ P3 ∗ P4 ∗ Rest) ⊢ (Q ∗ Mid) := by
  have hgrp : (P1 ∗ P2 ∗ P3 ∗ P4 ∗ Rest) = ((P1 ∗ P2 ∗ P3 ∗ P4) ∗ Rest) := by
    simp only [sepConj_assoc]
  rw [hgrp]
  exact sepConj_mono h14 htail

private theorem join_head_eq {A B Rest : SepProp} {C : SepProp} (h : (A ∗ B) = C) :
    (A ∗ B ∗ Rest) = (C ∗ Rest) := by
  rw [← sepConj_assoc, h]

theorem pack_b2a_decoder (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (decPad : List (BitVec 8))
    (hspF : spF.toNat + 0x410 ≤ 2 ^ 64) (hpad : decPad.length = 7) :
    (ptsTo (spF + 0x40#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x60#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x70#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x80#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x90#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0xa0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0xb0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0xc0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0xe0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0xf0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x100#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x110#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x120#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x130#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x140#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x150#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x160#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x170#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x180#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x190#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x1a0#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
      ptsTo (spF + 0x1b0#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
      ptsTo (spF + 0x1c0#64) .full (leBytes64 0#64 ++ leBytes64 48#64) ∗
      ptsTo (spF + 0x1d0#64) .full [0#8] ∗
      ptsTo (spF + 0x1d1#64) .full decPad) ⊢
    (ptsToU64 (spF + 0x40#64) .full 1#64 ∗
      PolyDecoderOwn block (spF + 0x48#64) .full
        { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false }) := by
  rw [ptsToU64_pair_off spF 0x40#64 0x48#64 1#64 0#64,
      ptsToU64_pair_off spF 0x70#64 0x78#64 0#64 0#64,
      ptsToU64_pair_off spF 0xa0#64 0xa8#64 0#64 0#64,
      ptsToU64_pair_off spF 0xd0#64 0xd8#64 0#64 0#64,
      ptsToU64_pair_off spF 0x100#64 0x108#64 0#64 0#64,
      ptsToU64_pair_off spF 0x130#64 0x138#64 0#64 0#64,
      ptsToU64_pair_off spF 0x160#64 0x168#64 0#64 0#64,
      ptsToU64_pair_off spF 0x190#64 0x198#64 0#64 0#64,
      ptsToU64_pair_off spF 0x1c0#64 0x1c8#64 0#64 48#64]
  simp only [sepConj_assoc]
  refine sepConj_mono_right _ ?_
  have hb (off : Nat) (ho : off + 48 ≤ 0x410) :
      (spF + BitVec.ofNat 64 off).toNat + 48 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := off) (n2 := 48) (by omega)
  refine Entails.trans
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x48#64 0x50#64 0x60#64 0x70#64 (hb 0x48 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x78#64 0x80#64 0x90#64 0xa0#64 (hb 0x78 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0xa8#64 0xb0#64 0xc0#64 0xd0#64 (hb 0xa8 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0xd8#64 0xe0#64 0xf0#64 0x100#64 (hb 0xd8 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x108#64 0x110#64 0x120#64 0x130#64 (hb 0x108 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x138#64 0x140#64 0x150#64 0x160#64 (hb 0x138 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x168#64 0x170#64 0x180#64 0x190#64 (hb 0x168 (by decide)))
    (step_pair_map (pack_sortedSetPt_pair_at block spF 0x198#64 0x1a0#64 0x1b0#64 0x1c0#64 (hb 0x198 (by decide)))
      Entails.rfl)))))))) ?_
  rw [join_head_eq (join_rep_k_2 block 2 4 spF 0x48#64 0x78#64),
      join_head_eq (join_rep_k_2 block 4 6 spF 0x48#64 0xa8#64),
      join_head_eq (join_rep_k_2 block 6 8 spF 0x48#64 0xd8#64),
      join_head_eq (join_rep_k_2 block 8 10 spF 0x48#64 0x108#64),
      join_head_eq (join_rep_k_2 block 10 12 spF 0x48#64 0x138#64),
      join_head_eq (join_rep_k_2 block 12 14 spF 0x48#64 0x168#64),
      join_head_eq (join_rep_k_2 block 14 16 spF 0x48#64 0x198#64)]
  unfold PolyDecoderOwn
  refine Entails.trans ?_ (sepExists_intro _ decPad)
  have hdec_bnd : (spF + 0x48#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x48) (n2 := 0x190) (by omega)
  have ha1c8 : (spF + 0x48#64) + 0x180#64 = spF + 0x1c8#64 := by rw [BitVec.add_assoc]; rfl
  have ha1d0 : (spF + 0x48#64) + 0x188#64 = spF + 0x1d0#64 := by rw [BitVec.add_assoc]; rfl
  have ha1d1 : (spF + 0x48#64) + 0x189#64 = spF + 0x1d1#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU8]
  rw [ha1c8, ha1d0, ha1d1]
  exact pure_sepConj_intro_left ⟨hdec_bnd, by decide, by decide, hpad⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.InitApiDefs
