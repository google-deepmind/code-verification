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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `libsignal_cli::stores::path` & Shared Formatting Helpers (`Cli.ParseFmtPath`)

Proves `0-sorry` layout-independent contracts for `stores::path` (`73i`) and shared
callee-saved / capacity helpers in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmtPath

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Dfrac Entails
  Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero
  ptsToUninit_add bupd_intro sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rawVecMinNonZeroCap rawVecGrowCapGen
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  unifiedDoReserveFreshSpec_frameX16 unifiedDoReserveFreshSpec_frameX30
  unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS file_cap_le_max_malloc_req
  mallocPhysCost_le_io_step reallocPhysCost_le_io_step
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step reaches_inspect_regs
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  cliDoReserveAtom cliFinishGrowAtom bit63_false_of_lt_pow63 ofNat64_ne_zero
  reaches_pull_pure_4 ptsToU64_pair_eq
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64
  cli_do_reserve_fresh_code_ok cli_do_reserve_grow_code_ok
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedDoReserveFreshSpec_frameX16 unifiedDoReserveFreshSpec_frameX30
  unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

abbrev pathAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom

/-! ## 1. Shared Register-Preservation, Capacity, & Stack-Bound Helpers -/

theorem exists_eq_of_ne {p : BitVec 64} (_ : p ≠ 0#64) : ∃ q, p = q := ⟨p, rfl⟩

structure SavedHigh (pre post : MachineRegs) : Prop where
  x26_eq : post.x26 = pre.x26 := by rfl
  x27_eq : post.x27 = pre.x27 := by rfl
  x28_eq : post.x28 = pre.x28 := by rfl
  d8_eq  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9_eq  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

structure Saved25 (pre post : MachineRegs) : Prop extends SavedHigh pre post where
  x25_eq : post.x25 = pre.x25 := by rfl

macro "close_saved_field" proj:ident : tactic =>
  `(tactic| (
    try dsimp only
    first
    | done
    | rfl
    | (apply $proj; first | assumption | (apply Saved25.toSavedHigh; assumption))))

structure SavedStep (a b' : MachineRegs) : Prop where
  x26_eq : b'.x26 = a.x26 := by close_saved_field SavedHigh.x26_eq
  x27_eq : b'.x27 = a.x27 := by close_saved_field SavedHigh.x27_eq
  x28_eq : b'.x28 = a.x28 := by close_saved_field SavedHigh.x28_eq
  d8_eq  : b'.simd.v8.truncate 64  = a.simd.v8.truncate 64  := by close_saved_field SavedHigh.d8_eq
  d9_eq  : b'.simd.v9.truncate 64  = a.simd.v9.truncate 64  := by close_saved_field SavedHigh.d9_eq
  d10_eq : b'.simd.v10.truncate 64 = a.simd.v10.truncate 64 := by close_saved_field SavedHigh.d10_eq
  d11_eq : b'.simd.v11.truncate 64 = a.simd.v11.truncate 64 := by close_saved_field SavedHigh.d11_eq
  d12_eq : b'.simd.v12.truncate 64 = a.simd.v12.truncate 64 := by close_saved_field SavedHigh.d12_eq
  d13_eq : b'.simd.v13.truncate 64 = a.simd.v13.truncate 64 := by close_saved_field SavedHigh.d13_eq
  d14_eq : b'.simd.v14.truncate 64 = a.simd.v14.truncate 64 := by close_saved_field SavedHigh.d14_eq
  d15_eq : b'.simd.v15.truncate 64 = a.simd.v15.truncate 64 := by close_saved_field SavedHigh.d15_eq

theorem SavedHigh.step {a b b' : MachineRegs} (_h : SavedHigh a b)
    (hs : SavedStep a b' := by exact {}) : SavedHigh a b' :=
  { x26_eq := hs.x26_eq, x27_eq := hs.x27_eq, x28_eq := hs.x28_eq
    d8_eq := hs.d8_eq, d9_eq := hs.d9_eq, d10_eq := hs.d10_eq, d11_eq := hs.d11_eq
    d12_eq := hs.d12_eq, d13_eq := hs.d13_eq, d14_eq := hs.d14_eq, d15_eq := hs.d15_eq }

theorem savedHigh_of_cs {a b b' c : MachineRegs} (hab : SavedHigh a b)
    (hbc : CalleeSavedPreserved b' c)
    (hs : SavedStep a b' := by exact {}) : SavedHigh a c :=
  let hb' := hab.step hs
  { x26_eq := hbc.x26_eq.trans hb'.x26_eq
    x27_eq := hbc.x27_eq.trans hb'.x27_eq
    x28_eq := hbc.x28_eq.trans hb'.x28_eq
    d8_eq := hbc.d8_eq.trans hb'.d8_eq
    d9_eq := hbc.d9_eq.trans hb'.d9_eq
    d10_eq := hbc.d10_eq.trans hb'.d10_eq
    d11_eq := hbc.d11_eq.trans hb'.d11_eq
    d12_eq := hbc.d12_eq.trans hb'.d12_eq
    d13_eq := hbc.d13_eq.trans hb'.d13_eq
    d14_eq := hbc.d14_eq.trans hb'.d14_eq
    d15_eq := hbc.d15_eq.trans hb'.d15_eq }

structure Saved25Step (a b' : MachineRegs) : Prop extends SavedStep a b' where
  x25_eq : b'.x25 = a.x25 := by try dsimp only; first | done | rfl | (apply Saved25.x25_eq; assumption)

theorem Saved25.step {a b b' : MachineRegs} (h : Saved25 a b)
    (hs : Saved25Step a b' := by exact {}) : Saved25 a b' :=
  { toSavedHigh := h.toSavedHigh.step hs.toSavedStep, x25_eq := hs.x25_eq }

theorem saved25_of_cs {a b b' c : MachineRegs} (hab : Saved25 a b)
    (hbc : CalleeSavedPreserved b' c)
    (hs : Saved25Step a b' := by exact {}) : Saved25 a c :=
  let hb' := hab.step hs
  { toSavedHigh := savedHigh_of_cs (b := b') hb'.toSavedHigh hbc {}
    x25_eq := hbc.x25_eq.trans hb'.x25_eq }

theorem grow_u8_bounds {oldCap reqCap : Nat} (hold : oldCap ≤ 16384) (hreq : reqCap ≤ 16384) :
    8 ≤ rawVecGrowCapGen 1 oldCap reqCap ∧ reqCap ≤ rawVecGrowCapGen 1 oldCap reqCap ∧
    rawVecGrowCapGen 1 oldCap reqCap ≤ 32768 ∧ rawVecGrowCapGen 1 oldCap reqCap ≤ FILE_CAP ∧
    1 * rawVecGrowCapGen 1 oldCap reqCap ≤ MAX_MALLOC_REQ := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap FILE_CAP MAX_MALLOC_REQ
  simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

theorem sp112_bounds {sp : BitVec 64} (h112 : 112 ≤ sp.toNat) :
    (sp - 112#64).toNat + 24 ≤ 2 ^ 64 ∧ (sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
    ((sp - 112#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ ((sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
    ((sp - 112#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt; have h2 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hsub : (sp - 112#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h112)]; rfl
  have hadd8 : ((sp - 112#64) + 8#64).toNat = sp.toNat - 112 + 8 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 112 + 8) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hadd24 : ((sp - 112#64) + 24#64).toNat = sp.toNat - 112 + 24 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 112 + 24) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  omega

theorem sp96_sret17_bnd {sp : BitVec 64} (h96 : 96 ≤ sp.toNat) :
    ((sp - 96#64) + 12#64).toNat + 17 ≤ 2 ^ 64 := by
  have hlt := sp.isLt; have h2 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hsub : (sp - 96#64).toNat = sp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h96)]; rfl
  have hadd : ((sp - 96#64) + 12#64).toNat = sp.toNat - 96 + 12 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 96 + 12) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  omega

/-! ## 2. `libsignal_cli::stores::path` (`pathAtom`, `73i`) -/

/-- `libsignal_cli::stores::path` with hardware stack budget `240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)`. -/
@[expose] def storesPathSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧ PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap (physAvail - PATH_PHYS) (slotsAvail - PATH_SLOTS)

#derive_abi_frames storesPathSpec

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl_rt : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl_rt hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl_rt hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl_rt hrt hm)

@[expose] def pathStep12Phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen : Nat) : Nat :=
  if dirLen = 0 then A.allocPhys 8 else A.allocPhys dirLen + A.reallocPhys (Nat.max 8 (2 * dirLen))

@[expose] def pathStep12Slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen : Nat) : Nat :=
  if dirLen = 0 then A.allocSlots 8 else A.allocSlots dirLen + A.reallocSlots (Nat.max 8 (2 * dirLen))

@[expose] def pathStep3Phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen nameLen : Nat) : Nat :=
  let cap1 := Nat.max 8 (2 * dirLen)
  if dirLen + 1 + nameLen ≤ cap1 then 0 else A.reallocPhys (Nat.max (2 * cap1) (dirLen + 1 + nameLen))

@[expose] def pathStep3Slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen nameLen : Nat) : Nat :=
  let cap1 := Nat.max 8 (2 * dirLen)
  if dirLen + 1 + nameLen ≤ cap1 then 0 else A.reallocSlots (Nat.max (2 * cap1) (dirLen + 1 + nameLen))

@[expose] def pathTotalPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen nameLen : Nat) : Nat :=
  pathStep12Phys A dirLen + pathStep3Phys A dirLen nameLen

@[expose] def pathTotalSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : CliAllocIface onExit pl ctx) (dirLen nameLen : Nat) : Nat :=
  pathStep12Slots A dirLen + pathStep3Slots A dirLen nameLen

@[expose] def unifiedStoresPathSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
      pathTotalPhys A dirBytes.length nameBytes.length ≤ physAvail ∧
      pathTotalSlots A dirBytes.length nameBytes.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
      (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)

private theorem rawVecGrowCapGen_u8_pos {d : Nat} (hd : 1 ≤ d) :
    rawVecGrowCapGen 1 d (d + 1) = Nat.max 8 (2 * d) := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [↓reduceIte, Nat.max_def]
  split_ifs <;> omega

private theorem rawVecGrowCapGen_u8_ge8 {c req : Nat} (hc : 8 ≤ c) :
    rawVecGrowCapGen 1 c req = Nat.max (2 * c) req := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [↓reduceIte, Nat.max_def]
  split_ifs <;> omega

private abbrev PathStackProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) : SepProp :=
  let stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  StackBelow (rb.sp - 112#64) (stackNeed - 112) ∗ ptsToUninit (rb.sp - 112#64) 8 ∗
  ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 112#64) + 48#64) .full (leBytes64 rb.x25) ∗ ptsToUninit ((rb.sp - 112#64) + 56#64) 8 ∗
  ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes

private abbrev PathPostProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → SepProp :=
  let stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
      (RustVecU8Own A.Block rb.x0 .full (pathBytes dirBytes nameBytes) ∗
        ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes ∗
        A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
          (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length))

set_option maxHeartbeats 400000 in
private theorem stores_path_join98_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h32768 : 32768 ≤ A.maxReq)
    (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pathAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hname_bnd : rb.x3.toNat + nameBytes.length ≤ 2 ^ 64)
    (htot8192 : dirBytes.length + 1 + nameBytes.length ≤ 8192)
    (hphys : pathTotalPhys A dirBytes.length nameBytes.length ≤ physAvail)
    (hslots : pathTotalSlots A dirBytes.length nameBytes.length ≤ slotsAvail)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (rb1 : MachineRegs) (cap1 : Nat) (ptr1 : BitVec 64)
    (hsp1 : rb1.sp = rb.sp - 112#64) (hx19_1 : rb1.x19 = rb.x0)
    (hx20_1 : rb1.x20 = BitVec.ofNat 64 nameBytes.length) (hx21_1 : rb1.x21 = rb.x3)
    (hx29_1 : rb1.x29 = (rb.sp - 112#64) + 32#64) (hsav1 : SavedHigh rb rb1)
    (hcap1_eq : cap1 = Nat.max 8 (2 * dirBytes.length))
    (hcap1_ge : dirBytes.length + 1 ≤ cap1) (hcap1_8 : 8 ≤ cap1) (hcap1_le : cap1 ≤ 16384)
    (hp1_ne : ptr1 ≠ 0#64) (hp1_bnd : ptr1.toNat + cap1 ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr pathAtom.id + 0x98#64)
      (ctx ∗ regsOwn rb1 ∗ PathStackProp A rb dqDir dqName dirBytes nameBytes ∗
        ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr1 ∗
        ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        ptsTo ptr1 .full dirBytes ∗ ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) ∗
        A.Block ptr1 cap1 ∗ A.Heap (physAvail - pathStep12Phys A dirBytes.length) (slotsAvail - pathStep12Slots A dirBytes.length))
      (PathPostProp A rb dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  have vd0 := hno_ven pathAtom.id 0xd0; have v118 := hno_ven pathAtom.id 0x118
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hplen : (pathBytes dirBytes nameBytes).length = dirBytes.length + 1 + nameBytes.length := by
    dsimp [pathBytes]; simp; omega
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  let stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  let PathStack := PathStackProp A rb dqDir dqName dirBytes nameBytes
  let PathPost := PathPostProp A rb dqDir dqName dirBytes nameBytes physAvail slotsAvail
  change Reaches onExit _ (ctx ∗ regsOwn rb1 ∗ PathStack ∗ _) PathPost
  have _ : True := trivial
  ·
    have hr1 : rb1 = { rb1 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
        x21 := rb.x3, x29 := (rb.sp - 112#64) + 32#64 } := by
      cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx29_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]; dsimp only [PathStack, PathStackProp, stackNeed]
    have hp_pair16 := ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 dirBytes.length)
    simp only [BitVec.add_assoc] at hp_pair16; sep_rw [Entails.of_eq hp_pair16]
    rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega,
        ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 dirBytes.length) (m := 1) (by omega)]
    sym_steps; rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 47#64)) = 0x2f#8 from rfl]
    sep_rw [Entails.of_eq (show (ptsTo ptr1 .full dirBytes ∗ ptsTo (ptr1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
      ptsTo ptr1 .full (dirBytes ++ [0x2f#8]) by rw [ptsTo_append (by simp; omega)])]
    have hlen1_bv : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := by
      bv_omega
    have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (dirBytes.length + 1) =
        BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by
      bv_omega
    rw [show (ptr1 + BitVec.ofNat 64 dirBytes.length) + 1#64 = ptr1 + BitVec.ofNat 64 (dirBytes.length + 1) by
      rw [BitVec.add_assoc, hlen1_bv]]
    try rw [hlen1_bv]
    rw [hrem_bv]
    have htot_bv : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length =
        BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length := by
      rw [hplen]; bv_omega
    have h_store_d4 : ∀ (rb3 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
        rb3.sp = rb.sp - 112#64 → rb3.x19 = rb.x0 → rb3.x20 = BitVec.ofNat 64 nameBytes.length →
        rb3.x22 = BitVec.ofNat 64 (dirBytes.length + 1) → rb3.x29 = (rb.sp - 112#64) + 32#64 →
        SavedHigh rb rb3 → dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
        ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
        Reaches onExit (pl.atomAddr pathAtom.id + 0xd4#64)
          (ctx ∗ regsOwn rb3 ∗ PathStack ∗
            ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
            ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
            ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
            ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
            ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
              (cap2 - (pathBytes dirBytes nameBytes).length) ∗
            A.Block ptr2 cap2 ∗ A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length) (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)) PathPost := by
      intro rb3 cap2 ptr2 hsp3 hx19_3 hx20_3 hx22_3 hx29_3 hsav3 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
      have hr3 : rb3 = { rb3 with
          sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
          x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
        cases rb3; subst hsp3 hx19_3 hx20_3 hx22_3 hx29_3; rfl
      rw [show regsOwn rb3 = regsOwn _ from congrArg regsOwn hr3]; dsimp only [PathStack, PathStackProp, PathPost, PathPostProp, stackNeed]
      have hp_q := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2
      simp only [BitVec.add_assoc] at hp_q; sep_rw [Entails.of_eq hp_q]
      rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]; sym_steps
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2]
      refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 8#64) _ _ _ (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
      stack_frame join (rb.sp - 112#64); sym_stack_free
      simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap2) ptr2, htot_bv]
      rcases hsav3 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      sym_ret; refine Entails.trans ?_ (bupd_intro _); sep_cancel
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ cap2); refine Entails.trans ?_ (sepExists_intro _ ptr2)
      simp only [show cap2 ≠ 0 by omega, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp2_ne, hp2_bnd⟩ (by sep_cancel)
    have h_copy_c0 : ∀ (rb2 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
        nameBytes.length ≠ 0 → rb2.sp = rb.sp - 112#64 → rb2.x19 = rb.x0 →
        rb2.x20 = BitVec.ofNat 64 nameBytes.length → rb2.x21 = rb.x3 →
        rb2.x22 = BitVec.ofNat 64 (dirBytes.length + 1) → rb2.x29 = (rb.sp - 112#64) + 32#64 →
        SavedHigh rb rb2 → dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
        ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
        Reaches onExit (pl.atomAddr pathAtom.id + 0xc0#64)
          (ctx ∗ regsOwn rb2 ∗ PathStack ∗
            ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
            ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
            ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
            ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
            ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
            A.Block ptr2 cap2 ∗ A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length) (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)) PathPost := by
      intro rb2 cap2 ptr2 _hnm0 hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2 hsav2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
      have hr2 : rb2 = { rb2 with
          sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
          x21 := rb.x3, x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
        cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2; rfl
      rw [show regsOwn rb2 = regsOwn _ from congrArg regsOwn hr2]; dsimp only [PathStack, PathStackProp, stackNeed]
      have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [show cap2 - (dirBytes.length + 1) = nameBytes.length + (cap2 - (pathBytes dirBytes nameBytes).length) by omega,
          ptsToUninit_add (addr := ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (m := nameBytes.length) (by omega)]
      sym_steps
      have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqName nameBytes) :=
        AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hsym_mc)
      have hmc_pure : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat ∧
          (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 ∧
          rb.x3.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
        rw [hnm_nat]; exact ⟨rfl, by bv_omega, hname_bnd⟩
      rw [show ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) nameBytes.length =
          ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 nameBytes.length).toNat by rw [hnm_nat]]
      sym_call hmc
      have hsav3 := savedHigh_of_cs hsav2 ‹CalleeSavedPreserved _ _›
      have hjoin_pb : (ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
          ptsTo (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full nameBytes) =
          ptsTo ptr2 .full (pathBytes dirBytes nameBytes) := by
        dsimp only [pathBytes]; conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
      rw [show (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 nameBytes.length =
          ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length by rw [BitVec.add_assoc, htot_bv]]
      refine reaches_inspect_regs fun rb3 hrb3 => ?_
      refine Reaches.mono_pre ?_
        (h_store_d4 rb3 cap2 ptr2 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
          (by rw [hrb3]; exact hsav3.step) hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd)
      dsimp only [PathStack, PathStackProp, stackNeed]; sep_rw [Entails.of_eq hjoin_pb]; sep_perm
    sym_branch hbhi
    · sym_steps
      have hgt : cap1 - (dirBytes.length + 1) < nameBytes.length := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : nameBytes.length < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : cap1 - (dirBytes.length + 1) < 18446744073709551616),
          decide_eq_true_eq] at hbhi; omega
      have hdr_g := cli_do_reserve_grow_code_gen_ok A ((rb.sp - 112#64) + 8#64) ptr1 1 1 cap1
        (dirBytes ++ [0x2f#8]) (physAvail - pathStep12Phys A dirBytes.length) (slotsAvail - pathStep12Slots A dirBytes.length) hno_ven hdr hfg
      have hreq_nat : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat = dirBytes.length + 1 + nameBytes.length := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have ⟨hc2_8, hc2_req, hc2_32, _, _⟩ :=
        grow_u8_bounds hcap1_le (reqCap := (BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)
          (by omega)
      have hcap2_eq : 1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat) =
          Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length) := by
        rw [Nat.one_mul, hreq_nat, rawVecGrowCapGen_u8_ge8 hcap1_8]
      have hst3_p : pathStep3Phys A dirBytes.length nameBytes.length =
          A.reallocPhys (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) := by
        rw [hcap2_eq]; dsimp only [pathStep3Phys]; rw [← hcap1_eq, ite_eq_right (by omega)]
      have hst3_s : pathStep3Slots A dirBytes.length nameBytes.length =
          A.reallocSlots (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) := by
        rw [hcap2_eq]; dsimp only [pathStep3Slots]; rw [← hcap1_eq, ite_eq_right (by omega)]
      have htot_p : pathTotalPhys A dirBytes.length nameBytes.length =
          pathStep12Phys A dirBytes.length + A.reallocPhys (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) := by
        rw [pathTotalPhys, hst3_p]
      have htot_s : pathTotalSlots A dirBytes.length nameBytes.length =
          pathStep12Slots A dirBytes.length + A.reallocSlots (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) := by
        rw [pathTotalSlots, hst3_s]
      have hpure_dr :
          (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ cap1 ∧
          ptr1 ≠ 0#64 ∧ (dirBytes ++ [0x2f#8]).length ≤ 1 * cap1 ∧
          1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat) ≤ A.maxReq ∧
          A.reallocPhys (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ physAvail - pathStep12Phys A dirBytes.length ∧
          A.reallocSlots (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ slotsAvail - pathStep12Slots A dirBytes.length :=
        ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, by omega, hp1_ne, by simp; omega, by omega, by omega, by omega⟩
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1)),
          show A.Block ptr1 cap1 = A.Block ptr1 (1 * cap1) by rw [Nat.one_mul],
          show ptsToUninit (ptr1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1)) =
            ptsToUninit (ptr1 + BitVec.ofNat 64 (dirBytes.length + 1)) (1 * cap1 - (dirBytes.length + 1)) by rw [Nat.one_mul]]
      simp only [BitVec.add_assoc]
      sym_call hdr_g
      have hsav_g := savedHigh_of_cs hsav1 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr2, hp2_ne, _, _, hp2_bnd⟩
      have hhm2 := A.Heap_mono (pa' := physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
        (sa' := slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)
        (pa := physAvail - pathStep12Phys A dirBytes.length - A.reallocPhys (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) + A.freeRefund (1 * cap1))
        (sa := slotsAvail - pathStep12Slots A dirBytes.length - A.reallocSlots (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat))) (by omega) (by omega)
      sep_rw [hhm2]
      simp only [Nat.one_mul] at hp2_bnd hc2_req ⊢
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp2_bnd hc2_req hc2_8 hc2_32 ⊢
      sym_step; sym_step
      refine reaches_inspect_regs fun rb2 hrb2 => ?_
      refine Reaches.mono_pre ?_
        (h_copy_c0 rb2 _ ptr2 (by omega) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
          (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav_g.step) hc2_req hc2_8 hc2_32 hp2_ne hp2_bnd)
      dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
      rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
      sep_perm
    · have hle_nm : nameBytes.length ≤ cap1 - (dirBytes.length + 1) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : nameBytes.length < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : cap1 - (dirBytes.length + 1) < 18446744073709551616),
          decide_eq_false_iff_not] at hbhi; omega
      have hhm_nm := A.Heap_mono (pa' := physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
        (sa' := slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)
        (pa := physAvail - pathStep12Phys A dirBytes.length) (sa := slotsAvail - pathStep12Slots A dirBytes.length)
        (by dsimp only [pathTotalPhys]; omega) (by dsimp only [pathTotalSlots]; omega)
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1))]
      simp only [BitVec.add_assoc]
      by_cases hnm0 : nameBytes.length = 0
      · have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0
        sym_branch hcbz
        · have hp_eq : pathBytes dirBytes nameBytes = dirBytes ++ [0x2f#8] := by subst hnm_nil; dsimp [pathBytes]; rw [List.append_nil]
          refine reaches_inspect_regs fun rb3 hrb3 => ?_
          refine Reaches.mono_pre ?_
            (h_store_d4 rb3 cap1 ptr1 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
              (by rw [hrb3]; exact hsav1.step) (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
          dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]; rw [hp_eq]
          rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
          simp only [List.length_append, List.length_singleton]
          sep_rw [hhm_nm]; sep_perm
        · exfalso; rw [hnm0] at hcbz; simp at hcbz
      · have hnm_ne : BitVec.ofNat 64 nameBytes.length ≠ 0#64 := ofNat64_ne_zero hnm0 (by omega)
        sym_branch hcbz
        · exfalso; simp [hnm_ne] at hcbz
        · refine reaches_inspect_regs fun rb2 hrb2 => ?_
          refine Reaches.mono_pre ?_
            (h_copy_c0 rb2 cap1 ptr1 hnm0 (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
              (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav1.step) (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
          dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
          rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
          sep_rw [hhm_nm]; sep_perm

set_option maxHeartbeats 400000 in
theorem stores_path_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h32768 : 32768 ≤ A.maxReq)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pathAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (unifiedStoresPathSpec A sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  have v50 := hno_ven pathAtom.id 0x50; have v60 := hno_ven pathAtom.id 0x60
  have v74 := hno_ven pathAtom.id 0x74; have v94 := hno_ven pathAtom.id 0x94
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [unifiedStoresPathSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, hx4, hsret24, hdir_bnd, hname_bnd, htot8192, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx3
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  sym_stack_alloc 112
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [8, 24, 16, 8, 8, 16, 16, 16]
  let stackNeed := 240 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  let PathStack := PathStackProp A rb dqDir dqName dirBytes nameBytes
  have h_join98 := stores_path_join98_ok (onExit := onExit) A h32768 rb dqDir dqName dirBytes nameBytes physAvail slotsAvail
    hno_ven hsym_mc hcode hdr hfg hmc_ctx hsret24 hname_bnd htot8192 hphys hslots hsp hsp_bound
  rw [ptsToUninit_add (addr := (rb.sp - 112#64) + 8#64) (m := 16) (n := 8) (by decide)]
  sym_steps; rw [hx2]; sym_branch htbz
  · sym_steps; rw [hx4]; sym_branch hcbnz
    · have hdir_nz : dirBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hdir_nat : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps; sym_call hshim
      have hsav_sh := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hst12_p : pathStep12Phys A dirBytes.length = A.allocPhys dirBytes.length + A.reallocPhys (Nat.max 8 (2 * dirBytes.length)) := by
        dsimp only [pathStep12Phys]; rw [ite_eq_right (fun h => absurd h hdir_nz)]
      have hst12_s : pathStep12Slots A dirBytes.length = A.allocSlots dirBytes.length + A.reallocSlots (Nat.max 8 (2 * dirBytes.length)) := by
        dsimp only [pathStep12Slots]; rw [ite_eq_right (fun h => absurd h hdir_nz)]
      have hst12_le_p : pathStep12Phys A dirBytes.length ≤ physAvail := by dsimp only [pathTotalPhys] at hphys; omega
      have hst12_le_s : pathStep12Slots A dirBytes.length ≤ slotsAvail := by dsimp only [pathTotalSlots] at hslots; omega
      have hpure_a :
          1 ≤ (BitVec.ofNat 64 dirBytes.length).toNat ∧ (BitVec.ofNat 64 dirBytes.length).toNat ≤ A.maxReq ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 dirBytes.length).toNat ∧
          A.allocPhys (BitVec.ofNat 64 dirBytes.length).toNat ≤ physAvail ∧
          A.allocSlots (BitVec.ofNat 64 dirBytes.length).toNat ≤ slotsAvail := by
        rw [hdir_nat]; exact ⟨by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      sym_call halloc
      have hsav0 := savedHigh_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp0_ne, _, _, hp0_bnd⟩
      obtain ⟨ptr0, hp0_eq⟩ := exists_eq_of_ne hp0_ne
      rw [hp0_eq] at hp0_ne hp0_bnd ⊢; rw [hdir_nat] at hp0_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hp0_ne] at hoom
      · sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqDir dirBytes) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqDir dirBytes hsym_mc)
        have hmc_pure : dirBytes.length = (BitVec.ofNat 64 dirBytes.length).toNat ∧
            ptr0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by
          rw [hdir_nat]; exact ⟨rfl, hp0_bnd, hdir_bnd⟩
        rw [show ptsToUninit ptr0 dirBytes.length = ptsToUninit ptr0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hdir_nat]]
        sym_call hmc
        have hsav0' := savedHigh_of_cs hsav0 ‹CalleeSavedPreserved _ _›
        sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
        rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 dirBytes.length) ptr0]; simp only [BitVec.add_assoc]
        have hdr_g := cli_do_reserve_grow_code_gen_ok A ((rb.sp - 112#64) + 8#64) ptr0 1 1 dirBytes.length dirBytes
          (physAvail - A.allocPhys dirBytes.length) (slotsAvail - A.allocSlots dirBytes.length) hno_ven hdr hfg
        have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hc1_eq : rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1) = Nat.max 8 (2 * dirBytes.length) :=
          rawVecGrowCapGen_u8_pos (by omega)
        have hc1_eq_bv : 1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat) = Nat.max 8 (2 * dirBytes.length) := by
          rw [Nat.one_mul, hdir_nat, h1_nat, hc1_eq]
        have ⟨hc1_8, hc1_req, _, _, _⟩ :=
          grow_u8_bounds (oldCap := dirBytes.length) (by omega)
            (reqCap := (BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)
            (by rw [hdir_nat]; change dirBytes.length + 1 ≤ 16384; omega)
        have hc1_le16 : rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ 16384 := by
          rw [hdir_nat, h1_nat, hc1_eq]; change max _ _ ≤ _; omega
        have hpure_dr1 : 1 * rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1) ≤ A.maxReq := by
          rw [Nat.one_mul, hc1_eq]; change max _ _ ≤ _; omega
        have hpure_dr1' : 1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1) ≤ A.maxReq := by
          rw [hdir_nat]; exact hpure_dr1
        have hpure_dr2 : A.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)) ≤ physAvail - A.allocPhys dirBytes.length := by
          rw [Nat.one_mul, hc1_eq]; omega
        have hpure_dr2' : A.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1)) ≤ physAvail - A.allocPhys dirBytes.length := by
          rw [hdir_nat]; exact hpure_dr2
        have hpure_dr3 : A.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)) ≤ slotsAvail - A.allocSlots dirBytes.length := by
          rw [Nat.one_mul, hc1_eq]; omega
        have hpure_dr3' : A.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1)) ≤ slotsAvail - A.allocSlots dirBytes.length := by
          rw [hdir_nat]; exact hpure_dr3
        have hpure_dr :
            (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ dirBytes.length ∧
            ptr0 ≠ 0#64 ∧ dirBytes.length ≤ 1 * dirBytes.length ∧
            1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ A.maxReq ∧
            A.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail - A.allocPhys dirBytes.length ∧
            A.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail - A.allocSlots dirBytes.length :=
          ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, by omega, hp0_ne, by omega, by rw [hc1_eq_bv]; change max _ _ ≤ _; omega, by rw [hc1_eq_bv]; omega, by rw [hc1_eq_bv]; omega⟩
        rw [show A.Block ptr0 dirBytes.length = A.Block ptr0 (1 * dirBytes.length) by rw [Nat.one_mul]]
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full dirBytes =
          (ptsTo ptr0 .full dirBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 dirBytes.length) (1 * dirBytes.length - dirBytes.length)) by
          rw [Nat.one_mul, Nat.sub_self, ptsToUninit_zero, AtomSep.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := savedHigh_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        have hhm_d := A.Heap_mono (pa' := physAvail - pathStep12Phys A dirBytes.length) (sa' := slotsAvail - pathStep12Slots A dirBytes.length)
          (pa := physAvail - A.allocPhys dirBytes.length - A.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) + A.freeRefund (1 * dirBytes.length))
          (sa := slotsAvail - A.allocSlots dirBytes.length - A.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat))) (by rw [hc1_eq_bv]; omega) (by rw [hc1_eq_bv]; omega)
        simp only [Nat.one_mul] at hhm_d hp1_bnd hc1_req ⊢
        simp only [hdir_nat, h1_nat] at hhm_d hp1_bnd hc1_req hc1_8 hc1_le16 ⊢
        refine reaches_inspect_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?_
          (h_join98 rb1 _ ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]; exact hsav1.step) hc1_eq hc1_req hc1_8 hc1_le16 hp1_ne hp1_bnd)
        dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
        rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
        sep_rw [hhm_d]; sep_perm
    · have hdir0 : dirBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hdir_nil : dirBytes = [] := List.eq_nil_of_length_eq_zero hdir0; subst hdir_nil
      simp only [List.length_nil] at hphys hslots h_join98 ⊢
      sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) 0#64 1#64]; simp only [BitVec.add_assoc]
      have hdr_f := cli_do_reserve_fresh_code_gen_ok A ((rb.sp - 112#64) + 8#64) 1#64 1 1 physAvail slotsAvail hpl_rt hno_ven hdr hfg hrt
      have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
      have hst12_0p : pathStep12Phys A 0 = A.allocPhys 8 := rfl
      have hst12_0s : pathStep12Slots A 0 = A.allocSlots 8 := rfl
      have hst12_0_le_p : A.allocPhys 8 ≤ physAvail := by dsimp only [pathTotalPhys] at hphys; omega
      have hst12_0_le_s : A.allocSlots 8 ≤ slotsAvail := by dsimp only [pathTotalSlots] at hslots; omega
      have hpure_dr1 : 1 * rawVecGrowCapGen 1 0 1 ≤ A.maxReq := by rw [hcap8]; omega
      have hpure_dr2 : A.allocPhys (1 * rawVecGrowCapGen 1 0 1) ≤ physAvail := by rw [hcap8, Nat.one_mul]; omega
      have hpure_dr3 : A.allocSlots (1 * rawVecGrowCapGen 1 0 1) ≤ slotsAvail := by rw [hcap8, Nat.one_mul]; omega
      have hpure_dr :
          (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) ≤ A.maxReq ∧
          A.allocPhys (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail ∧
          A.allocSlots (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail :=
        ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, hpure_dr1, hpure_dr2, hpure_dr3⟩
      sym_call hdr_f
      have hsav1 := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      simp only [hcap8, Nat.one_mul] at hp1_bnd ⊢
      have hhm0 := A.Heap_mono (pa' := physAvail - pathStep12Phys A 0) (sa' := slotsAvail - pathStep12Slots A 0)
        (pa := physAvail - A.allocPhys 8) (sa := slotsAvail - A.allocSlots 8) (by omega) (by omega)
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (h_join98 rb1 8 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) rfl (by decide) (by decide) (by decide) hp1_ne hp1_bnd)
      dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
      try rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
      simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
      sep_rw [hhm0]; sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz


theorem stores_path_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded pathAtom pl) (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  let A := mkMallocngCliAlloc m hpl_rt hrt hm
  by_cases h8192 : dirBytes.length + 1 + nameBytes.length ≤ 8192
  · have hp_le : pathTotalPhys A dirBytes.length nameBytes.length ≤ PATH_PHYS := by
      have hpp : PATH_PHYS = 3 * IO_STEP_PHYS := rfl
      have hfc : 65536 ≤ FILE_CAP := by dsimp [FILE_CAP]; decide
      have hm1 : Nat.max 8 (2 * dirBytes.length) ≤ 16384 := by change max _ _ ≤ _; omega
      have hm2 : Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length) ≤ 32768 := by
        change max (2 * max _ _) _ ≤ _; omega
      dsimp only [pathTotalPhys, pathStep12Phys, pathStep3Phys, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocPhysCost_le_io_step (req := 8) (by omega)
      have hd := mallocPhysCost_le_io_step (req := dirBytes.length) (by omega)
      have hc1 := reallocPhysCost_le_io_step (req := Nat.max 8 (2 * dirBytes.length)) (by omega)
      have hc2 := reallocPhysCost_le_io_step
        (req := Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length)) (by omega)
      split_ifs <;> omega
    have hs_le : pathTotalSlots A dirBytes.length nameBytes.length ≤ PATH_SLOTS := by
      have hps : PATH_SLOTS = 3 * IO_STEP_SLOTS := rfl
      dsimp only [pathTotalSlots, pathStep12Slots, pathStep3Slots, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocSlotsCost_le_io_step 8
      have hd := mallocSlotsCost_le_io_step dirBytes.length
      have hc1 := reallocSlotsCost_le_io_step (Nat.max 8 (2 * dirBytes.length))
      have hc2 := reallocSlotsCost_le_io_step
        (Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length))
      split_ifs <;> omega
    refine AbiCallOk.conseq
      (spec := unifiedStoresPathSpec A sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail)
      (by dsimp only [unifiedStoresPathSpec, storesPathSpec, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
          change 240 + max 64 (max m.mallocStackNeed (max 64 m.reallocStackNeed)) ≤
            240 + max 64 (max m.mallocStackNeed m.reallocStackNeed); omega)
      (fun _ => by
        dsimp only [storesPathSpec, unifiedStoresPathSpec]
        exact AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [storesPathSpec, unifiedStoresPathSpec]
        exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (A.Heap_mono (by omega) (by omega)))))
      (stores_path_code_gen_ok A (by dsimp [A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
        sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
        hpl_rt hno_ven hsym_mc hcode hdr hfg hmc_ctx hrt)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [storesPathSpec]
    exact reaches_pull_pure_4 fun h => (h8192 h.2.2.2.2.2.2.2.2.1).elim
theorem stores_path_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) :=
  stores_path_code_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem stores_path_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx
      (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  exact stores_path_code_ok m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmtPath
