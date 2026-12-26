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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParsePathDecomp

/-!
# `libsignal_cli::stores::path` & Shared Formatting Helpers (`Cli.ParseFmtPath`)

Proves `0-sorry` layout-independent contracts for `stores::path` (`73i`, ProofLib V5) and shared
callee-saved / capacity helpers in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmtPath

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustNoAllocShimSpec
  rawVecMinNonZeroCap rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  unifiedDoReserveFreshSpec unifiedDoReserveGrowSpec
  cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step reallocPhysCost_le_io_step
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  pathBytes CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  cliDoReserveAtom cliFinishGrowAtom ofNat64_ne_zero
  reaches_pull_pure_4 ptsToU64_pair_eq le128_append64
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.CliV5ParsePathDecomp (
  cliParsePath_ccTable cliParsePath_hints cliParsePath_l2 cliParsePath_lowerSoundWith
)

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

/-! ## 2. `libsignal_cli::stores::path` (`pathAtom`, `73i`, ProofLib V5) -/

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

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 0x8000000000000000#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact pure_sepConj_elim_left h

private def pathSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr cliDoReserveAtom.id
  | _ => pl.atomAddr pathAtom.id

private def pathStackOf (allocSN reallocSN : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => allocSN
  | 3 => 0
  | 4 => 112 + Nat.max 64 (Nat.max allocSN reallocSN)
  | _ => 224 + Nat.max 64 (Nat.max allocSN reallocSN)

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
  exact BitVec.add_zero _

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
  let maxCallee : Nat := 112 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)
  let stackOf := pathStackOf A.allocStackNeed A.reallocStackNeed
  let shimV4 : V4CallSpec SepProp :=
    mkV4GprSpec 2 0 0 (gprPre rustNoAllocShimSpec) (gprPost rustNoAllocShimSpec)
  let mkAllocV4 (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 3 2 1 (gprPre (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed))
      (gprPost (unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots pa sa A.allocStackNeed))
  let mkMemcpyV4 (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
    mkV4GprSpec 4 3 1 (gprPre (memcpyUninitSpec dq bs)) (gprPost (memcpyUninitSpec dq bs))
  let mkFreshV4 (selfPtr oldPtr : BitVec 64) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 5 5 0 (gprPre (unifiedDoReserveFreshSpec A selfPtr oldPtr 1 1 pa sa))
      (gprPost (unifiedDoReserveFreshSpec A selfPtr oldPtr 1 1 pa sa))
  let mkGrowV4 (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 5 5 0 (gprPre (unifiedDoReserveGrowSpec A selfPtr oldPtr 1 1 oldCap bs pa sa))
      (gprPost (unifiedDoReserveGrowSpec A selfPtr oldPtr 1 1 oldCap bs pa sa))
  let ext : Arm64EnvCtx :=
    { symAddr := pathSymAddr pl
      callConvs := cliParsePath_ccTable
      calls := fun s cId sp =>
        (s = 1 ∧ cId = 2 ∧ sp = shimV4) ∨
        (s = 2 ∧ cId = 3 ∧ ∃ pa sa, sp = mkAllocV4 pa sa) ∨
        (s = 3 ∧ cId = 4 ∧ ∃ dq bs, sp = mkMemcpyV4 dq bs) ∨
        (s = 4 ∧ cId = 5 ∧
          ((∃ selfPtr oldPtr pa sa, sp = mkFreshV4 selfPtr oldPtr pa sa) ∨
           (∃ selfPtr oldPtr oldCap bs pa sa, sp = mkGrowV4 selfPtr oldPtr oldCap bs pa sa)))
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩ | ⟨rfl, rfl, dq, bs, rfl⟩ | ⟨rfl, rfl, hDr⟩
    · have hcc : cc = aapcs64CallConv 0 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt)
    · have hcc : cc = aapcs64CallConv 2 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 2 1 A.allocStackNeed .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (A.alloc_ok pa sa)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm; subst hsig
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl 0) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq bs hsym_mc))
    · have hcc : cc = aapcs64CallConv 5 0 0 0 false := Option.some.inj hLook.symm; subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 5 0 maxCallee .sysv := Option.some.inj hSig.symm; subst hsig
      rcases hDr with ⟨selfPtr, oldPtr, pa, sa, rfl⟩ | ⟨selfPtr, oldPtr, oldCap, bs, pa, sa, rfl⟩
      · exact fnSpecAt_of_abiCallOk_gpr
          (by dsimp only [maxCallee, unifiedDoReserveFreshSpec]; simp only [Nat.max_def]; split_ifs <;> omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cli_do_reserve_fresh_code_gen_ok A selfPtr oldPtr 1 1 pa sa hpl_rt hno_ven hdr hfg hrt)
      · exact fnSpecAt_of_abiCallOk_gpr
          (by dsimp only [maxCallee, unifiedDoReserveGrowSpec]; simp only [Nat.max_def]; split_ifs <;> omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr 1 1 oldCap bs pa sa hno_ven hdr hfg)
  let P : MidProg :=
    MidProg.add MidProg.empty 5
      { fn := cliParsePath_l2
        cc := 0
        abPred := FrameChunksAbLayout cliParsePath_hints.frameSize cliParsePath_hints.chunks }
  have hVen : ctx ⊢ AtomVeneersLoaded pathAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hno_ven pathAtom.id))
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
    intro envCtx _ _ _ hCalls
    have hstk5 : stackOf 5 = cliParsePath_hints.frameSize + maxCallee := by
      change 224 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed) =
        112 + (112 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed)); omega
    rw [hstk5]
    refine cliParsePath_lowerSoundWith onExit pl ctx envCtx maxCallee
      (fun d => stackOf d.sym) hcode hVen ?_ ?_
    · intro d hd
      simp only [cliParsePath_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [stackOf, pathStackOf, maxCallee]; simp only [Nat.max_def]; split_ifs <;> omega)
    · intro desc calleeCc sig spec hmem hLook hSig hCall
      simp only [cliParsePath_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLook hSig hCall⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 1 2 calleeCc sig spec hLook hSig hCall⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 2 3 calleeCc sig spec hLook hSig hCall⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 3 4 calleeCc sig spec hLook hSig hCall⟩
      · dsimp only at hLook hSig hCall ⊢
        rw [resolveTarget_atom_zero]
        exact ⟨rfl, hCalls 4 5 calleeCc sig spec hLook hSig hCall⟩
  let targetSpec :=
    unifiedStoresPathSpec A sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (sym := 5) (ccId := 0) (nArgs := 5) (nRets := 0) (tp := 0#64)
    hLinked rfl (by change 224 + _ ≤ 240 + _; omega)
    (gprPre targetSpec) (gprPost targetSpec) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, unifiedStoresPathSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hsret24, hdir_bnd, hname_bnd, htot8192, hphys, hslots⟩ => ?_
  subst x0 x1 x2 x3 x4
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hdir_nat : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hplen : (pathBytes dirBytes nameBytes).length = dirBytes.length + 1 + nameBytes.length := by
    dsimp [pathBytes]; simp; omega
  have hbit63 : BitVec.ofNat 64 dirBytes.length &&& 0x8000000000000000#64 = 0#64 :=
    bit63_zero_of_lt (by rw [hdir_nat]; omega)
  prog_inline; intro ab _
  dsimp only [List.map]
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ A.Heap physAvail slotsAvail))
    (by sep_cancel) ?_
  refine pure_sepConj_elim_left fun hab32 => ?_
  have hab8_16 : (ab 0 + 8#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hlen1_bv : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := by bv_omega
  have htot_bv : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length =
      BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length := by rw [hplen]; bv_omega
  let postK : List Val → SepProp := fun rets =>
    |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParsePath_l2.allocas ab ∗
      matchGprList 0 rets (gprPost targetSpec
        [sretPtr, dirPtr, BitVec.ofNat 64 dirBytes.length, namePtr, BitVec.ofNat 64 nameBytes.length]))
  -- Shared block 10: write sret Vec<u8> header & reclaim 32 B stack alloca.
  have hB10 : ∀ (cap2 : Nat) (ptr2 : BitVec 64),
      dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
      ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ab 0 + 16#64) .full ptr2 ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
        ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
        ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
          (cap2 - (pathBytes dirBytes nameBytes).length) ∗
        A.Block ptr2 cap2 ∗
        A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
          (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliParsePath_l2 ab postK postK (fun o _ => onExit o) 10
        [.int .w64 (BitVec.ofNat 64 (dirBytes.length + 1)),
         .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 nameBytes.length)] := by
    intro cap2 ptr2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    have hp_ab : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ab 0 + 16#64) .full ptr2) =
        ptsTo (ab 0 + 8#64) .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) := by
      have h := ptsToU64_pair_eq (ab 0 + 8#64) (BitVec.ofNat 64 cap2) ptr2
      rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega, ← le128_append64] at h
      exact h
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide)]
    refine Entails.trans (by sep_rw [Entails.of_eq hp_ab]; sep_cancel : _ ⊢
      ptsTo (ab 0 + 8#64) .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsToUninit (ab 0) 8 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
      ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
      ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
        (cap2 - (pathBytes dirBytes nameBytes).length) ∗
      A.Block ptr2 cap2 ∗
      A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
        (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)) ?_
    prog_enter; prog_steps_block
    dsimp only [postK, matchGprList, gprPost, targetSpec, unifiedStoresPathSpec, regsOfGpr,
      ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
    have hsret_pair : ptsTo sretPtr .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) =
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (sretPtr + 8#64) .full ptr2) := by
      rw [le128_append64, ← ptsToU64_pair_eq]
    have hvec_out :
        (ptsTo sretPtr .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) ∗
          ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
            (cap2 - (pathBytes dirBytes nameBytes).length) ∗
          A.Block ptr2 cap2) ⊢
        RustVecU8Own A.Block sretPtr .full (pathBytes dirBytes nameBytes) := by
      rw [hsret_pair, htot_bv]
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ cap2)
      refine Entails.trans ?_ (sepExists_intro _ ptr2)
      simp only [show cap2 ≠ 0 by omega, ↓reduceIte]
      exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp2_ne, hp2_bnd⟩ (by sep_cancel)
    have hab_reclaim :
        (ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length))) ⊢
        |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParsePath_l2.allocas ab := by
      have h16 := AtomSep.ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2))
      have h8 := AtomSep.ptsTo_uninit_of_full (ab 0 + 24#64)
        (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length))
      rw [show (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)).length = 16 from rfl] at h16
      rw [show (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length)).length = 8 from rfl] at h8
      refine Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro _) (AtomSep.bupd_sep_pair h16 h8)) ?_
      refine Entails.trans (AtomSep.bupd_sep_pair (Entails.rfl) (Entails.rfl)) (AtomSep.bupd_mono ?_)
      simp only [ProofLib.Core.V5.midAllocaRes, cliParsePath_l2]
      refine pure_sepConj_intro_left hab32 ?_
      change _ ⊢ ptsToUninit (ab 0) 32 ∗ emp
      rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide),
          show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (addr := ab 0 + 8#64) (m := 16) (n := 8) (by decide),
          show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
      sep_cancel
    refine Entails.trans (Q :=
        (ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length))) ∗
        ((ptsTo sretPtr .full (leBytes128 (ptr2 ++ BitVec.ofNat 64 cap2)) ∗
          ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length)) ∗
          ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
            (cap2 - (pathBytes dirBytes nameBytes).length) ∗
          A.Block ptr2 cap2) ∗
        (ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
            (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length))))
      (by sep_cancel) ?_
    exact Entails.trans (AtomSep.bupd_sep_pair hab_reclaim
      (Entails.trans (sepConj_mono_left _ hvec_out) (AtomSep.bupd_intro _))) (AtomSep.bupd_mono (by sep_cancel))
  -- Shared block 9: `memcpy(ptr2 + (dirLen + 1), namePtr, nameLen)` then jump to block 10.
  have hB9 : ∀ (cap2 : Nat) (ptr2 : BitVec 64),
      dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
      ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      (ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ab 0 + 16#64) .full ptr2 ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
        ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
        A.Block ptr2 cap2 ∗
        A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
          (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } cliParsePath_l2 ab postK postK (fun o _ => onExit o) 9
        [.int .w64 (BitVec.ofNat 64 (dirBytes.length + 1)),
         .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 nameBytes.length),
         .int .w64 namePtr] := by
    intro cap2 ptr2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    rw [show cap2 - (dirBytes.length + 1) = nameBytes.length + (cap2 - (pathBytes dirBytes nameBytes).length) by omega,
        ptsToUninit_add (addr := ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (m := nameBytes.length) (by omega)]
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1
      (xs := [ptr2 + BitVec.ofNat 64 (dirBytes.length + 1), namePtr, BitVec.ofNat 64 nameBytes.length])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 (ab 0 + 16#64) .full ptr2 ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗
        ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsToUninit ((ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 nameBytes.length)
          (cap2 - (pathBytes dirBytes nameBytes).length) ∗
        A.Block ptr2 cap2 ∗
        A.Heap (physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
          (slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length))
      rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqName, nameBytes, rfl⟩))) rfl rfl
      (by
        dsimp only [gprPre, memcpyUninitSpec, regsOfGpr]
        rw [hnm_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by bv_omega, hname_bnd⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro _r0
    dsimp only [gprPost, memcpyUninitSpec, regsOfGpr]
    dsimp only [wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have hjoin_pb : (ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsTo (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full nameBytes) =
        ptsTo ptr2 .full (pathBytes dirBytes nameBytes) := by
      dsimp only [pathBytes]
      conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
    rw [show (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 nameBytes.length =
        ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length by rw [BitVec.add_assoc, htot_bv]]
    refine Entails.trans ?_ (hB10 cap2 ptr2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd)
    sep_rw [Entails.of_eq hjoin_pb]
    sep_cancel
  -- Shared block 7 post-reserve continuation: write `'/'`, optionally grow for `nameBytes`, copy, return.
  have hB7_after : ∀ (cap1 : Nat) (ptr1 oldPtr : BitVec 64),
      cap1 = Nat.max 8 (2 * dirBytes.length) →
      dirBytes.length + 1 ≤ cap1 → 8 ≤ cap1 → cap1 ≤ 16384 →
      ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      (ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (ab 0 + 16#64) .full ptr1 ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
        ptsTo ptr1 .full dirBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) ∗
        A.Block ptr1 cap1 ∗
        A.Heap (physAvail - pathStep12Phys A dirBytes.length)
          (slotsAvail - pathStep12Slots A dirBytes.length)) ⊢
      wpOps (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (cliParsePath_l2.blocks[7].ops.drop 17)
        ([.int .w64 (ab 0 + 24#64), .int .w64 (ab 0 + 16#64), .int .w64 8#64, .int .w64 (ab 0 + 8#64),
          .int .w64 1#64, .int .w32 1#32, .int .w64 1#64, .int .w32 1#32, .int .w64 1#64, .int .w32 1#32,
          .int .w64 (BitVec.ofNat 64 dirBytes.length), .int .w64 0#64, .int .w64 (ab 0 + 8#64),
          .int .w64 oldPtr, .int .w64 namePtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
          .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dirBytes.length)])
        (fun env' => ProofLib.V4.wpTerm
          (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext 7
          (wpBlockTerm (progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased ext { tlsBase := 0#64 } cliParsePath_l2 ab postK postK (fun o _ => onExit o))
          postK postK (.condBr 0 11 [5, 30, 29, 28] 8 [5, 30, 29, 28]) env') := by
    intro cap1 ptr1 oldPtr hcap1_eq hcap1_ge hcap1_8 hcap1_le hp1_ne hp1_bnd
    rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega,
        ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 dirBytes.length) (m := 1) (by omega)]
    prog_steps_block
    have hslash_join : (ptsTo ptr1 .full dirBytes ∗
        ptsTo (ptr1 + BitVec.ofNat 64 dirBytes.length) .full
          (ProofLib.V4.Val.encodeLE .w8 (.int .w8 (BitVec.truncate ProofLib.V4.W.w8.bits 47#32)))) =
        ptsTo ptr1 .full (dirBytes ++ [0x2f#8]) := by
      dsimp only [ProofLib.V4.Val.encodeLE]
      rw [show BitVec.truncate ProofLib.V4.W.w8.bits 47#32 = 0x2f#8 from rfl]
      exact (ptsTo_append (by simp; omega)).symm
    have hrem_bv : BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 dirBytes.length + 1#64) =
        BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by
      rw [hlen1_bv]; bv_omega
    rw [show (ptr1 + BitVec.ofNat 64 dirBytes.length) + 1#64 = ptr1 + BitVec.ofNat 64 (dirBytes.length + 1) by
      rw [BitVec.add_assoc, hlen1_bv], hrem_bv, hlen1_bv]
    by_cases hgrow : cap1 - (dirBytes.length + 1) < nameBytes.length
    · have hugt : (BitVec.ofNat 64 (cap1 - (dirBytes.length + 1))).ult (BitVec.ofNat 64 nameBytes.length) = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      prog_branch_true
      prog_enter; prog_steps_block
      have hreq_nat : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat =
          dirBytes.length + 1 + nameBytes.length := by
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
      refine wpProgOps_call_ext_gpr0
        (xs := [ab 0 + 8#64, BitVec.ofNat 64 (dirBytes.length + 1), BitVec.ofNat 64 nameBytes.length, 1#64, 1#64])
        (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
          ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes)
        rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨ab 0 + 8#64, ptr1, cap1, dirBytes ++ [0x2f#8],
          physAvail - pathStep12Phys A dirBytes.length, slotsAvail - pathStep12Slots A dirBytes.length, rfl⟩⟩)))
        rfl rfl
        (by
          dsimp only [gprPre, unifiedDoReserveGrowSpec, regsOfGpr]
          sep_rw [Entails.of_eq hslash_join]
          rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
              show A.Block ptr1 cap1 = A.Block ptr1 (1 * cap1) by rw [Nat.one_mul],
              show cap1 - (dirBytes.length + 1) = 1 * cap1 - (dirBytes ++ [0x2f#8]).length by simp,
              show (dirBytes ++ [0x2f#8]).length = dirBytes.length + 1 by simp]
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, hab8_16, rfl, rfl, by decide, by decide, by decide, by omega, hp1_ne,
             by simp; omega, by omega, by omega, by omega⟩ Entails.rfl))
          sep_cancel)
        ?_
      dsimp only [gprPost, unifiedDoReserveGrowSpec, regsOfGpr]
      rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
          AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun ptr2 => ?_
      refine entails_pure_left_pair fun ⟨hp2_ne, _, _, hp2_bnd⟩ => ?_
      have hhm2 := A.Heap_mono
        (pa' := physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
        (sa' := slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)
        (pa := physAvail - pathStep12Phys A dirBytes.length -
          A.reallocPhys (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) +
          A.freeRefund (1 * cap1))
        (sa := slotsAvail - pathStep12Slots A dirBytes.length -
          A.reallocSlots (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)))
        (by omega) (by omega)
      simp only [Nat.one_mul, List.length_append, List.length_singleton] at hhm2 hp2_bnd hc2_req ⊢
      rw [hreq_nat] at hhm2 hp2_bnd hc2_req hc2_8 hc2_32 ⊢
      prog_steps_block
      refine Entails.trans ?_ (hB9 (rawVecGrowCapGen 1 cap1 (dirBytes.length + 1 + nameBytes.length)) ptr2
        hc2_req hc2_8 hc2_32 hp2_ne hp2_bnd)
      sep_rw [hhm2]
      sep_cancel
    · have hnot_ugt : (BitVec.ofNat 64 (cap1 - (dirBytes.length + 1))).ult (BitVec.ofNat 64 nameBytes.length) = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      prog_branch_false
      have hhm_nm := A.Heap_mono
        (pa' := physAvail - pathTotalPhys A dirBytes.length nameBytes.length)
        (sa' := slotsAvail - pathTotalSlots A dirBytes.length nameBytes.length)
        (pa := physAvail - pathStep12Phys A dirBytes.length)
        (sa := slotsAvail - pathStep12Slots A dirBytes.length)
        (by dsimp only [pathTotalPhys]; omega) (by dsimp only [pathTotalSlots]; omega)
      prog_enter; prog_steps_block
      by_cases hnm0 : nameBytes.length = 0
      · have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0
        have hp_eq : pathBytes dirBytes nameBytes = dirBytes ++ [0x2f#8] := by
          subst hnm_nil; dsimp [pathBytes]; rw [List.append_nil]
        have hnm_bv0 : BitVec.ofNat 64 nameBytes.length = 0#64 := by rw [hnm0]
        prog_branch_true
        refine Entails.trans ?_ (hB10 cap1 ptr1 (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
        sep_rw [Entails.of_eq hslash_join]
        sep_rw [hhm_nm]
        rw [hp_eq, show (dirBytes ++ [0x2f#8]).length = dirBytes.length + 1 by simp]
        sep_cancel
      · have hnm_ne : BitVec.ofNat 64 nameBytes.length ≠ 0#64 := ofNat64_ne_zero hnm0 (by omega)
        prog_branch_false
        refine Entails.trans ?_ (hB9 cap1 ptr1 (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
        sep_rw [Entails.of_eq hslash_join]
        sep_rw [hhm_nm]
        sep_cancel
  -- Main entry: B0 -> B3 -> (B4 | B5 -> B6) -> B7 -> hB7_after.
  prog_enter; prog_steps_block; prog_branch_true
  prog_enter; prog_steps_block
  by_cases hdir0 : dirBytes.length = 0
  · have hdir_nil : dirBytes = [] := List.eq_nil_of_length_eq_zero hdir0
    subst hdir_nil
    simp only [List.length_nil] at hphys hslots hB7_after hlen1_bv htot_bv hdir_nat ⊢
    prog_branch_false
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
    have hst12_0p : pathStep12Phys A 0 = A.allocPhys 8 := rfl
    have hst12_0s : pathStep12Slots A 0 = A.allocSlots 8 := rfl
    have hst12_0_le_p : A.allocPhys 8 ≤ physAvail := by dsimp only [pathTotalPhys] at hphys; omega
    have hst12_0_le_s : A.allocSlots 8 ≤ slotsAvail := by dsimp only [pathTotalSlots] at hslots; omega
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 8#64, 0#64, 1#64, 1#64, 1#64])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir [] ∗ ptsTo namePtr dqName nameBytes)
      rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨ab 0 + 8#64, 1#64, physAvail, slotsAvail, rfl⟩⟩)))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedDoReserveFreshSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ptsToU64]
        rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
            show (0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat = 1 from rfl, hcap8, Nat.one_mul]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, hab8_16, rfl, rfl, by decide, by decide, by decide, by omega, hst12_0_le_p, hst12_0_le_s⟩ Entails.rfl))
        sep_cancel)
      ?_
    dsimp only [gprPost, unifiedDoReserveFreshSpec, regsOfGpr]
    rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
        show (0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat = 1 from rfl,
        hcap8, Nat.one_mul, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun ptr1 => ?_
    refine entails_pure_left_pair fun ⟨hp1_ne, _, _, hp1_bnd⟩ => ?_
    refine Entails.trans ?_ (hB7_after 8 ptr1 1#64 rfl (by decide) (by decide) (by decide) hp1_ne hp1_bnd)
    rw [hst12_0p, hst12_0s, show BitVec.ofNat 64 0 = 0#64 from rfl]
    simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
    sep_cancel
  · have hdir_ne : BitVec.ofNat 64 dirBytes.length ≠ 0#64 := ofNat64_ne_zero hdir0 (by omega)
    prog_branch_true
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (xs := [])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ A.Heap physAvail slotsAvail)
      rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl (by dsimp only [gprPre, rustNoAllocShimSpec]; sep_cancel) ?_
    prog_steps_block
    have hst12_p : pathStep12Phys A dirBytes.length = A.allocPhys dirBytes.length + A.reallocPhys (Nat.max 8 (2 * dirBytes.length)) := by
      dsimp only [pathStep12Phys]; rw [ite_eq_right (fun h => absurd h hdir0)]
    have hst12_s : pathStep12Slots A dirBytes.length = A.allocSlots dirBytes.length + A.reallocSlots (Nat.max 8 (2 * dirBytes.length)) := by
      dsimp only [pathStep12Slots]; rw [ite_eq_right (fun h => absurd h hdir0)]
    have hst12_le_p : pathStep12Phys A dirBytes.length ≤ physAvail := by dsimp only [pathTotalPhys] at hphys; omega
    have hst12_le_s : pathStep12Slots A dirBytes.length ≤ slotsAvail := by dsimp only [pathTotalSlots] at hslots; omega
    refine wpProgOps_call_ext_gpr1
      (xs := [BitVec.ofNat 64 dirBytes.length, 1#64])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit sretPtr 24 ∗
        ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes)
      rfl (Or.inr (Or.inl ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩)) rfl rfl
      (by
        dsimp only [gprPre, unifiedRdlAllocSpec, regsOfGpr]
        rw [hdir_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro ptr0
    dsimp only [gprPost, unifiedRdlAllocSpec, regsOfGpr]
    rw [hdir_nat]
    refine entails_pure_left_pair fun ⟨hp0_ne, _, _, hp0_bnd⟩ => ?_
    prog_steps_block; prog_branch_false
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1
      (xs := [ptr0, dirPtr, BitVec.ofNat 64 dirBytes.length])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit sretPtr 24 ∗ ptsTo namePtr dqName nameBytes ∗
        A.Block ptr0 dirBytes.length ∗
        A.Heap (physAvail - A.allocPhys dirBytes.length) (slotsAvail - A.allocSlots dirBytes.length))
      rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqDir, dirBytes, rfl⟩))) rfl rfl
      (by
        dsimp only [gprPre, memcpyUninitSpec, regsOfGpr]
        rw [hdir_nat]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hp0_bnd, hdir_bnd⟩ Entails.rfl))
        sep_cancel)
      ?_
    intro _r0
    dsimp only [gprPost, memcpyUninitSpec, regsOfGpr]
    prog_steps_block
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
    have hc1_eq : rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1) = Nat.max 8 (2 * dirBytes.length) :=
      rawVecGrowCapGen_u8_pos (by omega)
    have hc1_eq_bv : 1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat) =
        Nat.max 8 (2 * dirBytes.length) := by
      rw [Nat.one_mul, hdir_nat, h1_nat, hc1_eq]
    have ⟨hc1_8, hc1_req, _, _, _⟩ :=
      grow_u8_bounds (oldCap := dirBytes.length) (by omega)
        (reqCap := (BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)
        (by rw [hdir_nat]; change dirBytes.length + 1 ≤ 16384; omega)
    have hc1_le16 : rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1) ≤ 16384 := by
      rw [hc1_eq]; change max _ _ ≤ _; omega
    refine wpProgOps_call_ext_gpr0
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 dirBytes.length, 1#64, 1#64, 1#64])
      (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes)
      rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨ab 0 + 8#64, ptr0, dirBytes.length, dirBytes,
        physAvail - A.allocPhys dirBytes.length, slotsAvail - A.allocSlots dirBytes.length, rfl⟩⟩)))
      rfl rfl
      (by
        dsimp only [gprPre, unifiedDoReserveGrowSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ptsToU64]
        rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
            show A.Block ptr0 dirBytes.length = A.Block ptr0 (1 * dirBytes.length) by rw [Nat.one_mul],
            Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, hab8_16, rfl, rfl, by decide, by decide, by decide, by omega, hp0_ne, by omega,
           by rw [hc1_eq_bv]; change max _ _ ≤ _; omega, by rw [hc1_eq_bv]; omega, by rw [hc1_eq_bv]; omega⟩ Entails.rfl))
        sep_cancel)
      ?_
    dsimp only [gprPost, unifiedDoReserveGrowSpec, regsOfGpr]
    rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega, AtomSep.sepExists_sepConj_left]
    refine sepExists_elim fun ptr1 => ?_
    refine entails_pure_left_pair fun ⟨hp1_ne, _, _, hp1_bnd⟩ => ?_
    have hhm_d := A.Heap_mono
      (pa' := physAvail - pathStep12Phys A dirBytes.length)
      (sa' := slotsAvail - pathStep12Slots A dirBytes.length)
      (pa := physAvail - A.allocPhys dirBytes.length -
        A.reallocPhys (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) +
        A.freeRefund (1 * dirBytes.length))
      (sa := slotsAvail - A.allocSlots dirBytes.length -
        A.reallocSlots (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)))
      (by rw [hc1_eq_bv]; omega) (by rw [hc1_eq_bv]; omega)
    simp only [Nat.one_mul, hdir_nat, h1_nat] at hhm_d hp1_bnd hc1_req hc1_8 ⊢
    refine Entails.trans ?_ (hB7_after (rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)) ptr1
      ptr0 hc1_eq hc1_req hc1_8 hc1_le16 hp1_ne hp1_bnd)
    sep_rw [hhm_d]
    sep_cancel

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
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [storesPathSpec, unifiedStoresPathSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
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
