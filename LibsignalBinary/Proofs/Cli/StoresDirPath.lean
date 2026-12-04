/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtPath
import GeneratedLean.CliAtoms

/-!
# Tight `< 4096`-Byte `stores::path` Contract for `Dir::get` (`Cli.StoresDirPath`)

Proves `stores_path_4096_ok` (`DIR_PATH_PHYS := 1,100,000` B) for `Dir::get` under
`dirBytes.length + 1 + nameBytes.length < 4096` (`DirValidRead`), fitting cleanly inside
`DIR_GET_PHYS = IO_CALL_PHYS + 1,250,000` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDirPath

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Dfrac Entails
  Reaches regsOwn ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero
  ptsToUninit_add bupd_intro sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
  freePhysRefund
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
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_STEP_SLOTS mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step reaches_inspect_regs
)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_SLOTS)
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
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  exists_eq_of_ne SavedHigh SavedHigh.step savedHigh_of_cs grow_u8_bounds sp112_bounds
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

/-- Tight `1.10 MB` physical-memory budget for `stores::path` when `eff.length < 4096`. -/
@[expose] def DIR_PATH_PHYS : Nat := 1100000

/-- Tight `< 4096`-byte `libsignal_cli::stores::path` contract used by `Dir::get`. -/
@[expose] def dirPath4096Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length < 4096 ∧
      DIR_PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)

theorem dirPath4096Spec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqD dqN : Dfrac)
    (d n : List (BitVec 8)) (pa sa : Nat) :
    (dirPath4096Spec m sretPtr dirPtr namePtr dqD dqN d n pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dirPath4096Spec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqD dqN : Dfrac)
    (d n : List (BitVec 8)) (pa sa : Nat) :
    (dirPath4096Spec m sretPtr dirPtr namePtr dqD dqN d n pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem mallocPhysCost_small {req : Nat} (hle : req ≤ 8192) :
    mallocPhysCost req ≤ 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD
  have hlt : req < 131052 := by omega
  simp only [hlt, ↓reduceIte]
  exact Nat.min_le_right _ _

private theorem reallocPhysCost_small {req : Nat} (hle : req ≤ 8192) :
    reallocPhysCost req ≤ 131072 + 48 * req :=
  mallocPhysCost_small hle

private theorem grow_cap_small {oldCap reqCap : Nat} (hold : oldCap ≤ 4095) (hreq : reqCap ≤ 4095) :
    rawVecGrowCapGen 1 oldCap reqCap ≤ 8190 ∧
    (rawVecGrowCapGen 1 oldCap reqCap < reqCap → False) := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap
  simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

private theorem path_two_grow_budget {d n : Nat} (hd1 : 1 ≤ d) (htot : d + 1 + n < 4096) :
    let cap1 := rawVecGrowCapGen 1 d (d + 1)
    let cap2 := rawVecGrowCapGen 1 cap1 (d + 1 + n)
    mallocPhysCost d + reallocPhysCost cap1 +
      (if cap1 < d + 1 + n then reallocPhysCost cap2 else 0) ≤ DIR_PATH_PHYS := by
  intro cap1 cap2
  have hc1_le : cap1 ≤ 8190 := (grow_cap_small (by omega) (by omega)).1
  have hm0 := mallocPhysCost_small (req := d) (by omega)
  have hm1 := reallocPhysCost_small (req := cap1) (by omega)
  dsimp only [DIR_PATH_PHYS]
  by_cases hlt : cap1 < d + 1 + n
  · simp only [hlt, ↓reduceIte]
    have hc1_2d : 2 * d ≤ cap1 := by
      dsimp only [cap1]; unfold rawVecGrowCapGen rawVecMinNonZeroCap
      simp only [Nat.max_def, ↓reduceIte]; split_ifs <;> omega
    have hc1_4094 : cap1 ≤ 4094 := by omega
    have hc2_le : cap2 ≤ 8190 := (grow_cap_small (by omega) (by omega)).1
    have hm2 := reallocPhysCost_small (req := cap2) (by omega)
    omega
  · simp only [hlt, ↓reduceIte]; omega

private def PathStackProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) : SepProp :=
  let stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  StackBelow (rb.sp - 112#64) (stackNeed - 112) ∗
    ptsToUninit (rb.sp - 112#64) 8 ∗
    ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsToU64 ((rb.sp - 112#64) + 48#64) .full rb.x25 ∗
    ptsToUninit ((rb.sp - 112#64) + 56#64) 8 ∗
    ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
    ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes

private abbrev PathPostProp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : BitVec 64 → SepProp :=
  fun pc' =>
    let stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp stackNeed ∗
      (RustVecU8Own m.Block rb.x0 .full (pathBytes dirBytes nameBytes) ∗
        ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes ∗
        m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS))

set_option maxHeartbeats 400000 in
private theorem stores_path_4096_join98_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail pa1 : Nat)
    (hpl : CliStoresPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hname_bnd : rb.x3.toNat + nameBytes.length ≤ 2 ^ 64)
    (htot : dirBytes.length + 1 + nameBytes.length < 4096)
    (hslots : PATH_SLOTS ≤ slotsAvail)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (rb1 : MachineRegs) (cap1 : Nat) (ptr1 : BitVec 64)
    (hsp1 : rb1.sp = rb.sp - 112#64) (hx19_1 : rb1.x19 = rb.x0)
    (hx20_1 : rb1.x20 = BitVec.ofNat 64 nameBytes.length) (hx21_1 : rb1.x21 = rb.x3)
    (hx29_1 : rb1.x29 = (rb.sp - 112#64) + 32#64) (hsav1 : SavedHigh rb rb1)
    (hcap1_ge : dirBytes.length + 1 ≤ cap1) (hcap1_8 : 8 ≤ cap1) (hcap1_le : cap1 ≤ 8190)
    (hp1_ne : ptr1 ≠ 0#64) (hp1_bnd : ptr1.toNat + cap1 ≤ 2 ^ 64)
    (hpa1 : physAvail - DIR_PATH_PHYS +
      (if cap1 < dirBytes.length + 1 + nameBytes.length
       then reallocPhysCost (rawVecGrowCapGen 1 cap1 (dirBytes.length + 1 + nameBytes.length))
       else 0) ≤ pa1) :
    Reaches onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id + 0x98#64)
      (ctx ∗ regsOwn rb1 ∗ PathStackProp m rb dqDir dqName dirBytes nameBytes ∗
        ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr1 ∗
        ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        ptsTo ptr1 .full dirBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) ∗
        m.Block ptr1 cap1 ∗ m.Heap pa1 (slotsAvail - 2 * IO_STEP_SLOTS))
      (PathPostProp m rb dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  have vd0 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0xd0
  have v118 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0x118
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hps : PATH_SLOTS = 3 * IO_STEP_SLOTS := rfl
  have hplen : (pathBytes dirBytes nameBytes).length = dirBytes.length + 1 + nameBytes.length := by
    dsimp [pathBytes]; simp; omega
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  let stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  let PathStack := PathStackProp m rb dqDir dqName dirBytes nameBytes
  let PathPost := PathPostProp m rb dqDir dqName dirBytes nameBytes physAvail slotsAvail
  change Reaches onExit _ (ctx ∗ regsOwn rb1 ∗ PathStack ∗ _) PathPost
  have hr1 : rb1 = { rb1 with
      sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
      x21 := rb.x3, x29 := (rb.sp - 112#64) + 32#64 } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx29_1; rfl
  rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
  dsimp only [PathStack, PathStackProp, stackNeed]
  have hp_pair16 := ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 dirBytes.length)
  simp only [BitVec.add_assoc] at hp_pair16; sep_rw [Entails.of_eq hp_pair16]
  rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega,
      ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 dirBytes.length) (m := 1) (by omega)]
  sym_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 47#64)) = 0x2f#8 from rfl]
  sep_rw [Entails.of_eq (show (ptsTo ptr1 .full dirBytes ∗
      ptsTo (ptr1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
    ptsTo ptr1 .full (dirBytes ++ [0x2f#8]) by rw [ptsTo_append (by simp; omega)])]
  have hlen1_bv : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := by bv_omega
  have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (dirBytes.length + 1) =
      BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by bv_omega
  rw [show (ptr1 + BitVec.ofNat 64 dirBytes.length) + 1#64 = ptr1 + BitVec.ofNat 64 (dirBytes.length + 1) by
    rw [BitVec.add_assoc, hlen1_bv]]
  try rw [hlen1_bv]
  rw [hrem_bv]
  have htot_bv : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length =
      BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length := by rw [hplen]; bv_omega
  have h_store_d4 : ∀ (rb3 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
      rb3.sp = rb.sp - 112#64 → rb3.x19 = rb.x0 → rb3.x20 = BitVec.ofNat 64 nameBytes.length →
      rb3.x22 = BitVec.ofNat 64 (dirBytes.length + 1) → rb3.x29 = (rb.sp - 112#64) + 32#64 →
      SavedHigh rb rb3 → dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
      ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id + 0xd4#64)
        (ctx ∗ regsOwn rb3 ∗ PathStack ∗
          ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
          ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
          ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
            (cap2 - (pathBytes dirBytes nameBytes).length) ∗
          m.Block ptr2 cap2 ∗ m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)) PathPost := by
    intro rb3 cap2 ptr2 hsp3 hx19_3 hx20_3 hx22_3 hx29_3 hsav3 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    have hr3 : rb3 = { rb3 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
        x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
      cases rb3; subst hsp3 hx19_3 hx20_3 hx22_3 hx29_3; rfl
    rw [show regsOwn rb3 = regsOwn _ from congrArg regsOwn hr3]
    dsimp only [PathStack, PathStackProp, PathPost, PathPostProp, stackNeed]
    have hp_q := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2
    simp only [BitVec.add_assoc] at hp_q; sep_rw [Entails.of_eq hp_q]
    rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]; sym_steps
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2]
    refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 8#64) _ _ _
      (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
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
      Reaches onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id + 0xc0#64)
        (ctx ∗ regsOwn rb2 ∗ PathStack ∗
          ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
          ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
          ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
          m.Block ptr2 cap2 ∗ m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)) PathPost := by
    intro rb2 cap2 ptr2 _hnm0 hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2 hsav2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    have hr2 : rb2 = { rb2 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
        x21 := rb.x3, x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
      cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2; rfl
    rw [show regsOwn rb2 = regsOwn _ from congrArg regsOwn hr2]
    dsimp only [PathStack, PathStackProp, stackNeed]
    have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show cap2 - (dirBytes.length + 1) = nameBytes.length + (cap2 - (pathBytes dirBytes nameBytes).length) by omega,
        ptsToUninit_add (addr := ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (m := nameBytes.length) (by omega)]
    sym_steps
    have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqName nameBytes) :=
      AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hpl.sym_memcpy)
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
    have hlt_cap1 : cap1 < dirBytes.length + 1 + nameBytes.length := by omega
    simp only [hlt_cap1, ↓reduceIte] at hpa1
    have hdr_g := cli_do_reserve_grow_code_ok m ((rb.sp - 112#64) + 8#64) ptr1 1 1 cap1
      (dirBytes ++ [0x2f#8]) pa1 (slotsAvail - 2 * IO_STEP_SLOTS) hpl.runtime hpl.no_veneers hdr hfg hrt hm
    have hto_eq : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat =
        dirBytes.length + 1 + nameBytes.length := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ⟨hc2_8, hc2_req, hc2_32, _, hc2_max⟩ :=
      grow_u8_bounds (by omega : cap1 ≤ 16384)
        (reqCap := (BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)
        (by rw [hto_eq]; omega)
    have hrc_p : reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ pa1 := by
      rw [Nat.one_mul, hto_eq]; omega
    have hrc_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ slotsAvail - 2 * IO_STEP_SLOTS := by
      have := reallocSlotsCost_le_io_step (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat))
      omega
    have hpure_dr :
        (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
        (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ cap1 ∧
        ptr1 ≠ 0#64 ∧ (dirBytes ++ [0x2f#8]).length ≤ 1 * cap1 ∧
        1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat) ≤ MAX_MALLOC_REQ ∧
        reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ pa1 ∧
        reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) ≤ slotsAvail - 2 * IO_STEP_SLOTS :=
      ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, by omega, hp1_ne, by simp; omega,
        hc2_max, hrc_p, hrc_s⟩
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1)),
        show m.Block ptr1 cap1 = m.Block ptr1 (1 * cap1) by rw [Nat.one_mul],
        show ptsToUninit (ptr1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1)) =
          ptsToUninit (ptr1 + BitVec.ofNat 64 (dirBytes.length + 1)) (1 * cap1 - (dirBytes.length + 1)) by rw [Nat.one_mul]]
    simp only [BitVec.add_assoc]
    sym_call hdr_g
    have hsav_g := savedHigh_of_cs hsav1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨ptr2, hp2_ne, _, _, hp2_bnd⟩
    have hrs2 := reallocSlotsCost_le_io_step (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat))
    have hhm2 := m.Heap_mono (phys' := physAvail - DIR_PATH_PHYS) (slots' := slotsAvail - PATH_SLOTS)
      (phys := pa1 - reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)) + freePhysRefund (1 * cap1))
      (slots := slotsAvail - 2 * IO_STEP_SLOTS - reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat)))
      (by rw [Nat.one_mul, hto_eq]; omega) (by rw [hps] at hslots ⊢; omega)
    sep_rw [hhm2]
    simp only [Nat.one_mul, hto_eq] at hp2_bnd hc2_req hc2_8 hc2_32 ⊢
    sym_step; sym_step
    refine reaches_inspect_regs fun rb2 hrb2 => ?_
    refine Reaches.mono_pre ?_
      (h_copy_c0 rb2 _ ptr2 (by omega) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
        (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav_g.step) hc2_req hc2_8 hc2_32 hp2_ne hp2_bnd)
    dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
    rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]; sep_perm
  · have hle_nm : nameBytes.length ≤ cap1 - (dirBytes.length + 1) := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nameBytes.length < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : cap1 - (dirBytes.length + 1) < 18446744073709551616),
        decide_eq_false_iff_not] at hbhi; omega
    have hhm_nm := m.Heap_mono (phys' := physAvail - DIR_PATH_PHYS) (slots' := slotsAvail - PATH_SLOTS)
      (phys := pa1) (slots := slotsAvail - 2 * IO_STEP_SLOTS) (by omega) (by rw [hps]; omega)
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1))]
    simp only [BitVec.add_assoc]
    by_cases hnm0 : nameBytes.length = 0
    · have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0
      sym_branch hcbz
      · have hp_eq : pathBytes dirBytes nameBytes = dirBytes ++ [0x2f#8] := by
          subst hnm_nil; dsimp [pathBytes]; rw [List.append_nil]
        refine reaches_inspect_regs fun rb3 hrb3 => ?_
        refine Reaches.mono_pre ?_
          (h_store_d4 rb3 cap1 ptr1 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
            (by rw [hrb3]; exact hsav1.step) (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
        dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]; rw [hp_eq]
        rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
        simp only [List.length_append, List.length_singleton]; sep_rw [hhm_nm]; sep_perm
      · exfalso; rw [hnm0] at hcbz; simp at hcbz
    · have hnm_ne : BitVec.ofNat 64 nameBytes.length ≠ 0#64 := ofNat64_ne_zero hnm0 (by omega)
      sym_branch hcbz
      · exfalso; simp [hnm_ne] at hcbz
      · refine reaches_inspect_regs fun rb2 hrb2 => ?_
        refine Reaches.mono_pre ?_
          (h_copy_c0 rb2 cap1 ptr1 hnm0 (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav1.step) (by omega) hcap1_8 (by omega) hp1_ne hp1_bnd)
        dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
        rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]; sep_rw [hhm_nm]; sep_perm

set_option maxHeartbeats 400000 in
theorem stores_path_4096_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
      (dirPath4096Spec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl :=
    Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)
  have hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl :=
    Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)
  have hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl :=
    Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)
  have v50 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0x50
  have v60 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0x60
  have v74 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0x74
  have v94 := hpl.no_veneers rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id 0x94
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dirPath4096Spec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, hx4, hsret24, hdir_bnd, hname_bnd, htot, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx3
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hps : PATH_SLOTS = 3 * IO_STEP_SLOTS := rfl
  sym_stack_alloc 112
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [8, 24, 16, 8, 8, 16, 16, 16]
  let stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  let PathStack := PathStackProp m rb dqDir dqName dirBytes nameBytes
  rw [ptsToUninit_add (addr := (rb.sp - 112#64) + 8#64) (m := 16) (n := 8) (by decide)]
  sym_steps; rw [hx2]; sym_branch htbz
  · sym_steps; rw [hx4]; sym_branch hcbnz
    · have hdir_nz : dirBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hdir_pos : 1 ≤ dirBytes.length := Nat.pos_of_ne_zero hdir_nz
      have hdir_nat : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hbud := path_two_grow_budget hdir_pos htot
      sym_steps; sym_call hshim
      have hsav_sh := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hms0 := mallocSlotsCost_le_io_step dirBytes.length
      have hpure_a :
          1 ≤ (BitVec.ofNat 64 dirBytes.length).toNat ∧ (BitVec.ofNat 64 dirBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 dirBytes.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ slotsAvail := by
        rw [hdir_nat]; exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, hdir_pos, by omega, by omega⟩
      sym_call halloc
      have hsav0 := savedHigh_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp0_ne, _, _, hp0_bnd⟩
      obtain ⟨ptr0, hp0_eq⟩ := exists_eq_of_ne hp0_ne
      rw [hp0_eq] at hp0_ne hp0_bnd ⊢; rw [hdir_nat] at hp0_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hp0_ne] at hoom
      · sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqDir dirBytes) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqDir dirBytes hpl.sym_memcpy)
        have hmc_pure : dirBytes.length = (BitVec.ofNat 64 dirBytes.length).toNat ∧
            ptr0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by
          rw [hdir_nat]; exact ⟨rfl, hp0_bnd, hdir_bnd⟩
        rw [show ptsToUninit ptr0 dirBytes.length = ptsToUninit ptr0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hdir_nat]]
        sym_call hmc
        have hsav0' := savedHigh_of_cs hsav0 ‹CalleeSavedPreserved _ _›
        sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
        rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 dirBytes.length) ptr0]; simp only [BitVec.add_assoc]
        have hdr_g := cli_do_reserve_grow_code_ok m ((rb.sp - 112#64) + 8#64) ptr0 1 1 dirBytes.length dirBytes
          (physAvail - mallocPhysCost dirBytes.length) (slotsAvail - mallocSlotsCost dirBytes.length)
          hpl.runtime hpl.no_veneers hdr hfg hrt hm
        have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have ⟨hc1_8, hc1_req, _, _, hc1_max⟩ :=
          grow_u8_bounds (oldCap := dirBytes.length) (by omega)
            (reqCap := (BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)
            (by rw [hdir_nat, h1_nat]; omega)
        have hc1_8190 : rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1) ≤ 8190 :=
          (grow_cap_small (by omega) (by omega)).1
        have hpure_dr1' : 1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1) ≤ MAX_MALLOC_REQ := by
          simpa only [h1_nat] using hc1_max
        have hpure_dr2' : reallocPhysCost (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1)) ≤ physAvail - mallocPhysCost dirBytes.length := by
          rw [Nat.one_mul, hdir_nat]; dsimp only [DIR_PATH_PHYS] at hphys hbud; omega
        have hpure_dr3' : reallocSlotsCost (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1)) ≤ slotsAvail - mallocSlotsCost dirBytes.length := by
          have := reallocSlotsCost_le_io_step (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + 1))
          omega
        have hpure_dr :
            (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ dirBytes.length ∧
            ptr0 ≠ 0#64 ∧ dirBytes.length ≤ 1 * dirBytes.length ∧
            1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail - mallocPhysCost dirBytes.length ∧
            reallocSlotsCost (1 * rawVecGrowCapGen 1 dirBytes.length ((BitVec.ofNat 64 dirBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail - mallocSlotsCost dirBytes.length :=
          ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, hdir_pos, hp0_ne, by omega, hc1_max,
            by simpa only [h1_nat] using hpure_dr2', by simpa only [h1_nat] using hpure_dr3'⟩
        rw [show m.Block ptr0 dirBytes.length = m.Block ptr0 (1 * dirBytes.length) by rw [Nat.one_mul]]
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full dirBytes =
          (ptsTo ptr0 .full dirBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 dirBytes.length) (1 * dirBytes.length - dirBytes.length)) by
          rw [Nat.one_mul, Nat.sub_self, ptsToUninit_zero, Carbon.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := savedHigh_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        simp only [Nat.one_mul, hdir_nat, h1_nat] at hp1_bnd hc1_req hc1_8 ⊢
        let pa1 := physAvail - mallocPhysCost dirBytes.length -
          reallocPhysCost (rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)) +
          freePhysRefund dirBytes.length
        have hrs1 := reallocSlotsCost_le_io_step (rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1))
        have hhm_d := m.Heap_mono (phys' := pa1) (slots' := slotsAvail - 2 * IO_STEP_SLOTS)
          (phys := pa1)
          (slots := slotsAvail - mallocSlotsCost dirBytes.length -
            reallocSlotsCost (rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)))
          (Nat.le_refl pa1) (by rw [hps] at hslots; omega)
        refine reaches_inspect_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?_
          (stores_path_4096_join98_ok m rb dqDir dqName dirBytes nameBytes physAvail slotsAvail pa1
            hpl hcode hdr hfg hmc_ctx hrt hm hsret24 hname_bnd htot hslots hsp hsp_bound
            rb1 _ ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]; exact hsav1.step) hc1_req hc1_8 hc1_8190 hp1_ne hp1_bnd
            (by dsimp only [pa1, DIR_PATH_PHYS] at hphys hbud ⊢; omega))
        dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
        rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
        sep_rw [hhm_d]; sep_perm
    · have hdir0 : dirBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hdir_nil : dirBytes = [] := List.eq_nil_of_length_eq_zero hdir0; subst hdir_nil
      simp only [List.length_nil] at htot ⊢
      sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) 0#64 1#64]; simp only [BitVec.add_assoc]
      have hdr_f := cli_do_reserve_fresh_code_ok m ((rb.sp - 112#64) + 8#64) 1#64 1 1 physAvail slotsAvail
        hpl.runtime hpl.no_veneers hdr hfg hrt hm
      have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
      have hmp8 : mallocPhysCost 8 = 131456 := by decide
      have hms8 := mallocSlotsCost_le_io_step 8
      have hc2_nil : reallocPhysCost (rawVecGrowCapGen 1 8 (0 + 1 + nameBytes.length)) ≤ 525000 := by
        have hc2 := (grow_cap_small (oldCap := 8) (reqCap := 0 + 1 + nameBytes.length) (by decide) (by omega)).1
        have hm2 := reallocPhysCost_small (by omega : rawVecGrowCapGen 1 8 (0 + 1 + nameBytes.length) ≤ 8192)
        omega
      have hpure_dr1 : 1 * rawVecGrowCapGen 1 0 1 ≤ MAX_MALLOC_REQ := by rw [hcap8]; decide
      have hpure_dr2 : mallocPhysCost (1 * rawVecGrowCapGen 1 0 1) ≤ physAvail := by
        rw [hcap8, Nat.one_mul, hmp8]; dsimp only [DIR_PATH_PHYS] at hphys; omega
      have hpure_dr3 : mallocSlotsCost (1 * rawVecGrowCapGen 1 0 1) ≤ slotsAvail := by
        rw [hcap8, Nat.one_mul]; rw [hps] at hslots; omega
      have hpure_dr :
          (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧ ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail ∧
          mallocSlotsCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail :=
        ⟨rfl, hs8_16, rfl, rfl, by decide, by decide, by decide, hpure_dr1, hpure_dr2, hpure_dr3⟩
      sym_call hdr_f
      have hsav1 := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      change ptr1.toNat + 1 * rawVecGrowCapGen 1 0 1 ≤ 2 ^ 64 at hp1_bnd
      simp only [hcap8, Nat.one_mul] at hp1_bnd ⊢
      have hhm0 := m.Heap_mono (phys' := physAvail - mallocPhysCost 8) (slots' := slotsAvail - 2 * IO_STEP_SLOTS)
        (phys := physAvail - mallocPhysCost 8) (slots := slotsAvail - mallocSlotsCost 8)
        (Nat.le_refl _) (by rw [hps] at hslots; omega)
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (stores_path_4096_join98_ok m rb dqDir dqName [] nameBytes physAvail slotsAvail (physAvail - mallocPhysCost 8)
          hpl hcode hdr hfg hmc_ctx hrt hm hsret24 hname_bnd htot hslots hsp hsp_bound
          rb1 8 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) (by decide) (by decide) (by decide) hp1_ne hp1_bnd
          (by simp only [List.length_nil]; dsimp only [DIR_PATH_PHYS] at hphys ⊢; split_ifs <;> omega))
      dsimp only [PathStack, PathStackProp, stackNeed, ptsToU64]
      rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl,
          show BitVec.ofNat 64 [].length = 0#64 from rfl,
          show ptr1 + 0#64 = ptr1 by bv_omega,
          show 8 - [].length = 8 from rfl]
      simp only [ptsTo_nil]
      sep_rw [hhm0]; sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz

end LibsignalBinary.Proofs.Cli.StoresDirPath
