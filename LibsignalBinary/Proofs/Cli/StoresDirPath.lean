/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtPath
import GeneratedLean.CliAtoms

/-!
# Tight `< 4096`-Byte `stores::path` Contract for `Dir::get` (`Cli.StoresDirPath`)

Proves `stores_path_4096_ok` (`DIR_PATH_PHYS := 1,100,000` B) for `Dir::get` under
`dirBytes.length + 1 + nameBytes.length < 4096` (`DirValidRead`), delegating the symbolic
execution to `ParseFmtPath.stores_path_code_gen_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDirPath

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_STEP_SLOTS mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (reaches_pull_pure_4)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  pathStep12Phys pathStep12Slots pathStep3Phys pathStep3Slots pathTotalPhys pathTotalSlots
  unifiedStoresPathSpec stores_path_code_gen_ok
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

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

#derive_abi_frames dirPath4096Spec

theorem mallocPhysCost_small {req : Nat} (hle : req ≤ 8192) :
    mallocPhysCost req ≤ 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD
  have hlt : req < 131052 := by omega
  simp only [hlt, ↓reduceIte]
  exact Nat.min_le_right _ _

theorem stores_path_4096_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
      (dirPath4096Spec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail) := by
  by_cases h4096 : dirBytes.length + 1 + nameBytes.length < 4096
  · let A : CliAllocIface onExit pl ctx :=
      CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
        (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
        (fun ptr bs oreq pa sa => rust_realloc_in_runtime_ctx m ptr bs oreq pa sa hpl.runtime hrt hm)
        (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
    have hp_le : pathTotalPhys A dirBytes.length nameBytes.length ≤ DIR_PATH_PHYS := by
      have hdp : DIR_PATH_PHYS = 1100000 := rfl
      have h8 := mallocPhysCost_small (req := 8) (by decide)
      have hd := mallocPhysCost_small (req := dirBytes.length) (by omega)
      have hc1_le : Nat.max 8 (2 * dirBytes.length) ≤ 8192 := by change max _ _ ≤ _; omega
      have hc1 := mallocPhysCost_small (req := Nat.max 8 (2 * dirBytes.length)) hc1_le
      dsimp only [pathTotalPhys, pathStep12Phys, pathStep3Phys, A, CliAllocIface.ofMallocng, reallocPhysCost]
      split_ifs with h0 hfit hfit'
      · omega
      · have hm2 : Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length) ≤ 8192 := by
          change max (2 * max _ _) _ ≤ _; omega
        have hc2 := mallocPhysCost_small hm2; omega
      · omega
      · have hm1 : Nat.max 8 (2 * dirBytes.length) < dirBytes.length + 1 + nameBytes.length := by omega
        have he_def : Nat.max 8 (2 * dirBytes.length) = max 8 (2 * dirBytes.length) := rfl
        have hg_def : Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length) =
            max (2 * max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length) := rfl
        have hm2 : Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length) ≤ 8192 := by
          rw [hg_def]; rw [he_def] at hm1; omega
        have hc2 := mallocPhysCost_small hm2
        rw [hg_def] at hc2 ⊢; rw [he_def] at hm1 ⊢
        change mallocPhysCost (max 8 (2 * dirBytes.length)) ≤ 131072 + 48 * max 8 (2 * dirBytes.length) at hc1
        omega
    have hs_le : pathTotalSlots A dirBytes.length nameBytes.length ≤ PATH_SLOTS := by
      have hps : PATH_SLOTS = 3 * IO_STEP_SLOTS := rfl
      dsimp only [pathTotalSlots, pathStep12Slots, pathStep3Slots, A, CliAllocIface.ofMallocng]
      have h8 := mallocSlotsCost_le_io_step 8
      have hd := mallocSlotsCost_le_io_step dirBytes.length
      have hc1 := reallocSlotsCost_le_io_step (Nat.max 8 (2 * dirBytes.length))
      have hc2 := reallocSlotsCost_le_io_step
        (Nat.max (2 * Nat.max 8 (2 * dirBytes.length)) (dirBytes.length + 1 + nameBytes.length))
      split_ifs <;> omega
    have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
    refine AbiCallOk.conseq
      (spec := unifiedStoresPathSpec A sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail)
      (by dsimp only [unifiedStoresPathSpec, dirPath4096Spec, A, CliAllocIface.ofMallocng]
          change 240 + max 64 (max m.mallocStackNeed (max 64 m.reallocStackNeed)) ≤
            240 + max 64 (max m.mallocStackNeed m.reallocStackNeed); omega)
      (fun _ => by
        dsimp only [dirPath4096Spec, unifiedStoresPathSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, by omega, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [dirPath4096Spec, unifiedStoresPathSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (A.Heap_mono (by omega) (by omega)))))
      (stores_path_code_gen_ok A (by dsimp [A, CliAllocIface.ofMallocng]; decide)
        sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
        hpl.runtime hpl.no_veneers hpl.sym_memcpy
        (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
        (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
        (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
        (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [dirPath4096Spec]
    exact reaches_pull_pure_4 fun h => (h4096 h.2.2.2.2.2.2.2.2.1).elim

end LibsignalBinary.Proofs.Cli.StoresDirPath
