/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.VmSyscallsV4

/-!
# MuslRust `mprotect` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect`)

Verifies `mprotectAtom` via ProofLib V4 (`mprotect_v4_generic`) against:
- `mprotectUninitToProtNoneSpec` (`PROT_NONE = 0` over `ptsToUninit`)
- `mprotectProtNoneToUninitSpec` (`PROT_READ | PROT_WRITE = 3` promoting `protNoneRange` + `physMem`)
- `mprotectZeroSpec` (`len = 0`, no-op `SYS_mprotect`)
- `mprotectRwToRxSpec` (one-way W^X `PROT_READ | PROT_EXEC = 5` freezing `ptsTo` → `rxBytesAt .dirty`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

private theorem pageAlignUp_ofNat_eq {n : Nat} (hle : Arm64.pageAlignUp n ≤ USER_VA_LIMIT) :
    Arm64.pageAlignUp (BitVec.ofNat 64 (Arm64.pageAlignUp n)).toNat = Arm64.pageAlignUp n := by
  have hlt : Arm64.pageAlignUp n < 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold Arm64.pageAlignUp PAGE_SIZE
  omega

private theorem toNat_pageAlignUp_pos {n : Nat} (hpos : 0 < n)
    (hle : Arm64.pageAlignUp n ≤ USER_VA_LIMIT) :
    0 < (BitVec.ofNat 64 (Arm64.pageAlignUp n)).toNat := by
  have hlt : Arm64.pageAlignUp n < 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold Arm64.pageAlignUp PAGE_SIZE
  omega

/-! ### 1. `mprotect` `ptsToUninit` → `protNoneRange` (`PROT_NONE`) -/

/-- `mprotectAtom` satisfies `mprotectUninitToProtNoneSpec`. -/
theorem mprotect_uninit_to_protNone_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc) := by
  refine mprotect_v4_generic pl dqLibc (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 0#32)
    (preR := fun rb => ptsToUninit rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
      anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (postR := fun rb => protNoneRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
      anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (prot32 := fun _ => 0#32)
    hsym_ret hven (Nat.le_refl _)
    (fun _ => by dsimp only [mprotectUninitToProtNoneSpec]; sep_perm)
    (fun _ ⟨hpg, _, hlim, hprot⟩ => ⟨hpg, hlim, hprot⟩)
    (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mprotectUninitToProtNoneSpec]; sep_perm)
    (fun pc0 rb rbE hpc ⟨hpg, hpos, hlim, _⟩ hx8 hx0 hx1 hx2 => by
      have hsz : Arm64.pageAlignUp rb.x1.toNat = Arm64.pageAlignUp rbE.x1.toNat := by
        rw [hx1]; exact pageAlignUp_ofNat_eq (Nat.le_trans (Nat.le_add_left _ _) hlim)
      have hpos' : 0 < rb.x1.toNat := by
        rw [hx1]; exact toNat_pageAlignUp_pos hpos (Nat.le_trans (Nat.le_add_left _ _) hlim)
      have hstep := Reaches.step_sys_mprotect_uninit_to_protNone (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 (by simpa [MMAP_PROT_NONE] using hx2) (by rw [hx0]; exact hpg)
        hpos' (by rw [hx0, hsz]; exact hlim)
      dsimp only at hstep
      rw [hx0, hsz] at hstep
      exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "mprotect"]
theorem mprotect_uninit_to_protNone_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectUninitToProtNoneSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_uninit_to_protNone_atom_ok onExit pl dqLibc hsym_ret hven

/-! ### 2. `mprotect` `protNoneRange` → `ptsToUninit` (`PROT_READ | PROT_WRITE`) -/

/-- `mprotectAtom` satisfies `mprotectProtNoneToUninitSpec`. -/
theorem mprotect_protNone_to_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc) := by
  refine mprotect_v4_generic pl dqLibc (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 3#32)
    (preR := fun rb => protNoneRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗
      physMem (Arm64.pageAlignUp rb.x1.toNat))
    (postR := fun rb => ptsToUninit rb.x0 (Arm64.pageAlignUp rb.x1.toNat))
    (prot32 := fun _ => 3#32)
    hsym_ret hven (Nat.le_refl _)
    (fun _ => by dsimp only [mprotectProtNoneToUninitSpec]; sep_perm)
    (fun _ ⟨hpg, _, hlim, hprot⟩ => ⟨hpg, hlim, hprot⟩)
    (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mprotectProtNoneToUninitSpec]; sep_perm)
    (fun pc0 rb rbE hpc ⟨hpg, hpos, hlim, _⟩ hx8 hx0 hx1 hx2 => by
      have hsz : Arm64.pageAlignUp rb.x1.toNat = Arm64.pageAlignUp rbE.x1.toNat := by
        rw [hx1]; exact pageAlignUp_ofNat_eq (Nat.le_trans (Nat.le_add_left _ _) hlim)
      have hpos' : 0 < rb.x1.toNat := by
        rw [hx1]; exact toNat_pageAlignUp_pos hpos (Nat.le_trans (Nat.le_add_left _ _) hlim)
      have hstep := Reaches.step_sys_mprotect_protNone_to_uninit (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 (by simpa [MMAP_PROT_RW] using hx2) (by rw [hx0]; exact hpg)
        hpos' (by rw [hx0, hsz]; exact hlim)
      dsimp only at hstep
      rw [hx0, hsz] at hstep
      exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "mprotect"]
theorem mprotect_protNone_to_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_protNone_to_uninit_atom_ok onExit pl dqLibc hsym_ret hven

/-! ### 3. Zero-Length `mprotect(addr, 0, prot)` (`mprotectZeroSpec`) -/

/-- Page-aligned zero-length `mprotect(addr, 0, prot)` (`prot ∈ {0, 3}`, `stackNeed := 48`). -/
def mprotectZeroSpec (libcAddr : BitVec 64) (dqLibc : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      rb.x1 = 0#64 ∧
      rb.x0.toNat ≤ USER_VA_LIMIT ∧
      (rb.x2.truncate 32 = 0#32 ∨ rb.x2.truncate 32 = 3#32)⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64

#derive_abi_frames mprotectZeroSpec

/-- `mprotectAtom` satisfies `mprotectZeroSpec`. -/
theorem mprotect_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectZeroSpec (pl.symAddr "__libc") dqLibc) := by
  refine mprotect_v4_generic pl dqLibc (mprotectZeroSpec (pl.symAddr "__libc") dqLibc)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧ rb.x1 = 0#64 ∧
      rb.x0.toNat ≤ USER_VA_LIMIT ∧ (rb.x2.truncate 32 = 0#32 ∨ rb.x2.truncate 32 = 3#32))
    (preR := fun _ => emp)
    (postR := fun _ => emp)
    (prot32 := fun rb => rb.x2.truncate 32)
    hsym_ret hven (Nat.le_refl _)
    (fun _ => by dsimp only [mprotectZeroSpec]; sep_perm)
    (fun _ ⟨hpg, hlen0, hlim, _⟩ => by
      refine ⟨hpg, ?_, rfl⟩
      rw [hlen0]
      have h0 : Arm64.pageAlignUp (0#64 : BitVec 64).toNat = 0 := rfl
      rw [h0]; omega)
    (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mprotectZeroSpec]; sep_perm)
    (fun pc0 rb rbE hpc ⟨hpg, hlen0, hlim, hprot⟩ hx8 hx0 hx1 hx2 => by
      have hx1_zero : rb.x1 = 0#64 := by rw [hx1, hlen0]; rfl
      have hprot' : rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_RW := by
        rcases hprot with h0 | h3
        · left; rw [hx2, h0]; rfl
        · right; rw [hx2, h3]; rfl
      have hstep := Reaches.step_sys_mprotect_zero (onExit := onExit) (pc := pc0)
        (rb := rb) hpc hx8 hprot' (by rw [hx0]; exact hpg) hx1_zero (by rw [hx0]; exact hlim)
      exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "mprotect"]
theorem mprotect_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectZeroSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact mprotect_zero_atom_ok onExit pl dqLibc hsym_ret hven

/-! ### 4. `mprotect` One-Way W^X Freeze (`ptsTo` → `rxBytesAt .dirty`, `PROT_READ | PROT_EXEC`) -/

/-- `AbiSpec` for musl's `mprotect(addr, len, PROT_READ | PROT_EXEC)`: freezes `ptsTo addr .full bs`
    (`bs.length = Arm64.pageAlignUp len.toNat`) into persistent `rxBytesAt .dirty addr bs`
    (ready for AArch64 `DC CVAU` / `DSB ISH` / `IC IVAU` / `DSB ISH` / `ISB` promotion to `codeAt`),
    returning `0` without consuming `physMem`. -/
@[expose] def mprotectRwToRxSpec (libcAddr : BitVec 64) (dqLibc : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0.toNat % PAGE_SIZE = 0 ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 5#32 ∧
      bs.length = Arm64.pageAlignUp rb.x1.toNat⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsTo rb.x0 .full bs ∗
    anonRange rb.x0 bs.length
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    rxBytesAt .dirty rb.x0 bs ∗
    anonRange rb.x0 bs.length

#derive_abi_frames mprotectRwToRxSpec

/-- `mprotectAtom` satisfies `mprotectRwToRxSpec`. -/
theorem mprotect_rw_to_rx_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) (bs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectRwToRxSpec (pl.symAddr "__libc") dqLibc bs) := by
  refine mprotect_v4_generic pl dqLibc (mprotectRwToRxSpec (pl.symAddr "__libc") dqLibc bs)
    (φ := fun rb => rb.x0.toNat % PAGE_SIZE = 0 ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 5#32 ∧
      bs.length = Arm64.pageAlignUp rb.x1.toNat)
    (preR := fun rb => ptsTo rb.x0 .full bs ∗ anonRange rb.x0 bs.length)
    (postR := fun rb => rxBytesAt .dirty rb.x0 bs ∗ anonRange rb.x0 bs.length)
    (prot32 := fun _ => 5#32)
    hsym_ret hven (Nat.le_refl _)
    (fun _ => by dsimp only [mprotectRwToRxSpec]; sep_perm)
    (fun _ ⟨hpg, hlim, hprot, _⟩ => ⟨hpg, hlim, hprot⟩)
    (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)
    (fun _ _ _ => by dsimp only [mprotectRwToRxSpec]; sep_perm)
    (fun pc0 rb rbE hpc ⟨hpg, hlim, _, hbs_len⟩ hx8 hx0 hx1 hx2 => by
      have hsz : Arm64.pageAlignUp rb.x1.toNat = Arm64.pageAlignUp rbE.x1.toNat := by
        rw [hx1]; exact pageAlignUp_ofNat_eq (Nat.le_trans (Nat.le_add_left _ _) hlim)
      have hstep := Reaches.step_sys_mprotect_rw_to_rx (onExit := onExit) (pc := pc0)
        (rb := rb) (bs := bs) hpc hx8 (by simpa [MMAP_PROT_RX] using hx2)
        (by rw [hx0]; exact hpg) (by rw [hx0, hsz]; exact hlim) (by rw [hsz]; exact hbs_len)
      rw [hx0] at hstep
      exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) hstep))

@[fn_spec "mprotect"]
theorem mprotect_rw_to_rx_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "mprotect")
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (mprotectRwToRxSpec (pl.symAddr "__libc") dqLibc bs) := by
  rw [hsym]
  exact mprotect_rw_to_rx_atom_ok onExit pl dqLibc bs hsym_ret hven

end VerifiedLibraries.MuslRust
end
