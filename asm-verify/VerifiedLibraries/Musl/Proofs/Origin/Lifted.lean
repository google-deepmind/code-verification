/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Origin
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.MemScanAtoms
public import VerifiedLibraries.Musl.Proofs.StrCmpAtoms
import VerifiedLibraries.Musl.Generated.BcmpV4
import VerifiedLibraries.Musl.Generated.MemcmpV4
import VerifiedLibraries.Musl.Generated.StrlenV4
import VerifiedLibraries.Musl.Generated.StrnlenV4
import VerifiedLibraries.Musl.Generated.MemchrV4
import VerifiedLibraries.Musl.Generated.StrcmpV4
import VerifiedLibraries.Musl.Generated.StrncmpV4
import VerifiedLibraries.Musl.Generated.MemsetV4
import VerifiedLibraries.Musl.Generated.MemcpyV4

/-!
# Certified Read-Only & Write-Origin Lifting Evaluation on Real Musl/Zig Binaries (`VerifiedLibraries.Musl.Proofs.Origin.Lifted`)

- **Layer / Role**: Untrusted library read-only base-origin evaluation (`VerifiedLibraries.Musl`, `Role::Proof`, `0` TCB).
- **Purpose**: Kernel-checked (`by decide +kernel`) read-only & write-origin lifting certificates
  across real compiled Zig/musl AArch64 binaries:
  1. **Pure-ISA (`ProofLib.Arm64.Origin.checkOriginAtom`)**: certifies 7 real compiled Musl/Zig
     read-only libc subroutines (`bcmp`, `memcmp`, `strlen`, `strnlen`, `memchr`, `strcmp`,
     `strncmp` — 133 AArch64 instructions total) write strictly within their 16-byte stack frame
     `[sp - 16, sp)` and never mutate caller buffers or `.rodata` (plus fail-closed negative
     witnesses rejecting empty write policy `[]`).
  2. **V5 SSA (`ProofLib.Arm64.V5.OriginLift`)**: certifies all 7 read-only `V4Fn`s via
     `checkV4FnReadOnly` and `checkPromotedFnReadOnly (promoteFn ... Mem2RegPlan.empty)`, plus
     write-origin confinement (`x0` writable, `x1` read-only) on `memset_l2` (66 words) and
     `memcpy_l2` (62 words) with fail-closed negative witnesses.
  3. **Zero-Reproof `Dfrac` Lifting (`bufReaches_readonly_map_dfrac`)**: lifts any `.full`
     `BufReaches` proof for `bcmp_l2` or `memcmp_l2` to arbitrary read-only/fractional permissions
     `(dq1, dq2 : Dfrac)` in 3 lines.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Origin

open _root_.Arm64 AtomSep ProofLib.V4 ProofLib.Arm64.Origin ProofLib.Core.V5 ProofLib.Arm64.V5.OriginLift
open VerifiedLibraries.Musl
open VerifiedLibraries.Musl.Generated.BcmpV4
open VerifiedLibraries.Musl.Generated.MemcmpV4
open VerifiedLibraries.Musl.Generated.StrlenV4
open VerifiedLibraries.Musl.Generated.StrnlenV4
open VerifiedLibraries.Musl.Generated.MemchrV4
open VerifiedLibraries.Musl.Generated.StrcmpV4
open VerifiedLibraries.Musl.Generated.StrncmpV4
open VerifiedLibraries.Musl.Generated.MemsetV4
open VerifiedLibraries.Musl.Generated.MemcpyV4

/-! ## 1. Pure-ISA `checkOriginAtom` Certificates (7 Real Musl Read-Only Subroutines, 133 Insns) -/

public section

/-- `bcmp` (`17` insns): writes strictly inside `[sp - 16, sp)`, leaving `x0` and `x1` read-only. -/
theorem musl_bcmp_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] bcmpCanonAtom 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

/-- Negative soundness witness: `bcmp`'s `STP x29, x30, [sp, #-16]!` prologue is rejected under `[]`. -/
theorem musl_bcmp_isa_nostack_rejected :
    checkOriginAtom [] bcmpCanonAtom 0 (AbsState.mkEntry [0, 1]) = false := by
  decide +kernel

/-- `memcmp` (`15` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_memcmp_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] memcmpCanonAtom 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

/-- `strlen` (`9` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_strlen_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] strlenCanonAtom 0 (AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- `strnlen` (`16` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_strnlen_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] strnlenCanonAtom 0 (AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- `memchr` (`15` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_memchr_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] memchrCanonAtom 0 (AbsState.mkEntry [0]) = true := by
  decide +kernel

/-- `strcmp` (`28` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_strcmp_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] strcmpCanonAtom 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

/-- `strncmp` (`33` insns): writes strictly inside `[sp - 16, sp)`. -/
theorem musl_strncmp_isa_readonly_ok :
    checkOriginAtom [.fixed .sp (-16) 0] strncmpCanonAtom 0 (AbsState.mkEntry [0, 1]) = true := by
  decide +kernel

end

/-! ## 2. V5 SSA `checkV4FnReadOnly` / `checkV4FnWriteOrigins` / `checkPromotedFnReadOnly` Certificates -/

private theorem v5_bcmp_readonly_ok : checkV4FnReadOnly bcmp_l2 = true := by decide +kernel
private theorem v5_memcmp_readonly_ok : checkV4FnReadOnly memcmp_l2 = true := by decide +kernel
private theorem v5_strlen_readonly_ok : checkV4FnReadOnly strlen_l2 = true := by decide +kernel
private theorem v5_strnlen_readonly_ok : checkV4FnReadOnly strnlen_l2 = true := by decide +kernel
private theorem v5_memchr_readonly_ok : checkV4FnReadOnly memchr_l2 = true := by decide +kernel
private theorem v5_strcmp_readonly_ok : checkV4FnReadOnly strcmp_l2 = true := by decide +kernel
private theorem v5_strncmp_readonly_ok : checkV4FnReadOnly strncmp_l2 = true := by decide +kernel

private theorem v5_bcmp_promoted_ro :
    checkPromotedFnReadOnly (promoteFn bcmp_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_memcmp_promoted_ro :
    checkPromotedFnReadOnly (promoteFn memcmp_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_strlen_promoted_ro :
    checkPromotedFnReadOnly (promoteFn strlen_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_strnlen_promoted_ro :
    checkPromotedFnReadOnly (promoteFn strnlen_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_memchr_promoted_ro :
    checkPromotedFnReadOnly (promoteFn memchr_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_strcmp_promoted_ro :
    checkPromotedFnReadOnly (promoteFn strcmp_l2 Mem2RegPlan.empty) = true := by decide +kernel
private theorem v5_strncmp_promoted_ro :
    checkPromotedFnReadOnly (promoteFn strncmp_l2 Mem2RegPlan.empty) = true := by decide +kernel

/-- Negative witness: `compiler_rt.fastMemset` (`memset_l2`, 66 words) is NOT read-only. -/
private theorem v5_memset_readonly_rejected :
    checkV4FnReadOnly memset_l2 = false := by
  decide +kernel

/-- Conservative fail-closed witness: `memset_l2` masks `dst` via bit-masking alignment (`AND`),
    which `evalV4OriginPure` soundly widens to `.top` and rejects. -/
private theorem v5_memset_bitmask_fail_closed :
    checkV4FnWriteOrigins memset_l2 { allowAllocas := true, writableDynParams := [0] } = false := by
  decide +kernel

/-- `compiler_rt.memcpyFast` (`memcpy_l2`, 62 words): writes strictly to `dst` (param 0) + allocas,
    proving `src` (param 1) is never mutated! -/
private theorem v5_memcpy_write_origins_ok :
    checkV4FnWriteOrigins memcpy_l2 { allowAllocas := true, writableDynParams := [0] } = true := by
  decide +kernel

/-- Negative witness: `memcpy_l2` is rejected if only `src` (param 1) is marked writable. -/
private theorem v5_memcpy_wrong_param_rejected :
    checkV4FnWriteOrigins memcpy_l2 { allowAllocas := true, writableDynParams := [1] } = false := by
  decide +kernel

/-! ## 3. Zero-Reproof `Dfrac` Lifting on Real `bcmp_l2` & `memcmp_l2` `BufReaches` Proofs -/

/-- Lift any `.full` `BufReaches` derivation for real compiled `bcmp_l2` to arbitrary read-only /
    fractional permissions `(dq1, dq2)` in 3 lines via `bufReaches_readonly_map_dfrac`. -/
private theorem bcmp_l2_bufReaches_lift_dfrac
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (raw : BufRawSem) (p1 p2 : BitVec 64) (hne : p1 ≠ p2) (n : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (Stop : StepOutcome → BufMem → Prop)
    (hfull : BufReaches (promoteFn bcmp_l2 Mem2RegPlan.empty) symAddr ab tls Stop 0
      [.int .w64 p1, .int .w64 p2, .int .w64 n] []
      [.init p1 .full bs1, .init p2 .full bs2] raw) :
    BufReaches (promoteFn bcmp_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => Stop out [.init p1 .full bs1, .init p2 .full bs2] ∧
        m' = [.init p1 dq1 bs1, .init p2 dq2 bs2])
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n] []
      [.init p1 dq1 bs1, .init p2 dq2 bs2] raw := by
  have hlift := bufReaches_readonly_map_dfrac
    (fun b _ => if b == p1 then dq1 else dq2)
    v5_bcmp_promoted_ro
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
    hfull
  simpa [bufCellWithDfrac, hne.symm] using hlift

/-- Lift any `.full` `BufReaches` derivation for real compiled `memcmp_l2` to `.discarded`
    (read-only / shared) permissions for arbitrary (even identical/overlapping!) buffers in 3 lines. -/
private theorem memcmp_l2_bufReaches_discarded
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (raw : BufRawSem) (p1 p2 : BitVec 64) (n : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) (Stop : StepOutcome → BufMem → Prop)
    (hfull : BufReaches (promoteFn memcmp_l2 Mem2RegPlan.empty) symAddr ab tls Stop 0
      [.int .w64 p1, .int .w64 p2, .int .w64 n] []
      [.init p1 .full bs1, .init p2 .full bs2] raw) :
    BufReaches (promoteFn memcmp_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' => Stop out [.init p1 .full bs1, .init p2 .full bs2] ∧
        m' = [.init p1 .discarded bs1, .init p2 .discarded bs2])
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n] []
      [.init p1 .discarded bs1, .init p2 .discarded bs2] raw := by
  have hlift := bufReaches_readonly_map_dfrac (fun _ _ => .discarded) v5_memcmp_promoted_ro
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
    hfull
  simpa [bufCellWithDfrac] using hlift

end VerifiedLibraries.Musl.Origin
