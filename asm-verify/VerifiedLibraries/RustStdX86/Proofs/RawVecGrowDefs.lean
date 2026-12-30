/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultReadDefs

/-!
# Public Contracts & ABI Adapters for `RawVecGrow` (`VerifiedLibraries.RustStdX86.Proofs.RawVecGrowDefs`)

Lightweight contract definitions and `FnSpecAt` ABI adapters shared by `RawVecGrow`, `OnceLeaves`,
and `OnceLockInit` without pulling in `RawVecGrow`'s V5 certificate proofs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open X86
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

public section

/-- Symbol name for `alloc::raw_vec::handle_error`. -/
abbrev rawVecHandleErrorSym : String :=
  "_RNvNtCs8WDM7dFiV1N_5alloc7raw_vec12handle_error"

/-- Reusable ABI adapter lifting any `sysv6Cc` `FnSpecAt` to `sysv6Ret2Cc` (ignoring `rdx`). -/
theorem fnSpecAt_sysv6_to_ret2 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      { cc := sysv6Ret2Cc
        stackNeed := s.stackNeed
        lm := s.lm
        tls := s.tls
        spec :=
          { cc := ccSysv6Ret2StdinId
            pre := s.spec.pre
            post := fun args rets =>
              match rets with
              | [r0, _] => s.spec.post args [r0]
              | _ => ⌜False⌝ } } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hCc] at hRun
  have hArgs : readCallConvArgs sysv6Ret2Cc rb = readCallConvArgs sysv6Cc rb := rfl
  rw [hArgs]
  refine X86.Reaches.mono_post (fun pc' => ?_) hRun
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hPres2 : SysvPreserved sysv6Ret2Cc rb rb' := hPres
  refine X86.pure_sepConj_intro_left hPres2 ?_
  have hRets1 : readCallConvRets sysv6Cc rb' = [.int .w64 (rb'.readReg64 .rax)] := rfl
  have hRets2 : readCallConvRets sysv6Ret2Cc rb' =
      [.int .w64 (rb'.readReg64 .rax), .int .w64 (rb'.readReg64 .rdx)] := rfl
  rw [hRets1, hRets2]
  exact X86.Entails.rfl

/-- Lift any `tls := none` `FnSpecAt` to an arbitrary `tls : Option (BitVec 64)` by framing
    `tlsRes tls`. -/
theorem fnSpecAt_withTls {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hTls : s.tls = none) (tls : Option (BitVec 64))
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx { s with tls := tls } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hTls] at hRun
  have hF := X86.Reaches.frame (tlsRes tls) hRun
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hF
  · change _ ⊢ ((ctx ∗ X86.emp ∗ _) ∗ tlsRes tls)
    rw [X86.emp_sepConj]; sep_perm
  · dsimp only; exact X86.sepConj_elim_left _ _

/-- Restrict `FnSpecAt` proof obligation for a `sysv6Cc` spec to exact 6-element `.int .w64`
    argument lists (matching `readCallConvArgs sysv6Cc rb`). -/
theorem fnSpecAt_of_sysv6_exact6 {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hCc : s.cc = sysv6Cc)
    (h : FnSpecAt runCfg addr ctx
      { s with
        spec :=
          { cc := s.spec.cc
            pre := fun args =>
              match args with
              | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
                s.spec.pre args
              | _ => ⌜False⌝
            post := s.spec.post } }) :
    FnSpecAt runCfg addr ctx s := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hCc] at hRun ⊢
  have hArgs : readCallConvArgs sysv6Cc rb =
      [.int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi),
       .int .w64 (rb.readReg64 .rdx), .int .w64 (rb.readReg64 .rcx),
       .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9)] := rfl
  simpa [hArgs] using hRun

/-- Allow a basic update (`|==>`) in the postcondition of any `FnSpecAt`. -/
theorem fnSpecAt_bupd_post {runCfg : X86.RunCfg} {entryAddr : BitVec 64} {ctx : X86.SepProp}
    {s : FnSpec}
    (h : FnSpecAt runCfg entryAddr ctx
      { s with spec := { s.spec with post := fun args rets => |==> s.spec.post args rets } }) :
    FnSpecAt runCfg entryAddr ctx s := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) (h rb retAddr cap hsp hdf hcap))
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  refine X86.sepExists_elim fun rb' => ?_
  dsimp only
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((|==> s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) ∗ _)) ?_
  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
  refine X86.pure_sepConj_intro_left hPc ?_
  exact X86.Entails.trans (by sep_perm) (X86.sepExists_intro (fun rb' => _) rb')

/-- Abstract non-null `FnSpec` for `__rustc::__rust_alloc(size, 1)` existentially returning
    `newPtr ≠ 0`. -/
@[expose] def rustAllocBytesOkFnSpec (size : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sz :: .int .w64 al :: _ =>
          ⌜sz = BitVec.ofNat 64 size ∧ al = 1#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗ Q newPtr }

/-- Abstract non-null `FnSpec` for `__rustc::__rust_realloc(oldPtr, oldSize, 1, newSize)`
    existentially returning `newPtr ≠ 0`. -/
@[expose] def rustReallocBytesOkFnSpec (oldPtr : BitVec 64) (oldSize newSize : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 op :: .int .w64 osz :: .int .w64 al :: .int .w64 nsz :: _ =>
          ⌜op = oldPtr ∧ osz = BitVec.ofNat 64 oldSize ∧ al = 1#64 ∧
           nsz = BitVec.ofNat 64 newSize⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr] ∧ newPtr ≠ 0#64⌝ ∗ Q newPtr }

/-- Abstract no-op `FnSpec` for `__rustc::__rust_no_alloc_shim_is_unstable_v2()` with `tls`. -/
@[expose] def rustNoAllocShimTlsFnSpec (stackNeed : Nat := 0)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

/-- Computed new capacity of `RawVecInner::do_reserve_and_handle` for `Vec<u8>` (`elemSize = 1`):
    `max (max (2 * oldCap) (len + additional)) 8`. -/
@[expose] def rawVecU8NextCap (oldCap len additional : Nat) : Nat :=
  max (max (2 * oldCap) (len + additional)) 8

end

end VerifiedLibraries.RustStdX86
