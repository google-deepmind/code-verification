/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.SepProp
public import ProofLib.X86.Object.ObjUnit
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `<stdexcept>` Object & `__libcpp_refstring` Representations (`VerifiedLibraries.LibcxxX86.Proofs.Containers.StdExceptAt`)

Reusable separation-logic representations for LLVM `libc++` `<stdexcept>` objects on little-endian
x86-64 (`stdexcept.cpp`):
- `LibcppRefstringAt`: heap-allocated `__libcpp_refstring` at `raw := msgPtr - 24` (`__len`,
  `__cap`, 32-bit refcount `rc` at `msgPtr - 8`, 4 padding bytes, NUL-terminated `bs ++ [0#8]`).
- `RuntimeErrorAt`, `LogicErrorAt`: 16-byte exception objects (`[obj + 0] = vptr`,
  `[obj + 8] = msgPtr`).
-/

public section

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open scoped X86.SepNotation

private theorem ptsToU64_pair_to_uninit16 (addr w0 w1 : BitVec 64) :
    (X86.ptsToU64 addr .full w0 ∗ X86.ptsToU64 (addr + 8#64) .full w1) ⊢
      |==> X86.ptsToUninit addr 16 := by
  unfold X86.ptsToU64
  refine X86.Entails.trans
    (X86.sepConj_mono (X86.ptsTo_to_uninit addr _) (X86.ptsTo_to_uninit (addr + 8#64) _)) ?_
  simp only [AsmCore.leBytes64, List.length_cons, List.length_nil]
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  rw [← X86.ptsToUninit_add (by omega)]
  exact X86.Entails.rfl

/-- Owning heap representation of LLVM `libc++`'s refcounted `__libcpp_refstring`:
    - `raw := msgPtr - 24#64` owns `bs.length + 25` heap bytes (`block raw (bs.length + 25)`).
    - `[raw + 0..7] = bs.length`, `[raw + 8..15] = bs.length`,
      `[raw + 16..19] = rc` (`0#32` = 1 owner, `k` = `k + 1` owners, i.e., `[msgPtr - 8]`),
      `[raw + 20..23]` = 4 alignment padding bytes, `[msgPtr .. msgPtr + bs.length] = bs ++ [0#8]`. -/
@[expose] def LibcppRefstringAt (block : BitVec 64 → Nat → X86.SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) : X86.SepProp :=
  ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
    (msgPtr - 24#64).toNat + (bs.length + 25) ≤ X86.X86_USER_VA_LIMIT.toNat ∧
    (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
  X86.ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
  X86.ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
  X86.ptsToU32 (msgPtr - 24#64 + 16#64) .full rc ∗
  X86.ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
  X86.ptsTo msgPtr .full (bs ++ [0#8]) ∗
  block (msgPtr - 24#64) (bs.length + 25)

/-- Owning 16-byte `std::runtime_error` object at `objPtr`. -/
@[expose] def RuntimeErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 objPtr .full (pl.symAddr "_ZTVSt13runtime_error" + 16#64) ∗
  X86.ptsToU64 (objPtr + 8#64) .full msgPtr

/-- Owning 16-byte `std::logic_error` object at `objPtr`. -/
@[expose] def LogicErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 objPtr .full (pl.symAddr "_ZTVSt11logic_error" + 16#64) ∗
  X86.ptsToU64 (objPtr + 8#64) .full msgPtr

/-- The `__libcpp_refstring` refcount slot `msgPtr - 24 + 16` equals `msgPtr + (-8)`. -/
theorem libcppRefstring_rc_addr (msgPtr : BitVec 64) :
    msgPtr - 24#64 + 16#64 = msgPtr + 0xfffffffffffffff8#64 := by
  bv_omega

/-- Convert a 16-byte `RuntimeErrorAt` slot back into `ptsToUninit objPtr 16`. -/
theorem runtimeErrorAt_to_uninit16 (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    RuntimeErrorAt pl objPtr msgPtr ⊢ |==> X86.ptsToUninit objPtr 16 :=
  ptsToU64_pair_to_uninit16 objPtr (pl.symAddr "_ZTVSt13runtime_error" + 16#64) msgPtr

/-- Convert a 16-byte `LogicErrorAt` slot back into `ptsToUninit objPtr 16`. -/
theorem logicErrorAt_to_uninit16 (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    LogicErrorAt pl objPtr msgPtr ⊢ |==> X86.ptsToUninit objPtr 16 :=
  ptsToU64_pair_to_uninit16 objPtr (pl.symAddr "_ZTVSt11logic_error" + 16#64) msgPtr

end VerifiedLibraries.LibcxxX86

end
