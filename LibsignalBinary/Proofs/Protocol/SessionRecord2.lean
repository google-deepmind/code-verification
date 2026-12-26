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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionRecord::archive_current_state_inner` Budgets & `AbiSpec` (`P065`, `Protocol.SessionRecord2`)

Defines the `AbiSpec` (`archiveCurrentStateInnerSpec`), `prev`-independent memory/stack budgets,
`memmove` discharge helper, and arithmetic helpers for `SessionRecord::archive_current_state_inner`
(`archiveCurrentStateInnerAtom`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp Entails)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx MuslAllocDepsCtx
  memmoveInBufSpec memmove_in_buf_sym_ok
)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (clearPending promotePrev)

/-! ## 1. `memmove` Discharge, `prev`-Independent Archive Budgets, & `P065` `AbiSpec` -/

/-- Discharges `memmoveInBufSpec` at `pl.symAddr "memmove"` from `MuslRustLeavesPlacement` and
`MuslRustLeavesCtx`. -/
theorem memmove_in_buf_of_musl {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hmusl : MuslRustLeavesPlacement pl) (hmctx : ctx ⊢ MuslRustLeavesCtx pl)
    (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff) :=
  AbiCallOk.mono_ctx
    (Entails.trans hmctx (by unfold MuslRustLeavesCtx MuslAllocDepsCtx; sep_cancel))
    (memmove_in_buf_sym_ok base bufBs dstOff srcOff
      hmusl.sym_memmove hmusl.sym_memcpy hmusl.ndef_memcpy hmusl.ven_memmove_memcpy)

/-- Allocation-size non-OOM condition on `curr` for `archive_current_state_inner` (`0` condition on
`prev`: when `40 ≤ prev.length`, `prev.dropLast.length < cap` skips `grow_one`; when
`prev.length ≤ 39`, `24 * rawVecGrowOne24Cap cap ≤ 1872 ≤ MAX_MALLOC_REQ`). -/
@[expose] def ArchiveCurrBounded : Option ProtoSessionData → Prop
  | none => True
  | some sd => sessionStructureEncodedLen (clearPending sd) ≤ MAX_MALLOC_REQ

/-- `prev`-independent physical-memory ceiling for `archive_current_state_inner`. -/
@[expose] def archiveCurrPhys : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    mallocPhysCost (Nat.max 1 (sessionStructureEncodedLen (clearPending sd))) +
      Nat.max (mallocPhysCost 96) (reallocPhysCost 1872)

/-- `prev`-independent `vaSlots` ceiling for `archive_current_state_inner`. -/
@[expose] def archiveCurrSlots : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    mallocSlotsCost (Nat.max 1 (sessionStructureEncodedLen (clearPending sd))) +
      Nat.max (mallocSlotsCost 96) (reallocSlotsCost 1872)

/-- Stack budget for `P065` `archive_current_state_inner` (`464` B frame + max callee stack). -/
@[expose] def archiveStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  464 + Nat.max 320
    (Nat.max (128 + m.freeStackNeed)
      (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))

/-- `AbiSpec` for `P065` `SessionRecord::archive_current_state_inner(recPtr @ x0) -> bool @ w0`. -/
@[expose] def archiveCurrentStateInnerSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (recPtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := archiveStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ ArchiveCurrBounded curr ∧
      archiveCurrPhys curr ≤ physAvail ∧ archiveCurrSlots curr ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn m.Block recPtr .full prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ∃ₛ pa sa : Nat,
      ⌜rb'.x0 = (if curr.isSome then 1#64 else 0#64) ∧
        physAvail - archiveCurrPhys curr ≤ pa ∧
        slotsAvail - archiveCurrSlots curr ≤ sa⌝ ∗
      SessionRecordRawOwn m.Block recPtr .full (promotePrev prev curr) none ∗
      m.Heap pa sa

#derive_abi_frames archiveCurrentStateInnerSpec

/-! ## 2. Arithmetic Helpers -/

theorem grow24_le39_bounds {oldCap : Nat} (hle : oldCap ≤ 39) :
    24 * rawVecGrowOne24Cap oldCap ≤ MAX_MALLOC_REQ ∧
    reallocPhysCost (24 * rawVecGrowOne24Cap oldCap) ≤ reallocPhysCost 1872 ∧
    reallocSlotsCost (24 * rawVecGrowOne24Cap oldCap) ≤ reallocSlotsCost 1872 := by
  match oldCap with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37
  | 38 | 39 => decide
  | n + 40 => omega

theorem ule_39_iff {n : Nat} (h : n < 2 ^ 63) :
    decide (BitVec.ofNat 64 n ≤ 39#64) = true ↔ n ≤ 39 := by
  have htn : (BitVec.ofNat 64 n).toNat = n := ofNat64_toNat (by omega)
  rw [decide_eq_true_eq, BitVec.le_def, htn, show (39#64 : BitVec 64).toNat = 39 from rfl]

theorem mul24_madd_eq (base : BitVec 64) {n : Nat} (h : 24 * n < 2 ^ 63) :
    base + BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) =
      base + BitVec.ofNat 64 (24 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 from rfl,
    BitVec.toNat_mul, ofNat64_toNat (by omega), show (24#64 : BitVec 64).toNat = 24 from rfl,
    ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem mul24_shl_eq {n : Nat} (h : 24 * n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3).toNat = 24 * n := by
  have h1 : (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : BitVec.ofNat 64 n + BitVec.ofNat 64 (2 * n) = BitVec.ofNat 64 (3 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), ofNat64_toNat (by omega),
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1, h2, BitVec.toNat_shiftLeft, ofNat64_toNat (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

end LibsignalBinary.Proofs.Protocol.SessionRecord2
