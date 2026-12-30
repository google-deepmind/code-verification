/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringGrowByDecomp

/-!
# LLVM `libc++` `basic_string<char>::__grow_by` Proof

Placement-generic ProofLib V5 Tier 0 (`MidProg`) proof over abstract `pl : LinkPlacement` for
`std::__1::basic_string<char>::__grow_by(size_t, size_t, size_t, size_t, size_t, size_t)`
(`std_1_basic_string_grow_byAtom`, 292 B / 73 insns, 112-byte stack frame with spilled `nAdd` at
`[sp, #8]`).

- Computes `newCap = growByAndReplaceCap curCap (oldCap + deltaCap)` where `curCap` is read from
  `*this` (`22` in SSO mode, `allocCap - 1` in Long mode) and rounded up via `Pure.alignAllocSize`.
- Allocates `newCap` bytes via `_Znwm`, copies the prefix `bs.take nCopy` (when `nCopy ≠ 0`) and
  suffix `bs.drop (nCopy + nDel)` (when `nCopy + nDel < bs.length`) via `memmove` around an
  uninitialized `nAdd`-byte gap, frees the old Long buffer via `_ZdlPvm` when in Long mode, and
  writes the poisoned Long header `[newCap ||| 1, -1#64, newData]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringGrowByDecomp

/-! ## 1. Public Specifications (`stringGrowBySpec`, `stringGrowByCallSpec`) -/

public section

/-- Budgeted AAPCS64 `AbiSpec` for
    `std::__1::basic_string<char>::__grow_by(oldCap, deltaCap, oldSz, nCopy, nDel, nAdd)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm`,
    73 insns, `stackNeed := 112 + max newStack deleteStack`).
    Reallocates `*this` into a Long-mode `LibcxxStringGrownAt` with capacity `newCap` satisfying
    `req < newCap ≤ Pure.alignAllocSize (2 * req)` (`req = oldCap + deltaCap`), poisoned size
    `-1#64`, prefix `bs.take nCopy`, uninitialized gap of `nAdd` bytes, and suffix
    `bs.drop (nCopy + nDel)`, preserving the worst-case heap budget slack. -/
@[expose] def stringGrowBySpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max newStack deleteStack
  pre := fun rb =>
    let req := rb.x1.toNat + rb.x2.toNat
    ⌜rb.x3.toNat = bs.length ∧
      rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      bs.length - rb.x5.toNat + rb.x6.toNat ≤ req ∧
      22 ≤ req ∧
      req < 2 ^ 64 ∧
      growByAndReplaceGuard physAvail slotsAvail req⌝ ∗
    LibcxxStringCapLeAt block rb.x0 bs req ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let req := rb.x1.toNat + rb.x2.toNat
    (∃ₛ newCap : Nat,
      ⌜req < newCap ∧ newCap ≤ Pure.alignAllocSize (2 * req)⌝ ∗
      LibcxxStringGrownAt block rb.x0
        (bs.take rb.x4.toNat) rb.x6.toNat (bs.drop (rb.x4.toNat + rb.x5.toNat)) newCap) ∗
    (∃ₛ phys' slots' : Nat,
      ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
        slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
      heap phys' slots')

#derive_abi_frames stringGrowBySpec

/-- V2 `CallSpec` (7 GPR args, void return) corresponding to `stringGrowBySpec`. -/
@[expose] def stringGrowByCallSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec
    (CallSig.c 7 0 (112 + Nat.max newStack deleteStack) .sysv)
    (stringGrowBySpec heap block bs physAvail slotsAvail newStack deleteStack)

end -- public section

/-! ## 2. Private V5 Environment & Callee Contracts -/

private def growByProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := stringGrowBy_l2, cc := 0 }

private def growBySymAddr (pl : LinkPlacement) : SymId → BitVec 64 := fun s =>
  if s == 0 then pl.symAddr "_Znwm"
  else if s == 1 then pl.symAddr "memmove"
  else if s == 2 then pl.symAddr "_ZdlPvm"
  else pl.atomAddr std_1_basic_string_grow_byAtom.id

private def growByStackOf (newStack deleteStack : Nat) : SymId → Nat := fun s =>
  if s == 0 then newStack
  else if s == 1 then 0
  else if s == 2 then deleteStack
  else 112 + Nat.max newStack deleteStack

private def newV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 1
    (fun
      | [reqBv] =>
        let req := max reqBv.toNat 1
        ⌜req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [reqBv], [ptr] =>
        let req := max reqBv.toNat 1
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧
          ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost req)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
      | _, _ => ⌜False⌝)

private def memmoveV4Spec (slice : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun
      | [dst, src, len] =>
        ⌜slice.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src .full slice
      | _ => ⌜False⌝)
    (fun args rets =>
      match args, rets with
      | [dst, src, _], [ret] =>
        ptsTo dst .full slice ∗
        ptsTo src .full slice ∗
        ⌜ret = dst⌝
      | _, _ => ⌜False⌝)

private def deleteV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap physAfter slotsAfter : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 0
    (fun
      | [p, _] =>
        ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
        ptsToUninit ptr cap ∗
        block ptr cap ∗
        heap physAfter slotsAfter
      | _ => ⌜False⌝)
    (fun _ _ =>
      heap (physAfter + Mallocng.Pure.freePhysRefund cap) slotsAfter)

private def growByCfg : arm64V4Arch.CallCfg := { tlsBase := 0#64 }

private def growByExt (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : arm64V4Arch.EnvCtx :=
  { symAddr := growBySymAddr pl
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = 1 ∧ spec = newV4Spec heap block physAvail slotsAvail) ∨
      (sym = 1 ∧ ccId = 2 ∧ ∃ slice : List (BitVec 8), spec = memmoveV4Spec slice) ∨
      (sym = 2 ∧ ccId = 3 ∧ ∃ ptr cap physAfter slotsAfter,
        spec = deleteV4Spec heap block ptr cap physAfter slotsAfter)
    callsInd := fun _ _ _ => False
    callConvs := stringGrowBy_ccTable }

private theorem growBy_cc0 :
    stringGrowBy_ccTable.lookup 0 = some (aapcs64CallConv 7 0 0 0 false) := by decide
private theorem growBy_cc1 :
    stringGrowBy_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem growBy_cc2 :
    stringGrowBy_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem growBy_cc3 :
    stringGrowBy_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by decide

private theorem growByExtSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    Arm64ExtSound onExit ctx (growByExt pl heap block physAvail slotsAvail)
      (growByStackOf newStack deleteStack) .sysv := by
  intro sym ccId cc sig spec hCall hLk hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, slice, rfl⟩ |
    ⟨rfl, rfl, ptr, cap, physAfter, slotsAfter, rfl⟩
  · have hcc : cc = aapcs64CallConv 1 1 0 0 false := by
      have := hLk.symm.trans growBy_cc1; exact Option.some.inj this
    subst hcc
    have hSigEq : sig = CallSig.c 1 1 newStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false)
          (growByStackOf newStack deleteStack 0) .sysv = some (CallSig.c 1 1 newStack .sysv) := by
        simp [growByStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := newStack)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _) hnew
  · have hcc : cc = aapcs64CallConv 3 1 0 0 false := by
      have := hLk.symm.trans growBy_cc2; exact Option.some.inj this
    subst hcc
    have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false)
          (growByStackOf newStack deleteStack 1) .sysv = some (CallSig.c 3 1 0 .sysv) := by
        simp [growByStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _) (hmemmove slice)
  · have hcc : cc = aapcs64CallConv 2 0 0 0 false := by
      have := hLk.symm.trans growBy_cc3; exact Option.some.inj this
    subst hcc
    have hSigEq : sig = CallSig.c 2 0 deleteStack .sysv := by
      have h1 : callConvToCallSig? (aapcs64CallConv 2 0 0 0 false)
          (growByStackOf newStack deleteStack 2) .sysv = some (CallSig.c 2 0 deleteStack .sysv) := by
        simp [growByStackOf, callConvToCallSig?_aapcs64C]
      exact Option.some.inj (hSig.symm.trans h1)
    subst hSigEq
    exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (stackNeed := deleteStack)
      (Nat.le_refl _) (fun rb => Entails.refl _) (fun rb rb' => Entails.refl _)
      (hdel ptr cap physAfter slotsAfter)

/-! ## 3. Private Pure Arithmetic & Layout Helpers -/

private theorem growBy_req_bound {physAvail slotsAvail req : Nat}
    (hGuard : growByAndReplaceGuard physAvail slotsAvail req) :
    req < 2 ^ 35 := by
  have h1 := hGuard.1
  have h2 := Pure.alignAllocSize_ge (2 * req)
  unfold Mallocng.Pure.MAX_MALLOC_REQ at h1
  omega

private theorem growBy_no_ovf {oldCap deltaCap : BitVec 64} {physAvail slotsAvail : Nat}
    (hGuard : growByAndReplaceGuard physAvail slotsAvail (oldCap.toNat + deltaCap.toNat)) :
    evalOvfPred OvfPred.addU W.w64 (deltaCap + oldCap) 9#64 = false := by
  have hlt := growBy_req_bound hGuard
  simp only [evalOvfPred, W.bits, decide_eq_false_iff_not]
  have hAdd : (deltaCap + oldCap).toNat = oldCap.toNat + deltaCap.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
  have h9 : (9#64 : BitVec 64).toNat = 9 := rfl
  omega

private theorem word64OfBytesLE_zero_truncate8 (b0 : BitVec 8) (rest : List (BitVec 8))
    (hlen : 7 ≤ rest.length) :
    (word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  rcases rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, BitVec.truncate, BitVec.setWidth_append]
    simp

private theorem growBy_sso_word0_lsb {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    let ssoBytes := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
    (word64OfBytesLE ssoBytes 0).truncate 8 &&& 1#8 = 0#8 ∧
    word64OfBytesLE ssoBytes 0 &&& 1#64 = 0#64 := by
  intro ssoBytes
  have hcons : ssoBytes = BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack) := by
    simp [ssoBytes]
  have hrest : 7 ≤ (bs ++ [0#8] ++ slack).length := by simp [hslack]; omega
  have htrunc : (word64OfBytesLE ssoBytes 0).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
    rw [hcons]; exact word64OfBytesLE_zero_truncate8 _ _ hrest
  have h8 : BitVec.ofNat 8 (bs.length * 2) &&& 1#8 = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    change ((bs.length * 2) % 2 ^ 8 &&& 1) = 0
    have hlt : bs.length * 2 < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.and_one_is_mod]
    omega
  refine ⟨by rw [htrunc]; exact h8, ?_⟩
  have hmod : (word64OfBytesLE ssoBytes 0).toNat % 2 = (BitVec.ofNat 8 (bs.length * 2)).toNat % 2 := by
    have ht := congrArg BitVec.toNat htrunc
    simp only [BitVec.truncate, BitVec.toNat_setWidth] at ht
    omega
  apply BitVec.eq_of_toNat_eq
  change (word64OfBytesLE ssoBytes 0).toNat &&& 1 = 0
  rw [Nat.and_one_is_mod, hmod]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ptsTo_24_eq_three_u64 (sPtr : BitVec 64) (bs24 : List (BitVec 8))
    (hlen : bs24.length = 24) :
    ptsTo sPtr .full bs24 =
      (ptsToU64 sPtr .full (word64OfBytesLE bs24 0) ∗
       ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE bs24 8) ∗
       ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE bs24 16)) := by
  have hsp : bs24 = bs24.take 8 ++ (bs24.drop 8).take 8 ++ bs24.drop 16 := by
    rw [List.append_assoc, show (bs24.drop 8).take 8 ++ bs24.drop 16 = bs24.drop 8 from by
      have h16 : bs24.drop 16 = (bs24.drop 8).drop 8 := by simp [List.drop_drop]
      rw [h16, List.take_append_drop], List.take_append_drop]
  have h0 : bs24.take 8 = leBytes64 (word64OfBytesLE bs24 0) := by
    have := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 0) (by omega)
    simpa using this.symm
  have h1 : (bs24.drop 8).take 8 = leBytes64 (word64OfBytesLE bs24 8) := by
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 8) (by omega)).symm
  have h2 : bs24.drop 16 = leBytes64 (word64OfBytesLE bs24 16) := by
    have htake : (bs24.drop 16).take 8 = bs24.drop 16 :=
      List.take_of_length_le (by simp [hlen])
    rw [← htake]
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs24) (off := 16) (by omega)).symm
  calc ptsTo sPtr .full bs24
      = ptsTo sPtr .full
          (leBytes64 (word64OfBytesLE bs24 0) ++ leBytes64 (word64OfBytesLE bs24 8) ++
           leBytes64 (word64OfBytesLE bs24 16)) := by rw [← h0, ← h1, ← h2, ← hsp]
    _ = ptsToU64 sPtr .full (word64OfBytesLE bs24 0) ∗
        ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE bs24 8) ∗
        ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE bs24 16) := by
        rw [ptsTo_split3 (by simp)]
        simp only [leBytes64_len]
        rfl

private theorem sso_bytes_join_entails (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
      ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack) := by
  rw [ptsTo_append (by simp [hslack]; omega),
      ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton, ptsToU8]
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : bs.length + 1 + 1 = bs.length + 2 := by omega
  rw [h2, h3]
  sep_perm

private theorem sso_bytes_split_entails (sPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack) ⊢
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
  rw [ptsTo_append (by simp [hslack]; omega),
      ptsTo_append (by simp; omega),
      ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton, ptsToU8]
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : bs.length + 1 + 1 = bs.length + 2 := by omega
  rw [h2, h3]
  sep_perm

private theorem growBy_curCap_sso {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    let ssoBytes := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true := by
  intro ssoBytes
  have h8 := (growBy_sso_word0_lsb hlen hslack).1
  rw [beq_iff_eq]
  have hz : ∀ x : BitVec 8, BitVec.zeroExtend 32 x &&& 1#32 = BitVec.zeroExtend 32 (x &&& 1#8) := by
    decide
  rw [hz, h8]; decide

private theorem growBy_long_hdr_props {oldCapAlloc : Nat}
    (heven : oldCapAlloc % 2 = 0) (hge : 24 ≤ oldCapAlloc) (hlt : oldCapAlloc < 2 ^ 64) :
    let hdr0 := BitVec.ofNat 64 oldCapAlloc ||| 1#64
    (BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 == 0#32) = false ∧
    (hdr0 &&& 18446744073709551614#64) = BitVec.ofNat 64 oldCapAlloc ∧
    (hdr0 &&& 18446744073709551614#64) - 1#64 = BitVec.ofNat 64 (oldCapAlloc - 1) ∧
    (hdr0 &&& 1#64) = 1#64 := by
  intro hdr0
  have hMod : (BitVec.ofNat 64 oldCapAlloc).toNat = oldCapAlloc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hBit1_64 : ∀ j : Fin 64, j.val ≠ 0 → Nat.testBit 1 j.val = false := by decide
  have hBitM_64 : ∀ j : Fin 64, j.val ≠ 0 →
      Nat.testBit 18446744073709551614 j.val = true := by decide
  have hBit1_32 : ∀ j : Fin 32, j.val ≠ 0 → Nat.testBit 1 j.val = false := by decide
  have hAndMask : hdr0 &&& 18446744073709551614#64 = BitVec.ofNat 64 oldCapAlloc := by
    dsimp only [hdr0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0
      have h0e : oldCapAlloc.testBit 0 = false := by simp [Nat.testBit_zero, heven]
      rw [h0e]; decide
    · rw [hBit1_64 ⟨i, hi⟩ h0, hBitM_64 ⟨i, hi⟩ h0, Bool.or_false, Bool.and_true]
  have hAnd1 : hdr0 &&& 1#64 = 1#64 := by
    dsimp only [hdr0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (1#64 : BitVec 64).getLsbD i <;> simp
  have hSub1 : (hdr0 &&& 18446744073709551614#64) - 1#64 = BitVec.ofNat 64 (oldCapAlloc - 1) := by
    rw [hAndMask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, hMod, BitVec.toNat_ofNat]
    omega
  have hZext : (BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    have h1 : BitVec.zeroExtend 32 (BitVec.truncate 8 hdr0) &&& 1#32 = 1#32 := by
      dsimp only [hdr0]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h0 : i = 0
      · subst h0; simp [Nat.testBit_zero]
      · simp [hBit1_32 ⟨i, hi⟩ h0]
    rw [h1]; decide
  exact ⟨hZext, hAndMask, hSub1, hAnd1⟩

private theorem growBy_newCap_eq {curCap req : Nat} {curCapBv reqBv : BitVec 64}
    (hCurGe : 22 ≤ curCap) (hCurLe : curCap ≤ req) (hReqLt : req < 2 ^ 35)
    (hCurToNat : curCapBv.toNat = curCap) (hReqBv : reqBv.toNat = req) :
    (9223372036854775795#64).ult curCapBv = false ∧
    (((if (curCapBv <<< 1).ult reqBv = true then reqBv
       else curCapBv <<< 1) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) ∧
    (BitVec.ofNat 64 (growByAndReplaceCap curCap req) == 24#64) = false := by
  have hShlToNat : (curCapBv <<< 1).toNat = 2 * curCap := by
    rw [BitVec.toNat_shiftLeft, hCurToNat]
    have hpow : curCap * 2 ^ 1 = 2 * curCap := by omega
    rw [Nat.shiftLeft_eq, hpow, Nat.mod_eq_of_lt (by omega)]
  have hUltThresh : (9223372036854775795#64).ult curCapBv = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, hCurToNat]
    have hT : (9223372036854775795#64 : BitVec 64).toNat = 9223372036854775795 := rfl
    omega
  have hMax : (if (curCapBv <<< 1).ult reqBv = true then reqBv
      else curCapBv <<< 1) = BitVec.ofNat 64 (max req (2 * curCap)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.ult, hShlToNat, hReqBv]
    split <;> rename_i h
    · have : 2 * curCap < req := of_decide_eq_true h
      rw [hReqBv]; omega
    · have : ¬ (2 * curCap < req) := by intro hc; exact h (decide_eq_true hc)
      rw [hShlToNat]; omega
  have hRound : ((BitVec.ofNat 64 (max req (2 * curCap)) &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (growByAndReplaceCap curCap req) := by
    rw [growByAndReplaceCap_eq hCurGe]
    let m := max req (2 * curCap)
    have hmLt : m < 2 ^ 37 := by dsimp only [m]; omega
    have hAnd : (BitVec.ofNat 64 m &&& 18446744073709551608#64) = BitVec.ofNat 64 ((m / 8) * 8) := by
      have hMaskLow : ∀ j : Fin 64, j.val < 3 →
          Nat.testBit 18446744073709551608 j.val = false := by decide
      have hMaskHi : ∀ j : Fin 64, 3 ≤ j.val →
          Nat.testBit 18446744073709551608 j.val = true := by decide
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h3 : i < 3
      · rw [hMaskLow ⟨i, hi⟩ h3, Bool.and_false]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have hLow : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hLow with rfl | rfl | rfl
        · have h0 : m / 8 * 8 / 2 ^ 0 % 2 = 0 := by
            change m / 8 * 8 / 1 % 2 = 0; omega
          rw [h0]; rfl
        · have h1 : m / 8 * 8 / 2 ^ 1 % 2 = 0 := by
            change m / 8 * 8 / 2 % 2 = 0; omega
          rw [h1]; rfl
        · have h2 : m / 8 * 8 / 2 ^ 2 % 2 = 0 := by
            change m / 8 * 8 / 4 % 2 = 0; omega
          rw [h2]; rfl
      · have hge3 : 3 ≤ (⟨i, hi⟩ : Fin 64).val := Nat.le_of_not_lt h3
        rw [hMaskHi ⟨i, hi⟩ hge3, Bool.and_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
          have hi3 : i = 3 + (i - 3) := by omega
          calc 2 ^ i = 2 ^ (3 + (i - 3)) := by rw [← hi3]
            _ = 2 ^ 3 * 2 ^ (i - 3) := Nat.pow_add 2 3 (i - 3)
            _ = 8 * 2 ^ (i - 3) := rfl
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ (by omega)]
    change (BitVec.ofNat 64 m &&& 18446744073709551608#64) + 8#64 = BitVec.ofNat 64 ((m / 8 + 1) * 8)
    rw [hAnd]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8mod : 8 % 2 ^ 64 = 8 := by decide
    rw [h8mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hNe24 : (BitVec.ofNat 64 (growByAndReplaceCap curCap req) == 24#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hEq
    have hGe48 := growByAndReplaceCap_ge_48 (reqCap := req) hCurGe
    have hLe := growByAndReplaceCap_le_double hCurLe
    have hCapLt : growByAndReplaceCap curCap req < 2 ^ 64 := by
      unfold Pure.alignAllocSize Pure.alignUp8 at hLe; split at hLe <;> omega
    have hNat := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCapLt] at hNat
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    omega
  exact ⟨hUltThresh, by rw [hMax, hRound], hNe24⟩

private theorem ptsToUninit_split4 (base : BitVec 64) (a b c total : Nat)
    (hle : a + b + c ≤ total) (htot : total ≤ 2 ^ 64) :
    ptsToUninit base total ⊢
      (ptsToUninit base a ∗
       ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) (total - (a + b + c))) := by
  have h1 : total = a + (b + (c + (total - (a + b + c)))) := by omega
  have hEq : ptsToUninit base total =
      (ptsToUninit base a ∗
       ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) (total - (a + b + c))) := by
    calc ptsToUninit base total
        = ptsToUninit base (a + (b + (c + (total - (a + b + c))))) := by rw [← h1]
      _ = ptsToUninit base a ∗
          ptsToUninit (base + BitVec.ofNat 64 a) b ∗
          ptsToUninit (base + BitVec.ofNat 64 (a + b)) c ∗
          ptsToUninit (base + BitVec.ofNat 64 (a + b + c)) (total - (a + b + c)) := by
          rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega),
              BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hEq]; exact Entails.refl _

private theorem ptsTo_split_prefix_mid_suffix (base : BitVec 64) (bs : List (BitVec 8))
    (nCopy nDel : Nat) (hcd : nCopy + nDel ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take nCopy) ∗
       ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
       ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel))) := by
  have hsp : bs = bs.take nCopy ++ (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel) := by
    rw [List.append_assoc, show (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel) = bs.drop nCopy from by
      rw [show bs.drop (nCopy + nDel) = (bs.drop nCopy).drop nDel by simp [List.drop_drop],
          List.take_append_drop], List.take_append_drop]
  have h1 : (bs.take nCopy).length = nCopy := by simp; omega
  have h2 : ((bs.drop nCopy).take nDel).length = nDel := by simp; omega
  calc ptsTo base .full bs
      = ptsTo base .full (bs.take nCopy ++ (bs.drop nCopy).take nDel ++ bs.drop (nCopy + nDel)) := by
        rw [← hsp]
    _ = ptsTo base .full (bs.take nCopy) ∗
        ptsTo (base + BitVec.ofNat 64 nCopy) .full ((bs.drop nCopy).take nDel) ∗
        ptsTo (base + BitVec.ofNat 64 (nCopy + nDel)) .full (bs.drop (nCopy + nDel)) := by
        rw [ptsTo_split3 (by simp [h1, h2]; omega), h1, h2]

/-! ## 4. Private V5 Block Helpers & Body WP Proof (`string_grow_by_wp`) -/

private abbrev growByCtx (pl : LinkPlacement) (onExit : ProcessOutcome → Prop)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := growByProg
    ext := growByExt pl heap block physAvail slotsAvail
    cfg := growByCfg
    onExit := fun o _ => onExit o
    fn := stringGrowBy_l2
    ab := ab
    post := post }

private theorem growBy_block7_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {ab : AllocaId → BitVec 64}
    {sPtr oldCap deltaCap nCopy nDel nAdd newData w0 w1 w2 : BitVec 64}
    {newCap phys' slots' : Nat}
    (hCopyDel : nCopy.toNat + nDel.toNat ≤ bs.length)
    (hNewCapEven : newCap % 2 = 0)
    (hNewCapGe48 : 48 ≤ newCap)
    (hNewCapGtReq : oldCap.toNat + deltaCap.toNat < newCap)
    (hNewCapLeDbl : newCap ≤ Pure.alignAllocSize (2 * (oldCap.toNat + deltaCap.toNat)))
    (hNewLen : bs.length - nDel.toNat + nAdd.toNat ≤ oldCap.toNat + deltaCap.toNat)
    (hNewNe : newData ≠ 0#64)
    (hNewVa : newData.toNat + newCap ≤ USER_VA_LIMIT)
    (hPhys' : physAvail - growByAndReplaceMaxPhysCost (oldCap.toNat + deltaCap.toNat) ≤ phys')
    (hSlots' : slotsAvail - growByAndReplaceMaxSlotsCost (oldCap.toNat + deltaCap.toNat) ≤ slots') :
    let req := oldCap.toNat + deltaCap.toNat
    let post : List Val → SepProp := fun rets =>
      |==> (midAllocaRes «IPM».instIpmLogicAtomSep stringGrowBy_l2.allocas ab ∗
        matchGprList 0 rets fun _ =>
          (∃ₛ nc : Nat,
            ⌜req < nc ∧ nc ≤ Pure.alignAllocSize (2 * req)⌝ ∗
            LibcxxStringGrownAt block sPtr
              (bs.take nCopy.toNat) nAdd.toNat (bs.drop (nCopy.toNat + nDel.toNat)) nc) ∗
          (∃ₛ p' s' : Nat,
            ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ p' ∧
              slotsAvail - growByAndReplaceMaxSlotsCost req ≤ s'⌝ ∗
            heap p' s'))
    (ptsToU64 sPtr .full w0 ∗
     ptsToU64 (sPtr + 8#64) .full w1 ∗
     ptsToU64 (sPtr + 16#64) .full w2 ∗
     ptsTo newData .full (bs.take nCopy.toNat) ∗
     ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
     ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
       (bs.drop (nCopy.toNat + nDel.toNat)) ∗
     ptsToUninit
       (newData + BitVec.ofNat 64
         (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
       (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
     block newData newCap ∗
     heap phys' slots' ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
     ptsToUninit (ab 0) 8 ∗
     ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝) ⊢
      (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 7
        [.int .w64 sPtr, .int .w64 newData, .int .w64 (BitVec.ofNat 64 newCap)] := by
  intro req post
  prog_steps_block
  dsimp only [growByCtx, post]
  prog_reclaim
  dsimp only [matchGprList]
  have hPreLen : (bs.take nCopy.toNat).length = nCopy.toNat := by simp; omega
  have hSufLen : (bs.drop (nCopy.toNat + nDel.toNat)).length =
      bs.length - (nCopy.toNat + nDel.toNat) := by simp
  have hTotLt : (bs.take nCopy.toNat).length + nAdd.toNat +
      (bs.drop (nCopy.toNat + nDel.toNat)).length < newCap := by
    rw [hPreLen, hSufLen]; omega
  have hGrown : (ptsToU64 sPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (sPtr + 8#64) .full (-1#64) ∗
      ptsToU64 (sPtr + 16#64) .full newData ∗
      ptsTo newData .full (bs.take nCopy.toNat) ∗
      ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
      ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
        (bs.drop (nCopy.toNat + nDel.toNat)) ∗
      ptsToUninit
        (newData + BitVec.ofNat 64
          (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
        (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
      block newData newCap) ⊢
      LibcxxStringGrownAt block sPtr
        (bs.take nCopy.toNat) nAdd.toNat (bs.drop (nCopy.toNat + nDel.toNat)) newCap := by
    have h0 := libcxxStringGrownAt_of_parts (block := block) (sPtr := sPtr) (dataPtr := newData)
      (prefixBs := bs.take nCopy.toNat) (suffixBs := bs.drop (nCopy.toNat + nDel.toNat))
      (gapLen := nAdd.toNat) (allocCap := newCap)
      hNewCapEven (by omega) hTotLt hNewNe hNewVa
    simpa only [hPreLen, hSufLen] using h0
  have hNeg1 : (18446744073709551615#64 : BitVec 64) = -1#64 := rfl
  refine Entails.trans (by rw [hNeg1]; sep_perm : _ ⊢
    (ptsToU64 sPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (-1#64) ∗
     ptsToU64 (sPtr + 16#64) .full newData ∗
     ptsTo newData .full (bs.take nCopy.toNat) ∗
     ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
     ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
       (bs.drop (nCopy.toNat + nDel.toNat)) ∗
     ptsToUninit
       (newData + BitVec.ofNat 64
         (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
       (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
     block newData newCap) ∗ heap phys' slots') ?_
  refine sepConj_mono ?_ ?_
  · refine Entails.trans ?_ (sepExists_intro _ newCap)
    exact pure_sepConj_intro_left ⟨hNewCapGtReq, hNewCapLeDbl⟩ hGrown
  · refine Entails.trans ?_ (sepExists_intro _ phys')
    refine Entails.trans ?_ (sepExists_intro _ slots')
    exact pure_sepConj_intro_left ⟨hPhys', hSlots'⟩ (Entails.refl _)

private theorem growBy_block3_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr nDel w21 w22 nCopy oldSz newData newCapBv w27 oldData nAdd : BitVec 64}
    {newCap : Nat} {R : SepProp}
    (hOldSz : oldSz.toNat = bs.length)
    (hCopyDel : nCopy.toNat + nDel.toNat ≤ bs.length)
    (hNewLen : bs.length - nDel.toNat + nAdd.toNat < newCap)
    (hOldVa : oldData.toNat + bs.length ≤ 2 ^ 64)
    (hNew64 : newData.toNat + newCap ≤ 2 ^ 64)
    (hBlock5 :
      (ptsTo oldData .full bs ∗
       ptsTo newData .full (bs.take nCopy.toNat) ∗
       ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
       ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
         (bs.drop (nCopy.toNat + nDel.toNat)) ∗
       ptsToUninit
         (newData + BitVec.ofNat 64
           (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
         (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
       R) ⊢
        (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 5
          [.int .w64 sPtr, .int .w64 w21, .int .w64 w22, .int .w64 newData,
           .int .w64 newCapBv, .int .w64 w27]) :
    (ptsTo oldData .full bs ∗
     ptsTo newData .full (bs.take nCopy.toNat) ∗
     ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
     ptsToUninit (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat))
       (bs.length - (nCopy.toNat + nDel.toNat)) ∗
     ptsToUninit
       (newData + BitVec.ofNat 64
         (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
       (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
     R) ⊢
      (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 3
        [.int .w64 sPtr, .int .w64 nDel, .int .w64 w21, .int .w64 w22,
         .int .w64 nCopy, .int .w64 oldSz, .int .w64 newData,
         .int .w64 newCapBv, .int .w64 w27, .int .w64 oldData] := by
  prog_steps_block
  by_cases hEq : nCopy.toNat + nDel.toNat = bs.length
  · have hCond : (oldSz == nDel + nCopy) = true := by
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      have hAdd : (nDel + nCopy).toNat = nCopy.toNat + nDel.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hOldSz, hAdd, hEq]
    simp only [hCond, ite_true]
    have hZero : bs.length - (nCopy.toNat + nDel.toNat) = 0 := by omega
    have hDrop : bs.drop (nCopy.toNat + nDel.toNat) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    refine Entails.trans ?_ hBlock5
    rw [hZero, hDrop, ptsToUninit_zero, ptsTo_nil]
    sep_perm
  · have hCond : (oldSz == nDel + nCopy) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have hAdd : (nDel + nCopy).toNat = nCopy.toNat + nDel.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      have hNat := congrArg BitVec.toNat h0
      rw [hOldSz, hAdd] at hNat
      omega
    simp only [hCond, Bool.false_eq_true, ite_false]
    prog_steps_block
    have hSub : (oldSz - (nDel + nCopy)).toNat = bs.length - (nCopy.toNat + nDel.toNat) := by
      have hAdd : (nDel + nCopy).toNat = nCopy.toNat + nDel.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_sub, hOldSz, hAdd]; omega
    have hDstEq : newData + nCopy + nAdd =
        newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      rfl
    have hSrcEq : oldData + nCopy + nDel =
        oldData + BitVec.ofNat 64 (nCopy.toNat + nDel.toNat) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      rfl
    have hDstBound : (newData + nCopy + nAdd).toNat + (oldSz - (nDel + nCopy)).toNat ≤ 2 ^ 64 := by
      rw [hDstEq, hSub, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nCopy.toNat + nAdd.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hSrcBound : (oldData + nCopy + nDel).toNat + (oldSz - (nDel + nCopy)).toNat ≤ 2 ^ 64 := by
      rw [hSrcEq, hSub, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nCopy.toNat + nDel.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hSplitOld := ptsTo_split_prefix_mid_suffix oldData bs nCopy.toNat nDel.toNat
      hCopyDel (by omega)
    refine Entails.trans (by rw [hSplitOld]; sep_perm : _ ⊢
      ptsTo (oldData + BitVec.ofNat 64 (nCopy.toNat + nDel.toNat)) .full
        (bs.drop (nCopy.toNat + nDel.toNat)) ∗
      ptsToUninit (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat))
        (bs.length - (nCopy.toNat + nDel.toNat)) ∗
      (ptsTo oldData .full (bs.take nCopy.toNat) ∗
       ptsTo (oldData + BitVec.ofNat 64 nCopy.toNat) .full
         ((bs.drop nCopy.toNat).take nDel.toNat) ∗
       ptsTo newData .full (bs.take nCopy.toNat) ∗
       ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
       ptsToUninit
         (newData + BitVec.ofNat 64
           (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
         (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗ R)) ?_
    have hExtMm : (growByExt pl heap block physAvail slotsAvail).calls 1 2
        (memmoveV4Spec (bs.drop (nCopy.toNat + nDel.toNat))) :=
      Or.inr (Or.inl ⟨rfl, rfl, bs.drop (nCopy.toNat + nDel.toNat), rfl⟩)
    rw [← hDstEq, ← hSrcEq, ← hSub]
    prog_ext_call! hExtMm => _r
    · simp only [List.length_drop]
      exact ⟨hSub.symm, hDstBound, hSrcBound⟩
    · refine Entails.trans (Q :=
        ⌜_r = newData + nCopy + nAdd⌝ ∗
        (ptsTo oldData .full (bs.take nCopy.toNat) ∗
         ptsTo (oldData + BitVec.ofNat 64 nCopy.toNat) .full
           ((bs.drop nCopy.toNat).take nDel.toNat) ∗
         ptsTo (oldData + nCopy + nDel) .full (bs.drop (nCopy.toNat + nDel.toNat)) ∗
         ptsTo newData .full (bs.take nCopy.toNat) ∗
         ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
         ptsTo (newData + nCopy + nAdd) .full (bs.drop (nCopy.toNat + nDel.toNat)) ∗
         ptsToUninit
           (newData + BitVec.ofNat 64
             (nCopy.toNat + nAdd.toNat + (oldSz - (nDel + nCopy)).toNat))
           (newCap - (nCopy.toNat + nAdd.toNat + (oldSz - (nDel + nCopy)).toNat)) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗ R))
        (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
      prog_steps 2
      refine Entails.trans ?_ hBlock5
      rw [hDstEq, hSrcEq, hSub, hSplitOld]
      sep_perm

private theorem growBy_prefix_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {sPtr nDel w21 w22 nCopy oldSz newData newCapBv w27 oldData nAdd : BitVec 64}
    {newCap : Nat} {R : SepProp}
    (hOldSz : oldSz.toNat = bs.length)
    (hCopyDel : nCopy.toNat + nDel.toNat ≤ bs.length)
    (hNewLen : bs.length - nDel.toNat + nAdd.toNat < newCap)
    (hOldVa : oldData.toNat + bs.length ≤ 2 ^ 64)
    (hNew64 : newData.toNat + newCap ≤ 2 ^ 64)
    (hBlock5 :
      (ptsTo oldData .full bs ∗
       ptsTo newData .full (bs.take nCopy.toNat) ∗
       ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
       ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
         (bs.drop (nCopy.toNat + nDel.toNat)) ∗
       ptsToUninit
         (newData + BitVec.ofNat 64
           (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
         (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
       R) ⊢
        (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 5
          [.int .w64 sPtr, .int .w64 w21, .int .w64 w22, .int .w64 newData,
           .int .w64 newCapBv, .int .w64 w27]) :
    (ptsTo oldData .full bs ∗
     ptsToUninit newData newCap ∗
     ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
     R) ⊢
      if (nCopy == 0#64) = true then
        (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 3
          [.int .w64 sPtr, .int .w64 nDel, .int .w64 w21, .int .w64 w22,
           .int .w64 nCopy, .int .w64 oldSz, .int .w64 newData,
           .int .w64 newCapBv, .int .w64 w27, .int .w64 oldData]
      else
        (growByCtx pl onExit heap block physAvail slotsAvail ab post).wpBlk 2
          [.int .w64 sPtr, .int .w64 nDel, .int .w64 w21, .int .w64 w22,
           .int .w64 nCopy, .int .w64 oldSz, .int .w64 newData,
           .int .w64 newCapBv, .int .w64 w27, .int .w64 oldData] := by
  have hSplitNew := ptsToUninit_split4 newData nCopy.toNat nAdd.toNat
    (bs.length - (nCopy.toNat + nDel.toNat)) newCap (by omega) (by omega)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSplitNew)) ?_
  by_cases hZero : nCopy = 0#64
  · have hCond : (nCopy == 0#64) = true := by rw [beq_iff_eq]; exact hZero
    simp only [hCond, ite_true]
    have h0 : nCopy.toNat = 0 := by rw [hZero]; rfl
    refine Entails.trans ?_
      (growBy_block3_wp hOldSz hCopyDel hNewLen hOldVa hNew64 hBlock5)
    rw [h0, ptsToUninit_zero, List.take_zero, ptsTo_nil]
    sep_perm
  · have hCond : (nCopy == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hZero
    simp only [hCond, Bool.false_eq_true, ite_false]
    prog_steps_block
    have hSplitOld := ptsTo_split_prefix_mid_suffix oldData bs nCopy.toNat nDel.toNat
      hCopyDel (by omega)
    refine Entails.trans (by rw [hSplitOld]; sep_perm : _ ⊢
      ptsToUninit newData nCopy.toNat ∗
      ptsTo oldData .full (bs.take nCopy.toNat) ∗
      (ptsTo (oldData + BitVec.ofNat 64 nCopy.toNat) .full
         ((bs.drop nCopy.toNat).take nDel.toNat) ∗
       ptsTo (oldData + BitVec.ofNat 64 (nCopy.toNat + nDel.toNat)) .full
         (bs.drop (nCopy.toNat + nDel.toNat)) ∗
       ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
       ptsToUninit (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat))
         (bs.length - (nCopy.toNat + nDel.toNat)) ∗
       ptsToUninit
         (newData + BitVec.ofNat 64
           (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
         (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
       ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗ R)) ?_
    have hExtMm : (growByExt pl heap block physAvail slotsAvail).calls 1 2
        (memmoveV4Spec (bs.take nCopy.toNat)) :=
      Or.inr (Or.inl ⟨rfl, rfl, bs.take nCopy.toNat, rfl⟩)
    prog_ext_call! hExtMm => _r
    · simp only [List.length_take]
      exact ⟨by omega, by omega, by omega⟩
    · refine Entails.trans (Q :=
        ⌜_r = newData⌝ ∗
        (ptsTo oldData .full (bs.take nCopy.toNat) ∗
         ptsTo (oldData + BitVec.ofNat 64 nCopy.toNat) .full
           ((bs.drop nCopy.toNat).take nDel.toNat) ∗
         ptsTo (oldData + BitVec.ofNat 64 (nCopy.toNat + nDel.toNat)) .full
           (bs.drop (nCopy.toNat + nDel.toNat)) ∗
         ptsTo newData .full (bs.take nCopy.toNat) ∗
         ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
         ptsToUninit (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat))
           (bs.length - (nCopy.toNat + nDel.toNat)) ∗
         ptsToUninit
           (newData + BitVec.ofNat 64
             (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
           (newCap - (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗ R))
        (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
      prog_steps 2
      refine Entails.trans ?_
        (growBy_block3_wp hOldSz hCopyDel hNewLen hOldVa hNew64 hBlock5)
      rw [hSplitOld]
      sep_perm

private theorem string_grow_by_wp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (sPtr oldCap deltaCap oldSz nCopy nDel nAdd : BitVec 64)
    (hOldSz : oldSz.toNat = bs.length)
    (hCopyDel : nCopy.toNat + nDel.toNat ≤ bs.length)
    (hNewLen : bs.length - nDel.toNat + nAdd.toNat ≤ oldCap.toNat + deltaCap.toNat)
    (hReqGe : 22 ≤ oldCap.toNat + deltaCap.toNat)
    (hReqLt : oldCap.toNat + deltaCap.toNat < 2 ^ 64)
    (hGuard : growByAndReplaceGuard physAvail slotsAvail (oldCap.toNat + deltaCap.toNat)) :
    (LibcxxStringCapLeAt block sPtr bs (oldCap.toNat + deltaCap.toNat) ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased growByProg
        (growByExt pl heap block physAvail slotsAvail) growByCfg
        (fun o _ => onExit o) 3 0
        [.int .w64 sPtr, .int .w64 oldCap, .int .w64 deltaCap, .int .w64 oldSz,
         .int .w64 nCopy, .int .w64 nDel, .int .w64 nAdd]
        (fun rets => matchGprList 0 rets fun _ =>
          let req := oldCap.toNat + deltaCap.toNat
          (∃ₛ newCap : Nat,
            ⌜req < newCap ∧ newCap ≤ Pure.alignAllocSize (2 * req)⌝ ∗
            LibcxxStringGrownAt block sPtr
              (bs.take nCopy.toNat) nAdd.toNat (bs.drop (nCopy.toNat + nDel.toNat)) newCap) ∗
          (∃ₛ phys' slots' : Nat,
            ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
              slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
            heap phys' slots')) := by
  have hNoOvf := growBy_no_ovf hGuard
  unfold LibcxxStringCapLeAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · -- Case 1: SSO string
    unfold LibcxxStringSsoAt
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜bs.length ≤ 22⌝ ∗
      (ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
        (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (sPtr + 1#64) .full bs ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         heap physAvail slotsAvail))) ?_
    refine pure_sepConj_elim_left fun hSsoLen => ?_
    refine wpProgCall_materialize_uninit arm64V4Arch .erased growByProg
      (growByExt pl heap block physAvail slotsAvail) growByCfg
      (fun o _ => onExit o) 3 0 _ _
      (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) _ fun slack hSlack => ?_
    let ssoBytes := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack
    have hSso24 : ssoBytes.length = 24 := by simp [ssoBytes, hSlack]; omega
    have hJoin : (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (sPtr + 1#64) .full bs ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         heap physAvail slotsAvail)) ⊢
        (ptsTo sPtr .full ssoBytes ∗ heap physAvail slotsAvail) := by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (sPtr + 1#64) .full bs ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
        heap physAvail slotsAvail) ?_
      exact sepConj_mono_left _ (sso_bytes_join_entails sPtr bs slack hSsoLen hSlack)
    refine Entails.trans hJoin ?_
    have hVaSso : ptsTo sPtr .full ssoBytes ⊢
        ⌜sPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗ ptsTo sPtr .full ssoBytes := by
      rw [← pers_and_eq_sepConj]
      have hne : ssoBytes ≠ [] := by intro h; simp [h] at hSso24
      have hvb := ptsTo_va_bound (addr := sPtr) (dq := .full) (bs := ssoBytes) hne
      rw [hSso24] at hvb
      exact sepAnd_intro hvb (Entails.refl _)
    refine Entails.trans (sepConj_mono_left _ hVaSso) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜sPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗ (ptsTo sPtr .full ssoBytes ∗ heap physAvail slotsAvail)) ?_
    refine pure_sepConj_elim_left fun hSsoVa => ?_
    rw [ptsTo_24_eq_three_u64 sPtr ssoBytes hSso24]
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [8, 8]
    prog_steps_block
    simp only [hNoOvf, Bool.false_eq_true, ite_false]
    prog_steps_block
    let req := oldCap.toNat + deltaCap.toNat
    have hReqSmall : req < 2 ^ 35 := growBy_req_bound hGuard
    have hReqBv : (deltaCap + oldCap).toNat = req := by
      dsimp only [req]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have hCurSso : (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true :=
      growBy_curCap_sso hSsoLen hSlack
    have ⟨hUltT, hRawEq, hNe24⟩ := growBy_newCap_eq (curCap := 22) (req := req)
      (curCapBv := 22#64) (reqBv := deltaCap + oldCap) (Nat.le_refl 22) hReqGe hReqSmall rfl hReqBv
    have hNewCapGe48 : 48 ≤ growByAndReplaceCap 22 req := growByAndReplaceCap_ge_48 (Nat.le_refl 22)
    have hNewCapGtReq : req < growByAndReplaceCap 22 req := growByAndReplaceCap_gt_req 22 req
    have hNewCapLeDbl : growByAndReplaceCap 22 req ≤ Pure.alignAllocSize (2 * req) :=
      growByAndReplaceCap_le_double hReqGe
    have hNewCapLt64 : growByAndReplaceCap 22 req < 2 ^ 64 := by
      have := Nat.le_trans hNewCapLeDbl hGuard.1; unfold Mallocng.Pure.MAX_MALLOC_REQ at this; omega
    have hExtNew : (growByExt pl heap block physAvail slotsAvail).calls 0 1
        (newV4Spec heap block physAvail slotsAvail) := Or.inl ⟨rfl, rfl, rfl⟩
    prog_ext_call! hExtNew => newData
    · simp only [hCurSso, ite_true, hUltT, Bool.false_eq_true, ite_false, hRawEq, hNe24,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt64,
        show max (growByAndReplaceCap 22 req) 1 = growByAndReplaceCap 22 req by omega]
      exact ⟨Nat.le_trans hNewCapLeDbl hGuard.1,
        Nat.le_trans (mallocPhysCost_le_growByAndReplaceMaxPhysCost hNewCapGtReq hNewCapLeDbl) hGuard.2.1,
        Nat.le_trans (mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hNewCapGtReq) hGuard.2.2⟩
    · refine Entails.trans (sepConj_mono_left _ (by
        simp only [hCurSso, ite_true, hUltT, Bool.false_eq_true, ite_false, hRawEq, hNe24,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt64,
          show max (growByAndReplaceCap 22 req) 1 = growByAndReplaceCap 22 req by omega]
        exact Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜newData ≠ 0#64 ∧ newData.toNat % 16 = 0 ∧
          newData.toNat + growByAndReplaceCap 22 req ≤ USER_VA_LIMIT ∧
          newData.toNat + growByAndReplaceCap 22 req ≤ 2 ^ 64⌝ ∗
        (ptsToUninit newData (growByAndReplaceCap 22 req) ∗
         block newData (growByAndReplaceCap 22 req) ∗
         heap (physAvail - Pure.mallocPhysCost (growByAndReplaceCap 22 req))
              (slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap 22 req)) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
         ptsToU64 sPtr .full (word64OfBytesLE ssoBytes 0) ∗
         ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
         ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE ssoBytes 16) ∗
         ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)) ?_
      refine pure_sepConj_elim_left fun ⟨hNewNe, _, hNewVa, hNew64⟩ => ?_
      prog_steps_block
      have hLsb0 : word64OfBytesLE ssoBytes 0 &&& 1#64 = 0#64 :=
        (growBy_sso_word0_lsb hSsoLen hSlack).2
      have hOldSsoVa : (sPtr + 1#64).toNat + bs.length ≤ 2 ^ 64 := by
        have hVa64 : sPtr.toNat + 24 ≤ 2 ^ 64 := by
          unfold USER_VA_LIMIT at hSsoVa; omega
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hPhysLe : physAvail - growByAndReplaceMaxPhysCost req ≤
          physAvail - Pure.mallocPhysCost (growByAndReplaceCap 22 req) := by
        have := mallocPhysCost_le_growByAndReplaceMaxPhysCost hNewCapGtReq hNewCapLeDbl
        omega
      have hSlotsLe : slotsAvail - growByAndReplaceMaxSlotsCost req ≤
          slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap 22 req) := by
        have := mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hNewCapGtReq
        omega
      have hSsoSplit : (ptsToU64 sPtr .full (word64OfBytesLE ssoBytes 0) ∗
          ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
          ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) ⊢
          (ptsTo (sPtr + 1#64) .full bs ∗
           ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
        rw [← ptsTo_24_eq_three_u64 sPtr ssoBytes hSso24]
        exact Entails.trans (sso_bytes_split_entails sPtr bs slack hSsoLen hSlack) (by sep_perm)
      have hNewCapEq : (if
          ((if (9223372036854775795#64).ult
                (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                  22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) = true then
              18446744073709551608#64
            else
              ((if ((if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                      22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) <<< 1).ult
                    (deltaCap + oldCap) = true then
                  deltaCap + oldCap
                else
                  (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                    22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) <<< 1) &&&
                18446744073709551608#64) + 8#64) == 24#64) = true then
          26#64
        else
          if (9223372036854775795#64).ult
              (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) = true then
            18446744073709551608#64
          else
            ((if ((if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                    22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) <<< 1).ult
                  (deltaCap + oldCap) = true then
                deltaCap + oldCap
              else
                (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (word64OfBytesLE ssoBytes 0)) &&& 1#32 == 0#32) = true then
                  22#64 else (word64OfBytesLE ssoBytes 0 &&& 18446744073709551614#64) - 1#64) <<< 1) &&&
              18446744073709551608#64) + 8#64) =
          BitVec.ofNat 64 (growByAndReplaceCap 22 req) := by
        simp only [hCurSso, ite_true, hUltT, Bool.false_eq_true, ite_false, hRawEq, hNe24]
      have hOldDataEq : (if (word64OfBytesLE ssoBytes 0 &&& 1#64 != 0#64) = true then
          word64OfBytesLE ssoBytes 16 else sPtr + 1#64) = sPtr + 1#64 := by
        simp [hLsb0]
      simp only [hNewCapEq, hOldDataEq]
      refine Entails.trans (by
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 sPtr .full (word64OfBytesLE ssoBytes 0) ∗
           ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
           ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) ∗
          (ptsToUninit newData (growByAndReplaceCap 22 req) ∗
           ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
           block newData (growByAndReplaceCap 22 req) ∗
           heap (physAvail - Pure.mallocPhysCost (growByAndReplaceCap 22 req))
                (slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap 22 req)) ∗
           ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)) ?_
        refine Entails.trans (sepConj_mono_left _ hSsoSplit) (by sep_perm) : _ ⊢
        ptsTo (sPtr + 1#64) .full bs ∗
        ptsToUninit newData (growByAndReplaceCap 22 req) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
        (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
         block newData (growByAndReplaceCap 22 req) ∗
         heap (physAvail - Pure.mallocPhysCost (growByAndReplaceCap 22 req))
              (slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap 22 req)) ∗
         ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)) ?_
      refine growBy_prefix_wp hOldSz hCopyDel (by omega) hOldSsoVa hNew64 ?_
      prog_steps_block
      simp only [hLsb0, beq_self_eq_true, ite_true]
      refine Entails.trans ?_
        (growBy_block7_wp
          (w0 := word64OfBytesLE ssoBytes 0)
          (w1 := word64OfBytesLE ssoBytes 8)
          (w2 := word64OfBytesLE ssoBytes 16)
          hCopyDel (growByAndReplaceCap_even 22 req) hNewCapGe48
          hNewCapGtReq hNewCapLeDbl hNewLen hNewNe hNewVa hPhysLe hSlotsLe)
      have hRejoin : (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (sPtr + 1#64) .full bs ∗
          ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
          (ptsToU64 sPtr .full (word64OfBytesLE ssoBytes 0) ∗
           ptsToU64 (sPtr + 8#64) .full (word64OfBytesLE ssoBytes 8) ∗
           ptsToU64 (sPtr + 16#64) .full (word64OfBytesLE ssoBytes 16)) := by
        rw [← ptsTo_24_eq_three_u64 sPtr ssoBytes hSso24]
        exact sso_bytes_join_entails sPtr bs slack hSsoLen hSlack
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (sPtr + 1#64) .full bs ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hRejoin) (by sep_perm)
  · -- Case 2: Long string
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun oldCapAlloc => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun oldData => ?_
    unfold LibcxxStringLongAt
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜oldCapAlloc - 1 ≤ oldCap.toNat + deltaCap.toNat⌝ ∗
      ⌜oldCapAlloc % 2 = 0 ∧ 24 ≤ oldCapAlloc ∧ bs.length < oldCapAlloc ∧
        oldData ≠ 0#64 ∧ oldData.toNat + oldCapAlloc ≤ USER_VA_LIMIT⌝ ∗
      (ptsToU64 sPtr .full (BitVec.ofNat 64 oldCapAlloc ||| 1#64) ∗
       ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (sPtr + 16#64) .full oldData ∗
       ptsTo oldData .full (bs ++ [0#8]) ∗
       ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1)) ∗
       block oldData oldCapAlloc ∗
       heap physAvail slotsAvail)) ?_
    refine pure_sepConj_elim_left fun hCapLe => ?_
    refine pure_sepConj_elim_left fun ⟨hOldEven, hOldGe24, hBsLt, hOldNe, hOldVaLim⟩ => ?_
    have hOldCap64 : oldCapAlloc < 2 ^ 64 := by unfold USER_VA_LIMIT at hOldVaLim; omega
    let req := oldCap.toNat + deltaCap.toNat
    have hReqSmall : req < 2 ^ 35 := growBy_req_bound hGuard
    have hReqBv : (deltaCap + oldCap).toNat = req := by
      dsimp only [req]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    have ⟨hZextL, hMaskL, hSub1L, hAnd1L⟩ :=
      growBy_long_hdr_props hOldEven hOldGe24 hOldCap64
    have hCurGe22 : 22 ≤ oldCapAlloc - 1 := by omega
    have hCurLeReq : oldCapAlloc - 1 ≤ req := hCapLe
    have hCurToNat : (BitVec.ofNat 64 (oldCapAlloc - 1)).toNat = oldCapAlloc - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ⟨hUltT, hRawEq, hNe24⟩ := growBy_newCap_eq (curCap := oldCapAlloc - 1) (req := req)
      (curCapBv := BitVec.ofNat 64 (oldCapAlloc - 1)) (reqBv := deltaCap + oldCap)
      hCurGe22 hCurLeReq hReqSmall hCurToNat hReqBv
    have hNewCapGe48 : 48 ≤ growByAndReplaceCap (oldCapAlloc - 1) req :=
      growByAndReplaceCap_ge_48 hCurGe22
    have hNewCapGtReq : req < growByAndReplaceCap (oldCapAlloc - 1) req :=
      growByAndReplaceCap_gt_req (oldCapAlloc - 1) req
    have hNewCapLeDbl : growByAndReplaceCap (oldCapAlloc - 1) req ≤ Pure.alignAllocSize (2 * req) :=
      growByAndReplaceCap_le_double hCurLeReq
    have hNewCapLt64 : growByAndReplaceCap (oldCapAlloc - 1) req < 2 ^ 64 := by
      have := Nat.le_trans hNewCapLeDbl hGuard.1; unfold Mallocng.Pure.MAX_MALLOC_REQ at this; omega
    prog_inline
    intro ab _
    prog_alloca_split (ab 0) into [8, 8]
    prog_steps_block
    simp only [hNoOvf, Bool.false_eq_true, ite_false]
    prog_steps_block
    have hExtNew : (growByExt pl heap block physAvail slotsAvail).calls 0 1
        (newV4Spec heap block physAvail slotsAvail) := Or.inl ⟨rfl, rfl, rfl⟩
    prog_ext_call! hExtNew => newData
    · simp only [hZextL, Bool.false_eq_true, ite_false, hSub1L, hUltT, hRawEq, hNe24,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt64,
        show max (growByAndReplaceCap (oldCapAlloc - 1) req) 1 =
          growByAndReplaceCap (oldCapAlloc - 1) req by omega]
      exact ⟨Nat.le_trans hNewCapLeDbl hGuard.1,
        Nat.le_trans (mallocPhysCost_le_growByAndReplaceMaxPhysCost hNewCapGtReq hNewCapLeDbl) hGuard.2.1,
        Nat.le_trans (mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hNewCapGtReq) hGuard.2.2⟩
    · refine Entails.trans (sepConj_mono_left _ (by
        simp only [hZextL, Bool.false_eq_true, ite_false, hSub1L, hUltT, hRawEq, hNe24,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewCapLt64,
          show max (growByAndReplaceCap (oldCapAlloc - 1) req) 1 =
            growByAndReplaceCap (oldCapAlloc - 1) req by omega]
        exact Entails.refl _)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜newData ≠ 0#64 ∧ newData.toNat % 16 = 0 ∧
          newData.toNat + growByAndReplaceCap (oldCapAlloc - 1) req ≤ USER_VA_LIMIT ∧
          newData.toNat + growByAndReplaceCap (oldCapAlloc - 1) req ≤ 2 ^ 64⌝ ∗
        (ptsToUninit newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
         block newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
         heap (physAvail - Pure.mallocPhysCost (growByAndReplaceCap (oldCapAlloc - 1) req))
              (slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap (oldCapAlloc - 1) req)) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
         ptsToU64 sPtr .full (BitVec.ofNat 64 oldCapAlloc ||| 1#64) ∗
         ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (sPtr + 16#64) .full oldData ∗
         ptsTo oldData .full (bs ++ [0#8]) ∗
         ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1)) ∗
         block oldData oldCapAlloc ∗
         ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8)) ?_
      refine pure_sepConj_elim_left fun ⟨hNewNe, _, hNewVa, hNew64⟩ => ?_
      prog_steps_block
      have hOldDataVa : oldData.toNat + bs.length ≤ 2 ^ 64 := by
        unfold USER_VA_LIMIT at hOldVaLim; omega
      have hNewCapEqL : (if
          ((if (9223372036854775795#64).ult
                (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                  22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) = true then
              18446744073709551608#64
            else
              ((if ((if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                      22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) <<< 1).ult
                    (deltaCap + oldCap) = true then
                  deltaCap + oldCap
                else
                  (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                    22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) <<< 1) &&&
                18446744073709551608#64) + 8#64) == 24#64) = true then
          26#64
        else
          if (9223372036854775795#64).ult
              (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) = true then
            18446744073709551608#64
          else
            ((if ((if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                    22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) <<< 1).ult
                  (deltaCap + oldCap) = true then
                deltaCap + oldCap
              else
                (if (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 oldCapAlloc ||| 1#64)) &&& 1#32 == 0#32) = true then
                  22#64 else ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 18446744073709551614#64) - 1#64) <<< 1) &&&
              18446744073709551608#64) + 8#64) =
          BitVec.ofNat 64 (growByAndReplaceCap (oldCapAlloc - 1) req) := by
        simp only [hZextL, Bool.false_eq_true, ite_false, hSub1L, hUltT, hRawEq, hNe24]
      have hOldDataEqL : (if ((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 1#64 != 0#64) = true then
          oldData else sPtr + 1#64) = oldData := by
        simp [hAnd1L]
      simp only [hNewCapEqL, hOldDataEqL]
      simp only [hMaskL]
      have hOldBufSplit : ptsTo oldData .full (bs ++ [0#8]) =
          (ptsTo oldData .full bs ∗ ptsTo (oldData + BitVec.ofNat 64 bs.length) .full [0#8]) :=
        ptsTo_append (by simp; omega)
      refine Entails.trans (by rw [hOldBufSplit]; sep_perm : _ ⊢
        ptsTo oldData .full bs ∗
        ptsToUninit newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
        ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
        (ptsTo (oldData + BitVec.ofNat 64 bs.length) .full [0#8] ∗
         ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1)) ∗
         block oldData oldCapAlloc ∗
         ptsToU64 sPtr .full (BitVec.ofNat 64 oldCapAlloc ||| 1#64) ∗
         ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (sPtr + 16#64) .full oldData ∗
         block newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
         heap (physAvail - Pure.mallocPhysCost (growByAndReplaceCap (oldCapAlloc - 1) req))
              (slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap (oldCapAlloc - 1) req)) ∗
         ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)) ?_
      refine growBy_prefix_wp hOldSz hCopyDel (by omega) hOldDataVa hNew64 ?_
      prog_steps_block
      have hTbzL : (((BitVec.ofNat 64 oldCapAlloc ||| 1#64) &&& 1#64) == 0#64) = false := by
        rw [hAnd1L]; decide
      simp only [hTbzL, Bool.false_eq_true, ite_false]
      prog_steps_block
      let physAfter := physAvail - Pure.mallocPhysCost (growByAndReplaceCap (oldCapAlloc - 1) req)
      let slotsAfter := slotsAvail - Pure.mallocSlotsCost (growByAndReplaceCap (oldCapAlloc - 1) req)
      have hExtDel : (growByExt pl heap block physAvail slotsAvail).calls 2 3
          (deleteV4Spec heap block oldData oldCapAlloc physAfter slotsAfter) :=
        Or.inr (Or.inr ⟨rfl, rfl, oldData, oldCapAlloc, physAfter, slotsAfter, rfl⟩)
      have hOldReclaim :
          (ptsTo oldData .full bs ∗
           ptsTo (oldData + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1))) ⊢
            |==> ptsToUninit oldData oldCapAlloc := by
        rw [← sepConj_assoc, ← hOldBufSplit]
        have h1 : ptsTo oldData .full (bs ++ [0#8]) ⊢ |==> ptsToUninit oldData (bs.length + 1) :=
          stackFrame_ptsTo_to_uninit_len (by simp)
        have h2 : (ptsToUninit oldData (bs.length + 1) ∗
            ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1))) ⊢
            ptsToUninit oldData oldCapAlloc := by
          have hsum : bs.length + 1 + (oldCapAlloc - (bs.length + 1)) = oldCapAlloc := by omega
          have hm := AtomSep.IPM.ptsToUninit_merge (addr := oldData) (m := bs.length + 1)
            (n := oldCapAlloc - (bs.length + 1))
          rw [hsum] at hm
          exact hm
        refine Entails.trans (sepConj_mono_left _ h1) ?_
        exact Entails.trans (bupd_frame_r _ _) (bupd_mono h2)
      refine Entails.trans (Q := |==> (ptsToUninit oldData oldCapAlloc ∗
          block oldData oldCapAlloc ∗ heap physAfter slotsAfter ∗
          ptsToU64 sPtr .full (BitVec.ofNat 64 oldCapAlloc ||| 1#64) ∗
          ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sPtr + 16#64) .full oldData ∗
          ptsTo newData .full (bs.take nCopy.toNat) ∗
          ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
          ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
            (bs.drop (nCopy.toNat + nDel.toNat)) ∗
          ptsToUninit
            (newData + BitVec.ofNat 64
              (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
            (growByAndReplaceCap (oldCapAlloc - 1) req -
              (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
          block newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
          ptsToUninit (ab 0) 8 ∗
          ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)) ?_
        (Entails.trans (bupd_mono ?_)
          (instElimBupdWpOpsProgCall arm64V4Arch growByProg
            (growByExt pl heap block physAvail slotsAvail) growByCfg ab (fun o _ => onExit o)
            2 3 [2, 0] [] _ _).elim_bupd)
      · refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo oldData .full bs ∗
           ptsTo (oldData + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (oldData + BitVec.ofNat 64 (bs.length + 1)) (oldCapAlloc - (bs.length + 1))) ∗
          (block oldData oldCapAlloc ∗ heap physAfter slotsAfter ∗
           ptsToU64 sPtr .full (BitVec.ofNat 64 oldCapAlloc ||| 1#64) ∗
           ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (sPtr + 16#64) .full oldData ∗
           ptsTo newData .full (bs.take nCopy.toNat) ∗
           ptsToUninit (newData + BitVec.ofNat 64 nCopy.toNat) nAdd.toNat ∗
           ptsTo (newData + BitVec.ofNat 64 (nCopy.toNat + nAdd.toNat)) .full
             (bs.drop (nCopy.toNat + nDel.toNat)) ∗
           ptsToUninit
             (newData + BitVec.ofNat 64
               (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat))))
             (growByAndReplaceCap (oldCapAlloc - 1) req -
               (nCopy.toNat + nAdd.toNat + (bs.length - (nCopy.toNat + nDel.toNat)))) ∗
           block newData (growByAndReplaceCap (oldCapAlloc - 1) req) ∗
           ptsTo (ab 0 + 8#64) .full (leBytes64 nAdd) ∗
           ptsToUninit (ab 0) 8 ∗
           ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝)) ?_
        exact Entails.trans (sepConj_mono_left _ hOldReclaim) (bupd_frame_r _ _)
      · prog_ext_call! hExtDel => _
        prog_steps 2
        have hPhysLe : physAvail - growByAndReplaceMaxPhysCost req ≤
            physAfter + Pure.freePhysRefund oldCapAlloc := by
          have := mallocPhysCost_le_growByAndReplaceMaxPhysCost hNewCapGtReq hNewCapLeDbl
          dsimp only [physAfter]; omega
        have hSlotsLe : slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slotsAfter := by
          have := mallocSlotsCost_le_growByAndReplaceMaxSlotsCost hNewCapGtReq
          dsimp only [slotsAfter]; omega
        refine Entails.trans ?_
          (growBy_block7_wp
            (w0 := BitVec.ofNat 64 oldCapAlloc ||| 1#64)
            (w1 := BitVec.ofNat 64 bs.length)
            (w2 := oldData)
            hCopyDel (growByAndReplaceCap_even (oldCapAlloc - 1) req) hNewCapGe48
            hNewCapGtReq hNewCapLeDbl hNewLen hNewNe hNewVa hPhysLe hSlotsLe)
        sep_perm

/-! ## 5. Public Machine-Code Theorems (`string_grow_by_{fnSpecAt,abi_ok,sym_ok}`) -/

public section

/-- Placement-generic `FnSpecAt` for `std::__1::basic_string<char>::__grow_by`
    (`std_1_basic_string_grow_byAtom`, 73 insns), verified on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_grow_by_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_byAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_grow_byAtom pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_grow_byAtom.id)
      (stringGrowByCallSpec heap block bs physAvail slotsAvail newStack deleteStack) := by
  let ext := growByExt pl heap block physAvail slotsAvail
  let stackOf := growByStackOf newStack deleteStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    growByExtSound heap block physAvail slotsAvail newStack deleteStack hnew hmemmove hdel
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 7 0 0 0 false) (stackOf 3) .sysv stringGrowBy_l2 := by
    intro envCtx _ _ _ hEnvCalls
    let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => stackOf d.sym
    have hStackLe : ∀ d ∈ stringGrowBy_hints.callees,
        calleeStack d ≤ Nat.max newStack deleteStack := by
      intro d hd
      simp only [stringGrowBy_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _
    have hLo := stringGrowBy_lowerSoundWith onExit pl ctx envCtx
      (Nat.max newStack deleteStack) calleeStack hcode hven hStackLe
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringGrowBy_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
          simpa [ext, growByExt, growBySymAddr, LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
          simpa [ext, growByExt, growBySymAddr, LinkPlacement.resolveTarget] using hSpec
        · refine ⟨rfl, ?_⟩
          have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
          simpa [ext, growByExt, growBySymAddr, LinkPlacement.resolveTarget] using hSpec)
    have hEntryEq : pl.atomAddr std_1_basic_string_grow_byAtom.id = ext.symAddr 3 := rfl
    have hCcEq : stringGrowBy_cc = aapcs64CallConv 7 0 0 0 false := by decide
    have hSnEq : stringGrowBy_hints.frameSize + Nat.max newStack deleteStack = stackOf 3 := by
      simp [stringGrowBy_hints, stackOf, growByStackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (nArgs := 7) (nRets := 0)
    (sn := 112 + Nat.max newStack deleteStack)
    (fn := stringGrowBy_l2)
    (spec := stringGrowByCallSpec heap block bs physAvail slotsAvail newStack deleteStack)
    hExt growBy_cc0 rfl (by simp [stackOf, growByStackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stringGrowByCallSpec,
    CallSpec.ofAbiSpec, stringGrowBySpec]
  refine matchGprList_elim 7 args _
    (fun a => wpProgCall arm64V4Arch .erased growByProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 3 0 a
      (fun rets => matchGprList 7 a fun xs => matchGprList 0 rets fun _ =>
        let rb := CallSig.regsOfVals
          (CallSig.c 7 0 (112 + Nat.max newStack deleteStack) .sysv).argLocs (xs.map AbiVal.gpr)
        let req := rb.x1.toNat + rb.x2.toNat
        (∃ₛ newCap : Nat,
          ⌜req < newCap ∧ newCap ≤ Pure.alignAllocSize (2 * req)⌝ ∗
          LibcxxStringGrownAt block rb.x0
            (bs.take rb.x4.toNat) rb.x6.toNat (bs.drop (rb.x4.toNat + rb.x5.toNat)) newCap) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - growByAndReplaceMaxPhysCost req ≤ phys' ∧
            slotsAvail - growByAndReplaceMaxSlotsCost req ≤ slots'⌝ ∗
          heap phys' slots')))
    fun xs hxs => ?_
  rcases xs with _ | ⟨sPtr, _ | ⟨oldCap, _ | ⟨deltaCap, _ | ⟨oldSz, _ | ⟨nCopy, _ | ⟨nDel, _ | ⟨nAdd, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hxs
  dsimp only [matchGprList, CallSig.c, CallSig.regsOfVals, RegLoc.write, writeGpr8,
    AbiVal.as64, List.map]
  refine pure_sepConj_elim_left fun ⟨hOldSz, hCopyDel, hNewLen, hReqGe, hReqLt, hGuard⟩ => ?_
  exact string_grow_by_wp heap block bs physAvail slotsAvail
    sPtr oldCap deltaCap oldSz nCopy nDel nAdd
    hOldSz hCopyDel hNewLen hReqGe hReqLt hGuard

/-- Placement-generic `AbiCallOk` for `std::__1::basic_string<char>::__grow_by`
    (`std_1_basic_string_grow_byAtom`, 73 insns), derived directly from
    `string_grow_by_fnSpecAt`. -/
theorem string_grow_by_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_byAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_grow_byAtom pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_grow_byAtom.id) ctx
      (stringGrowBySpec heap block bs physAvail slotsAvail newStack deleteStack) :=
  abiCallOk_of_fnSpecAt_c (nArgs := 7) (nRets := 0) (sn := 112 + Nat.max newStack deleteStack)
    rfl (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (string_grow_by_fnSpecAt heap block bs physAvail slotsAvail newStack deleteStack
      hcode hven hnew hmemmove hdel)

/-- Registered `@[fn_spec]` contract for
    `std::__1::basic_string<char>::__grow_by(size_t, size_t, size_t, size_t, size_t, size_t)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm"]
theorem string_grow_by_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8))
    (physAvail slotsAvail newStack deleteStack : Nat)
    (hsym : pl.symAddr
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm" =
      pl.atomAddr std_1_basic_string_grow_byAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_grow_byAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_grow_byAtom pl)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack))
    (hmemmove : ∀ slice : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveUninitSpec .full slice))
    (hdel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    AbiCallOk onExit
      (pl.symAddr
        "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE9__grow_byEmmmmmm")
      ctx
      (stringGrowBySpec heap block bs physAvail slotsAvail newStack deleteStack) :=
  hsym ▸ string_grow_by_abi_ok heap block bs physAvail slotsAvail newStack deleteStack
    hcode hven hnew hmemmove hdel

end -- public section

end VerifiedLibraries.Libcxx
