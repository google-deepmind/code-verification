/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionEncode2
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SessionRecord::serialize` Pure Cost/Length Helpers (`Protocol.SessionEncode5a`, `P060`)

Defines the pure length/cost models (`prevBodySum`, `encodeRecordStructure_length`,
`SessionRecordSerializeBounded`, `sessionRecordSerializePhysCost`,
`sessionRecordSerializeSlotsCost`, `sessionRecordSerializeStackNeed`), arithmetic lemmas, and
no-refund deallocation helper for `P060` `SessionRecord::serialize` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails AbiSpec AbiCallOk
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen nestedMsgFieldLen)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SessionStructureCloneBounded sessionStructureClonePhysCost sessionStructureCloneSlotsCost
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodePrevSessions encodeRecordStructure encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (encodeSessionStructure_length)
open LibsignalBinary.Generated.Protocol (
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom
)

abbrev sessionRecordSerializeAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom

@[expose] def sessionRecordSerializeSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serialize"

/-! ## 1. Pure Length, Boundedness, & Allocation-Budget Definitions for `P060` -/

/-- Sum of `v.length + varintLen (BitVec.ofNat 64 v.length)` across `previous_sessions`
(computed by the encoded-len loop before adding `prev.length` tag bytes). -/
@[expose] def prevBodySum : List (List (BitVec 8)) → Nat
  | [] => 0
  | v :: vs => (v.length + varintLen (BitVec.ofNat 64 v.length)) + prevBodySum vs

@[simp] theorem encodePrevSessions_length :
    ∀ prev : List (List (BitVec 8)),
      (encodePrevSessions prev).length = prevBodySum prev + prev.length
  | [] => rfl
  | v :: vs => by
    simp only [encodePrevSessions, List.length_append, encodeDelimited_length,
      nestedMsgFieldLen, prevBodySum, List.length_cons, encodePrevSessions_length vs]
    omega

/-- Encoded length of `current_session` field (`tag 1`, `0x0a`). -/
@[expose] def currSessionFieldLen : Option ProtoSessionData → Nat
  | none => 0
  | some sd => nestedMsgFieldLen (sessionStructureEncodedLen sd)

@[simp] theorem encodeRecordStructure_length (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) :
    (encodeRecordStructure prev curr).length =
      (prevBodySum prev + prev.length) + currSessionFieldLen curr := by
  cases curr with
  | none =>
    dsimp only [encodeRecordStructure, currSessionFieldLen]
    rw [List.nil_append, encodePrevSessions_length]; omega
  | some sd =>
    dsimp only [encodeRecordStructure, currSessionFieldLen, nestedMsgFieldLen]
    rw [List.length_append, encodeDelimited_length, encodeSessionStructure_length,
        encodePrevSessions_length]
    dsimp only [nestedMsgFieldLen]
    omega

/-- Non-OOM / layout-validity precondition for `P060` `SessionRecord::serialize`. -/
@[expose] def SessionRecordSerializeBounded (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Prop :=
  24 * prev.length ≤ MAX_MALLOC_REQ ∧
  (∀ v ∈ prev, v.length ≤ MAX_MALLOC_REQ) ∧
  (∀ sd, curr = some sd → SessionStructureCloneBounded sd) ∧
  (encodeRecordStructure prev curr).length ≤ MAX_MALLOC_REQ

/-- Clone physical cost of `curr : Option ProtoSessionData`. -/
@[expose] def optSessionClonePhysCost : Option ProtoSessionData → Nat
  | none => 0
  | some sd => sessionStructureClonePhysCost sd

/-- Clone slot cost of `curr : Option ProtoSessionData`. -/
@[expose] def optSessionCloneSlotsCost : Option ProtoSessionData → Nat
  | none => 0
  | some sd => sessionStructureCloneSlotsCost sd

/-- Output `Vec<u8>` allocation physical cost (`0` when `totalLen = 0`). -/
@[expose] def outVecPhysCost (totalLen : Nat) : Nat :=
  if totalLen = 0 then 0 else mallocPhysCost totalLen

/-- Output `Vec<u8>` allocation slot cost (`0` when `totalLen = 0`). -/
@[expose] def outVecSlotsCost (totalLen : Nat) : Nat :=
  if totalLen = 0 then 0 else mallocSlotsCost totalLen

/-- Total physical-memory budget required by `P060` `SessionRecord::serialize`. -/
@[expose] def sessionRecordSerializePhysCost (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Nat :=
  optSessionClonePhysCost curr +
  vecVecU8ClonePhysCost prev +
  outVecPhysCost (encodeRecordStructure prev curr).length

/-- Total `vaSlots` budget required by `P060` `SessionRecord::serialize`. -/
@[expose] def sessionRecordSerializeSlotsCost (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Nat :=
  optSessionCloneSlotsCost curr +
  vecVecU8CloneSlotsCost prev +
  outVecSlotsCost (encodeRecordStructure prev curr).length

/-- Minimum stack headroom (`(1248 + chainStack) + max mallocStackNeed freeStackNeed`) required by `P060`. -/
@[expose] def sessionRecordSerializeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (chainStack : Nat := 208) : Nat :=
  (1248 + chainStack) + Nat.max m.mallocStackNeed m.freeStackNeed

/-! ## 2. Arithmetic & Deallocation Helpers -/

theorem sub_one_ofNat64 {k : Nat} (hlt : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (k + 1)).toNat = k + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : 1#64 ≤ BitVec.ofNat 64 (k + 1) := by
    rw [BitVec.le_def, h1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  rw [BitVec.toNat_sub_of_le hle, h1, show (1#64 : BitVec 64).toNat = 1 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul24_shift_eq {n : Nat} (hn : 24 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 =
    BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, h0, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by
    rw [BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

theorem sub24_mul_succ {k : Nat} (hlt : 24 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (24 * (k + 1)) - 24#64 = BitVec.ofNat 64 (24 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 (24 * (k + 1))).toNat = 24 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : 24#64 ≤ BitVec.ofNat 64 (24 * (k + 1)) := by
    rw [BitVec.le_def, h1, show (24#64 : BitVec 64).toNat = 24 from rfl]; omega
  rw [BitVec.toNat_sub_of_le hle, h1, show (24#64 : BitVec 64).toNat = 24 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

@[expose] def freeNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
      |==> ptsToUninit p 24 := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full)
      (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
    rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
    exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h
    exact h.symm
  rw [h16, h24]
  exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸
    ptsTo_uninit_of_full p _

end LibsignalBinary.Proofs.Protocol.SessionEncode5a
