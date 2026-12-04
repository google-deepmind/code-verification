/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `SessionRecord::serialize` Pure Cost/Length Helpers & `prev` Loops (`Protocol.SessionEncode5a`, `P060`)

Proves the pure length/cost models (`prevBodySum`, `encodeRecordStructure_length`,
`SessionRecordSerializeBounded`, `sessionRecordSerializePhysCost`,
`sessionRecordSerializeSlotsCost`) and the three `previous_sessions` (`Vec<Vec<u8>>`) loop stages
(`+0x0d0..+0x104` encoded-len loop, `+0x1d8..+0x244` delimited-bytes encode loop, and
`+0x2dc..+0x32c` cloned-`Vec<Vec<u8>>` drop loop) of `P060` `SessionRecord::serialize` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode5a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists sepExists_intro sepExists_sepConj_left
  sepConj_mono_left pure_sepConj_intro_left bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  vecVecU8ClonePhysCost vecVecU8CloneSlotsCost
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds nestedMsgFieldLen
  bv_ofNat_add hw_varint_raw ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (sessionStructureEncodedLen)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step memcpy_in_rt
  SessionStructureCloneBounded sessionStructureClonePhysCost sessionStructureCloneSlotsCost
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodeSessionStructure encodePrevSessions encodeRecordStructure
  cap_sub_len_not_lt encodeVarint_length encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode2 (
  encodeSessionStructure_length
  VecCapFacts vecU8CapOwn_drop_pure vecU8CapOwn_close_byte
  vecU8CapOwn_drop_copy vecU8CapOwn_close_slice
  memcpy_cap_pure VecDataRest vecDataRest_of_pos rustVecU8Own_eq_dataRest
  cap_eq_absurd
)
open LibsignalBinary.Generated.Protocol (
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom
)

abbrev sessionRecordSerializeAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom

@[expose] def sessionRecordSerializeSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serialize"

/-! ## 1. Pure Length, Boundedness, & Allocation-Budget Definitions for `P060` -/

/-- Sum of `v.length + varintLen (BitVec.ofNat 64 v.length)` across `previous_sessions`
(computed in `x12` by `+0x0d0..+0x100`, before `+0x104` adds `prev.length` tag bytes). -/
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

/-- Minimum stack headroom (`1456 + max mallocStackNeed freeStackNeed`) required by `P060`. -/
@[expose] def sessionRecordSerializeStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) : Nat :=
  1456 + Nat.max m.mallocStackNeed m.freeStackNeed

/-! ## 2. Arithmetic & Deallocation Helpers -/

theorem ult_ofNat64_false_of_le {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = false := by
  rw [decide_eq_false_iff_not, BitVec.lt_def,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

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

theorem pos_ofNat64_ne_zero {k : Nat} (hlt : k + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
  rw [bne_iff_ne]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  simp at ht

theorem pos_ofNat64_beq_zero_false {k : Nat} (hlt : k + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  simp at ht

theorem mul24_shift_eq {n : Nat} (hn : 24 * n < 2 ^ 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3
     else
      ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 61 - 1)) <<< 3) =
    BitVec.ofNat 64 (24 * n) := by
  change ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * n)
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

theorem mul24_pos_beq_zero_false {k : Nat} (hlt : 24 * (k + 1) < 2 ^ 64) :
    (BitVec.ofNat 64 (24 * (k + 1)) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  simp at ht

@[expose] def freeNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

theorem freeNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem freeNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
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

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2))
      (bupd_frame_r _ R))) hk

theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm <|
    SessionClone0.reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
  refine SessionClone0.reaches_merge_uninit bufPtr bs.length (cap - bs.length)
    (by omega) (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]

/-! ## 3. Loop 1: `prev` Encoded-Length Loop (`+0x0d0..+0x104`) -/

theorem sr_prev_len_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (spF : BitVec 64) (rb0 : MachineRegs) (stRem : Nat)
    (x8v x19v x22v x23v x25v : BitVec 64) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (elemPtr : BitVec 64) (acc : Nat)
      (_hsum : acc + prevBodySum (v :: vs) < 2 ^ 64)
      (_hlen : (v :: vs).length < 2 ^ 64)
      (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rb.sp = spF → rb.x29 = spF + 0x2c0#64 →
      rb.x8 = x8v → rb.x19 = x19v → rb.x22 = x22v →
      rb.x23 = x23v → rb.x24 = spF → rb.x25 = x25v →
      rb.x9 = elemPtr + 16#64 →
      rb.x10 = BitVec.ofNat 64 (v :: vs).length →
      rb.x11 = BitVec.ofNat 64 acc →
      SimdCsEq rb0 rb →
      (∀ rbEnd : MachineRegs,
        rbEnd.sp = spF → rbEnd.x29 = spF + 0x2c0#64 →
        rbEnd.x8 = x8v → rbEnd.x19 = x19v → rbEnd.x22 = x22v →
        rbEnd.x23 = x23v → rbEnd.x24 = spF → rbEnd.x25 = x25v →
        rbEnd.x12 = BitVec.ofNat 64 (acc + prevBodySum (v :: vs)) →
        SimdCsEq rb0 rbEnd →
        Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x104#64)
          (ctx ∗ regsOwn rbEnd ∗ StackBelow spF stRem ∗
           RustVecU8SliceOwn block elemPtr dq (v :: vs) ∗ Frame) finalPost) →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x0d0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
         RustVecU8SliceOwn block elemPtr dq (v :: vs) ∗ Frame) finalPost
  | [], v, elemPtr, acc, hsum, _hlen, rb, Frame, finalPost,
      hsp, h29, h8, h19, h22, h23, h24, h25, h9, h10, h11, hsimd, hk => by
    dsimp only [RustVecU8SliceOwn, prevBodySum] at hsum hk ⊢
    simp only [List.length_singleton] at h10
    open_vec_ro block, elemPtr, dq, v as ⟨fCap, fBuf, _h24b, _hfLe, hf63, _hne, _hfBnd, hrepV⟩
    have hv_vb := varintLen_bounds (BitVec.ofNat 64 v.length)
    have hnew_lt : acc + (v.length + varintLen (BitVec.ofNat 64 v.length)) < 2 ^ 64 := by omega
    have hrb : rb =
        { rb with
          sp := spF, x29 := spF + 0x2c0#64, x8 := x8v, x19 := x19v, x22 := x22v,
          x23 := x23v, x24 := spF, x25 := x25v,
          x9 := elemPtr + 16#64, x10 := 1#64, x11 := BitVec.ofNat 64 acc } := by
      cases rb; dsimp only at *; rw [hsp, h29, h8, h19, h22, h23, h24, h25, h9, h10, h11]
    rw [hrb]; sym_steps
    rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]
    sym_branch hlo
    · exfalso
      have hf := ult_ofNat64_false_of_le
        (a := (v.length + acc) + varintLen (BitVec.ofNat 64 v.length)) (b := acc)
        (by omega) (by omega)
      simp only [hlo] at hf; cases hf
    · sym_steps to 0x104; sym_bind_regs rbEnd
      have hx12 : BitVec.ofNat 64 ((v.length + acc) + varintLen (BitVec.ofNat 64 v.length)) =
          BitVec.ofNat 64 (acc + ((v.length + varintLen (BitVec.ofNat 64 v.length)) + 0)) := by
        congr 1; omega
      refine Reaches.mono_pre (by sep_rw [hrepV]; sep_frame)
        (hk rbEnd rfl rfl rfl rfl rfl rfl rfl rfl hx12 (simdCsEq_upd hsimd rfl))
  | v1 :: vsRest, v, elemPtr, acc, hsum, hlen, rb, Frame, finalPost,
      hsp, h29, h8, h19, h22, h23, h24, h25, h9, h10, h11, hsimd, hk => by
    rw [show prevBodySum (v :: v1 :: vsRest) =
        (v.length + varintLen (BitVec.ofNat 64 v.length)) + prevBodySum (v1 :: vsRest) from rfl]
      at hsum hk
    rw [show RustVecU8SliceOwn block elemPtr dq (v :: v1 :: vsRest) =
        RustVecU8Own block elemPtr dq v ∗
        RustVecU8SliceOwn block (elemPtr + 24#64) dq (v1 :: vsRest) from rfl] at hk ⊢
    open_vec_ro block, elemPtr, dq, v as ⟨fCap, fBuf, _h24b, _hfLe, hf63, _hne, _hfBnd, hrepV⟩
    have hv_vb := varintLen_bounds (BitVec.ofNat 64 v.length)
    let acc' := acc + (v.length + varintLen (BitVec.ofNat 64 v.length))
    have hacc'_lt : acc' < 2 ^ 64 := by dsimp only [acc']; omega
    have hrb : rb =
        { rb with
          sp := spF, x29 := spF + 0x2c0#64, x8 := x8v, x19 := x19v, x22 := x22v,
          x23 := x23v, x24 := spF, x25 := x25v,
          x9 := elemPtr + 16#64, x10 := BitVec.ofNat 64 (v :: v1 :: vsRest).length,
          x11 := BitVec.ofNat 64 acc } := by
      cases rb; dsimp only at *; rw [hsp, h29, h8, h19, h22, h23, h24, h25, h9, h10, h11]
    rw [hrb]; sym_steps
    rw [hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega)]
    sym_branch hlo
    · exfalso
      have hf := ult_ofNat64_false_of_le
        (a := (v.length + acc) + varintLen (BitVec.ofNat 64 v.length)) (b := acc)
        (by omega) (by omega)
      simp only [hlo] at hf; cases hf
    · have hsub : BitVec.ofNat 64 (vsRest.length + 1 + 1) - 1#64 =
          BitVec.ofNat 64 (v1 :: vsRest).length :=
        sub_one_ofNat64 (k := (v1 :: vsRest).length) (by simpa [List.length_cons] using hlen)
      sym_steps; rw [hsub]
      sym_branch hne
      · sym_bind_regs rbNext
        have hx9' : rbNext.x9 = (elemPtr + 24#64) + 16#64 := by dsimp only [rbNext]; bv_omega
        have hx11' : rbNext.x11 = BitVec.ofNat 64 acc' := by
          dsimp only [rbNext, acc']; congr 1; omega
        sep_rw [hrepV]
        refine Reaches.mono_pre (by sep_frame) <|
          sr_prev_len_loop block dq hcode spF rb0 stRem x8v x19v x22v x23v x25v
            vsRest v1 (elemPtr + 24#64) acc'
            (by dsimp only [acc']; omega)
            (by simp only [List.length_cons] at hlen ⊢; omega)
            rbNext (RustVecU8Own block elemPtr dq v ∗ Frame) finalPost
            rfl rfl rfl rfl rfl rfl rfl rfl hx9' rfl hx11' (simdCsEq_upd hsimd rfl)
            fun rbEnd hspE h29E h8E h19E h22E h23E h24E h25E h12E hsimdE => ?_
        have h12_tot : rbEnd.x12 =
            BitVec.ofNat 64 (acc + ((v.length + varintLen (BitVec.ofNat 64 v.length)) +
              prevBodySum (v1 :: vsRest))) := by
          rw [h12E]; dsimp only [acc']; congr 1; omega
        exact Reaches.mono_pre (by sep_frame)
          (hk rbEnd hspE h29E h8E h19E h22E h23E h24E h25E h12_tot hsimdE)
      · exfalso
        rw [bne_eq_false_iff_eq] at hne
        have ht := congrArg BitVec.toNat hne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlen; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
        omega

/-! ## 4. Loop 2: `prev` Varint + `memcpy` Encode Loop (`+0x200..+0x2b4`) -/

set_option maxHeartbeats 350000 in
theorem sr_prev_encode_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionRecordSerializeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hext : ProtocolProstPrimitives onExit pl ctx m)
    (spF outBuf : BitVec 64) (cap stRem : Nat) (rb0 : MachineRegs)
    (x19v x23v : BitVec 64)
    (hv : VecCapFacts (spF + 0x170#64) outBuf cap)
    (hsp_al : spF.toNat % 16 = 0) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (elemPtr : BitVec 64) (curBs : List (BitVec 8))
      (_h24 : 24 * (v :: vs).length < 2 ^ 64)
      (_hfit : curBs.length + (encodePrevSessions (v :: vs)).length ≤ cap)
      (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp),
      rb.sp = spF → rb.x29 = spF + 0x2c0#64 →
      rb.x19 = x19v → rb.x23 = x23v → rb.x24 = spF →
      rb.x20 = BitVec.ofNat 64 curBs.length →
      rb.x25 = BitVec.ofNat 64 (24 * (v :: vs).length) →
      rb.x26 = elemPtr + 16#64 →
      rb.x27.truncate 32 = 0x12#32 →
      SimdCsEq rb0 rb →
      (∀ rbEnd : MachineRegs,
        rbEnd.sp = spF → rbEnd.x29 = spF + 0x2c0#64 →
        rbEnd.x19 = x19v → rbEnd.x23 = x23v → rbEnd.x24 = spF →
        SimdCsEq rb0 rbEnd →
        Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x2b4#64)
          (ctx ∗ regsOwn rbEnd ∗ StackBelow spF stRem ∗
           RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗
           VecU8CapOwn (spF + 0x170#64) outBuf cap (curBs ++ encodePrevSessions (v :: vs)) ∗
           Frame) finalPost) →
      (128 ≤ stRem) →
      Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x200#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stRem ∗
         RustVecU8SliceOwn m.Block elemPtr .full (v :: vs) ∗
         VecU8CapOwn (spF + 0x170#64) outBuf cap curBs ∗
         Frame) finalPost
  | vs, v, elemPtr, curBs, h24_lt, hfit, rb, Frame, finalPost,
      hsp, h29, h19, h23, h24, h20, h25, h26, h27, hsimd, hk, hst128 => by
    have hv_vi := hpl.no_veneers sessionRecordSerializeAtom.id 0x228
    have hv_mc := hpl.no_veneers sessionRecordSerializeAtom.id 0x1e8
    have hc63 := hv.2.2.1
    have hc64 : cap < 2 ^ 64 := by omega
    have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
    dsimp only [RustVecU8SliceOwn]
    open_vec_ro m.Block, elemPtr, .full, v as ⟨fCap, fBuf, _h24b, hfLe, hf63, _hne, hfBnd, hrepV⟩
    have hfit_v : curBs.length + (encodeDelimited 0x12#8 v).length ≤ cap := by
      dsimp only [encodePrevSessions] at hfit
      rw [List.length_append] at hfit; omega
    have hfit_1 : curBs.length + 1 ≤ cap := by
      rw [encodeDelimited_length] at hfit_v
      dsimp only [nestedMsgFieldLen] at hfit_v; omega
    have hfit_vl : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 v.length)).length ≤ cap := by
      rw [encodeDelimited_length] at hfit_v
      dsimp only [nestedMsgFieldLen] at hfit_v
      rw [encodeVarint_length]; omega
    let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 v.length)
    have hmid_len : midBs.length + v.length ≤ cap := by
      rw [encodeDelimited_length] at hfit_v
      dsimp only [nestedMsgFieldLen] at hfit_v
      simp only [midBs, List.length_append, List.length_singleton, encodeVarint_length]; omega
    let nextBs := curBs ++ encodeDelimited 0x12#8 v
    suffices hk1f4 : ∀ rbStep : MachineRegs,
        rbStep.sp = spF → rbStep.x29 = spF + 0x2c0#64 →
        rbStep.x19 = x19v → rbStep.x23 = x23v → rbStep.x24 = spF →
        rbStep.x20 = BitVec.ofNat 64 nextBs.length →
        rbStep.x25 = BitVec.ofNat 64 (24 * (v :: vs).length) →
        rbStep.x26 = elemPtr + 16#64 →
        rbStep.x27.truncate 32 = 0x12#32 →
        SimdCsEq rb0 rbStep →
        Reaches onExit (pl.atomAddr sessionRecordSerializeAtom.id + 0x1f4#64)
          (ctx ∗ regsOwn rbStep ∗ StackBelow spF stRem ∗
           RustVecU8Own m.Block elemPtr .full v ∗
           RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full vs ∗
           VecU8CapOwn (spF + 0x170#64) outBuf cap nextBs ∗
           Frame) finalPost by
      have hrb : rb =
          { rb with
            sp := spF, x29 := spF + 0x2c0#64,
            x19 := x19v, x23 := x23v, x24 := spF,
            x20 := BitVec.ofNat 64 curBs.length,
            x25 := BitVec.ofNat 64 (24 * (v :: vs).length),
            x26 := elemPtr + 16#64 } := by
        cases rb; dsimp only at *; rw [hsp, h29, h19, h23, h24, h20, h25, h26]
      rw [hrb]
      have hldp_addr : (elemPtr + 16#64) + BitVec.signExtend 64 (-8#9) = elemPtr + 8#64 := by
        rw [show BitVec.signExtend 64 (-8#9) = -8#64 from rfl]; bv_omega
      sep_rw [vecU8CapOwn_drop_pure curBs hfit_1]
      sym_steps; sym_branch hcap0
      · exact False.elim (cap_eq_absurd hfit_1 hc64 hcap0)
      · sym_steps
        have hw27_8 : rb.x27.truncate 8 = 0x12#8 := by
          have := congrArg (fun w : BitVec 32 => w.truncate 8) h27
          simpa using this
        rw [hw27_8]
        sep_rw [vecU8CapOwn_close_byte curBs 0x12#8 hv hfit_1]
        sym_call (hext.encode_varint_cap_ok
          (BitVec.ofNat 64 v.length) (spF + 0x170#64) outBuf cap (curBs ++ [0x12#8]))
        have hcs1 := ‹CalleeSavedPreserved _ _›
        have hsimd1 := simdCsEq_step hsimd hcs1
        sep_rw [vecU8CapOwn_drop_copy midBs hmid_len]
        sym_steps; sym_branch hhi
        · exfalso; exact cap_sub_len_not_lt hmid_len hc64 (by simpa using hhi)
        · sym_branch hvnz
          · have hnz : v.length ≠ 0 := fun hz => by simp [hz] at hvnz
            have hpos : 1 ≤ v.length := by omega
            rw [vecDataRest_of_pos m.Block fBuf .full fCap v hpos hfLe]
            sym_steps
            obtain ⟨_, _, _⟩ := memcpy_cap_pure hpos hmid_len hfLe hf63 hfBnd hv
            sym_call (memcpy_in_rt .full v hpl hrt)
            have hcs2 := ‹CalleeSavedPreserved _ _›
            have hsimd2 := simdCsEq_step hsimd1 hcs2
            sym_steps to 0x1f4
            sep_rw [vecU8CapOwn_close_slice midBs v hv hmid_len]
            sep_rw [Entails.of_eq (vecDataRest_of_pos m.Block fBuf .full fCap v hpos hfLe).symm]
            sep_rw [hrepV]
            have hnext_eq : midBs ++ v = nextBs := by
              simp [midBs, nextBs, encodeDelimited, List.append_assoc]
            sym_bind_regs rbStep
            have hx20_eq : rbStep.x20 = BitVec.ofNat 64 nextBs.length := by
              dsimp only [rbStep]
              rw [bv_ofNat_add (by
                dsimp only [midBs] at hmid_len ⊢
                simp only [List.length_append, List.length_singleton] at hmid_len ⊢; omega)]
              congr 1; simp [midBs, nextBs, encodeDelimited]; omega
            have hx27_eq : rbStep.x27.truncate 32 = 0x12#32 := by
              dsimp only [rbStep]; exact h27
            refine Reaches.mono_pre (by rw [hnext_eq]; sep_frame)
              (hk1f4 rbStep rfl rfl rfl rfl rfl hx20_eq rfl rfl hx27_eq (simdCsEq_upd hsimd2 rfl))
          · have hz : v.length = 0 := by
              by_contra hne
              exact Bool.eq_false_iff.mp hvnz
                ((CodecsEncodedLen1.ofNat64_ne_zero_iff (by omega)).mpr hne)
            have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hz
            have hmid_next : midBs = nextBs := by
              simp [midBs, nextBs, encodeDelimited, hv_nil, List.append_assoc]
            sym_steps to 0x1f4
            have hclose0 :
                (ptsToU64 (spF + 368#64) .full (BitVec.ofNat 64 cap) ∗
                 ptsToU64 ((spF + 368#64) + 8#64) .full outBuf ∗
                 ptsToU64 ((spF + 368#64) + 16#64) .full (BitVec.ofNat 64 midBs.length) ∗
                 ptsTo outBuf .full midBs ∗
                 ptsToUninit (outBuf + BitVec.ofNat 64 midBs.length) v.length ∗
                 ptsToUninit (outBuf + BitVec.ofNat 64 (midBs.length + v.length))
                   (cap - (midBs.length + v.length))) ⊢
                VecU8CapOwn (spF + 368#64) outBuf cap midBs := by
              rw [hz, ptsToUninit_zero, Nat.add_zero]
              dsimp only [VecU8CapOwn]
              exact pure_sepConj_intro_left
                ⟨hv.1, by omega, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩ (by sep_perm)
            sep_rw [hclose0]
            sep_rw [hrepV]
            sym_bind_regs rbStep
            have hx20_eq : rbStep.x20 = BitVec.ofNat 64 nextBs.length := by
              dsimp only [rbStep]; congr 1; simp [midBs, nextBs, encodeDelimited, hv_nil]
            refine Reaches.mono_pre (by rw [hmid_next]; sep_frame)
              (hk1f4 rbStep rfl rfl rfl rfl rfl hx20_eq rfl rfl h27 (simdCsEq_upd hsimd1 rfl))
    intro rbStep hspS h29S h19S h23S h24S h20S h25S h26S h27S hsimdS
    have hrbS : rbStep =
        { rbStep with
          sp := spF, x29 := spF + 0x2c0#64,
          x19 := x19v, x23 := x23v, x24 := spF,
          x20 := BitVec.ofNat 64 nextBs.length,
          x25 := BitVec.ofNat 64 (24 * (v :: vs).length),
          x26 := elemPtr + 16#64 } := by
      cases rbStep; dsimp only at *; rw [hspS, h29S, h19S, h23S, h24S, h20S, h25S, h26S]
    rw [hrbS]
    cases vs with
    | nil =>
      simp only [List.length_singleton, Nat.mul_one] at h24_lt ⊢
      sym_steps to 0x2b4; sym_bind_regs rbEnd
      have hout : nextBs = curBs ++ encodePrevSessions [v] := by
        simp [nextBs, encodePrevSessions]
      exact Reaches.mono_pre
        (by rw [hout]; dsimp only [RustVecU8SliceOwn]; sep_frame)
        (hk rbEnd rfl rfl rfl rfl rfl (simdCsEq_upd hsimdS rfl))
    | cons v1 vsRest =>
      have hsub : BitVec.ofNat 64 (24 * (vsRest.length + 1 + 1)) - 24#64 =
          BitVec.ofNat 64 (24 * (v1 :: vsRest).length) :=
        sub24_mul_succ (k := (v1 :: vsRest).length) (by simpa [List.length_cons] using h24_lt)
      sym_steps; rw [hsub]
      sym_branch hbeq0
      · exfalso
        rw [beq_iff_eq] at hbeq0
        have ht := congrArg BitVec.toNat hbeq0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at h24_lt; omega),
            show (24#64 : BitVec 64).toNat = 24 from rfl] at ht
        omega
      · sym_bind_regs rbNext
        have hx26' : rbNext.x26 = (elemPtr + 24#64) + 16#64 := by dsimp only [rbNext]; bv_omega
        have hfit' : nextBs.length + (encodePrevSessions (v1 :: vsRest)).length ≤ cap := by
          dsimp only [nextBs]
          rw [show encodePrevSessions (v :: v1 :: vsRest) =
              encodeDelimited 0x12#8 v ++ encodePrevSessions (v1 :: vsRest) from rfl,
              List.length_append] at hfit
          rw [List.length_append]; omega
        refine Reaches.mono_pre (by dsimp only [nextBs]; sep_frame) <|
          sr_prev_encode_loop m hpl hcode hrt hext spF outBuf cap stRem rb0 x19v x23v hv hsp_al
            vsRest v1 (elemPtr + 24#64) nextBs
            (by simp only [List.length_cons] at h24_lt ⊢; omega) hfit'
            rbNext (RustVecU8Own m.Block elemPtr .full v ∗ Frame) finalPost
            rfl rfl rfl rfl rfl rfl rfl hx26' h27S (simdCsEq_upd hsimdS rfl)
            (fun rbEnd hspE h29E h19E h23E h24E hsimdE => ?_) hst128
        have hout : nextBs ++ encodePrevSessions (v1 :: vsRest) =
            curBs ++ encodePrevSessions (v :: v1 :: vsRest) := by
          simp [nextBs, encodePrevSessions, List.append_assoc]
        rw [show RustVecU8SliceOwn m.Block elemPtr .full (v :: v1 :: vsRest) =
            RustVecU8Own m.Block elemPtr .full v ∗
            RustVecU8SliceOwn m.Block (elemPtr + 24#64) .full (v1 :: vsRest) from rfl] at hk
        exact Reaches.mono_pre (by rw [hout]; sep_frame)
          (hk rbEnd hspE h29E h19E h23E h24E hsimdE)

end LibsignalBinary.Proofs.Protocol.SessionEncode5a
