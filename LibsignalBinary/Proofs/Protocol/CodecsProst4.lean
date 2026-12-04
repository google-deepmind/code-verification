/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3

/-!
# `prost::encoding::int32::merge` & `uint64::merge` Contracts (`Protocol.CodecsProst4`)

Proves `0-sorry` `AbiCallOk` contracts `prost_int32_merge_atom_ok` (`P050`, `prostInt32MergeSpec`)
and `prost_uint64_merge_atom_ok` (`P051`, `prostUint64MergeSpec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepExists sepExists_sepConj_left sepConj_assoc
  ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr SliceRefOwn DecodeVarintSlowPost
  decodeVarintSlowCallSpec invalidVarintKindWord
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostInt32MergeAtom prostUint64MergeAtom
  ProstBufCursorOwn ProstDecodeErr0Own mergeVarintField
  prostInt32MergeSpec prostUint64MergeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  cursor_advance_bound ptsToU64_pair_eq slice16_to_uninit
  reaches_pull_pure_4 reaches_to_frame
  reaches_materialize_uninit_from_2nd reaches_replace_from_2nd
  reaches_forget_ptsTo_from_2nd reaches_bupd_from_2nd
  decodeVarintAux_suffix varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31
  signExtend64_of_bit7_false decAux decAux_false
  ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)

/-- Standalone `decode_varint_slow` external contract (`rfl`-identical to
`ProtocolExtSpqr.decode_varint_slow_ok` without quantifying over `spqrInitB2A`). -/
@[expose] def DecodeVarintSlowOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))

theorem decodeVarintSlowOk_of_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    DecodeVarintSlowOk onExit pl ctx m :=
  hspqr.decode_varint_slow_ok

/-! ## 1. Shared Pure & Spatial Framing Helpers -/

private theorem wmask_ff_trunc64 (x : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64) =
      (x.truncate 8).zeroExtend 32 := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.1 = decide (k.1 < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmi := hm ⟨i, hi⟩
  have h64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, h64, decide_true, Bool.true_and]
  by_cases h8 : i < 8 <;> simp [h8, hmi]

private theorem tst_wt_zero_iff {x : BitVec 64} {wt : WireType}
    (hx : x.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64) == 0#32) = true) ↔
      wt = .varint := by
  rw [wmask_ff_trunc64, hx]
  cases wt <;> decide

private theorem mergeVarintField_ne {wt : WireType} (hwt : wt ≠ .varint) (bs : List (BitVec 8)) :
    mergeVarintField wt bs = none := by
  unfold mergeVarintField; cases wt <;> simp_all

private theorem sp48_split_wt (sp0 : BitVec 64) :
    ptsToUninit sp0 48 = (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 1 ∗
      ptsToUninit (sp0 + 9#64) 1 ∗ ptsToUninit (sp0 + 10#64) 38) := by
  have h1 := ptsToUninit_add (addr := sp0) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := sp0 + 8#64) (m := 1) (n := 39) (by decide)
  have h3 := ptsToUninit_add (addr := sp0 + 9#64) (m := 1) (n := 38) (by decide)
  rw [show (sp0 + 8#64) + 1#64 = sp0 + 9#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show (sp0 + 9#64) + 1#64 = sp0 + 10#64 by rw [BitVec.add_assoc]; rfl] at h3
  rw [h1, h2, h3]

private theorem sp48_merge_wt (sp0 w : BitVec 64) (b1 b2 : BitVec 8) (pad38 : List (BitVec 8))
    (hpad : pad38.length = 38) :
    (ptsTo sp0 .full (leBytes64 w) ∗ ptsTo (sp0 + 8#64) .full [b1] ∗
      ptsTo (sp0 + 9#64) .full [b2] ∗ ptsTo (sp0 + 10#64) .full pad38) =
      ptsTo sp0 .full (leBytes64 w ++ ([b1, b2] ++ pad38)) := by
  have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  have m3 := ptsTo_append (addr := sp0 + 9#64) (dq := .full) (bs1 := [b2]) (bs2 := pad38) (by rw [List.length_singleton, hpad]; decide)
  rw [List.length_singleton, show (sp0 + 9#64) + 1#64 = sp0 + 10#64 by rw [BitVec.add_assoc]; rfl] at m3
  change ptsTo (sp0 + 9#64) .full (b2 :: pad38) = _ at m3
  have m2 := ptsTo_append (addr := sp0 + 8#64) (dq := .full) (bs1 := [b1]) (bs2 := b2 :: pad38) (by simp [hpad])
  rw [List.length_singleton, show (sp0 + 8#64) + 1#64 = sp0 + 9#64 by rw [BitVec.add_assoc]; rfl] at m2
  change ptsTo (sp0 + 8#64) .full ([b1, b2] ++ pad38) = _ at m2
  have m1 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := [b1, b2] ++ pad38) (by simp [hl8, hpad])
  rw [hl8] at m1; rw [← m3, ← m2, ← m1]

private theorem reaches_pull_exists_from_2nd {α : Sort _} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp} (hextract : rest ⊢ (∃ₛ x, Φ x) ∗ F)
    (hk : ∀ x, Reaches onExit pc (ctx ∗ regsOwn r ∗ (Φ x ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ∃ₛ x, Φ x ∗ (ctx ∗ regsOwn r ∗ F))
    (by rw [← sepExists_sepConj_left]
        exact Entails.trans (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x))

private theorem reaches_pull_pure_from_2nd {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    {P : Prop} {post : BitVec 64 → SepProp} (hextract : rest ⊢ ⌜P⌝ ∗ F)
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (ctx ∗ regsOwn r ∗ F))
    (Entails.trans (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.pure_left hk)

private theorem reaches_pull_pure_head2 {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {A B : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ ((⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (Entails.of_eq (sepConj_assoc _ _ _)) hk

private theorem reaches_pull_pure_after_sb {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} {r : MachineRegs} {SB A B : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ A ∗ B)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (SB ∗ (⌜P⌝ ∗ A) ∗ B)) post :=
  reaches_pull_pure_from_2nd (by sep_perm) hk

private theorem sp48_split_8_40 (sp0 : BitVec 64) : ptsToUninit sp0 48 = (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 40) :=
  ptsToUninit_add (addr := sp0) (m := 8) (n := 40) (by decide)

private theorem sp48_merge_8_40 (sp0 w : BitVec 64) (pad40 : List (BitVec 8)) (hpad : pad40.length = 40) :
    (ptsTo sp0 .full (leBytes64 w) ∗ ptsTo (sp0 + 8#64) .full pad40) = ptsTo sp0 .full (leBytes64 w ++ pad40) := by
  have hl8 : (leBytes64 w).length = 8 := by simp [leBytes64]
  have m1 := ptsTo_append (addr := sp0) (dq := .full) (bs1 := leBytes64 w) (bs2 := pad40) (by rw [hl8, hpad]; decide)
  rw [hl8] at m1; exact m1.symm

private theorem sp48_split_24_24 (sp0 : BitVec 64) : ptsToUninit sp0 48 = (ptsToUninit sp0 24 ∗ ptsToUninit (sp0 + 24#64) 24) :=
  ptsToUninit_add (addr := sp0) (m := 24) (n := 24) (by decide)

private theorem ptsToU64_0_split32 (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  change ptsTo p .full (leBytes64 0#64) = _
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl, h, show (leBytes32 0#32).length = 4 from rfl]; rfl

private theorem ptsToU64_1_split32 (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32) (by decide)
  change ptsTo p .full (leBytes64 1#64) = _
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl, h, show (leBytes32 1#32).length = 4 from rfl]; rfl

private theorem sp0_bound_48 {sp : BitVec 64} (hsp_bound : 80 ≤ sp.toNat) : (sp - 80#64).toNat + 48 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (80#64).toNat ≤ sp.toNat from hsp_bound))]
  simp only [BitVec.toNat_ofNat]; omega

private theorem decodeVarint_1byte_ok {b0 : BitVec 8} (rest0 : List (BitVec 8)) (hb0 : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
  have h0 : decodeVarint (b0 :: rest0) = decAux 0 0 (b0 :: rest0) := rfl
  rw [h0, decAux_false (by omega) (by omega) hb0, signExtend64_of_bit7_false hb0]; simp

private theorem cursor_advance_1_eq (dataPtr : BitVec 64) (b0 : BitVec 8) (rest0 : List (BitVec 8))
    (hbs_lt : (b0 :: rest0).length < 2 ^ 64) (hdata_bd : dataPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64) :
    BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length ∧
      (dataPtr + 1#64).toNat + rest0.length ≤ 2 ^ 64 ∧ (b0 :: rest0).length - rest0.length = 1 := by
  have hl : (b0 :: rest0).length = rest0.length + 1 := rfl
  refine ⟨?_, ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    have hle : 1#64 ≤ BitVec.ofNat 64 (b0 :: rest0).length := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]; omega
    rw [BitVec.toNat_sub_of_le hle]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)]; omega
  · by_cases hsum : dataPtr.toNat + 1 < 2 ^ 64
    · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt hsum]; omega
    · have heq : dataPtr.toNat + 1 = 2 ^ 64 := by omega
      have h0 : rest0.length = 0 := by omega
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; rw [heq, Nat.mod_self, h0]; omega

private theorem decodeVarint_some_bounds {dataPtr : BitVec 64} {bs bs' : List (BitVec 8)} {val : BitVec 64}
    (hdec : decodeVarint bs = some (val, bs')) (hbs_lt : bs.length < 2 ^ 64)
    (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    let k := bs.length - bs'.length
    k ≤ bs.length ∧ bs.length - k = bs'.length ∧ ¬ (BitVec.ofNat 64 bs.length < BitVec.ofNat 64 k) ∧
      BitVec.ofNat 64 bs.length - BitVec.ofNat 64 k = BitVec.ofNat 64 bs'.length ∧
      (dataPtr + BitVec.ofNat 64 k).toNat + bs'.length ≤ 2 ^ 64 := by
  obtain ⟨k0, _, hk0_le, rfl⟩ := decodeVarintAux_suffix bs 0 0 val bs' hdec
  have hdlen : (bs.drop k0).length = bs.length - k0 := List.length_drop
  dsimp only; rw [show bs.length - (bs.drop k0).length = k0 by rw [hdlen]; omega, hdlen]
  have hk0_lt : k0 < 2 ^ 64 := by omega
  have hle_bv : BitVec.ofNat 64 k0 ≤ BitVec.ofNat 64 bs.length := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hbs_lt]
    exact hk0_le
  refine ⟨hk0_le, rfl, fun hlt => ?_, ?_, ?_⟩
  · have h1 := BitVec.lt_def.mp hlt
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt] at h1; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hbs_lt, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt (by omega : bs.length - k0 < 2 ^ 64)]
  · by_cases hsum : dataPtr.toNat + k0 < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hsum]; omega
    · have heq : dataPtr.toNat + k0 = 2 ^ 64 := by omega
      have h0 : bs.length - k0 = 0 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk0_lt, heq, Nat.mod_self, h0]; omega

/-! ## 2. `prost::encoding::int32::merge` (`P050`, `prostInt32MergeAtom`) -/

private theorem int32_slice_at_0a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {valPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {oldVal : BitVec 32} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat)
    (_hval_bd : valPtr.toNat + 4 ≤ 2 ^ 64) (hbs_lt : bs.length < 2 ^ 64)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hp_le : mallocPhysCost 72 ≤ pa) (hs_le : mallocSlotsCost 72 ≤ sa)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hcode : ctx ⊢ CodeAtomLoaded prostInt32MergeAtom pl)
    (hcs_cur : CalleeSavedPreserved
      { rb with x19 := rCur.x19, x20 := rCur.x20, x29 := rCur.x29, sp := rb.sp - 80#64 } rCur)
    (hr : rCur.x8 = BitVec.ofNat 64 bs.length ∧ rCur.x9 = dataPtr ∧
      rCur.x19 = slicePtr ∧ rCur.x20 = valPtr ∧ rCur.sp = rb.sp - 80#64) :
    Reaches onExit (pl.atomAddr prostInt32MergeAtom.id + 0x0a0#64)
      (ctx ∗ regsOwn rCur ∗
        (StackBelow (rb.sp - 80#64) (192 + m.mallocStackNeed - 80) ∗
          ptsToUninit (rb.sp - 80#64) 48 ∗
          ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsToU32 valPtr .full oldVal ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (192 + m.mallocStackNeed) ∗
        (prostInt32MergeSpec m.Heap m.Block .varint valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
          pa sa m.mallocStackNeed).post rb rb') := by
  obtain ⟨hx8, hx9, hx19, hx20, hspCur⟩ := hr
  cases rCur; dsimp only at hx8 hx9 hx19 hx20 hspCur hcs_cur
  rw [hx8, hx9, hx19, hx20, hspCur] at hcs_cur ⊢
  have hven0ac := hpl.no_veneers prostInt32MergeAtom.id 0x0ac
  have hsret24 : (rb.sp - 80#64).toNat + 24 ≤ 2 ^ 64 := by have := sp0_bound_48 hsp_bound; omega
  rw [sp48_split_24_24 (rb.sp - 80#64)]
  sym_steps
  have hpure_slice : True ∧ True ∧ True ∧
      (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
      bs.length < 2 ^ 64 ∧ (rb.sp - 80#64).toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
    ⟨trivial, trivial, trivial, hcond, hbs_lt, hsret24, hdata_bd, hp_le, hs_le⟩
  sym_call (decode_varint_slice_atom_ok m (rb.sp - 80#64) dataPtr dq bs pa sa hpl hcodecs hwire)
  dsimp only [prostInt32MergeSpec, mergeVarintField, beq_self_eq_true, ite_true]
  cases hdec : decodeVarint bs with
  | none =>
    dsimp only
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (rb.sp - 80#64)]
    refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64 + 16#64) pad8 8 hpad8
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_stack_free; sym_ret
  | some p =>
    obtain ⟨val, bs'⟩ := p
    dsimp only
    obtain ⟨_, _, hnlt, hsub_bv, hnew_bd⟩ := decodeVarint_some_bounds hdec hbs_lt hdata_bd
    rw [ptsToU64_0_split32 (rb.sp - 80#64), ← ptsToU64_pair_eq slicePtr]
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps; sym_stack_free
      rw [hsub_bv, ptsToU64_pair_eq slicePtr]
      sym_ret
      have _ := hnew_bd
      unfold ProstBufCursorOwn
      sep_frame

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::int32::merge` (`prostInt32MergeAtom`, `P050`). -/
theorem prost_int32_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded prostInt32MergeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven030 := hpl.no_veneers prostInt32MergeAtom.id 0x030
  have hven108 := hpl.no_veneers prostInt32MergeAtom.id 0x108
  apply AbiCallOk.of_exact_stack; intro rb hsp
  conv => arg 3; dsimp only [prostInt32MergeSpec, ProstBufCursorOwn]; simp only [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hx0_wt, hx1, hx2, hval_bd, hbs_lt, hp_le, hs_le⟩ => ?_
  refine reaches_pull_pure_from_2nd
    (P := bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl)
    fun ⟨hbpp_bd, hslice_bd, hdata_bd⟩ => ?_
  subst hx1 hx2
  sym_stack_alloc 80
  have hsp_bound : 80 ≤ rb.sp.toNat := ‹_›
  have hsp48 : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 := sp0_bound_48 hsp_bound
  sym_steps; sym_branch hwt_br
  · have hwt : wt = .varint := (tst_wt_zero_iff hx0_wt).mp hwt_br
    subst hwt
    sym_steps; sym_branch hcbz
    · have hbs_nil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b rest =>
          exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
      subst hbs_nil
      dsimp only [prostInt32MergeSpec, mergeVarintField, decodeVarint, decodeVarintAux,
        beq_self_eq_true, ite_true]
      rw [sp48_split_8_40 (rb.sp - 80#64)]
      sym_steps
      refine reaches_materialize_uninit_from_2nd (rb.sp - 80#64 + 8#64) 40
        (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
      refine reaches_replace_from_2nd
        (Entails.of_eq (sp48_merge_8_40 (rb.sp - 80#64) 0x8000000000000001#64 pad40 hpad40))
        (by sep_frame; exact Entails.rfl) ?_
      have hpure_err : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 ∧
          (leBytes64 0x8000000000000001#64 ++ pad40).length = 48 ∧
          mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
        ⟨hsp48, by rw [List.length_append, hpad40]; rfl, hp_le, hs_le⟩
      sym_call (hwire.prost_err_from_ok (rb.sp - 80#64) .full
        (leBytes64 0x8000000000000001#64 ++ pad40) physAvail slotsAvail)
      refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64)
        (leBytes64 0x8000000000000001#64 ++ pad40) 48
        (by rw [List.length_append, hpad40]; rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_replace_from_2nd
        (prostDecodeErr0Own_of_inner m.Block _ _
          (prostKindNonOwning_of_word pad40 hpad40 (k := 1) (by omega) rfl))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_stack_free; sym_ret
    · cases bs with
      | nil => exfalso; simp at hcbz
      | cons b0 rest0 =>
        have hne : b0 :: rest0 ≠ [] := by simp
        have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hdata_bd ⊢; omega)
        have hp0 : ptsTo dataPtr dq (b0 :: rest0) =
            (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
          simpa [BitVec.add_zero] using hp0_raw
        rw [hp0]
        sym_steps; sym_branch hb0_br
        · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hhi10
          · have hge11 : 11 ≤ (b0 :: rest0).length := by
              have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
              simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
            apply reaches_to_frame
            refine ⟨_, int32_slice_at_0a0 m hsp hsp_bound hval_bd hbs_lt hbpp_bd hslice_bd hdata_bd
              hp_le hs_le ⟨hne, .inl hge11⟩ hpl hcodecs hwire hcode
              (by constructor <;> rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
          · obtain ⟨pLast, hpLast, hsplit⟩ :=
              ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
            simp only [List.length_cons] at hpLast
            sym_steps to 0x098
            conv => arg 3; arg 2; arg 1; simp only [hpLast]
            refine reaches_replace_from_2nd (Entails.of_eq hsplit)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps; sym_branch hlast_br
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              sym_steps
              have hpure_slow : (b0 :: rest0).length < 2 ^ 64 ∧
                  dataPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := ⟨hbs_lt, hdata_bd⟩
              have herr_pre : m.Heap physAvail slotsAvail ⊢
                  ⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
                    m.Heap physAvail slotsAvail :=
                Carbon.pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl
              refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
              have hsref : (ptsToU64 slicePtr .full dataPtr ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                  SliceRefOwn slicePtr dataPtr (rest0.length + 1) := rfl
              refine reaches_replace_from_2nd (Entails.of_eq hsref)
                (by sep_frame; exact Entails.rfl) ?_
              sym_call (hslow rb.x2 slicePtr dataPtr .full dq (b0 :: rest0) physAvail slotsAvail)
              dsimp only [DecodeVarintSlowPost, prostInt32MergeSpec, mergeVarintField,
                beq_self_eq_true, ite_true]
              cases hvs : varintSlow (b0 :: rest0) with
              | some vk =>
                obtain ⟨val, k⟩ := vk
                obtain ⟨_, hk_le, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
                rw [hdec_ok]; dsimp only [SliceRefOwn]
                refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
                refine reaches_pull_pure_from_2nd
                  (P := mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)
                  (by sep_frame; exact Entails.rfl) fun _ => ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
                sym_steps; sym_stack_free; sym_ret
                have hdlen : ((b0 :: rest0).drop k).length = (b0 :: rest0).length - k :=
                  List.length_drop
                have hk_diff : (b0 :: rest0).length - ((b0 :: rest0).drop k).length = k := by
                  rw [hdlen]; omega
                have hnew_bd : (dataPtr + BitVec.ofNat 64 k).toNat + ((b0 :: rest0).drop k).length ≤ 2 ^ 64 := by
                  rw [hdlen]; exact cursor_advance_bound hdata_bd hk_le
                simp only [List.length_cons] at hdlen hk_diff
                have _ := hnew_bd
                unfold ProstBufCursorOwn
                rw [hk_diff, hdlen]
                sep_frame
              | none =>
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                rw [hdec_none]; dsimp only [SliceRefOwn]
                refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
                refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
                refine reaches_replace_from_2nd
                  (prostDecodeErr0Own_of_inner m.Block _ _
                    (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _)
                  (by sep_frame; exact Entails.rfl) ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0]
                sym_steps; sym_stack_free; sym_ret
            · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
                simpa [signExtend32_ze64_bit31] using hlast_br
              refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              apply reaches_to_frame
              refine ⟨_, int32_slice_at_0a0 m hsp hsp_bound hval_bd hbs_lt hbpp_bd hslice_bd hdata_bd
                hp_le hs_le ⟨hne, .inr hlast_f⟩ hpl hcodecs hwire hcode
                (by constructor <;> rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
        · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
          have hm1 : mergeVarintField .varint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
            unfold mergeVarintField; simp [decodeVarint_1byte_ok rest0 hb0]
          obtain ⟨hsub1, hnew_bd, hk1⟩ := cursor_advance_1_eq dataPtr b0 rest0 hbs_lt hdata_bd
          dsimp only [prostInt32MergeSpec]; rw [hm1]
          refine reaches_replace_from_2nd
            (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_stack_free
          simp only [List.length_cons] at hsub1 hk1
          rw [hsub1, ptsToU64_pair_eq slicePtr]
          sep_rw [Entails.of_eq hp0.symm]
          sym_ret
          have _ := hnew_bd
          unfold ProstBufCursorOwn
          rw [hk1]
          sep_frame
  · have hwt : wt ≠ .varint := mt (tst_wt_zero_iff hx0_wt).mpr (by rw [hwt_br]; decide)
    dsimp only [prostInt32MergeSpec]; rw [mergeVarintField_ne hwt bs]; dsimp only
    rw [sp48_split_wt (rb.sp - 80#64)]
    sym_steps
    refine reaches_materialize_uninit_from_2nd (rb.sp - 80#64 + 10#64) 38
      (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    refine reaches_replace_from_2nd
      (Entails.of_eq (sp48_merge_wt (rb.sp - 80#64) _ _ _ pad38 hpad38))
      (by sep_frame; exact Entails.rfl) ?_
    have hlen48 : (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)).length = 48 := by
      simp [leBytes64, hpad38]
    have hpure_wt : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 ∧
        (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)).length = 48 ∧
        mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
      ⟨hsp48, hlen48, hp_le, hs_le⟩
    sym_call (hwire.prost_err_from_ok (rb.sp - 80#64) .full
      (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38))
      physAvail slotsAvail)
    refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64)
      (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)) 48 hlen48
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_replace_from_2nd
      (prostDecodeErr0Own_of_inner m.Block _ _
        (prostKindNonOwning_of_word ([rb.x0.truncate 8, 0#8] ++ pad38)
          (by simp [hpad38]) (k := 6) (by omega) rfl))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_stack_free; sym_ret

/-! ## 3. `prost::encoding::uint64::merge` (`P051`, `prostUint64MergeAtom`) -/

private theorem uint64_slice_at_0a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {valPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {oldVal : BitVec 64} {bs : List (BitVec 8)} {pa sa : Nat} {rb rCur : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 80 ≤ rb.sp.toNat)
    (_hval_bd : valPtr.toNat + 8 ≤ 2 ^ 64) (hbs_lt : bs.length < 2 ^ 64)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hp_le : mallocPhysCost 72 ≤ pa) (hs_le : mallocSlotsCost 72 ≤ sa)
    (hcond : ∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hcode : ctx ⊢ CodeAtomLoaded prostUint64MergeAtom pl)
    (hcs_cur : CalleeSavedPreserved
      { rb with x19 := rCur.x19, x20 := rCur.x20, x29 := rCur.x29, sp := rb.sp - 80#64 } rCur)
    (hr : rCur.x8 = BitVec.ofNat 64 bs.length ∧ rCur.x9 = dataPtr ∧
      rCur.x19 = slicePtr ∧ rCur.x20 = valPtr ∧ rCur.sp = rb.sp - 80#64) :
    Reaches onExit (pl.atomAddr prostUint64MergeAtom.id + 0x0a0#64)
      (ctx ∗ regsOwn rCur ∗
        (StackBelow (rb.sp - 80#64) (192 + m.mallocStackNeed - 80) ∗
          ptsToUninit (rb.sp - 80#64) 48 ∗
          ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 80#64 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsToU64 valPtr .full oldVal ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full dataPtr ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' => ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (192 + m.mallocStackNeed) ∗
        (prostUint64MergeSpec m.Heap m.Block .varint valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
          pa sa m.mallocStackNeed).post rb rb') := by
  obtain ⟨hx8, hx9, hx19, hx20, hspCur⟩ := hr
  cases rCur; dsimp only at hx8 hx9 hx19 hx20 hspCur hcs_cur
  rw [hx8, hx9, hx19, hx20, hspCur] at hcs_cur ⊢
  have hven0ac := hpl.no_veneers prostUint64MergeAtom.id 0x0ac
  have hsret24 : (rb.sp - 80#64).toNat + 24 ≤ 2 ^ 64 := by have := sp0_bound_48 hsp_bound; omega
  rw [sp48_split_24_24 (rb.sp - 80#64)]
  sym_steps
  have hpure_slice : True ∧ True ∧ True ∧
      (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
      bs.length < 2 ^ 64 ∧ (rb.sp - 80#64).toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa :=
    ⟨trivial, trivial, trivial, hcond, hbs_lt, hsret24, hdata_bd, hp_le, hs_le⟩
  sym_call (decode_varint_slice_atom_ok m (rb.sp - 80#64) dataPtr dq bs pa sa hpl hcodecs hwire)
  dsimp only [prostUint64MergeSpec, mergeVarintField, beq_self_eq_true, ite_true]
  cases hdec : decodeVarint bs with
  | none =>
    dsimp only
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (rb.sp - 80#64)]
    refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64 + 16#64) pad8 8 hpad8
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_stack_free; sym_ret
  | some p =>
    obtain ⟨val, bs'⟩ := p
    dsimp only
    obtain ⟨_, _, hnlt, hsub_bv, hnew_bd⟩ := decodeVarint_some_bounds hdec hbs_lt hdata_bd
    rw [ptsToU64_0_split32 (rb.sp - 80#64), ← ptsToU64_pair_eq slicePtr]
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps; sym_stack_free
      rw [hsub_bv, ptsToU64_pair_eq slicePtr]
      sym_ret
      have _ := hnew_bd
      unfold ProstBufCursorOwn
      sep_frame

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::uint64::merge` (`prostUint64MergeAtom`, `P051`). -/
theorem prost_uint64_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostUint64MergeAtom.id) ctx
      (prostUint64MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded prostUint64MergeAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven030 := hpl.no_veneers prostUint64MergeAtom.id 0x030
  have hven108 := hpl.no_veneers prostUint64MergeAtom.id 0x108
  apply AbiCallOk.of_exact_stack; intro rb hsp
  conv => arg 3; dsimp only [prostUint64MergeSpec, ProstBufCursorOwn]; simp only [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hx0_wt, hx1, hx2, hval_bd, hbs_lt, hp_le, hs_le⟩ => ?_
  refine reaches_pull_pure_from_2nd
    (P := bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl)
    fun ⟨hbpp_bd, hslice_bd, hdata_bd⟩ => ?_
  subst hx1 hx2
  sym_stack_alloc 80
  have hsp_bound : 80 ≤ rb.sp.toNat := ‹_›
  have hsp48 : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 := sp0_bound_48 hsp_bound
  sym_steps; sym_branch hwt_br
  · have hwt : wt = .varint := (tst_wt_zero_iff hx0_wt).mp hwt_br
    subst hwt
    sym_steps; sym_branch hcbz
    · have hbs_nil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b rest =>
          exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt] at ht; simp at ht
      subst hbs_nil
      dsimp only [prostUint64MergeSpec, mergeVarintField, decodeVarint, decodeVarintAux,
        beq_self_eq_true, ite_true]
      rw [sp48_split_8_40 (rb.sp - 80#64)]
      sym_steps
      refine reaches_materialize_uninit_from_2nd (rb.sp - 80#64 + 8#64) 40
        (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
      refine reaches_replace_from_2nd
        (Entails.of_eq (sp48_merge_8_40 (rb.sp - 80#64) 0x8000000000000001#64 pad40 hpad40))
        (by sep_frame; exact Entails.rfl) ?_
      have hpure_err : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 ∧
          (leBytes64 0x8000000000000001#64 ++ pad40).length = 48 ∧
          mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
        ⟨hsp48, by rw [List.length_append, hpad40]; rfl, hp_le, hs_le⟩
      sym_call (hwire.prost_err_from_ok (rb.sp - 80#64) .full
        (leBytes64 0x8000000000000001#64 ++ pad40) physAvail slotsAvail)
      refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64)
        (leBytes64 0x8000000000000001#64 ++ pad40) 48
        (by rw [List.length_append, hpad40]; rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_replace_from_2nd
        (prostDecodeErr0Own_of_inner m.Block _ _
          (prostKindNonOwning_of_word pad40 hpad40 (k := 1) (by omega) rfl))
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_stack_free; sym_ret
    · cases bs with
      | nil => exfalso; simp at hcbz
      | cons b0 rest0 =>
        have hne : b0 :: rest0 ≠ [] := by simp
        have hp0_raw := ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hdata_bd ⊢; omega)
        have hp0 : ptsTo dataPtr dq (b0 :: rest0) =
            (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
          simpa [BitVec.add_zero] using hp0_raw
        rw [hp0]
        sym_steps; sym_branch hb0_br
        · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hhi10
          · have hge11 : 11 ≤ (b0 :: rest0).length := by
              have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
              simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
            apply reaches_to_frame
            refine ⟨_, uint64_slice_at_0a0 m hsp hsp_bound hval_bd hbs_lt hbpp_bd hslice_bd hdata_bd
              hp_le hs_le ⟨hne, .inl hge11⟩ hpl hcodecs hwire hcode
              (by constructor <;> rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
          · obtain ⟨pLast, hpLast, hsplit⟩ :=
              ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
            simp only [List.length_cons] at hpLast
            sym_steps to 0x098
            conv => arg 3; arg 2; arg 1; simp only [hpLast]
            refine reaches_replace_from_2nd (Entails.of_eq hsplit)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps; sym_branch hlast_br
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              sym_steps
              have hpure_slow : (b0 :: rest0).length < 2 ^ 64 ∧
                  dataPtr.toNat + (b0 :: rest0).length ≤ 2 ^ 64 := ⟨hbs_lt, hdata_bd⟩
              have herr_pre : m.Heap physAvail slotsAvail ⊢
                  ⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
                    m.Heap physAvail slotsAvail :=
                Carbon.pure_sepConj_intro_left ⟨hp_le, hs_le⟩ Entails.rfl
              refine reaches_replace_from_2nd herr_pre (by sep_frame; exact Entails.rfl) ?_
              have hsref : (ptsToU64 slicePtr .full dataPtr ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                  SliceRefOwn slicePtr dataPtr (rest0.length + 1) := rfl
              refine reaches_replace_from_2nd (Entails.of_eq hsref)
                (by sep_frame; exact Entails.rfl) ?_
              sym_call (hslow rb.x2 slicePtr dataPtr .full dq (b0 :: rest0) physAvail slotsAvail)
              dsimp only [DecodeVarintSlowPost, prostUint64MergeSpec, mergeVarintField,
                beq_self_eq_true, ite_true]
              cases hvs : varintSlow (b0 :: rest0) with
              | some vk =>
                obtain ⟨val, k⟩ := vk
                obtain ⟨_, hk_le, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) val k).mp hvs
                rw [hdec_ok]; dsimp only [SliceRefOwn]
                refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
                refine reaches_pull_pure_from_2nd
                  (P := mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail)
                  (by sep_frame; exact Entails.rfl) fun _ => ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
                sym_steps; sym_stack_free; sym_ret
                have hdlen : ((b0 :: rest0).drop k).length = (b0 :: rest0).length - k :=
                  List.length_drop
                have hk_diff : (b0 :: rest0).length - ((b0 :: rest0).drop k).length = k := by
                  rw [hdlen]; omega
                have hnew_bd : (dataPtr + BitVec.ofNat 64 k).toNat + ((b0 :: rest0).drop k).length ≤ 2 ^ 64 := by
                  rw [hdlen]; exact cursor_advance_bound hdata_bd hk_le
                simp only [List.length_cons] at hdlen hk_diff
                have _ := hnew_bd
                unfold ProstBufCursorOwn
                rw [hk_diff, hdlen]
                sep_frame
              | none =>
                have hdec_none := decodeVarint_none_of_varintSlow_none hvs
                rw [hdec_none]; dsimp only [SliceRefOwn]
                refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
                refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
                refine reaches_replace_from_2nd
                  (prostDecodeErr0Own_of_inner m.Block _ _
                    (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _)
                  (by sep_frame; exact Entails.rfl) ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0]
                sym_steps; sym_stack_free; sym_ret
            · have hlast_f : ((b0 :: rest0).getLast hne).getLsbD 7 = false := by
                simpa [signExtend32_ze64_bit31] using hlast_br
              refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm)
                (by sep_frame; exact Entails.rfl) ?_
              apply reaches_to_frame
              refine ⟨_, uint64_slice_at_0a0 m hsp hsp_bound hval_bd hbs_lt hbpp_bd hslice_bd hdata_bd
                hp_le hs_le ⟨hne, .inr hlast_f⟩ hpl hcodecs hwire hcode
                (by constructor <;> rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩, by sep_perm⟩
        · have hb0 : b0.getLsbD 7 = false := by simpa [signExtend64_bit63] using hb0_br
          have hm1 : mergeVarintField .varint (b0 :: rest0) = some (b0.signExtend 64, rest0) := by
            unfold mergeVarintField; simp [decodeVarint_1byte_ok rest0 hb0]
          obtain ⟨hsub1, hnew_bd, hk1⟩ := cursor_advance_1_eq dataPtr b0 rest0 hbs_lt hdata_bd
          dsimp only [prostUint64MergeSpec]; rw [hm1]
          refine reaches_replace_from_2nd
            (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_stack_free
          simp only [List.length_cons] at hsub1 hk1
          rw [hsub1, ptsToU64_pair_eq slicePtr]
          sep_rw [Entails.of_eq hp0.symm]
          sym_ret
          have _ := hnew_bd
          unfold ProstBufCursorOwn
          rw [hk1]
          sep_frame
  · have hwt : wt ≠ .varint := mt (tst_wt_zero_iff hx0_wt).mpr (by rw [hwt_br]; decide)
    dsimp only [prostUint64MergeSpec]; rw [mergeVarintField_ne hwt bs]; dsimp only
    rw [sp48_split_wt (rb.sp - 80#64)]
    sym_steps
    refine reaches_materialize_uninit_from_2nd (rb.sp - 80#64 + 10#64) 38
      (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    refine reaches_replace_from_2nd
      (Entails.of_eq (sp48_merge_wt (rb.sp - 80#64) _ _ _ pad38 hpad38))
      (by sep_frame; exact Entails.rfl) ?_
    have hlen48 : (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)).length = 48 := by
      simp [leBytes64, hpad38]
    have hpure_wt : (rb.sp - 80#64).toNat + 48 ≤ 2 ^ 64 ∧
        (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)).length = 48 ∧
        mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail :=
      ⟨hsp48, hlen48, hp_le, hs_le⟩
    sym_call (hwire.prost_err_from_ok (rb.sp - 80#64) .full
      (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38))
      physAvail slotsAvail)
    refine reaches_forget_ptsTo_from_2nd (rb.sp - 80#64)
      (leBytes64 0x8000000000000006#64 ++ ([rb.x0.truncate 8, 0#8] ++ pad38)) 48 hlen48
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_replace_from_2nd
      (prostDecodeErr0Own_of_inner m.Block _ _
        (prostKindNonOwning_of_word ([rb.x0.truncate 8, 0#8] ++ pad38)
          (by simp [hpad38]) (k := 6) (by omega) rfl))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr dataPtr _)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_stack_free; sym_ret

end LibsignalBinary.Proofs.Protocol.CodecsProst4
