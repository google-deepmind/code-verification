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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `Chain::merge` Specification, Frame Invariants & Shared Helpers (`Protocol.SessionMerge2a`)

Defines `ProtocolMergeExtDeps`, `chainMergeSubStack`, `chainMergeSpec`, reusable `Reaches` /
dealloc / byte-read / `decodeKey` lemmas, and `P031` (`Chain::merge`) stack-frame invariants
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit StackBelow regsOwn Reaches ReachesAt
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore decodeErrorFromKindSym decodeErrorPushSym decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProtocolExtSpqr prostPushCapAfter
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn prostBytesMergeSubStack ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP mergeChain chainMergePhys chainMergeSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn wireType_ofNat_of_lt6 wireType_ofNat_of_ge6
  key_and7_toNat key_hi32_iff lsr_w_3_toNat
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShEBVAtom
)

abbrev chainMergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShEBVAtom

/-! ## 1. External Dependencies, Stack Budgets, & `chainMergeSpec` -/

/-- External `prost` / `spqr` / `wire` callees required by `Chain::merge` and
`SessionStructure::merge_field` (free of `spqrInitB2A`). -/
structure ProtocolMergeExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  prost : ProtocolProstPrimitives onExit pl ctx m
  prost_err_from_ok : ∀ kindPtr dq kindBytes physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx
      (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr dq kindBytes
        physAvail slotsAvail (32 + m.mallocStackNeed))
  prost_err_push_ok : ∀ selfPtr dq boxPtr kindBytes cap es entry physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr dq boxPtr kindBytes cap es entry
        physAvail slotsAvail (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
  decode_varint_slow_ok : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))

theorem ProtocolMergeExtDeps.ofParts {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    ProtocolMergeExtDeps onExit pl ctx m :=
  ⟨hprost, hwire.prost_err_from_ok, hwire.prost_err_push_ok, hspqr.decode_varint_slow_ok⟩

@[expose] def mergeAllocStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

@[expose] def chainMergeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (depth : Nat) (m : MallocngIface onExit pl) : Nat :=
  96 * depth + 400 + mergeAllocStack m

theorem chainMergeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (depth : Nat) (m : MallocngIface onExit pl) (hd2 : 2 ≤ depth) :
    80 + 32 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    96 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    192 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    224 + prostBytesMergeSubStack m ≤ chainMergeSubStack depth m ∧
    96 * ((depth - 1) + 1) + 192 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    96 * ((depth - 2) + 1) + 192 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    112 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    112 + Nat.max 64 m.reallocStackNeed ≤ chainMergeSubStack depth m ∧
    32 + m.mallocStackNeed ≤ chainMergeSubStack depth m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ chainMergeSubStack depth m ∧
    m.freeStackNeed ≤ chainMergeSubStack depth m := by
  have hm : m.mallocStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤ mergeAllocStack m :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h64 : 64 ≤ mergeAllocStack m := Nat.le_max_left _ _
  have hmr : m.mallocStackNeed.max m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.max_le.mpr ⟨hm, hr⟩
  have h64r : (64 : Nat).max m.reallocStackNeed ≤ mergeAllocStack m :=
    Nat.max_le.mpr ⟨h64, hr⟩
  unfold chainMergeSubStack prostBytesMergeSubStack
  change _ ∧ _ ∧ _ ∧ (224 + (176 + mergeAllocStack m) ≤ _) ∧ _
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- `AbiSpec` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`). -/
@[expose] def chainMergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + chainMergeSubStack depth m
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = chainPtr ∧
      rb.x2 = bufPtrPtr ∧
      rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      2 ≤ depth ∧ depth < 2 ^ 32 ∧
      bs.length ≤ PROTO_LEN_CAP ∧
      ch.messageKeys.length + bs.length ≤ PROTO_LEN_CAP ∧
      chainMergePhys depth wt ch bs ≤ physAvail ∧
      chainMergeSlots depth wt ch bs ≤ slotsAvail⌝ ∗
    ProtoChainOwn m.Block chainPtr .full ch ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          physAvail - chainMergePhys depth wt ch bs ≤ pa ∧
          slotsAvail - chainMergeSlots depth wt ch bs ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
        ⌜physAvail - chainMergePhys depth wt ch bs ≤ pa ∧
          slotsAvail - chainMergeSlots depth wt ch bs ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
        m.Heap pa sa

@[simp] theorem chainMergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeChain depth wt ch bs <;> rfl⟩

@[simp] theorem chainMergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeChain depth wt ch bs <;> rfl⟩

/-! ## 2. Shared `Reaches`, Dealloc, Byte-Read, & `decodeKey` Helpers -/

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)

theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo addr .full bs ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.materialize_uninit addr n hk)

theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) : Reaches onExit pc P post := by
  rw [← hlen] at hk
  exact Reaches.mono_pre hextract (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)) hk)

theorem uninit_split (base : BitVec 64) (a b total : Nat)
    (hle : a + b ≤ total) (hbd : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h1 : total - a = b + (total - (a + b)) := by omega
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [h1, ptsToUninit_add (by omega), h2]

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]
  refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  have hk : k < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn
  have hsub : n - k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le n k) hn
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 k ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]; exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hsub]

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (req physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ _ => heap physAvail slotsAvail

@[simp] theorem freeBlockNoRefundSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem freeBlockNoRefundSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (req pa sa sn : Nat) :
    (freeBlockNoRefundSpec heap block ptr req pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat) (hpl : ProtocolPlacementCore pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem ptsTo_cons_u8 {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {tail : List (BitVec 8)}
    (hbd : p.toNat + (b :: tail).length ≤ 2 ^ 64) :
    ptsTo p dq (b :: tail) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq tail) := by
  rw [show b :: tail = [b] ++ tail from rfl,
      ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := tail) (by simp at hbd ⊢; omega)]
  rfl

theorem ptsTo_last_u8 {p : BitVec 64} {dq : Dfrac} {l : List (BitVec 8)} (hne : l ≠ [])
    (hl : l.length < 2 ^ 64) :
    ptsTo p dq l =
      (ptsTo p dq (l.take (l.length - 1)) ∗
       ptsToU8 ((p + BitVec.ofNat 64 l.length) - 1#64) dq (l.getLast hne)) := by
  have hpos : 1 ≤ l.length := List.length_pos_iff.mpr hne
  have hdrop : l.drop (l.length - 1) = [l.getLast hne] := by
    rw [List.drop_length_sub_one hne]
  have htd := (List.take_append_drop (l.length - 1) l).symm
  rw [hdrop] at htd
  have htl : (l.take (l.length - 1)).length = l.length - 1 := List.length_take_of_le (by omega)
  have happ := ptsTo_append (addr := p) (dq := dq) (bs1 := l.take (l.length - 1))
    (bs2 := [l.getLast hne]) (by simp [htl]; omega)
  rw [← htd, htl] at happ
  have hadj : p + BitVec.ofNat 64 (l.length - 1) = (p + BitVec.ofNat 64 l.length) - 1#64 := by
    rw [← bv64_ofNat_sub hpos hl]
    bv_omega
  rw [hadj] at happ
  exact happ

theorem signExtend32_bit31_false {b : BitVec 8}
    (hb : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false) :
    b.getLsbD 7 = false := by
  rw [BitVec.getLsbD_setWidth] at hb
  simp only [show (31 : Nat) < 64 by decide, decide_true, Bool.true_and] at hb
  rw [BitVec.getLsbD_signExtend] at hb
  simpa [BitVec.msb_eq_getLsbD_last] using hb

theorem prostDecodeErrLe_of_inner0 (block : BitVec 64 → Nat → SepProp)
    (maxEntries : Nat) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (hk : ProstKindNonOwning kindBytes) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 [] ⊢
      ProstDecodeErrLeOwn block maxEntries boxPtr := by
  unfold ProstDecodeErrLeOwn
  let qEs : List ProstStackEntry → SepProp := fun es =>
    ⌜ProstKindNonOwning kindBytes ∧ es.length ≤ maxEntries ∧
      (es = [] → 0 = 0) ∧ (es ≠ [] → 0 = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes 0 es
  let qCap : Nat → SepProp := fun cap => ∃ₛ es,
    ⌜ProstKindNonOwning kindBytes ∧ es.length ≤ maxEntries ∧
      (es = [] → cap = 0) ∧ (es ≠ [] → cap = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es
  let qKb : List (BitVec 8) → SepProp := fun kb => ∃ₛ cap, ∃ₛ es,
    ⌜ProstKindNonOwning kb ∧ es.length ≤ maxEntries ∧
      (es = [] → cap = 0) ∧ (es ≠ [] → cap = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kb cap es
  exact Entails.trans
    (Entails.trans
      (pure_sepConj_intro_left ⟨hk, Nat.zero_le _, fun _ => rfl, fun h => absurd rfl h⟩ Entails.rfl)
      (sepExists_intro qEs []))
    (Entails.trans (sepExists_intro qCap 0) (sepExists_intro qKb kindBytes))

theorem prostDecodeErrLe_after_push (block : BitVec 64 → Nat → SepProp)
    (maxAfter : Nat) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (hk : ProstKindNonOwning kindBytes) (hlen : es.length + 1 ≤ maxAfter)
    (hcap4 : prostPushCapAfter cap es.length = 4) :
    ProstDecodeErrorInnerOwn block boxPtr kindBytes
      (prostPushCapAfter cap es.length) (es ++ [entry]) ⊢
      ProstDecodeErrLeOwn block maxAfter boxPtr := by
  unfold ProstDecodeErrLeOwn
  let es' := es ++ [entry]
  let cap' := prostPushCapAfter cap es.length
  have hlen' : es'.length ≤ maxAfter := by simp [es']; exact hlen
  have hne' : es' ≠ [] := by simp [es']
  let qEs : List ProstStackEntry → SepProp := fun e =>
    ⌜ProstKindNonOwning kindBytes ∧ e.length ≤ maxAfter ∧
      (e = [] → cap' = 0) ∧ (e ≠ [] → cap' = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap' e
  let qCap : Nat → SepProp := fun c => ∃ₛ e,
    ⌜ProstKindNonOwning kindBytes ∧ e.length ≤ maxAfter ∧
      (e = [] → c = 0) ∧ (e ≠ [] → c = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes c e
  let qKb : List (BitVec 8) → SepProp := fun kb => ∃ₛ c, ∃ₛ e,
    ⌜ProstKindNonOwning kb ∧ e.length ≤ maxAfter ∧
      (e = [] → c = 0) ∧ (e ≠ [] → c = 4)⌝ ∗
    ProstDecodeErrorInnerOwn block boxPtr kb c e
  exact Entails.trans
    (Entails.trans
      (pure_sepConj_intro_left ⟨hk, hlen', fun h0 => absurd h0 hne', fun _ => hcap4⟩ Entails.rfl)
      (sepExists_intro qEs es'))
    (Entails.trans (sepExists_intro qCap cap') (sepExists_intro qKb kindBytes))

theorem decodeKey_none_of_hi32 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hd : decodeVarint bs = some (key, rest)) (hhi : (key >>> 32 != 0#64) = true) :
    decodeKey bs = none := by
  have hge := (key_hi32_iff (key := key)).mp hhi
  simp only [decodeKey, hd]
  split
  · rfl
  · rename_i h; omega

theorem decodeKey_none_of_wt_ge6 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hd : decodeVarint bs = some (key, rest)) (hhi : (key >>> 32 != 0#64) = false)
    (hge6 : 6#64 ≤ key &&& 0x7#64) :
    decodeKey bs = none := by
  have hlt32 : key.toNat < 2 ^ 32 := by
    by_contra h
    have ht := (key_hi32_iff (key := key)).mpr (by omega)
    rw [ht] at hhi; cases hhi
  have hnone := wireType_ofNat_of_ge6 hge6
  rw [key_and7_toNat] at hnone
  simp only [decodeKey, hd, hnone]
  split <;> rfl

theorem decodeKey_none_of_tag0 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hd : decodeVarint bs = some (key, rest)) (hhi : (key >>> 32 != 0#64) = false)
    (hlt6 : key &&& 0x7#64 < 6#64) (htag0 : (key.truncate 32 >>> 3 == 0#32) = true) :
    decodeKey bs = none := by
  have hlt32 : key.toNat < 2 ^ 32 := by
    by_contra h
    have ht := (key_hi32_iff (key := key)).mpr (by omega)
    rw [ht] at hhi; cases hhi
  obtain ⟨wt, hwt, _⟩ := wireType_ofNat_of_lt6 hlt6
  rw [key_and7_toNat] at hwt
  obtain ⟨hdiv, hsh_eq⟩ := lsr_w_3_toNat hlt32
  rw [beq_iff_eq, hsh_eq] at htag0
  have hdiv0 : key.toNat / 8 = 0 := by rw [← hdiv, htag0]; rfl
  simp only [decodeKey, hd, hwt, hdiv0]
  split
  · rfl
  · rfl

theorem decodeKey_some_of_valid {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hd : decodeVarint bs = some (key, rest)) (hhi : (key >>> 32 != 0#64) = false)
    (hlt6 : key &&& 0x7#64 < 6#64) (htag_nz : (key.truncate 32 >>> 3 == 0#32) = false) :
    ∃ wt : WireType,
      key &&& 0x7#64 = BitVec.ofNat 64 wt.toNat ∧
      key.truncate 32 >>> 3 = BitVec.ofNat 32 (key.toNat / 8) ∧
      1 ≤ key.toNat / 8 ∧ key.toNat / 8 < 2 ^ 29 ∧
      decodeKey bs = some (((key.toNat / 8, wt), rest)) := by
  have hlt32 : key.toNat < 2 ^ 32 := by
    by_contra h
    have ht := (key_hi32_iff (key := key)).mpr (by omega)
    rw [ht] at hhi; cases hhi
  obtain ⟨wt, hwt, hv⟩ := wireType_ofNat_of_lt6 hlt6
  rw [key_and7_toNat] at hwt
  obtain ⟨hdiv, hsh_eq⟩ := lsr_w_3_toNat hlt32
  have hpos : 1 ≤ key.toNat / 8 := by
    by_contra h0
    have hz : key.toNat / 8 = 0 := by omega
    have hb0 : key.truncate 32 >>> 3 = 0#32 := by
      rw [hsh_eq]; apply BitVec.eq_of_toNat_eq; rw [hdiv, hz]; rfl
    rw [hb0] at htag_nz; simp at htag_nz
  have h29 : key.toNat / 8 < 2 ^ 29 := by
    change key.toNat / 8 < 536870912; omega
  have hsh_ofNat : key.truncate 32 >>> 3 = BitVec.ofNat 32 (key.toNat / 8) := by
    rw [hsh_eq]; apply BitVec.eq_of_toNat_eq
    rw [hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨wt, hv, hsh_ofNat, hpos, h29, ?_⟩
  simp only [decodeKey, hd, hwt]
  split
  · rename_i h; omega
  · split
    · rename_i h; omega
    · rfl

/-! ## 3. `P031` (`Chain::merge`) Frame Invariants -/

@[expose] def ChainSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 256#64 ∧
  r.x29 = (rb.sp - 256#64) + 160#64 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
             x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
             x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }

theorem chainSavedRegs_step {rb r1 r2 : MachineRegs}
    (hs : ChainSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 256#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 256#64) + 160#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    ChainSavedRegs rb r2 :=
  ⟨hsp, hx29, CalleeSavedPreserved.trans hs.2.2 hnext⟩

theorem chainSavedRegs_after_call {rb rMid rbRet : MachineRegs}
    (hs : ChainSavedRegs rb rMid) (hcall : CalleeSavedPreserved rMid rbRet) :
    ChainSavedRegs rb rbRet := by
  rcases hs with ⟨hsp, hx29, hcs⟩
  refine ⟨hcall.sp_eq.trans hsp, hcall.x29_eq.trans hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
    d8_eq := hcall.d8_eq.trans hcs.d8_eq, d9_eq := hcall.d9_eq.trans hcs.d9_eq,
    d10_eq := hcall.d10_eq.trans hcs.d10_eq, d11_eq := hcall.d11_eq.trans hcs.d11_eq,
    d12_eq := hcall.d12_eq.trans hcs.d12_eq, d13_eq := hcall.d13_eq.trans hcs.d13_eq,
    d14_eq := hcall.d14_eq.trans hcs.d14_eq, d15_eq := hcall.d15_eq.trans hcs.d15_eq }⟩

theorem chain_csp_of_epilogue {rb rMid rEnd : MachineRegs}
    (hs : ChainSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rb.x25 := by rfl) (hx26 : rEnd.x26 = rb.x26 := by rfl)
    (hx27 : rEnd.x27 = rb.x27 := by rfl) (hx28 : rEnd.x28 = rb.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd = rMid.simd := by rfl) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24, x25_eq := hx25, x26_eq := hx26,
    x27_eq := hx27, x28_eq := hx28, x29_eq := hx29, sp_eq := hsp,
    d8_eq := (congrArg (fun s => s.v8.truncate 64) hsimd).trans hcs.d8_eq,
    d9_eq := (congrArg (fun s => s.v9.truncate 64) hsimd).trans hcs.d9_eq,
    d10_eq := (congrArg (fun s => s.v10.truncate 64) hsimd).trans hcs.d10_eq,
    d11_eq := (congrArg (fun s => s.v11.truncate 64) hsimd).trans hcs.d11_eq,
    d12_eq := (congrArg (fun s => s.v12.truncate 64) hsimd).trans hcs.d12_eq,
    d13_eq := (congrArg (fun s => s.v13.truncate 64) hsimd).trans hcs.d13_eq,
    d14_eq := (congrArg (fun s => s.v14.truncate 64) hsimd).trans hcs.d14_eq,
    d15_eq := (congrArg (fun s => s.v15.truncate 64) hsimd).trans hcs.d15_eq }

@[expose] def ChainSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 256#64) subStack ∗
  ptsTo (rb.sp - 256#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 256#64 + 176#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 256#64 + 192#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 256#64 + 208#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 256#64 + 224#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 256#64 + 240#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def ChainMergePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (256 + chainMergeSubStack depth m) ∗
      match res with
      | some (ch', bs') =>
        ∃ₛ pa sa : Nat,
          ⌜rb'.x0 = 0#64 ∧ physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          ProtoChainOwn m.Block chainPtr .full ch' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗
          m.Heap pa sa
      | none =>
        ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
          ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          ProtoChainOwn m.Block chainPtr .full chErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗
          ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
          m.Heap pa sa

theorem chain_sub256_bound {n : Nat} {rb : MachineRegs} (hsp256 : 256 + n ≤ rb.sp.toNat) :
    (rb.sp - 256#64).toNat + 256 ≤ 2 ^ 64 := by
  have hle : (256#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 256 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt
  rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 256 + 256 ≤ 2 ^ 64; omega

theorem chain_fp_off48 (sp0 : BitVec 64) : (sp0 + 160#64) - 48#64 = sp0 + 112#64 := by bv_omega

end LibsignalBinary.Proofs.Protocol.SessionMerge2a
