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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge2b
import LibsignalBinary.Proofs.Protocol.SessionMerge2
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Shared Varint Cursor Advances & `P031` `MessageKey` Field Dispatch (`Protocol.SessionMerge3d`)

1. Proves `fast1_cursor_advance` and `slice_varint_cursor_advance` (reused across all inline
   varint decode sites in `Chain::merge`, `SessionStructure::merge_field`, and
   `SessionRecord::deserialize`).
2. Proves `chain_mk_field_at_388` (`+0x388..+0x444`, `+0x8d8..+0x990` of `P031`) for
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoChainData
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP mergeInt32 skipUnknownAt mergeMessageKeyField
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  prostDecodeErrLe_of_err0 drop_chain cursor_chain_ptr ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeAtom uninit_split bv64_ofNat_sub ChainSavedRegs ChainSavedArea chain_sub256_bound
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (
  chain_sp0_aligned chainSavedRegs_upd chainSavedRegs_of_call
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2 (
  chain_err_mk_drop_at_73c chain_err_mk_field_push_at_988
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  ChainCapMode ProtoChainModeOwn protoChainModeOwn_to_own
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost reaches_chain_err_from_tier0
)
open LibsignalBinary.Generated.Protocol (
  cst4_off0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_93Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_110Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_111Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_112Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_113Atom
)

attribute [local simp]
  uSubInt32MergeSpec_frameX16 uSubInt32MergeSpec_frameX30
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

/-! ## 1. Reusable Varint Cursor-Advance & Tag-Comparison Helpers -/

theorem fast1_cursor_advance {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    rest.length < (b0 :: rest).length ∧ rest.length ≤ bs.length ∧
    rest = bs.drop (bs.length - rest.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full
        (leBytes64 ((dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) + 1#64) ++
         leBytes64 (BitVec.ofNat 64 (b0 :: rest).length - 1#64)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest) := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hsuf : rest.length ≤ (b0 :: rest).length ∧
      rest = (b0 :: rest).drop ((b0 :: rest).length - rest.length) := ⟨by simp, by simp⟩
  obtain ⟨hr_le, hr_drop⟩ := drop_chain hcur_le hdrop hsuf.1 hsuf.2
  have hptr : (dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) + 1#64 =
      dataPtr + BitVec.ofNat 64 (bs.length - rest.length) := by
    have h1 : (b0 :: rest).length - rest.length = 1 := by simp
    rw [← show BitVec.ofNat 64 ((b0 :: rest).length - rest.length) = 1#64 by rw [h1]]
    exact cursor_chain_ptr dataPtr hbs_lt64 hcur_le hsuf.1
  have hlen : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    rw [List.length_cons]
    exact bv64_ofNat_sub (by omega) (Nat.lt_of_le_of_lt hcur_le hbs_lt64)
  refine ⟨by simp, hr_le, hr_drop, ?_⟩
  rw [hptr, hlen, ptsToU64_pair_eq]; unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, sub_ptr_bound hbs_lt64 hbnd hr_le⟩ (by sep_frame)

theorem slice_varint_cursor_advance {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs cur cur' : List (BitVec 8)} {val : BitVec 64}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length))
    (hd : decodeVarint cur = some (val, cur')) :
    ¬ (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 (cur.length - cur'.length)) ∧
    cur'.length < cur.length ∧ cur'.length ≤ bs.length ∧
    cur' = bs.drop (bs.length - cur'.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full
        (leBytes64 ((dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) +
            BitVec.ofNat 64 (cur.length - cur'.length)) ++
         leBytes64 (BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length))) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur') := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  obtain ⟨_, hc'_lt, hc'_drop⟩ := decodeVarint_len_drop hd
  have hc'_le : cur'.length ≤ cur.length := Nat.le_of_lt hc'_lt
  obtain ⟨hr_le, hr_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
  have hnlt : ¬ (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 (cur.length - cur'.length)) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt (by omega)]; omega
  have hptr := cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le
  have hlen : BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length) =
      BitVec.ofNat 64 cur'.length := by
    rw [bv64_ofNat_sub (by omega) hcur_lt64, show cur.length - (cur.length - cur'.length) = cur'.length by omega]
  refine ⟨hnlt, hc'_lt, hr_le, hr_drop, ?_⟩
  rw [hptr, hlen, ptsToU64_pair_eq]; unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, sub_ptr_bound hbs_lt64 hbnd hr_le⟩ (by sep_frame)

theorem false_of_sle32_true {tag k : Nat} (hgt : k < tag) (hlt29 : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : BitVec.sle (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k) = true) : False := by
  have h31 : (2 : Nat) ^ 29 < 2 ^ 31 := by decide
  have h32 : (2 : Nat) ^ 29 < 2 ^ 32 := by decide
  unfold BitVec.sle BitVec.toInt at h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  simp only [decide_eq_true_eq] at h; omega

theorem false_of_slt32_false {tag k : Nat} (hgt : k < tag) (hlt29 : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 tag) = false) : False := by
  rw [← Bool.not_eq_true', ← BitVec.sle_eq_not_slt] at h
  exact false_of_sle32_true hgt hlt29 hk h

theorem false_of_beq32_true {tag k : Nat} (hne : tag ≠ k) (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : (BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = true) : False := by
  have h32 : (2 : Nat) ^ 29 < 2 ^ 32 := by decide
  rw [beq_iff_eq] at h
  have ht_eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht_eq
  exact hne ht_eq

theorem false_of_bne32_false {tag k : Nat} (hne : tag ≠ k) (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : (BitVec.ofNat 32 tag != BitVec.ofNat 32 k) = false) : False := by
  rw [bne_eq_false_iff_eq, ← beq_iff_eq] at h
  exact false_of_beq32_true hne ht hk h

theorem reaches_err0_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp} (boxPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstDecodeErr0Own block boxPtr ∗ F)
    (hk : boxPtr ≠ 0#64 → Reaches onExit pc (ProstDecodeErr0Own block boxPtr ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (prostDecodeErr0Own_peek_nz block boxPtr))) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

/-! ## 2. `P031` `MessageKey` Field Dispatch (`chain_mk_field_at_388`) -/

private theorem pack_protoMessageKey (block : BitVec 64 → Nat → SepProp) (sp0 : BitVec 64)
    (mk : ProtoMessageKeyData) (pad : List (BitVec 8))
    (h104 : (sp0 + 8#64).toNat + 104 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (RustVecU8Own block (sp0 + 8#64) .full mk.cipherKey ∗
     RustVecU8Own block (sp0 + 32#64) .full mk.macKey ∗
     RustVecU8Own block (sp0 + 56#64) .full mk.iv ∗
     RustVecU8Own block (sp0 + 80#64) .full mk.seed ∗
     ptsToU32 (sp0 + 104#64) .full mk.index ∗ ptsTo (sp0 + 108#64) .full pad) ⊢
    ProtoMessageKeyOwn block (sp0 + 8#64) .full mk := by
  unfold ProtoMessageKeyOwn
  let q : List (BitVec 8) → SepProp := fun pad' =>
    ⌜(sp0 + 8#64).toNat + 104 ≤ 2 ^ 64 ∧ pad'.length = 4⌝ ∗
    RustVecU8Own block (sp0 + 8#64) .full mk.cipherKey ∗
    RustVecU8Own block ((sp0 + 8#64) + 24#64) .full mk.macKey ∗
    RustVecU8Own block ((sp0 + 8#64) + 48#64) .full mk.iv ∗
    RustVecU8Own block ((sp0 + 8#64) + 72#64) .full mk.seed ∗
    ptsToU32 ((sp0 + 8#64) + 96#64) .full mk.index ∗ ptsTo ((sp0 + 8#64) + 100#64) .full pad'
  refine Entails.trans ?_ (sepExists_intro q pad); dsimp only [q]
  simp only [show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by bv_omega,
             show (sp0 + 8#64) + 48#64 = sp0 + 56#64 by bv_omega,
             show (sp0 + 8#64) + 72#64 = sp0 + 80#64 by bv_omega,
             show (sp0 + 8#64) + 96#64 = sp0 + 104#64 by bv_omega,
             show (sp0 + 8#64) + 100#64 = sp0 + 108#64 by bv_omega]
  exact pure_sepConj_intro_left ⟨h104, hpad⟩ Entails.rfl

private theorem mk_regs_eq {rb r : MachineRegs} {tag : Nat} {wt : WireType}
    {bufPtrPtr chainPtr : BitVec 64} (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat)
    (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr) (hx25 : r.x25 = rb.sp - 256#64 + 8#64) :
    r = { r with
          x0 := BitVec.ofNat 64 wt.toNat, x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag),
          x19 := bufPtrPtr, x20 := chainPtr, x25 := rb.sp - 256#64 + 8#64,
          x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
  have h1 := hs.1; have h2 := hs.2.1
  cases r; dsimp at h1 h2 hx0 hx1 hx19 hx20 hx25
  subst h1 h2 hx0 hx1 hx19 hx20 hx25; rfl

private theorem mkField_unk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    {d : Nat} {mk : ProtoMessageKeyData} {tag : Nat} {wt : WireType} {bs1 : List (BitVec 8)}
    (hge6 : 6 ≤ tag) :
    mergeMessageKeyField d mk tag wt bs1 = (skipUnknownAt d tag wt bs1).map (fun r => (mk, r)) ∧
    E.mkFieldP mk tag wt bs1 = E.errP ∧ E.mkFieldS mk tag wt bs1 = E.errS := by
  match tag with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => exact ⟨rfl, rfl, rfl⟩

section MkField

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
  (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (mk : ProtoMessageKeyData) (ch : ProtoChainData)
  (bs : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
  (physOut slotsOut : Nat) (rb : MachineRegs)

private theorem mk_bytes_err_to_988 {rErr : MachineRegs}
    (errPtr fieldPtr fieldLen : BitVec 64) (pad : List (BitVec 8)) (errPIn errSIn : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres_n : res = none)
    (hmk104 : (rb.sp - 256#64 + 8#64).toNat + 104 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hpa_o : physOut + E.errPushP ≤ errPIn) (hsa_o : slotsOut + E.errPushS ≤ errSIn)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb rErr)
    (hx0 : rErr.x0 = (rb.sp - 256#64 + 160#64) - 48#64)
    (hx1 : rErr.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_110Atom.id)
    (hx2 : rErr.x2 = 10#64) (hx3 : rErr.x3 = fieldPtr) (hx4 : rErr.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x988#64)
      (ctx ∗ regsOwn rErr ∗
        Carbon.StackBelow (rb.sp - 256#64) (E.chainSubStack depth) ∗
        ptsTo (rb.sp - 256#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 256#64 + 176#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (rb.sp - 256#64 + 192#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (rb.sp - 256#64 + 208#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 256#64 + 224#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 256#64 + 240#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 8#64) .full mk.cipherKey ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 32#64) .full mk.macKey ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 56#64) .full mk.iv ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 80#64) .full mk.seed ∗
        ptsToU32 (rb.sp - 256#64 + 104#64) .full mk.index ∗ ptsTo (rb.sp - 256#64 + 108#64) .full pad ∗
        ptsTo ((rb.sp - 256#64 + 160#64) - 48#64) .full (leBytes64 errPtr) ∗
        ptsToUninit (rb.sp - 256#64 + 120#64) 40 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errPIn errSIn)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
    errPIn errSIn physOut slotsOut rb hres_n hpa_o hsa_o (by sep_frame; exact Entails.rfl)
    fun mErr paE saE paFloorE saFloorE hBlk hSub hext hmErr hpaE hsaE => ?_
  refine Reaches.mono_pre ?_
    (chain_err_mk_field_push_at_988 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_110Atom.id) 10#64 fieldPtr fieldLen
      dq mk ch bs res paE saE paFloorE saFloorE rb
      hsp (by rw [hSub]; exact hsp256) hd2 hres_n (by omega) (by omega) (by omega) (by omega)
      hpl hcode hrt hmErr hext hs (by rw [hx0]; bv_omega) hx1 hx2 hx3 hx4)
  dsimp only [ChainSavedArea, ptsToU64]
  rw [show (rb.sp - 256#64 + 160#64) - 48#64 = rb.sp - 256#64 + 112#64 by bv_omega, hSub, hBlk]
  sep_rw [pack_protoMessageKey E.Block (rb.sp - 256#64) mk pad hmk104 hpad4]
  sep_rw [protoChainModeOwn_to_own mode E.Block chainPtr .full ch]; sep_frame

variable (tag : Nat) (wt : WireType) (bs1 : List (BitVec 8)) (paCur saCur : Nat)

private def MkFieldCont (r : MachineRegs) : Prop :=
  ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
    mergeMessageKeyField (depth - 2) mk tag wt bs1 = some (mk', bs2) →
    bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
    ChainSavedRegs rb rNext →
    rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
    rNext.x24 = r.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = r.x26 → rNext.x28 = r.x28 →
    paCur - E.mkFieldP mk tag wt bs1 ≤ paNext → saCur - E.mkFieldS mk tag wt bs1 ≤ saNext →
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
      (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk' ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

private def MkFieldGoal (r : MachineRegs) : Prop :=
  rb.sp.toNat % 16 = 0 → 256 + E.chainSubStack depth ≤ rb.sp.toNat → 2 ≤ depth →
  bs.length ≤ PROTO_LEN_CAP → dataPtr.toNat + bs.length ≤ 2 ^ 64 →
  bs1.length ≤ bs.length → bs1 = bs.drop (bs.length - bs1.length) →
  E.mkFieldP mk tag wt bs1 ≤ paCur → E.mkFieldS mk tag wt bs1 ≤ saCur →
  (mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → res = none) →
  (mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → physOut ≤ paCur - E.mkFieldP mk tag wt bs1) →
  (mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → slotsOut ≤ saCur - E.mkFieldS mk tag wt bs1) →
  ProtocolPlacementCore pl → (ctx ⊢ CodeAtomLoaded chainMergeAtom pl) →
  (ctx ⊢ RuntimeLoadedCtx pl) → ChainSavedRegs rb r →
  r.x0 = BitVec.ofNat 64 wt.toNat → r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag) →
  r.x19 = bufPtrPtr → r.x20 = chainPtr → r.x25 = rb.sp - 256#64 + 8#64 →
  MkFieldCont E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur r →
  Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x388#64)
    (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
      ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
      ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
      ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
    (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)

private theorem mk_ok_repack {r rNext : MachineRegs} {mk' : ProtoMessageKeyData}
    {pad bs2 : List (BitVec 8)} {paNext saNext : Nat}
    (hk_ok : MkFieldCont E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur r)
    (hm : mergeMessageKeyField (depth - 2) mk tag wt bs1 = some (mk', bs2))
    (hbs2_le : bs2.length ≤ bs.length) (hbs2_drop : bs2 = bs.drop (bs.length - bs2.length))
    (hmk104 : (rb.sp - 256#64 + 8#64).toNat + 104 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
    (hs : ChainSavedRegs rb rNext)
    (hx19 : rNext.x19 = bufPtrPtr) (hx20 : rNext.x20 = chainPtr) (hx21 : rNext.x21 = r.x21)
    (hx22 : rNext.x22 = r.x22) (hx24 : rNext.x24 = r.x24) (hx25 : rNext.x25 = rb.sp - 256#64 + 8#64)
    (hx26 : rNext.x26 = r.x26) (hx28 : rNext.x28 = r.x28)
    (hpa : paCur - E.mkFieldP mk tag wt bs1 ≤ paNext) (hsa : saCur - E.mkFieldS mk tag wt bs1 ≤ saNext) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
      (ctx ∗ regsOwn rNext ∗
        Carbon.StackBelow (rb.sp - 256#64) (E.chainSubStack depth) ∗
        ptsTo (rb.sp - 256#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 256#64 + 176#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (rb.sp - 256#64 + 192#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (rb.sp - 256#64 + 208#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 256#64 + 224#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 256#64 + 240#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 8#64) .full mk'.cipherKey ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 32#64) .full mk'.macKey ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 56#64) .full mk'.iv ∗
        RustVecU8Own E.Block (rb.sp - 256#64 + 80#64) .full mk'.seed ∗
        ptsToU32 (rb.sp - 256#64 + 104#64) .full mk'.index ∗ ptsTo (rb.sp - 256#64 + 108#64) .full pad ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  refine Reaches.mono_pre ?_
    (hk_ok rNext mk' bs2 paNext saNext hm hbs2_le hbs2_drop hs hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx28 hpa hsa)
  dsimp only [ChainSavedArea]; sep_rw [pack_protoMessageKey E.Block (rb.sp - 256#64) mk' pad hmk104 hpad4]; sep_frame

set_option maxHeartbeats 400000 in
private theorem chain_mk_field_12 {r : MachineRegs} (htag12 : tag = 1 ∨ tag = 2) :
    MkFieldGoal E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur r := by
  intro hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f
    herr_none herr_pa herr_sa hpl hcode hrt hs hx0 hx1 hx19 hx20 hx25 hk_ok
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_i32 := hst_bnds.2.2.1; have hst_bytes := hst_bnds.2.2.2.1
  have hv3d8 := hpl.no_veneers chainMergeAtom.id 0x3d8; have hv420 := hpl.no_veneers chainMergeAtom.id 0x420
  have hwt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
  rw [mk_regs_eq hs hx0 hx1 hx19 hx20 hx25]
  sym_open_inv [ProtoMessageKeyOwn] as ⟨pad, hmk104, hpad4⟩
  simp only [show (rb.sp - 256#64 + 8#64) + 24#64 = rb.sp - 256#64 + 32#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 72#64 = rb.sp - 256#64 + 80#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 100#64 = rb.sp - 256#64 + 108#64 by bv_omega]
  dsimp only [ChainSavedArea]
  rcases htag12 with rfl | rfl
  · simp only [mergeMessageKeyField, ProtoMergeEnv.mkFieldP, ProtoMergeEnv.mkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa
    sym_steps
    have h104_4 : (rb.sp - 256#64 + 104#64).toNat + 4 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have hpure_1 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 ∧ bufPtrPtr = bufPtrPtr ∧
        (rb.sp - 256#64 + 104#64).toNat + 4 ≤ 2 ^ 64 ∧ bs1.length ≤ bs.length ∧
        bs1 = bs.drop (bs.length - bs1.length) ∧ bs.length ≤ PROTO_LEN_CAP ∧
        dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ E.errP ≤ paCur ∧ E.errS ≤ saCur :=
      ⟨hwt8, by bv_omega, rfl, h104_4, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
    sym_call (E.sub_int32_merge_ok wt (rb.sp - 256#64 + 104#64) bufPtrPtr slicePtr dataPtr dq mk.index bs bs1 paCur saCur)
    have hs_1 := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeInt32 wt bs1 with
    | some p =>
      rcases p with ⟨val, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
      exact Reaches.mono_pre (by sep_frame)
        (mk_ok_repack (mk' := { mk with index := val }) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb 1 wt bs1 paCur saCur
          hk_ok (by rw [mergeMessageKeyField, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
          (chainSavedRegs_upd rNext hs_1) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl); have hpa_o := herr_pa (by rw [hres_m]; rfl)
      have hsa_o := herr_sa (by rw [hres_m]; rfl); have hsum := E.err_sum_eq
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)]
        sym_steps to 0x988; sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (mk_bytes_err_to_988 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb
            rb_ret.x0 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_93Atom.id) 5#64 pad
            (paCur - E.err72P) (saCur - E.err72S) hsp hsp256 hd2 hres_n hmk104 hpad4
            (by omega) (by omega) hpl hcode hrt (chainSavedRegs_upd rErr hs_1) rfl rfl rfl rfl rfl)
      · exact absurd (by simpa using hcbnz) herr_nz
  · simp only [mergeMessageKeyField, ProtoMergeEnv.mkFieldP, ProtoMergeEnv.mkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa
    sym_steps
    have hpure_b : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        rb.sp - 256#64 + 8#64 = rb.sp - 256#64 + 8#64 ∧ bufPtrPtr = bufPtrPtr ∧
        bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
        bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        E.bytesP wt bs1 ≤ paCur ∧ E.bytesS wt bs1 ≤ saCur :=
      ⟨hwt8, rfl, rfl, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
    sym_call (E.sub_bytes_merge_ok wt (rb.sp - 256#64 + 8#64) bufPtrPtr slicePtr dataPtr dq mk.cipherKey bs bs1 paCur saCur)
    have hs_b := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
      exact Reaches.mono_pre (by sep_frame)
        (mk_ok_repack (mk' := { mk with cipherKey := valBs }) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb 2 wt bs1 paCur saCur
          hk_ok (by rw [mergeMessageKeyField, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
          (chainSavedRegs_upd rNext hs_b) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl); have hpa_o := herr_pa (by rw [hres_m]; rfl)
      have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)]
        sym_steps to 0x988; sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (mk_bytes_err_to_988 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb
            rb_ret.x0 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_111Atom.id) 10#64 pad
            (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
            hsp hsp256 hd2 hres_n hmk104 hpad4 (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs_b) rfl rfl rfl rfl rfl)
      · exact absurd (by simpa using hcbnz) herr_nz

set_option maxHeartbeats 400000 in
private theorem chain_mk_field_34 {r : MachineRegs} (htag34 : tag = 3 ∨ tag = 4) :
    MkFieldGoal E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur r := by
  intro hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f
    herr_none herr_pa herr_sa hpl hcode hrt hs hx0 hx1 hx19 hx20 hx25 hk_ok
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bytes := (E.chainSubStack_bounds depth hd2).2.2.2.1
  have hv3f0 := hpl.no_veneers chainMergeAtom.id 0x3f0; have hv408 := hpl.no_veneers chainMergeAtom.id 0x408
  have hwt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
  rw [mk_regs_eq hs hx0 hx1 hx19 hx20 hx25]
  sym_open_inv [ProtoMessageKeyOwn] as ⟨pad, hmk104, hpad4⟩
  simp only [show (rb.sp - 256#64 + 8#64) + 24#64 = rb.sp - 256#64 + 32#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 72#64 = rb.sp - 256#64 + 80#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 100#64 = rb.sp - 256#64 + 108#64 by bv_omega]
  dsimp only [ChainSavedArea]
  rcases htag34 with rfl | rfl
  · simp only [mergeMessageKeyField, ProtoMergeEnv.mkFieldP, ProtoMergeEnv.mkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa
    sym_steps
    have hpure_b : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        (rb.sp - 256#64 + 8#64) + 24#64 = rb.sp - 256#64 + 32#64 ∧ bufPtrPtr = bufPtrPtr ∧
        bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
        bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        E.bytesP wt bs1 ≤ paCur ∧ E.bytesS wt bs1 ≤ saCur :=
      ⟨hwt8, by bv_omega, rfl, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
    sym_call (E.sub_bytes_merge_ok wt (rb.sp - 256#64 + 32#64) bufPtrPtr slicePtr dataPtr dq mk.macKey bs bs1 paCur saCur)
    have hs_b := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
      exact Reaches.mono_pre (by sep_frame)
        (mk_ok_repack (mk' := { mk with macKey := valBs }) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb 3 wt bs1 paCur saCur
          hk_ok (by rw [mergeMessageKeyField, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
          (chainSavedRegs_upd rNext hs_b) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl); have hpa_o := herr_pa (by rw [hres_m]; rfl)
      have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)]
        sym_steps to 0x988; sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (mk_bytes_err_to_988 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb
            rb_ret.x0 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_112Atom.id) 7#64 pad
            (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
            hsp hsp256 hd2 hres_n hmk104 hpad4 (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs_b) rfl rfl rfl rfl rfl)
      · exact absurd (by simpa using hcbnz) herr_nz
  · simp only [mergeMessageKeyField, ProtoMergeEnv.mkFieldP, ProtoMergeEnv.mkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa
    sym_steps
    have hpure_b : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 ∧ bufPtrPtr = bufPtrPtr ∧
        bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
        bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        E.bytesP wt bs1 ≤ paCur ∧ E.bytesS wt bs1 ≤ saCur :=
      ⟨hwt8, by bv_omega, rfl, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
    sym_call (E.sub_bytes_merge_ok wt (rb.sp - 256#64 + 56#64) bufPtrPtr slicePtr dataPtr dq mk.iv bs bs1 paCur saCur)
    have hs_b := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
      exact Reaches.mono_pre (by sep_frame)
        (mk_ok_repack (mk' := { mk with iv := valBs }) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb 4 wt bs1 paCur saCur
          hk_ok (by rw [mergeMessageKeyField, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
          (chainSavedRegs_upd rNext hs_b) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl); have hpa_o := herr_pa (by rw [hres_m]; rfl)
      have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)]
        sym_steps to 0x988; sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (mk_bytes_err_to_988 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb
            rb_ret.x0 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_113Atom.id) 2#64 pad
            (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
            hsp hsp256 hd2 hres_n hmk104 hpad4 (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs_b) rfl rfl rfl rfl rfl)
      · exact absurd (by simpa using hcbnz) herr_nz

set_option maxHeartbeats 400000 in
private theorem chain_mk_field_ge5 {r : MachineRegs}
    (hd32 : depth < 2 ^ 32) (htag5 : 5 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2)) :
    MkFieldGoal E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur r := by
  intro hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f
    herr_none herr_pa herr_sa hpl hcode hrt hs hx0 hx1 hx19 hx20 hx25 hk_ok
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_bytes := hst_bnds.2.2.2.1; have hst_skip2 := hst_bnds.2.2.2.2.2.1
  have hv3b0 := hpl.no_veneers chainMergeAtom.id 0x3b0; have hv438 := hpl.no_veneers chainMergeAtom.id 0x438
  have hwt8 : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl
  rw [mk_regs_eq hs hx0 hx1 hx19 hx20 hx25]
  sym_open_inv [ProtoMessageKeyOwn] as ⟨pad, hmk104, hpad4⟩
  simp only [show (rb.sp - 256#64 + 8#64) + 24#64 = rb.sp - 256#64 + 32#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 72#64 = rb.sp - 256#64 + 80#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega,
             show (rb.sp - 256#64 + 8#64) + 100#64 = rb.sp - 256#64 + 108#64 by bv_omega]
  dsimp only [ChainSavedArea]
  by_cases h5 : tag = 5
  · subst h5
    simp only [mergeMessageKeyField, ProtoMergeEnv.mkFieldP, ProtoMergeEnv.mkFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa
    sym_steps
    have hpure_b : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        (rb.sp - 256#64 + 8#64) + 72#64 = rb.sp - 256#64 + 80#64 ∧ bufPtrPtr = bufPtrPtr ∧
        bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
        bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        E.bytesP wt bs1 ≤ paCur ∧ E.bytesS wt bs1 ≤ saCur :=
      ⟨hwt8, by bv_omega, rfl, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
    sym_call (E.sub_bytes_merge_ok wt (rb.sp - 256#64 + 80#64) bufPtrPtr slicePtr dataPtr dq mk.seed bs bs1 paCur saCur)
    have hs_b := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
      exact Reaches.mono_pre (by sep_frame)
        (mk_ok_repack (mk' := { mk with seed := valBs }) E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb 5 wt bs1 paCur saCur
          hk_ok (by rw [mergeMessageKeyField, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
          (chainSavedRegs_upd rNext hs_b) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl); have hpa_o := herr_pa (by rw [hres_m]; rfl)
      have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)]
        sym_steps to 0x988; sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (mk_bytes_err_to_988 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb
            rb_ret.x0 (pl.atomAddr cst4_off0Atom.id) 4#64 pad
            (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
            hsp hsp256 hd2 hres_n hmk104 hpad4 (by omega) (by omega)
            hpl hcode hrt (chainSavedRegs_upd rErr hs_b) rfl rfl rfl rfl rfl)
      · exact absurd (by simpa using hcbnz) herr_nz
  · obtain ⟨hunk_m, hunk_p, hunk_s⟩ := mkField_unk_eq E (d := depth - 2) (mk := mk) (tag := tag) (wt := wt) (bs1 := bs1) (by omega)
    rw [hunk_p] at hpa_f herr_pa; rw [hunk_s] at hsa_f herr_sa
    sym_steps; sym_branch hle2
    · exact False.elim (false_of_sle32_true (k := 2) (by omega) htag29 (by decide) hle2)
    · sym_steps; sym_branch heq3
      · exact False.elim (false_of_beq32_true (k := 3) (by omega) htag29 (by decide) heq3)
      · sym_steps; sym_branch heq4
        · exact False.elim (false_of_beq32_true (k := 4) (by omega) htag29 (by decide) heq4)
        · sym_steps; sym_branch hne5
          · sym_steps
            have hpure_s : (BitVec.ofNat 64 wt.toNat).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
                (BitVec.zeroExtend 64 (BitVec.ofNat 32 tag)).truncate 32 = BitVec.ofNat 32 tag ∧
                bufPtrPtr = bufPtrPtr ∧
                (BitVec.zeroExtend 64 (BitVec.truncate 32 r.x22)).truncate 32 = BitVec.ofNat 32 (depth - 2) ∧
                tag < 2 ^ 29 ∧ depth - 2 < 2 ^ 32 ∧ bs1.length ≤ bs.length ∧
                bs1 = bs.drop (bs.length - bs1.length) ∧ bs.length ≤ PROTO_LEN_CAP ∧
                dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ E.errP ≤ paCur ∧ E.errS ≤ saCur :=
              ⟨hwt8, by simp, rfl, by rw [hx22]; bv_omega, htag29, by omega, hbs1_le, hbs1_drop, hbs_cap, hbnd, hpa_f, hsa_f⟩
            sym_call (E.sub_skip_field_ok wt tag (depth - 2) bufPtrPtr slicePtr dataPtr dq bs bs1 paCur saCur)
            have hs_s := chainSavedRegs_of_call hs ‹_›
            cases hres_m : skipUnknownAt (depth - 2) tag wt bs1 with
            | some bs2 =>
              dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
              rw [hx0_0]; sym_steps to 0x300; sym_bind_regs rNext
              exact Reaches.mono_pre (by sep_frame)
                (mk_ok_repack E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur
                  hk_ok (by rw [hunk_m, hres_m]; rfl) hbs2_le hbs2_drop hmk104 hpad4
                  (chainSavedRegs_upd rNext hs_s) rfl rfl rfl rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
            | none =>
              dsimp only; sym_open_inv as ⟨herr_nz⟩
              have hnone_unk : mergeMessageKeyField (depth - 2) mk tag wt bs1 = none := by rw [hunk_m, hres_m]; rfl
              have hres_n := herr_none hnone_unk; have hpa_o := herr_pa hnone_unk
              have hsa_o := herr_sa hnone_unk; have hsum := E.err_sum_eq
              sym_steps; sym_branch hcbz
              · exact absurd (by simpa using hcbz) herr_nz
              · sym_steps to 0x73c; sym_bind_regs rErr
                refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr
                  dq bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb hres_n
                  (by omega) (by omega) (by sep_frame; exact Entails.rfl)
                  fun mErr paE saE paFloorE saFloorE hBlk hSub hext hmErr hpaE hsaE => ?_
                sep_rw [prostDecodeErrLe_of_err0 E.Block 1 rb_ret.x0]
                refine Reaches.mono_pre ?_
                  (chain_err_mk_drop_at_73c (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr
                    rb_ret.x0 dq mk ch bs res paE saE paFloorE saFloorE rb
                    hsp (by rw [hSub]; exact hsp256) hd2 hres_n (by omega) (by omega) (by omega) (by omega)
                    hpl hcode hrt hmErr hext (chainSavedRegs_upd rErr hs_s) rfl)
                dsimp only [ChainSavedArea]; rw [hSub, hBlk]
                sep_rw [pack_protoMessageKey E.Block (rb.sp - 256#64) mk pad hmk104 hpad4]
                sep_rw [protoChainModeOwn_to_own mode E.Block chainPtr .full ch]; sep_frame
          · exact False.elim (false_of_bne32_false (k := 5) (by omega) htag29 (by decide) hne5)

end MkField

/-- `+0x388..+0x444` (`+0x8d8..+0x990`): unified merge of one decoded `(tag, wt)` field into
stack `mk` at `sp0 + 8`. -/
theorem chain_mk_field_at_388 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth tag : Nat) (wt : WireType)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData)
    (bs bs1 : List (BitVec 8)) (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32) (htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hpa_f : E.mkFieldP mk tag wt bs1 ≤ paCur) (hsa_f : E.mkFieldS mk tag wt bs1 ≤ saCur)
    (herr_none : mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → res = none)
    (herr_pa : mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → physOut ≤ paCur - E.mkFieldP mk tag wt bs1)
    (herr_sa : mergeMessageKeyField (depth - 2) mk tag wt bs1 = none → slotsOut ≤ saCur - E.mkFieldS mk tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2)) (hx25 : r.x25 = rb.sp - 256#64 + 8#64)
    (hk_ok : ∀ (rNext : MachineRegs) (mk' : ProtoMessageKeyData) (bs2 : List (BitVec 8))
        (paNext saNext : Nat),
      mergeMessageKeyField (depth - 2) mk tag wt bs1 = some (mk', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) →
      ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = r.x26 → rNext.x28 = r.x28 →
      paCur - E.mkFieldP mk tag wt bs1 ≤ paNext → saCur - E.mkFieldS mk tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x300#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk' ∗
          ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x388#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗ ProtoMessageKeyOwn E.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  by_cases h12 : tag = 1 ∨ tag = 2
  · exact chain_mk_field_12 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur h12
      hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hrt hs hx0 hx1 hx19 hx20 hx25 hk_ok
  · by_cases h34 : tag = 3 ∨ tag = 4
    · exact chain_mk_field_34 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur h34
        hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hrt hs hx0 hx1 hx19 hx20 hx25 hk_ok
    · exact chain_mk_field_ge5 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq mk ch bs res physOut slotsOut rb tag wt bs1 paCur saCur
        hd32 (by omega) htag29 hx22 hsp hsp256 hd2 hbs_cap hbnd hbs1_le hbs1_drop hpa_f hsa_f herr_none herr_pa herr_sa hpl hcode hrt hs
        hx0 hx1 hx19 hx20 hx25 hk_ok

end LibsignalBinary.Proofs.Protocol.SessionMerge3d
