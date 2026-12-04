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
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3d
import LibsignalBinary.Proofs.Protocol.SessionMerge3f
import LibsignalBinary.Proofs.Protocol.SessionMerge3h
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Unified `P031` (`Chain::merge`) `Ok` Epilogue & Outer Field Dispatch (`Protocol.SessionMerge3i`)

Proves unified `chain_ok_ret_at_0f0` (`+0x0f0..+0x10c`) and `chain_outer_field_at_1a8`
(`+0x1a8..+0x268`, `+0x828..+0x888`, delegating tag 3 to `SessionMerge3h.chain_tag3_at_268` and
tag 4 to `SessionMerge3f.chain_tag4_at_1e8`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3i

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP skipUnknownAt mergeChainField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (prostDecodeErrLe_of_err0)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom uninit_split
  ChainSavedRegs chain_csp_of_epilogue ChainSavedArea chain_sub256_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (chain_sp0_aligned chainSavedRegs_upd
  chainSavedRegs_of_call chain_err_ret_at_0f0 chain_err_push_at_7ac)
open LibsignalBinary.Proofs.Protocol.SessionMerge3d (false_of_slt32_false false_of_beq32_true
  false_of_bne32_false reaches_err0_nz)
open LibsignalBinary.Proofs.Protocol.SessionMerge3f (chain_tag4_at_1e8)
open LibsignalBinary.Proofs.Protocol.SessionMerge3h (chain_tag3_at_268)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  ChainCapMode ProtoChainModeOwn protoChainModeOwn_eq protoChainModeOwn_to_own pack_chain_mode_fields
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30
  ProtoMergeEnv ChainMergeUnifiedPost
  reaches_chain_err_from_tier0 reaches_chain_err_no_alloc
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_48Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_49Atom)

private theorem mov_w_wt_trunc8 (wt : WireType) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 wt.toNat))))).truncate 8 =
      BitVec.ofNat 8 wt.toNat := by cases wt <;> rfl

private theorem mov_w_trunc32 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 32 = v.truncate 32 := by
  ext i; simp

attribute [local simp]
  mov_w_wt_trunc8 mov_w_trunc32
  uSubBytesMergeSpec_frameX16 uSubBytesMergeSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

/-! ## 1. `Ok` Return Epilogue (`+0x0f0..+0x10c`) & Unknown-Tag Cost Lemma -/

/-- `+0x0f0..+0x10c`: unified `Ok` return epilogue (`r.x0 = 0#64`). -/
theorem chain_ok_ret_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (chCur : ProtoChainData) (bs cur : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hres : res = some (chCur, cur)) (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r) (hx0 : r.x0 = 0#64) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainModeOwn mode E.Block chainPtr .full chCur ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  dsimp only [ChainSavedArea, ChainMergeUnifiedPost]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := 0#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl
  rw [hr_eq]
  sym_steps; sym_stack_free; sym_bind_regs rEnd
  refine Carbon.Reaches.ret (rb0 := rb) (Q := fun rb' =>
    StackBelow rb.sp (256 + E.chainSubStack depth) ∗
    ⌜rb'.x0 = 0#64⌝ ∗
    ProtoChainModeOwn mode E.Block chainPtr .full chCur ∗
    ProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
    ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) rfl (chain_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_rw [E.Heap_mono hpa hsa]
  have hpack : (ProtoChainModeOwn mode E.Block chainPtr .full chCur ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) ⊢
      (⌜rEnd.x0 = 0#64⌝ ∗
      ProtoChainModeOwn mode E.Block chainPtr .full chCur ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) :=
    pure_sepConj_intro_left rfl Entails.rfl
  sep_rw [hpack]; sep_frame

private theorem chainField_unk_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    {d : Nat} {ch : ProtoChainData} {tag : Nat}
    {wt : WireType} {bs1 : List (BitVec 8)} (hge5 : 5 ≤ tag) :
    mergeChainField d ch tag wt bs1 = (skipUnknownAt (d - 1) tag wt bs1).map (fun r => (ch, r)) ∧
    E.chainFieldP mode d ch tag wt bs1 = E.errP ∧
    E.chainFieldS mode d ch tag wt bs1 = E.errS := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => exact ⟨rfl, rfl, rfl⟩

/-! ## 2. Outer `Chain` Field Dispatch (`chain_outer_field_at_1a8`) -/

set_option maxHeartbeats 400000 in
/-- `+0x1a8..+0x268` (`+0x828..+0x888`): unified merge of one decoded `(tag, wt)` field into `ch`
at `chainPtr`. -/
theorem chain_outer_field_at_1a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode) (depth tag : Nat) (wt : WireType)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (bs bs1 : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32) (_htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs1_le : bs1.length ≤ bs.length) (hbs1_drop : bs1 = bs.drop (bs.length - bs1.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_f : E.chainFieldP mode depth ch tag wt bs1 ≤ paCur)
    (hsa_f : E.chainFieldS mode depth ch tag wt bs1 ≤ saCur)
    (herr_none : mergeChainField depth ch tag wt bs1 = none → res = none)
    (herr_pa : mergeChainField depth ch tag wt bs1 = none →
      physOut ≤ paCur - E.chainFieldP mode depth ch tag wt bs1)
    (herr_sa : mergeChainField depth ch tag wt bs1 = none →
      slotsOut ≤ saCur - E.chainFieldS mode depth ch tag wt bs1)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : ChainSavedRegs rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hx1 : r.x1 = BitVec.zeroExtend 64 (BitVec.ofNat 32 tag))
    (hx19 : r.x19 = bufPtrPtr) (hx20 : r.x20 = chainPtr)
    (hx21 : r.x21.truncate 32 = BitVec.ofNat 32 (depth - 1))
    (hx22 : r.x22.truncate 32 = BitVec.ofNat 32 (depth - 2))
    (hx25 : r.x25 = rb.sp - 256#64 + 8#64) (hx26 : r.x26 = 1#64)
    (hk_ok : ∀ (rNext : MachineRegs) (ch' : ProtoChainData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeChainField depth ch tag wt bs1 = some (ch', bs2) →
      bs2.length ≤ bs.length → bs2 = bs.drop (bs.length - bs2.length) → ChainSavedRegs rb rNext →
      rNext.x19 = bufPtrPtr → rNext.x20 = chainPtr → rNext.x21 = r.x21 → rNext.x22 = r.x22 →
      rNext.x24 = r.x24 → rNext.x25 = rb.sp - 256#64 + 8#64 → rNext.x26 = 1#64 →
      paCur - E.chainFieldP mode depth ch tag wt bs1 ≤ paNext →
      saCur - E.chainFieldS mode depth ch tag wt bs1 ≤ saNext →
      Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x120#64)
        (ctx ∗ regsOwn rNext ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
          ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs2.length)) bs2 ∗
          ptsTo dataPtr dq bs ∗ E.Heap paNext saNext)
        (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb)) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x1a8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (E.chainSubStack depth) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (ChainMergeUnifiedPost E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256; have hsp_al := chain_sp0_aligned hsp hsp256
  have hst_bnds := E.chainSubStack_bounds depth hd2
  have hst_bytes := hst_bnds.2.2.2.1; have hst_skip1 := hst_bnds.2.2.2.2.1
  have hv1cc := hpl.no_veneers chainMergeAtom.id 0x1cc
  have hv240 := hpl.no_veneers chainMergeAtom.id 0x240
  have hv258 := hpl.no_veneers chainMergeAtom.id 0x258
  have hu160_s : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
        uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega), BitVec.add_zero]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x1 := BitVec.zeroExtend 64 (BitVec.ofNat 32 tag), x8 := BitVec.ofNat 64 wt.toNat,
      x19 := bufPtrPtr, x20 := chainPtr, x25 := rb.sp - 256#64 + 8#64, x26 := 1#64,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r; dsimp at hsp_r hx29_r hx1 hx8 hx19 hx20 hx25 hx26
    subst hsp_r hx29_r hx1 hx8 hx19 hx20 hx25 hx26; rfl
  rw [hr_eq]
  by_cases ht1 : tag = 1
  · subst ht1
    simp only [mergeChainField, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
    rw [protoChainModeOwn_eq]; sym_open_inv as ⟨hch104⟩
    dsimp only [ChainSavedArea]; sym_steps
    sym_call (E.sub_bytes_merge_ok wt chainPtr bufPtrPtr slicePtr
      dataPtr dq ch.senderRatchetKey bs bs1 paCur saCur)
    have hs_1 := chainSavedRegs_of_call hs ‹_›
    cases hres_m : mergeBytes wt bs1 with
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only
      sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
      rw [hx0_0]; sym_steps to 0x120; sym_bind_regs rNext
      have hpack := pack_chain_mode_fields mode E.Block chainPtr { ch with senderRatchetKey := valBs } hch104
      refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
        (hk_ok rNext { ch with senderRatchetKey := valBs } bs2
          (paCur - E.bytesP wt bs1) (saCur - E.bytesS wt bs1) (by rw [hres_m]; rfl)
          hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_1)
          rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
    | none =>
      dsimp only
      have hres_n := herr_none (by rw [hres_m]; rfl)
      have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
      refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
      sym_branch hcbnz
      · rw [hu160_s]; sym_steps to 0x7ac; sym_bind_regs rErr
        have hpack := Entails.trans (pack_chain_mode_fields mode E.Block chainPtr ch hch104)
          (protoChainModeOwn_to_own mode E.Block chainPtr .full ch)
        refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
          (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
          physOut slotsOut rb hres_n (by omega) (by omega) (by sep_frame; exact Entails.rfl)
          fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
        sep_rw [prostDecodeErrLe_of_err0 E.Block 1 rb_ret.x0]
        refine Reaches.mono_pre ?_
          (chain_err_push_at_7ac (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_48Atom.id) 18#64
            dq ch bs res paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres_n
            (by omega) (by omega) (by omega) (by omega) hpl hcode hext
            (chainSavedRegs_upd rErr hs_1) rfl rfl rfl rfl rfl)
        dsimp only [ChainSavedArea, ptsToU64]; rw [hSub, hBlk]; sep_rw [hpack]; sep_frame
      · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz
  · by_cases ht2 : tag = 2
    · subst ht2
      simp only [mergeChainField, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
      rw [protoChainModeOwn_eq]; sym_open_inv as ⟨hch104⟩
      dsimp only [ChainSavedArea]; sym_steps
      sym_call (E.sub_bytes_merge_ok wt (chainPtr + 24#64) bufPtrPtr slicePtr
        dataPtr dq ch.senderRatchetKeyPrivate bs bs1 paCur saCur)
      have hs_2 := chainSavedRegs_of_call hs ‹_›
      cases hres_m : mergeBytes wt bs1 with
      | some p =>
        rcases p with ⟨valBs, bs2⟩; dsimp only
        sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
        rw [hx0_0]; sym_steps to 0x120; sym_bind_regs rNext
        have hpack := pack_chain_mode_fields mode E.Block chainPtr
          { ch with senderRatchetKeyPrivate := valBs } hch104
        refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_rw [hpack]; sep_frame)
          (hk_ok rNext { ch with senderRatchetKeyPrivate := valBs } bs2
            (paCur - E.bytesP wt bs1) (saCur - E.bytesS wt bs1) (by rw [hres_m]; rfl)
            hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_2)
            rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _))
      | none =>
        dsimp only
        have hres_n := herr_none (by rw [hres_m]; rfl)
        have hpa_o := herr_pa (by rw [hres_m]; rfl); have hsa_o := herr_sa (by rw [hres_m]; rfl)
        refine reaches_err0_nz rb_ret.x0 (by sep_frame; exact Entails.rfl) fun herr_nz => ?_
        sym_branch hcbz
        · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
        · rw [hu160_s]; sym_steps to 0x7ac; sym_bind_regs rErr
          have hpack := Entails.trans (pack_chain_mode_fields mode E.Block chainPtr ch hch104)
            (protoChainModeOwn_to_own mode E.Block chainPtr .full ch)
          refine reaches_chain_err_from_tier0 E mode depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res
            (paCur - E.bytesP wt bs1 + E.errPushP) (saCur - E.bytesS wt bs1 + E.errPushS)
            physOut slotsOut rb hres_n (by omega) (by omega) (by sep_frame; exact Entails.rfl)
            fun mErr paE saE paFloorE saFloorE hBlk hSub hext _ hpaE hsaE => ?_
          sep_rw [prostDecodeErrLe_of_err0 E.Block 1 rb_ret.x0]
          refine Reaches.mono_pre ?_
            (chain_err_push_at_7ac (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
              (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
              (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_49Atom.id) 26#64
              dq ch bs res paE saE paFloorE saFloorE rb hsp (by rw [hSub]; exact hsp256) hd2 hres_n
              (by omega) (by omega) (by omega) (by omega) hpl hcode hext
              (chainSavedRegs_upd rErr hs_2) rfl rfl rfl rfl rfl)
          dsimp only [ChainSavedArea, ptsToU64]; rw [hSub, hBlk]; sep_rw [hpack]; sep_frame
    · by_cases ht3 : tag = 3
      · subst ht3
        simp only [mergeChainField, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
        dsimp only [ChainSavedArea]; sym_steps to 0x268; sym_bind_regs r3
        refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
          (chain_tag3_at_268 (r := r3) E mode depth wt chainPtr bufPtrPtr slicePtr dataPtr dq
            ch bs bs1 res paCur saCur physOut slotsOut rb hsp hsp256 hd2 hd32 hbs_cap hbnd
            hbs1_le hbs1_drop hpa_f hsa_f
            (fun hm => herr_none (by rw [hm]; rfl))
            (fun hm => herr_pa (by rw [hm]; rfl))
            (fun hm => herr_sa (by rw [hm]; rfl))
            hpl hcode (chainSavedRegs_upd r3 hs) rfl rfl rfl
            (by dsimp only [r3]; exact hx22) rfl rfl
            (fun rNext ck' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN
                h19N h20N h21N h22N h24N h25N h26N hpaN hsaN =>
              hk_ok rNext { ch with chainKey := some ck' } bs2 paN saN
                (by rw [hm_ok]; rfl) hbs2_le hbs2_drop hsN
                h19N h20N h21N h22N h24N h25N h26N hpaN hsaN))
      · by_cases ht4 : tag = 4
        · subst ht4
          simp only [mergeChainField, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS] at hpa_f hsa_f herr_none herr_pa herr_sa hk_ok
          dsimp only [ChainSavedArea]; sym_steps to 0x1e8; sym_bind_regs r4
          refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
            (chain_tag4_at_1e8 (r := r4) E mode depth wt chainPtr bufPtrPtr slicePtr dataPtr dq
              ch bs bs1 res paCur saCur physOut slotsOut rb hsp hsp256 hd2 hd32 hbs_cap hbnd
              hbs1_le hbs1_drop hlen_cap hpa_f hsa_f
              (fun hm => herr_none (by rw [hm]; rfl))
              (fun hm => herr_pa (by rw [hm]; rfl))
              (fun hm => herr_sa (by rw [hm]; rfl))
              hpl hcode hrt (chainSavedRegs_upd r4 hs) rfl rfl rfl
              (by dsimp only [r4]; exact hx22) rfl rfl
              (fun rNext mk' bs2 paN saN hm_ok hbs2_le hbs2_drop hsN
                  h19N h20N h21N h22N h24N h25N h26N hpaN hsaN =>
                hk_ok rNext { ch with messageKeys := ch.messageKeys ++ [mk'] } bs2 paN saN
                  (by rw [hm_ok]; rfl) hbs2_le hbs2_drop hsN
                  h19N h20N h21N h22N h24N h25N h26N hpaN hsaN))
        · obtain ⟨hunk_m, hunk_p, hunk_s⟩ := chainField_unk_eq E mode (d := depth) (ch := ch)
            (tag := tag) (wt := wt) (bs1 := bs1) (by omega)
          rw [hunk_p] at hpa_f herr_pa hk_ok; rw [hunk_s] at hsa_f herr_sa hk_ok
          dsimp only [ChainSavedArea]; sym_steps; sym_branch hgt2
          · sym_steps; sym_branch heq3
            · exact False.elim (false_of_beq32_true ht3 htag29 (by decide) heq3)
            · sym_steps; sym_branch hne4
              · sym_steps
                have hd1_lt : depth - 1 < 2 ^ 32 := by omega
                sym_call (E.sub_skip_field_ok wt tag (depth - 1) bufPtrPtr slicePtr
                  dataPtr dq bs bs1 paCur saCur)
                have hs_s := chainSavedRegs_of_call hs ‹_›
                cases hres_m : skipUnknownAt (depth - 1) tag wt bs1 with
                | some bs2 =>
                  dsimp only; sym_open_inv as ⟨hx0_0, hbs2_le, hbs2_drop⟩
                  rw [hx0_0]; sym_steps to 0x120; sym_bind_regs rNext
                  refine Reaches.mono_pre (by dsimp only [ChainSavedArea]; sep_frame)
                    (hk_ok rNext ch bs2 paCur saCur (by rw [hunk_m, hres_m]; rfl)
                      hbs2_le hbs2_drop (chainSavedRegs_upd rNext hs_s)
                      rfl rfl rfl rfl rfl rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _))
                | none =>
                  dsimp only; sym_open_inv as ⟨herr_nz⟩
                  have hres_n := herr_none (by rw [hunk_m, hres_m]; rfl)
                  have hpa_o := herr_pa (by rw [hunk_m, hres_m]; rfl)
                  have hsa_o := herr_sa (by rw [hunk_m, hres_m]; rfl)
                  have hsum := E.err_sum_eq
                  sym_branch hcbz
                  · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
                  · sym_steps to 0x0f0; sym_bind_regs rErr
                    have hch_own := protoChainModeOwn_to_own mode E.Block chainPtr .full ch
                    refine reaches_chain_err_no_alloc E mode depth chainPtr bufPtrPtr slicePtr
                      dataPtr dq bs res (paCur - E.err72P) (saCur - E.err72S) physOut slotsOut rb
                      hres_n (by omega) (by omega) (by sep_frame; exact Entails.rfl)
                      fun mErr paE saE paFloorE saFloorE hBlk hSub _ _ hpaE hsaE => ?_
                    sep_rw [prostDecodeErrLe_of_err0 E.Block 2 rb_ret.x0]
                    refine Reaches.mono_pre ?_
                      (chain_err_ret_at_0f0 (r := rErr) mErr depth chainPtr bufPtrPtr slicePtr
                        dataPtr rb_ret.x0 dq ch bs res paE saE paFloorE saFloorE rb
                        hsp (by rw [hSub]; exact hsp256) hres_n hpaE hsaE hcode
                        (chainSavedRegs_upd rErr hs_s) rfl)
                    dsimp only [ChainSavedArea]; rw [hSub, hBlk]; sep_rw [hch_own]; sep_frame
              · exact False.elim (false_of_bne32_false ht4 htag29 (by decide) hne4)
          · exact False.elim (false_of_slt32_false (k := 2) (by omega) htag29 (by decide) hgt2)

end LibsignalBinary.Proofs.Protocol.SessionMerge3i
