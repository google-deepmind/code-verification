/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2b -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `Chain::merge` `MessageKey` Stack-Drop & Error Epilogues (`Protocol.SessionMerge2`)

Proves the `MessageKey` stack-drop sequence (`+0x73c..+0x7ac`) and error epilogues
(`+0x72c..+0x7b4`, `+0x988..+0x990`) of `prost::encoding::message::merge::<Chain, &mut &[u8]>`
(`P031`, `634i`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches ReachesAt
  sepConj_mono_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own ProstStackEntry ProstKindNonOwning
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk prostPushPhysAfter prostPushSlotsAfter
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn prostPushBudget_of_errLe prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeAtom ProtocolMergeExtDeps chainMergeSubStack chainMergeSubStack_bounds
  reaches_bind_framed reaches_materialize_any reaches_forget_any
  uninit_split ofNat64_eq_zero_iff freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok prostDecodeErrLe_of_inner0
  ChainSavedRegs ChainSavedArea ChainMergePost chain_sub256_bound
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2b (
  chain_sp0_aligned chainSavedRegs_upd chainSavedRegs_of_call
  chain_err_push_at_7ac chain_err_push_cap4_at_7ac
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] chainMergeSubStack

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

private theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2))
      (bupd_frame_r _ R))) hk

private theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_any bufPtr bs bs.length rfl
    (by sep_frame; exact Entails.rfl) ?_)
  have hm := (ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length)
    (by omega)).symm
  rw [show bs.length + (cap - bs.length) = cap by omega] at hm
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hm]; sep_frame) hk

set_option hygiene false in
local macro "drop_mk_vec_at" "(" callOff:num "," nextOff:num "," vecPtr:term "," bs:term "," rCur:ident "," hsCur:ident ")" : tactic => `(tactic|
  refine reaches_bind_framed
    (nextPc := pl.atomAddr chainMergeAtom.id + BitVec.ofNat 64 $nextOff)
    (A := ctx ∗ regsOwn $rCur ∗ StackBelow (rb.sp - 256#64) (chainMergeSubStack depth m) ∗
      RustVecU8Own m.Block $vecPtr .full $bs ∗ m.Heap paCur saCur)
    (Q := ∃ₛ rNext : MachineRegs,
      ⌜ChainSavedRegs rb rNext ∧ rNext.x23 = ($rCur).x23⌝ ∗
      regsOwn rNext ∗ StackBelow (rb.sp - 256#64) (chainMergeSubStack depth m) ∗
      ptsToUninit $vecPtr 24 ∗ m.Heap paCur saCur)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt
      have hsp_cur := ($hsCur).1; have hx29_cur := ($hsCur).2.1
      have hr_eq : $rCur = { $rCur with x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
        cases ($rCur:ident); dsimp at hsp_cur hx29_cur; subst hsp_cur hx29_cur; rfl
      rw [hr_eq]
      sym_open_inv [RustVecU8Own] as ⟨cap, bufPtr, _, hle, hc63, hp_ne, _⟩
      have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff h64).mp hcbz
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]
        exact chainSavedRegs_upd rOut $hsCur
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (Nat.le_of_lt h64) (by sep_frame; exact Entails.rfl) ?_
        have hven := hpl.no_veneers chainMergeAtom.id $callOff
        sym_steps
        sym_call (dealloc_no_refund_ok m bufPtr cap paCur saCur hpl hrt hm)
        have hcs_d : CalleeSavedPreserved _ _ := ‹_›
        have hs_d := chainSavedRegs_of_call $hsCur hcs_d
        try sym_steps to $nextOff
        refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]
        first
        | exact chainSavedRegs_upd rOut hs_d
        | (constructor; exact chainSavedRegs_upd rOut hs_d; exact hcs_d.x23_eq))
    ?_)

set_option maxHeartbeats 400000 in
/-- `+0x73c..+0x7ac`: drops all 4 `Vec<u8>`s of stack `MessageKey` at `sp + 8`, stores `errPtr` to
`[sp + 8]`, and sets registers `(x0..x4)` for `DecodeError::push("Chain", "message_keys")` at `+0x7ac`. -/
theorem drop_mk_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (errPtr : BitVec 64) (mk : ProtoMessageKeyData)
    (paCur saCur : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : ChainSavedRegs rb r) (hx23 : r.x23 = errPtr) :
    ReachesAt onExit (pl.atomAddr chainMergeAtom.id + 0x73c#64)
      (pl.atomAddr chainMergeAtom.id + 0x7ac#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 256#64) (chainMergeSubStack depth m) ∗
        ProtoMessageKeyOwn m.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗
        m.Heap paCur saCur)
      (∃ₛ r' : MachineRegs,
        ⌜ChainSavedRegs rb r' ∧
          r'.x0 = rb.sp - 256#64 + 8#64 ∧
          r'.x1 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id ∧
          r'.x2 = 5#64 ∧
          r'.x3 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom.id ∧
          r'.x4 = 12#64⌝ ∗
        regsOwn r' ∗
        StackBelow (rb.sp - 256#64) (chainMergeSubStack depth m) ∗
        ptsToU64 (rb.sp - 256#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 16#64) 144 ∗
        m.Heap paCur saCur) := by
  unfold ReachesAt
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hfree_le : m.freeStackNeed ≤ chainMergeSubStack depth m :=
    (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.2
  sym_open_inv [ProtoMessageKeyOwn] as ⟨pad4, _, hpad4⟩
  rw [show (rb.sp - 256#64 + 8#64) + 24#64 = rb.sp - 256#64 + 32#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 48#64 = rb.sp - 256#64 + 56#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 72#64 = rb.sp - 256#64 + 80#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 96#64 = rb.sp - 256#64 + 104#64 by bv_omega,
      show (rb.sp - 256#64 + 8#64) + 100#64 = rb.sp - 256#64 + 108#64 by bv_omega]
  drop_mk_vec_at (0x74c, 0x750, rb.sp - 256#64 + 8#64, mk.cipherKey, r, hs)
  sym_open_inv as ⟨r1, hs1, hx23_1⟩
  drop_mk_vec_at (0x760, 0x764, rb.sp - 256#64 + 32#64, mk.macKey, r1, hs1)
  sym_open_inv as ⟨r2, hs2, hx23_2⟩
  drop_mk_vec_at (0x774, 0x778, rb.sp - 256#64 + 56#64, mk.iv, r2, hs2)
  sym_open_inv as ⟨r3, hs3, hx23_3⟩
  drop_mk_vec_at (0x788, 0x78c, rb.sp - 256#64 + 80#64, mk.seed, r3, hs3)
  sym_open_inv as ⟨r4, hs4, hx23_4⟩
  have hx23_all : r4.x23 = errPtr := hx23_4.trans (hx23_3.trans (hx23_2.trans (hx23_1.trans hx23)))
  refine reaches_forget_any (rb.sp - 256#64 + 104#64) (leBytes32 mk.index) 4 (by simp [leBytes32])
    (by dsimp [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (rb.sp - 256#64 + 108#64) pad4 4 hpad4
    (by sep_frame; exact Entails.rfl) ?_
  have h24_split : ptsToUninit (rb.sp - 256#64 + 8#64) 24 =
      (ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 16#64) 16) := by
    have h := ptsToUninit_add (addr := rb.sp - 256#64 + 8#64) (m := 8) (n := 16) (by decide)
    rwa [show (rb.sp - 256#64 + 8#64) + 8#64 = rb.sp - 256#64 + 16#64 by bv_omega] at h
  rw [h24_split]
  have hsp_r4 := hs4.1; have hx29_r4 := hs4.2.1
  have hr4_eq : r4 = { r4 with x23 := errPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } := by
    cases r4; dsimp at hsp_r4 hx29_r4 hx23_all; subst hsp_r4 hx29_r4 hx23_all; rfl
  rw [hr4_eq]
  sym_steps
  sym_bind_regs rEnd
  have hm144 : ptsToUninit (rb.sp - 256#64 + 16#64) 144 =
      (ptsToUninit (rb.sp - 256#64 + 16#64) 16 ∗
       ptsToUninit (rb.sp - 256#64 + 32#64) 24 ∗
       ptsToUninit (rb.sp - 256#64 + 56#64) 24 ∗
       ptsToUninit (rb.sp - 256#64 + 80#64) 24 ∗
       ptsToUninit (rb.sp - 256#64 + 104#64) 4 ∗
       ptsToUninit (rb.sp - 256#64 + 108#64) 4 ∗
       ptsToUninit (rb.sp - 256#64 + 112#64) 48) := by
    rw [uninit_split (rb.sp - 256#64) 16 16 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 32 24 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 56 24 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 80 24 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 104 4 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 108 4 160 (by omega) (by omega)]
  sep_rw [Entails.of_eq hm144.symm]
  dsimp only [ptsToU64]
  sym_pack_post [rEnd]
  exact chainSavedRegs_upd rEnd hs4

/-- `+0x73c..+0x7b4`: drops all 4 `Vec<u8>`s of stack `MessageKey` at `sp + 8`, stores `r.x23 = errPtr`
to `sp + 8`, pushes `("Chain", "message_keys")`, and returns `Err`. -/
theorem chain_err_mk_drop_at_73c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx23 : r.x23 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x73c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn m.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 1 errPtr ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  dsimp only [ChainSavedArea]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (drop_mk_to_7ac m depth errPtr mk paCur saCur rb hsp hsp256 hd2 hpl hcode hrt hm hs hx23) ?_
  sym_open_inv as ⟨r', hs', hx0, hx1, hx2, hx3, hx4⟩
  refine Reaches.mono_pre ?_
    (chain_err_push_at_7ac (r := r') m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom.id) 12#64
      dq chCur bs res paCur saCur physOut slotsOut rb hsp hsp256 hd2 hres
      hpa128 hsa128 hpa hsa hpl hcode hext hs' hx0 hx1 hx2 hx3 hx4)
  dsimp only [ChainSavedArea]; sep_frame

private theorem chain_err_mk_from_at_734 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (kindBytes : List (BitVec 8))
    (mk : ProtoMessageKeyData) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx0 : r.x0 = rb.sp - 256#64 + 112#64) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x734#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn m.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsTo (rb.sp - 256#64 + 112#64) .full kindBytes ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hfrom_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv734 := hpl.no_veneers chainMergeAtom.id 0x734
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 256#64 + 112#64, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl]
  have h112_bd : (rb.sp - 256#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold varintErrPhys at hpa_in hpa; unfold varintErrSlots at hsa_in hsa
  have hpure : rb.sp - 256#64 + 112#64 = rb.sp - 256#64 + 112#64 ∧
      (rb.sp - 256#64 + 112#64).toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, h112_bd, hkind.1, by omega, by omega⟩
  sym_call (hext.prost_err_from_ok (rb.sp - 256#64 + 112#64) .full kindBytes paCur saCur)
  let errPtr := rb_ret.x0
  have hs_call := chainSavedRegs_of_call hs ‹_›
  sym_steps to 0x73c
  sym_bind_regs rCur
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 1 errPtr kindBytes hkind]
  refine reaches_forget_any (rb.sp - 256#64 + 112#64) kindBytes 48 hkind.1
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (chain_err_mk_drop_at_73c (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq mk chCur bs res
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp256 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hrt hm hext (chainSavedRegs_upd rCur hs_call) rfl)
  dsimp only [ChainSavedArea]; sep_frame

/-- `+0x72c..+0x7b4`: stores `r.x8 = kindWord` to `[x29 - 48]` (`sp + 112`), calls
`DecodeError::from`, moves `x0` to `x23`, drops stack `MessageKey`, and pushes
`("Chain", "message_keys")`. -/
theorem chain_err_mk_word_at_72c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr kindWord : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x72c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn m.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToUninit (rb.sp - 256#64 + 112#64) 48 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hu48 : ptsToUninit (rb.sp - 256#64 + 112#64) 48 =
      (ptsToUninit (rb.sp - 256#64 + 112#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 120#64) 40) :=
    uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)
  rw [hu48]
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := kindWord, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx8; subst hsp_r hx29_r hx8; rfl]
  sym_steps
  sym_bind_regs rCur
  refine reaches_materialize_any (rb.sp - 256#64 + 120#64) 40 (by sep_frame; exact Entails.rfl)
    fun tail40 htail40 => ?_
  have hcomb : (ptsTo (rb.sp - 256#64 + 112#64) .full (leBytes64 kindWord) ∗
      ptsTo (rb.sp - 256#64 + 120#64) .full tail40) =
      ptsTo (rb.sp - 256#64 + 112#64) .full (leBytes64 kindWord ++ tail40) := by
    have h := (ptsTo_append (addr := rb.sp - 256#64 + 112#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [leBytes64, htail40])).symm
    rwa [show (leBytes64 kindWord).length = 8 by simp,
      show (rb.sp - 256#64 + 112#64) + 8#64 = rb.sp - 256#64 + 120#64 by bv_omega] at h
  refine Reaches.mono_pre ?_
    (chain_err_mk_from_at_734 (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kindWord ++ tail40) mk chCur bs res paCur saCur physOut slotsOut rb
      hsp hsp256 hd2 hres (prostKindNonOwning_of_word tail40 htail40 hk11 hkw)
      hpa_in hsa_in hpa hsa hpl hcode hrt hm hext (chainSavedRegs_upd rCur hs)
      (by dsimp only [rCur]; bv_omega))
  dsimp only [ChainSavedArea]; rw [← hcomb]; sep_frame

/-- `+0x988..+0x990`: pushes `("MessageKey", field)` at `x29 - 48` (`sp + 112`), loads `x23`,
drops stack `MessageKey` (`+0x73c`), and pushes `("Chain", "message_keys")` (`+0x7ac`, `cap = 4`!). -/
theorem chain_err_mk_field_push_at_988 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (mk : ProtoMessageKeyData) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 256#64 + 112#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x988#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ProtoMessageKeyOwn m.Block (rb.sp - 256#64 + 8#64) .full mk ∗
        ptsToU64 (rb.sp - 256#64 + 112#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 120#64) 40 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErr0Own m.Block errPtr ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hpush_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hv988 := hpl.no_veneers chainMergeAtom.id 0x988
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 256#64 + 112#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rfl]
  sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hno⟩
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (cap := 0) (len := 0) (by decide) (fun _ => rfl) (fun h => absurd rfl h)
    (by simpa using hpa128) (by simpa using hsa128)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 256#64 + 112#64 = rb.sp - 256#64 + 112#64 ∧
      msgPtr = entry.msgPtr ∧ msgLen = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur :=
    ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 256#64 + 112#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hs_call := chainSavedRegs_of_call hs ‹_›
  rw [hcap4]
  sym_steps to 0x73c
  sym_bind_regs r0
  refine reaches_forget_any (rb.sp - 256#64 + 112#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hu48 : (ptsToUninit (rb.sp - 256#64 + 112#64) 8 ∗ ptsToUninit (rb.sp - 256#64 + 120#64) 40) =
      ptsToUninit (rb.sp - 256#64 + 112#64) 48 :=
    (uninit_split (rb.sp - 256#64) 112 8 160 (by omega) (by omega)).symm
  refine reaches_bind_framed
    (by sep_rw [Entails.of_eq hu48]; sep_frame; exact Entails.rfl)
    (drop_mk_to_7ac m depth errPtr mk
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur)
      rb hsp hsp256 hd2 hpl hcode hrt hm (chainSavedRegs_upd r0 hs_call) rfl) ?_
  sym_open_inv as ⟨r', hs', hx0', hx1', hx2', hx3', hx4'⟩
  refine Reaches.mono_pre ?_
    (chain_err_push_cap4_at_7ac (r := r') m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_51Atom.id) 12#64
      dq kindBytes [entry] chCur bs res
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur) physOut slotsOut rb
      hsp hsp256 hd2 hres hno rfl
      (by simp at hpa_post; omega) (by simp at hsa_post; omega)
      hpl hcode hext hs' hx0' hx1' hx2' hx3' hx4')
  dsimp only [ChainSavedArea]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge2
