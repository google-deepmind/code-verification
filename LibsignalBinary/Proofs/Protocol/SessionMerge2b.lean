/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `Chain::merge` Outer & `ChainKey` Error Epilogues (`Protocol.SessionMerge2b`)

Proves shared outer and `ChainKey` error epilogues (`+0x0e4..+0x10c`, `+0x6f0..+0x71c`,
`+0x7ac..+0x7b4`, `+0x81c..+0x824`) of `prost::encoding::message::merge::<Chain, &mut &[u8]>`
(`P031`, `634i`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProstStackEntry ProstKindNonOwning
  ProstDecodeErrorInnerOwn ProtoChainData ProtoChainOwn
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
  reaches_perm_from_2nd reaches_materialize_any reaches_forget_any uninit_split
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  ChainSavedRegs chainSavedRegs_after_call chain_csp_of_epilogue
  ChainSavedArea ChainMergePost chain_sub256_bound
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_50Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30

attribute [local irreducible] chainMergeSubStack

theorem chain_sp0_aligned {n : Nat} {rb : MachineRegs}
    (hsp : rb.sp.toNat % 16 = 0) (hsp256 : 256 + n ≤ rb.sp.toNat) :
    (rb.sp - 256#64).toNat % 16 = 0 := by
  have hle : (256#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 256 ≤ rb.sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 256) % 16 = 0; omega

theorem chainSavedRegs_upd {rb r1 : MachineRegs} (r2 : MachineRegs)
    (hs : ChainSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 256#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 256#64) + 160#64 := by rfl)
    (hsimd : r2.simd = r1.simd := by rfl) :
    ChainSavedRegs rb r2 := by
  rcases hs with ⟨_, _, hcs⟩
  exact ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
    d8_eq := (congrArg (fun s => s.v8.truncate 64) hsimd).trans hcs.d8_eq,
    d9_eq := (congrArg (fun s => s.v9.truncate 64) hsimd).trans hcs.d9_eq,
    d10_eq := (congrArg (fun s => s.v10.truncate 64) hsimd).trans hcs.d10_eq,
    d11_eq := (congrArg (fun s => s.v11.truncate 64) hsimd).trans hcs.d11_eq,
    d12_eq := (congrArg (fun s => s.v12.truncate 64) hsimd).trans hcs.d12_eq,
    d13_eq := (congrArg (fun s => s.v13.truncate 64) hsimd).trans hcs.d13_eq,
    d14_eq := (congrArg (fun s => s.v14.truncate 64) hsimd).trans hcs.d14_eq,
    d15_eq := (congrArg (fun s => s.v15.truncate 64) hsimd).trans hcs.d15_eq }⟩

theorem chainSavedRegs_of_call {rb r1 rMid rbRet : MachineRegs}
    (hs : ChainSavedRegs rb r1) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 256#64 := by first | rfl | exact hs.1)
    (hx29 : rMid.x29 = (rb.sp - 256#64) + 160#64 := by first | rfl | exact hs.2.1)
    (hsimd : rMid.simd = r1.simd := by rfl) :
    ChainSavedRegs rb rbRet :=
  chainSavedRegs_after_call (chainSavedRegs_upd rMid hs hsp hx29 hsimd) hcall

/-- `+0x0f0..+0x10c`: shared `Err` return epilogue (`r.x0 = errPtr`). -/
theorem chain_err_ret_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64) (dq : Dfrac)
    (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hres : res = none) (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hs : ChainSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 errPtr ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  dsimp only [ChainSavedArea, ChainMergePost]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := errPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl]
  sym_steps; sym_stack_free
  sym_bind_regs rEnd
  refine Carbon.Reaches.ret (rb0 := rb) (Q := fun rb' =>
    StackBelow rb.sp (256 + chainMergeSubStack depth m) ∗
    (∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
      ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
      ProtoChainOwn m.Block chainPtr .full chErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
      m.Heap pa sa)) rfl (chain_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  let qSa : Nat → SepProp := fun sa =>
    ⌜physOut ≤ paCur ∧ slotsOut ≤ sa⌝ ∗
    ProtoChainOwn m.Block chainPtr .full chCur ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur sa
  let qPa : Nat → SepProp := fun pa => ∃ₛ sa,
    ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
    ProtoChainOwn m.Block chainPtr .full chCur ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap pa sa
  let qCh : ProtoChainData → SepProp := fun chE => ∃ₛ pa, ∃ₛ sa,
    ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
    ProtoChainOwn m.Block chainPtr .full chE ∗
    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap pa sa
  have hpack : (ProtoChainOwn m.Block chainPtr .full chCur ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur saCur) ⊢
      ∃ₛ chE, ∃ₛ pa, ∃ₛ sa,
        ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chE ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap pa sa :=
    Entails.trans
      (Entails.trans (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl) (sepExists_intro qSa saCur))
      (Entails.trans (sepExists_intro qPa paCur) (sepExists_intro qCh chCur))
  sep_rw [hpack]; sep_frame

/-- `+0x0e8..+0x10c`: `DecodeError::from(sp + 8)` -> `Err` return. -/
theorem chain_err_from_at_0e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa72 : mallocPhysCost 72 ≤ paCur) (hsa72 : mallocSlotsCost 72 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 72) (hsa : slotsOut ≤ saCur - mallocSlotsCost 72)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : ChainSavedRegs rb r) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0e8#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ptsTo (rb.sp - 256#64 + 8#64) .full kindBytes ∗
        ptsToUninit (rb.sp - 256#64 + 56#64) 104 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hfrom_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv0ec := hpl.no_veneers chainMergeAtom.id 0x0ec
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl]
  sym_steps
  have h8_bd : (rb.sp - 256#64 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpure : (rb.sp - 256#64 + 8#64) = rb.sp - 256#64 + 8#64 ∧
      (rb.sp - 256#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, h8_bd, hkind.1, hpa72, hsa72⟩
  sym_call (hext.prost_err_from_ok (rb.sp - 256#64 + 8#64) .full kindBytes paCur saCur)
  let errPtr := rb_ret.x0
  have hs_call := chainSavedRegs_of_call hs ‹_›
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 2 errPtr kindBytes hkind]
  sym_bind_regs rRet
  refine reaches_forget_any (rb.sp - 256#64 + 8#64) kindBytes 48 hkind.1
    (by sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 48 ∗
       ptsToUninit (rb.sp - 256#64 + 56#64) 104) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 48 160 (by omega) (by omega), BitVec.add_zero]
  refine Reaches.mono_pre ?_
    (chain_err_ret_at_0f0 (r := rRet) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq chCur bs res
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp256 hres hpa hsa hcode (chainSavedRegs_upd rRet hs_call) rfl)
  dsimp only [ChainSavedArea]; rw [hm160]; sep_frame

/-- `+0x0e4..+0x10c`: stores `r.x8 = kindWord` to `[sp + 8]`, materializes 40-byte tail, and calls
`DecodeError::from`. -/
theorem chain_err_word_at_0e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr kindWord : BitVec 64) (dq : Dfrac)
    (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa72 : mallocPhysCost 72 ≤ paCur) (hsa72 : mallocSlotsCost 72 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 72) (hsa : slotsOut ≤ saCur - mallocSlotsCost 72)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x0e4#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hsplit160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 40 ∗
       ptsToUninit (rb.sp - 256#64 + 56#64) 104) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 16 40 160 (by omega) (by omega), BitVec.add_zero]
  rw [hsplit160]
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := kindWord, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx8; subst hsp_r hx29_r hx8; rfl]
  sym_steps to 0x0e8
  sym_bind_regs rCur
  refine reaches_materialize_any (rb.sp - 256#64 + 16#64) 40 (by sep_frame; exact Entails.rfl)
    fun tail40 htail40 => ?_
  have hcomb : (ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kindWord) ∗
      ptsTo (rb.sp - 256#64 + 16#64) .full tail40) =
      ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kindWord ++ tail40) := by
    have h := (ptsTo_append (addr := rb.sp - 256#64 + 8#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [leBytes64, htail40])).symm
    rwa [show (leBytes64 kindWord).length = 8 by simp,
      show (rb.sp - 256#64 + 8#64) + 8#64 = rb.sp - 256#64 + 16#64 by bv_omega] at h
  refine Reaches.mono_pre ?_
    (chain_err_from_at_0e8 (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kindWord ++ tail40) chCur bs res paCur saCur physOut slotsOut rb
      hsp hsp256 hd2 hres (prostKindNonOwning_of_word tail40 htail40 hk11 hkw)
      hpa72 hsa72 hpa hsa hpl hcode hext (chainSavedRegs_upd rCur hs))
  dsimp only [ChainSavedArea]; rw [← hcomb]; sep_frame

/-- `+0x7ac..+0x7b4`: calls `DecodeError::push` on `sp + 8` (`ProstDecodeErrLeOwn m.Block 1 errPtr`
→ `ProstDecodeErrLeOwn m.Block 2 errPtr`), loads `x0`, and jumps to `+0x0f0`. -/
theorem chain_err_push_at_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 256#64 + 8#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x7ac#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ptsToU64 (rb.sp - 256#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 16#64) 144 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 1 errPtr ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hpush_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hv7ac := hpl.no_veneers chainMergeAtom.id 0x7ac
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 256#64 + 8#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rfl]
  sym_open_inv [ProstDecodeErrLeOwn] as ⟨kindBytes, cap, es, hno, hlen1, hc0, hc4⟩
  have hc0' : es.length = 0 → cap = 0 := fun hz => hc0 (List.eq_nil_of_length_eq_zero hz)
  have hc4' : es.length ≠ 0 → cap = 4 := fun hnz => hc4 (fun hnil => hnz (by simp [hnil]))
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (by omega : es.length ≤ 3) hc0' hc4'
    (by split <;> omega) (by split <;> omega)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 256#64 + 8#64 = rb.sp - 256#64 + 8#64 ∧
      msgPtr = entry.msgPtr ∧ msgLen = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk cap es.length paCur saCur :=
    ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 256#64 + 8#64) .full errPtr kindBytes cap es entry paCur saCur)
  have hs_call := chainSavedRegs_of_call hs ‹_›
  sym_steps to 0x0f0
  sym_bind_regs rCur
  sep_rw [prostDecodeErrLe_after_push m.Block 2 errPtr kindBytes cap es entry hno (by omega) hcap4]
  refine reaches_forget_any (rb.sp - 256#64 + 8#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega), BitVec.add_zero]
  refine Reaches.mono_pre ?_
    (chain_err_ret_at_0f0 (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq chCur bs res
      (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
      physOut slotsOut rb hsp hsp256 hres (by split at hpa_post <;> omega)
      (by split at hsa_post <;> omega) hcode (chainSavedRegs_upd rCur hs_call) rfl)
  dsimp only [ChainSavedArea]; rw [hm160]; sep_frame

/-- `+0x7ac..+0x7b4` when `cap = 4` (`1` entry already pushed): pushes 2nd entry with `0` heap cost! -/
theorem chain_err_push_cap4_at_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry)
    (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hno : ProstKindNonOwning kindBytes) (hes1 : es.length = 1)
    (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 256#64 + 8#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x7ac#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ptsToU64 (rb.sp - 256#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 16#64) 144 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 4 es ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hpush_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hv7ac := hpl.no_veneers chainMergeAtom.id 0x7ac
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 256#64 + 8#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rfl]
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (cap := 4) (len := es.length) (physAvail := paCur) (slotsAvail := saCur)
    (by omega) (by omega) (fun _ => rfl) (by simp [hes1]) (by simp [hes1])
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 256#64 + 8#64 = rb.sp - 256#64 + 8#64 ∧
      msgPtr = entry.msgPtr ∧ msgLen = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk 4 es.length paCur saCur :=
    ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 256#64 + 8#64) .full errPtr kindBytes 4 es entry paCur saCur)
  have hs_call := chainSavedRegs_of_call hs ‹_›
  sym_steps to 0x0f0
  sym_bind_regs rCur
  sep_rw [prostDecodeErrLe_after_push m.Block 2 errPtr kindBytes 4 es entry hno (by omega) hcap4]
  refine reaches_forget_any (rb.sp - 256#64 + 8#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega), BitVec.add_zero]
  refine Reaches.mono_pre ?_
    (chain_err_ret_at_0f0 (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq chCur bs res
      (prostPushPhysAfter 4 es.length paCur) (prostPushSlotsAfter 4 es.length saCur)
      physOut slotsOut rb hsp hsp256 hres (by rw [hes1] at hpa_post ⊢; dsimp [prostPushPhysAfter] at hpa_post ⊢; omega)
      (by rw [hes1] at hsa_post ⊢; dsimp [prostPushSlotsAfter] at hsa_post ⊢; omega)
      hcode (chainSavedRegs_upd rCur hs_call) rfl)
  dsimp only [ChainSavedArea]; rw [hm160]; sep_frame

/-- `+0x6fc..+0x71c`: stores `r.x0 = errPtr` to `[sp + 8]`, sets `("Chain", "chain_key")`, and
jumps to `+0x7ac`. -/
theorem chain_err_ck_push_at_6fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x6fc#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 1 errPtr ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hsplit160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 144) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega), BitVec.add_zero]
  rw [hsplit160]
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := errPtr, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl]
  sym_steps
  sym_bind_regs rCur
  apply reaches_perm_from_2nd
  · exact chain_err_push_at_7ac m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_50Atom.id) 9#64
      dq chCur bs res paCur saCur physOut slotsOut rb hsp hsp256 hd2 hres
      hpa128 hsa128 hpa hsa hpl hcode hext (chainSavedRegs_upd rCur hs) rfl rfl rfl rfl rfl
  · dsimp only [ChainSavedArea, ptsToU64]; sep_frame

/-- `+0x6f4..+0x71c`: `DecodeError::from(sp + 8)` followed by `("Chain", "chain_key")` push. -/
theorem chain_err_ck_from_at_6f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none) (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : ChainSavedRegs rb r) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x6f4#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ptsTo (rb.sp - 256#64 + 8#64) .full kindBytes ∗
        ptsToUninit (rb.sp - 256#64 + 56#64) 104 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hfrom_st := (chainMergeSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv6f8 := hpl.no_veneers chainMergeAtom.id 0x6f8
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl]
  sym_steps
  have h8_bd : (rb.sp - 256#64 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold varintErrPhys at hpa_in hpa; unfold varintErrSlots at hsa_in hsa
  have hpure : rb.sp - 256#64 + 8#64 = rb.sp - 256#64 + 8#64 ∧
      (rb.sp - 256#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨rfl, h8_bd, hkind.1, by omega, by omega⟩
  sym_call (hext.prost_err_from_ok (rb.sp - 256#64 + 8#64) .full kindBytes paCur saCur)
  let errPtr := rb_ret.x0
  have hs_call := chainSavedRegs_of_call hs ‹_›
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 1 errPtr kindBytes hkind]
  sym_bind_regs rRet
  refine reaches_forget_any (rb.sp - 256#64 + 8#64) kindBytes 48 hkind.1
    (by sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 48 ∗
       ptsToUninit (rb.sp - 256#64 + 56#64) 104) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 48 160 (by omega) (by omega), BitVec.add_zero]
  refine Reaches.mono_pre ?_
    (chain_err_ck_push_at_6fc (r := rRet) m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr dq chCur bs res
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp256 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext (chainSavedRegs_upd rRet hs_call) rfl)
  dsimp only [ChainSavedArea]; rw [hm160]; sep_frame

/-- `+0x6f0..+0x71c`: stores `r.x8 = kindWord` to `[sp + 8]` -> `DecodeError::from` -> push
`("Chain", "chain_key")`. -/
theorem chain_err_ck_word_at_6f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth k : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr kindWord : BitVec 64) (dq : Dfrac)
    (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x6f0#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 160 ∗
        ProtoChainOwn m.Block chainPtr .full chCur ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        m.Heap paCur saCur)
      (ChainMergePost m depth chainPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp0_bd := chain_sub256_bound hsp256
  have hsp_al := chain_sp0_aligned hsp hsp256
  have hsplit160 : ptsToUninit (rb.sp - 256#64) 160 =
      (ptsToUninit (rb.sp - 256#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 8#64) 8 ∗
       ptsToUninit (rb.sp - 256#64 + 16#64) 40 ∗
       ptsToUninit (rb.sp - 256#64 + 56#64) 104) := by
    have h0 : ptsToUninit (rb.sp - 256#64) 160 = ptsToUninit ((rb.sp - 256#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0, uninit_split (rb.sp - 256#64) 0 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 8 8 160 (by omega) (by omega),
      uninit_split (rb.sp - 256#64) 16 40 160 (by omega) (by omega), BitVec.add_zero]
  rw [hsplit160]
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := kindWord, x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx8; subst hsp_r hx29_r hx8; rfl]
  sym_steps to 0x6f4
  sym_bind_regs rCur
  refine reaches_materialize_any (rb.sp - 256#64 + 16#64) 40 (by sep_frame; exact Entails.rfl)
    fun tail40 htail40 => ?_
  have hcomb : (ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kindWord) ∗
      ptsTo (rb.sp - 256#64 + 16#64) .full tail40) =
      ptsTo (rb.sp - 256#64 + 8#64) .full (leBytes64 kindWord ++ tail40) := by
    have h := (ptsTo_append (addr := rb.sp - 256#64 + 8#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [leBytes64, htail40])).symm
    rwa [show (leBytes64 kindWord).length = 8 by simp,
      show (rb.sp - 256#64 + 8#64) + 8#64 = rb.sp - 256#64 + 16#64 by bv_omega] at h
  refine Reaches.mono_pre ?_
    (chain_err_ck_from_at_6f4 (r := rCur) m depth chainPtr bufPtrPtr slicePtr dataPtr dq
      (leBytes64 kindWord ++ tail40) chCur bs res paCur saCur physOut slotsOut rb
      hsp hsp256 hd2 hres (prostKindNonOwning_of_word tail40 htail40 hk11 hkw)
      hpa_in hsa_in hpa hsa hpl hcode hext (chainSavedRegs_upd rCur hs))
  dsimp only [ChainSavedArea]; rw [← hcomb]; sep_frame

/-- `+0x81c..+0x824`: pushes `("ChainKey", field)` (`ProstDecodeErr0Own` -> `cap = 4, len = 1`)
and jumps to `+0x6fc` (`("Chain", "chain_key")` -> `ProstDecodeErrLeOwn 2` at `0` extra heap!). -/
theorem chain_err_ck_field_push_at_81c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (chCur : ProtoChainData) (bs : List (BitVec 8))
    (res : Option (ProtoChainData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp256 : 256 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : mallocPhysCost 128 ≤ paCur) (hsa_in : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : ChainSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 256#64 + 8#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr chainMergeAtom.id + 0x81c#64)
      (ctx ∗ regsOwn r ∗ ChainSavedArea rb (chainMergeSubStack depth m) ∗
        ptsToUninit (rb.sp - 256#64) 8 ∗
        ptsToU64 (rb.sp - 256#64 + 8#64) .full errPtr ∗
        ptsToUninit (rb.sp - 256#64 + 16#64) 144 ∗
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
  have hv81c := hpl.no_veneers chainMergeAtom.id 0x81c
  dsimp only [ChainSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 256#64 + 8#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 256#64) + 160#64, sp := rb.sp - 256#64 } by
    cases r; dsimp at hsp_r hx29_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx0 hx1 hx2 hx3 hx4; rfl]
  sym_open_inv [ProstDecodeErr0Own] as ⟨kindBytes, hno⟩
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe
    (cap := 0) (len := 0) (by decide) (fun _ => rfl) (fun h => absurd rfl h)
    (by simpa using hpa_in) (by simpa using hsa_in)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 256#64 + 8#64 = rb.sp - 256#64 + 8#64 ∧
      msgPtr = entry.msgPtr ∧ msgLen = entry.msgLen ∧
      fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur :=
    ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 256#64 + 8#64) .full errPtr kindBytes 0 [] entry paCur saCur)
  have hs_call := chainSavedRegs_of_call hs ‹_›
  rw [hcap4]
  sym_steps
  sym_bind_regs rCur
  apply reaches_perm_from_2nd
  · exact chain_err_push_cap4_at_7ac m depth chainPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_47Atom.id) 5#64
      (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_50Atom.id) 9#64
      dq kindBytes [entry] chCur bs res
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur) physOut slotsOut rb
      hsp hsp256 hd2 hres hno rfl
      (by simp at hpa_post; omega) (by simp at hsa_post; omega)
      hpl hcode hext (chainSavedRegs_upd rCur hs_call) rfl rfl rfl rfl rfl
  · dsimp only [ChainSavedArea, ptsToU64]; sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge2b
