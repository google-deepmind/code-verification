/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.RatchetDrop1

/-!
# Ratchet `String::clone`, SIMD Word Splitters, & `Box<dyn Future>` Helpers (`Cli.RatchetEncrypt2`)

Proves `SignalProtocolErrorAnyOwn` constructors, unified `<String as Clone>::clone`, SIMD
word-block splitters (`Words192At`, `Words208At`, `split_ptsTo_40`, `split_ptsTo_240`), and
`Box<dyn Future>` uninit helpers for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

open Carbon (AbiCallOk AbiSpec Dfrac Entails Reaches SepPersistent SepProp StackBelow bupd_frame_r emp emp_sepConj ptsTo ptsToU128 ptsToU64 ptsToU8 ptsToUninit ptsTo_append ptsTo_uninit_of_full pure_sepConj_elim_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left sepExists_elim sepExists_intro sepExists_sepConj_left)

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Defs (stringCloneSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag isSpeStringTag
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture24AddrOwn BoxedFuture32Ptr3Own BoxedFuture32TrustOwn
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp max_malloc_req_lt_pow63 pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  reaches_pure_4th reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  split_ptsTo_word64 split_ptsTo_word128 reaches_of_abiCallOk_frame
)

/-! ## 1. `SignalProtocolErrorAnyOwn` Constructors & Unified `String::clone` -/

theorem speOwn_to_any {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64}
    {err : SignalProtocolError} :
    SignalProtocolErrorOwn block ptr .full err ⊢ SignalProtocolErrorAnyOwn block ptr .full := by
  unfold SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  exact sepExists_elim fun rv => pure_sepConj_elim_left fun _ => sepExists_intro _ rv

theorem spe_copy_tag_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat)
    {bs : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true)
    (hlen : bs.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full bs) ⊢
      SignalProtocolErrorAnyOwn block p .full := by
  unfold SignalProtocolErrorAnyOwn
  refine Carbon.Entails.trans ?_ (sepExists_intro _ (.copy tag bs))
  dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hp, htag, hlen⟩, emp_sepConj]; exact Carbon.Entails.rfl

theorem spe_sessionNotFound_some_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (nameBytes tail24 : List (BitVec 8)) (hp : p.toNat + 48 ≤ 2 ^ 64) (hl24 : tail24.length = 24) :
    (RustVecU8Own block p .full nameBytes ∗ ptsTo (p + 24#64) .full tail24) ⊢
      SignalProtocolErrorAnyOwn block p .full := by
  unfold SignalProtocolErrorAnyOwn
  refine Carbon.Entails.trans ?_ (sepExists_intro _ (.sessionNotFound (some nameBytes) tail24))
  dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hp, hl24⟩, emp_sepConj]; exact Carbon.Entails.rfl

theorem spe_withString_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tag : Nat)
    (strBytes tail16 : List (BitVec 8)) (hp : p.toNat + 48 ≤ 2 ^ 64)
    (htag : isSpeStringTag tag = true) (hl16 : tail16.length = 16) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      RustVecU8Own block (p + 8#64) .full strBytes ∗
      ptsTo (p + 32#64) .full tail16) ⊢
      SignalProtocolErrorAnyOwn block p .full := by
  unfold SignalProtocolErrorAnyOwn
  refine Carbon.Entails.trans ?_ (sepExists_intro _ (.withString tag strBytes tail16))
  dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hp, htag, hl16⟩, emp_sepConj]; sep_perm

@[expose] def stringCloneVecSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧ rb.x8 = sretPtr ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat % 8 = 0 ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    RustVecU8Own block srcPtr dq bs ∗ ptsToUninit sretPtr 24 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - mallocPhysCost bs.length ≤ pa ∧ slotsAvail - mallocSlotsCost bs.length ≤ sa⌝ ∗
      RustVecU8Own block srcPtr dq bs ∗ RustVecU8Own block sretPtr .full bs ∗ heap pa sa

@[simp] theorem stringCloneVecSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (srcPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa asn : Nat) :
    (stringCloneVecSpec heap block srcPtr sretPtr dq bs pa sa asn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem stringCloneVecSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (srcPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa asn : Nat) :
    (stringCloneVecSpec heap block srcPtr sretPtr dq bs pa sa asn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem string_clone_vec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hrt_mod : RuntimeSatisfiesModule pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
      (stringCloneVecSpec m.Heap m.Block srcPtr sretPtr dq bs physAvail slotsAvail m.mallocStackNeed) := by
  apply Carbon.AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [stringCloneVecSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8, hs_ne, hs_al, hr_ne, hr_al, hr_24, hmax, hpa, hsa⟩ => ?_
  change Reaches onExit _ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp _ ∗
    ((∃ₛ cap bufPtr, _) ∗ ptsToUninit sretPtr 24 ∗ m.Heap physAvail slotsAvail)) _
  sym_open_inv as ⟨cap, bufPtr, hs_24, hle, hc63, hne, hbnd⟩
  have hpack_src := pack_rustVecU8Src (block := m.Block) (ptr := srcPtr) (bufPtr := bufPtr)
    (dq := dq) (cap := cap) (bs := bs) ⟨hs_24, hle, hc63, hne, hbnd⟩
  by_cases hn : bs.length = 0
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero hn
    subst hnil; simp only [List.length_nil] at *
    have hcall := hrt_mod.string_clone_empty_ok (onExit := onExit) srcPtr sretPtr dq hrt
    refine reaches_of_abiCallOk_frame
      (F := ptsToU64 srcPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (srcPtr + 8#64) dq bufPtr ∗
        (if cap = 0 then emp else ptsTo bufPtr dq [] ∗
          if dq = .full then ptsToUninit (bufPtr + 0#64) (cap - 0) ∗ m.Block bufPtr cap else emp) ∗
        m.Heap physAvail slotsAvail)
      hcall hsp0 rfl rfl (Carbon.CalleeSavedPreserved.refl rb0)
      (by dsimp [LibsignalBinary.Proofs.Runtime.Defs.stringCloneEmptySpec]; omega) ?_ (fun rb' _ => ?_)
    · dsimp only [LibsignalBinary.Proofs.Runtime.Defs.stringCloneEmptySpec]
      rw [pure_eq_emp ⟨hx0, hx8, hs_ne, hs_al, hs_24, hr_ne, hr_al, hr_24⟩, emp_sepConj]; sep_frame
    · dsimp only [LibsignalBinary.Proofs.Runtime.Defs.stringCloneEmptySpec]
      have hpack_dst :
          (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
            ptsToU64 (sretPtr + 16#64) .full 0#64) ⊢
          RustVecU8Own m.Block sretPtr .full [] := by
        dsimp only [RustVecU8Own]
        refine Carbon.Entails.trans ?_ (sepExists_intro _ 0)
        refine Carbon.Entails.trans ?_ (sepExists_intro _ 1#64)
        rw [pure_eq_emp ⟨hr_24, by decide, by decide, by decide, by decide⟩, emp_sepConj]
        simp only [↓reduceIte]; sep_frame
      sep_rw [hpack_src]; sep_rw [hpack_dst]
      refine Carbon.Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Carbon.Entails.trans ?_ (sepExists_intro _ slotsAvail)
      rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm
  · have hc_ne : cap ≠ 0 := by omega
    simp only [hc_ne, ↓reduceIte]
    have h1 : 1 ≤ bs.length := by omega
    have hcall := hrt_mod.string_clone_nonempty_ok m srcPtr bufPtr sretPtr dq dq bs physAvail slotsAvail hrt hm
    refine reaches_of_abiCallOk_frame
      (F := ptsToU64 srcPtr dq (BitVec.ofNat 64 cap) ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          m.Block bufPtr cap else emp)
      hcall hsp0 rfl rfl (Carbon.CalleeSavedPreserved.refl rb0)
      (by dsimp [LibsignalBinary.Proofs.Runtime.Defs.stringCloneNonemptySpec]; omega) ?_ (fun rb' _ => ?_)
    · dsimp only [LibsignalBinary.Proofs.Runtime.Defs.stringCloneNonemptySpec]
      rw [pure_eq_emp ⟨hx0, hx8, hs_ne, hs_al, hs_24, hr_ne, hr_al, hr_24, hne, by omega, h1, hmax, hpa, hsa⟩,
        emp_sepConj]
      sep_frame
    · dsimp only [LibsignalBinary.Proofs.Runtime.Defs.stringCloneNonemptySpec]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
      simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hnew_ne, _, _, hnew_b⟩ => ?_
      have hpack_dst :
          (ptsToU64 sretPtr .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sretPtr + 8#64) .full newPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo newPtr .full bs ∗ m.Block newPtr bs.length) ⊢
          RustVecU8Own m.Block sretPtr .full bs := by
        dsimp only [RustVecU8Own]
        refine Carbon.Entails.trans ?_ (sepExists_intro _ bs.length)
        refine Carbon.Entails.trans ?_ (sepExists_intro _ newPtr)
        have hlt63 : bs.length < 2 ^ 63 := Nat.lt_of_le_of_lt hmax max_malloc_req_lt_pow63
        rw [pure_eq_emp ⟨hr_24, Nat.le_refl _, hlt63, hnew_ne, hnew_b⟩, emp_sepConj]
        simp only [hn, ↓reduceIte, Nat.sub_self, Carbon.ptsToUninit_zero, emp_sepConj]; sep_frame
      have hpack_src' :
          (ptsToU64 srcPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (srcPtr + 8#64) dq bufPtr ∗
            ptsToU64 (srcPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
            ptsTo bufPtr dq bs ∗
            if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap else emp) ⊢
          RustVecU8Own m.Block srcPtr dq bs := by
        simpa only [hc_ne, ↓reduceIte] using hpack_src
      sep_rw [hpack_src']; sep_rw [hpack_dst]
      refine Carbon.Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost bs.length))
      refine Carbon.Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost bs.length))
      rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩, emp_sepConj]; sep_perm

/-! ## 2. SIMD Word-Block Splitters (`Words192At`, `Words208At`, `split_ptsTo_40`, `split_ptsTo_240`) -/

@[expose] def Words192At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU128 p .full (word128OfBytesLE bs 0) ∗
  ptsToU128 (p + 0x10#64) .full (word128OfBytesLE (bs.drop 0x10) 0) ∗
  ptsToU128 (p + 0x20#64) .full (word128OfBytesLE (bs.drop 0x20) 0) ∗
  ptsToU128 (p + 0x30#64) .full (word128OfBytesLE (bs.drop 0x30) 0) ∗
  ptsToU128 (p + 0x40#64) .full (word128OfBytesLE (bs.drop 0x40) 0) ∗
  ptsToU128 (p + 0x50#64) .full (word128OfBytesLE (bs.drop 0x50) 0) ∗
  ptsToU128 (p + 0x60#64) .full (word128OfBytesLE (bs.drop 0x60) 0) ∗
  ptsToU128 (p + 0x70#64) .full (word128OfBytesLE (bs.drop 0x70) 0) ∗
  ptsToU128 (p + 0x80#64) .full (word128OfBytesLE (bs.drop 0x80) 0) ∗
  ptsToU128 (p + 0x90#64) .full (word128OfBytesLE (bs.drop 0x90) 0) ∗
  ptsToU128 (p + 0xa0#64) .full (word128OfBytesLE (bs.drop 0xa0) 0) ∗
  ptsToU128 (p + 0xb0#64) .full (word128OfBytesLE (bs.drop 0xb0) 0)

theorem ptsTo_eq_words192 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 192) :
    ptsTo p .full bs = Words192At p bs := by
  dsimp only [Words192At]
  rw [split_ptsTo_word128 p (n := 176) hl]
  rw [split_ptsTo_word128 (p + 16#64) (n := 160) (by simp [hl])]
  rw [split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 144) (by simp [hl])]
  rw [split_ptsTo_word128 (((p + 16#64) + 16#64) + 16#64) (n := 128) (by simp [hl])]
  rw [split_ptsTo_word128 ((((p + 16#64) + 16#64) + 16#64) + 16#64) (n := 112) (by simp [hl])]
  rw [split_ptsTo_word128 (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 96) (by simp [hl])]
  rw [split_ptsTo_word128 ((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 80) (by simp [hl])]
  rw [split_ptsTo_word128 (((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 64) (by simp [hl])]
  rw [split_ptsTo_word128 ((((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 48) (by simp [hl])]
  rw [split_ptsTo_word128 (((((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 32) (by simp [hl])]
  rw [split_ptsTo_word128 ((((((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 16) (by simp [hl])]
  rw [split_ptsTo_word128 (((((((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : ((((((((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

@[expose] def Words208At (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  Words192At p (bs.take 192) ∗
  ptsToU128 (p + 0xc0#64) .full (word128OfBytesLE (bs.drop 0xc0) 0)

theorem ptsTo_eq_words208 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 208) :
    ptsTo p .full bs = Words208At p bs := by
  have hbs : bs = bs.take 192 ++ bs.drop 192 := (List.take_append_drop 192 bs).symm
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 192) (bs2 := bs.drop 192)
    (by simp [hl])
  rw [← hbs, show BitVec.ofNat 64 (bs.take 192).length = 0xc0#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words192 p (by simp [hl]),
    split_ptsTo_word128 (p + 0xc0#64) (n := 0) (by simp [hl])]
  have hnil : (bs.drop 192).drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; rfl

theorem split_ptsTo_40 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 40) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
        ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word64 p (n := 32) hl]
  rw [split_ptsTo_word64 (p + 8#64) (n := 24) (by simp [hl])]
  rw [split_ptsTo_word128 ((p + 8#64) + 8#64) (n := 8) (by simp [hl])]
  rw [split_ptsTo_word64 (((p + 8#64) + 8#64) + 16#64) (n := 0) (by simp [hl])]
  have hnil : (((bs.drop 8).drop 8).drop 16).drop 8 = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_240 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 240) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0) ∗
        Words208At (p + 24#64) ((bs.drop 24).take 208) ∗
        ptsToU64 (p + 232#64) .full (word64OfBytesLE (bs.drop 232) 0)) := by
  rw [split_ptsTo_word64 p (n := 232) hl]
  rw [split_ptsTo_word64 (p + 8#64) (n := 224) (by simp [hl])]
  rw [split_ptsTo_word64 ((p + 8#64) + 8#64) (n := 216) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h216 : bs.drop 24 = (bs.drop 24).take 208 ++ (bs.drop 24).drop 208 :=
    (List.take_append_drop 208 (bs.drop 24)).symm
  have happ := ptsTo_append (addr := p + 24#64) (dq := .full)
    (bs1 := (bs.drop 24).take 208) (bs2 := (bs.drop 24).drop 208) (by simp [hl])
  rw [← h216, show BitVec.ofNat 64 ((bs.drop 24).take 208).length = 208#64 by simp [hl]] at happ
  rw [happ, ptsTo_eq_words208 (p + 24#64) (by simp [hl])]
  rw [List.drop_drop, show (p + 24#64) + 208#64 = p + 232#64 by bv_omega]
  rw [split_ptsTo_word64 (p + 232#64) (n := 0) (by simp [hl])]
  have hnil : (bs.drop 232).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]

/-! ## 3. Uninit Forgetting & `Box<dyn Future>` Cleanup Helpers -/

theorem reaches_forget_ptsTo_len {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post := by
  refine Carbon.Reaches.bupd_left
    (Carbon.Entails.trans hperm (Carbon.Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ _))) ?_
  simpa only [hlen] using hk

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr v : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr 8 rfl hperm hk

theorem reaches_forget_u8 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (v : BitVec 8) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU8 addr .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 1 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr 1 rfl hperm hk

theorem reaches_forget_boxed24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P R : SepProp}
    (futPtr selfPtr addrPtr : BitVec 64) (st : BitVec 8) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ BoxedFuture24AddrOwn block futPtr selfPtr addrPtr st ∗ R)
    (hk : futPtr ≠ 0#64 → Reaches onExit pc (ptsToUninit futPtr 24 ∗ block futPtr 24 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Carbon.Reaches.mono_pre hperm ?_
  dsimp only [BoxedFuture24AddrOwn]; simp only [sepConj_assoc]
  refine Carbon.Reaches.pure_left fun ⟨hne, _, _⟩ => ?_
  refine reaches_forget_u64 futPtr selfPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 8#64) addrPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 16#64) st (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 8 8 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 16 1 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 17 7 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  exact Carbon.Reaches.mono_pre (by sep_perm) (hk hne)

theorem reaches_forget_boxed32Ptr3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P R : SepProp}
    (futPtr selfPtr addrPtr arg2Ptr : BitVec 64) (st : BitVec 8) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ BoxedFuture32Ptr3Own block futPtr selfPtr addrPtr arg2Ptr st ∗ R)
    (hk : futPtr ≠ 0#64 → Reaches onExit pc (ptsToUninit futPtr 32 ∗ block futPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Carbon.Reaches.mono_pre hperm ?_
  dsimp only [BoxedFuture32Ptr3Own]; simp only [sepConj_assoc]
  refine Carbon.Reaches.pure_left fun ⟨hne, _, _⟩ => ?_
  refine reaches_forget_u64 futPtr selfPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 8#64) addrPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 16#64) arg2Ptr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 24#64) st (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 8 8 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 16 8 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 24 1 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 25 7 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  exact Carbon.Reaches.mono_pre (by sep_perm) (hk hne)

theorem reaches_forget_boxed32Trust {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P R : SepProp}
    (futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir st : BitVec 8) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ BoxedFuture32TrustOwn block futPtr selfPtr addrPtr keyPtr dir st ∗ R)
    (hk : futPtr ≠ 0#64 → Reaches onExit pc (ptsToUninit futPtr 32 ∗ block futPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Carbon.Reaches.mono_pre hperm ?_
  dsimp only [BoxedFuture32TrustOwn]; simp only [sepConj_assoc]
  refine Carbon.Reaches.pure_left fun ⟨hne, _, _⟩ => ?_
  refine reaches_forget_u64 futPtr selfPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 8#64) addrPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u64 (futPtr + 16#64) keyPtr (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 24#64) st (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_forget_u8 (futPtr + 25#64) dir (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 8 8 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 16 8 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 24 1 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 25 1 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  refine reaches_merge_uninit futPtr 26 6 (by decide) (by sep_frame; exact Carbon.Entails.rfl) ?_
  exact Carbon.Reaches.mono_pre (by sep_perm) (hk hne)

end LibsignalBinary.Proofs.Cli.RatchetEncrypt2
