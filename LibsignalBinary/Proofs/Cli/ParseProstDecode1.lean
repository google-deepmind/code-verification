/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `SignedPreKeyRecordStructure::decode` Shared Epilogues (`Cli.ParseProstDecode1`)

Proves the shared `+0x290` (`Err` & `Ok`), `+0x288` (`DecodeError::push`), and `+0x174`
(`DecodeError::from`) epilogues of `<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`)
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_mono_left sepConj_mono_right ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord RustVecU8Own ProstStackEntry ProstKindNonOwning
  ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProstPushBudgetOk ProstGrowBudgetOk prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  prostGrowPhysAfter prostGrowSlotsAfter prostRawVecGrowOneCap
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseExtDeps
  SignedPreKeyRecordStructureOwn SignedPreKeyDecodeResultOwn
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstDecodeErr0Own prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom spkDecodeSubStack spkDecodeSubStack_bounds
  prostDecodeErrorBox4_of_inner prostDecodeErrorInner_peek_nz
  SpkSavedRegs spkSavedRegs_step spkSavedRegs_after_call spk_csp_of_epilogue
  SpkSavedArea SpkFieldsStackOwn SpkDecodePost
  spk_sub224_bound spk_off_eq spk_uninit_split
  spk_reaches_materialize_any spk_reaches_forget_any spk_reaches_clear_vec_buf
  spk_reaches_open_vec
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] spkDecodeSubStack

attribute [local irreducible] SignedPreKeyDecodeResultOwn ProstDecodeErrorBoxOwn

private theorem spk_err_ret_at_2e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (errPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2e0#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  dsimp only [SpkSavedArea, SpkDecodePost]
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r; subst hsp_r; rfl]
  refine spk_reaches_materialize_any (rb.x0 + 16#64) 72 (by sep_frame; exact Entails.rfl)
    fun tail72 htail72 => ?_
  sym_steps
  sym_stack_free
  sym_bind_regs rEnd
  refine Carbon.Reaches.ret (Q := fun _ =>
    StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 none ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap physOut slotsOut)) rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have hpair := ptsToU64_pair_eq rb.x0 vecNoneNicheWord errPtr
  have hpack : (ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
      ptsTo (rb.x0 + 16#64) .full tail72 ∗
      ProstDecodeErrorBoxOwn m.Block 4 errPtr) ⊢
      SignedPreKeyDecodeResultOwn m.Block rb.x0 none := by
    rw [hpair]
    unfold SignedPreKeyDecodeResultOwn
    refine Entails.trans ?_ (sepExists_intro _ errPtr)
    refine Entails.trans ?_ (sepExists_intro _ tail72)
    exact pure_sepConj_intro_left ⟨hsret_bd, htail72⟩ (by sep_perm)
  have hmono := m.Heap_mono hpa_rem hsa_rem
  sep_rw [hpack]
  sep_rw [hmono]
  sep_frame

private theorem spk_err_free3_at_2cc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (errPtr slicePtr ptr3 : BitVec 64) (cap3 : Nat)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hc3_63 : cap3 < 2 ^ 63) (hp3_ne : ptr3 ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r)
    (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        (if cap3 = 0 then emp else ptsToUninit ptr3 cap3 ∗ m.Block ptr3 cap3) ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2dc := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2dc
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3,
      x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx20 hx21
    subst hsp_r hx29_r hx19_r hx24_r hx20 hx21; rfl]
  by_cases hc3 : cap3 = 0
  · subst hc3; simp only [↓reduceIte]
    sym_steps to 0x2e0
    apply reaches_perm_from_2nd
    · exact spk_err_ret_at_2e0 m errPtr slicePtr dqSlice bs paCur saCur physOut slotsOut
        rb hsp hsp224 hsret_bd hpa_rem hsa_rem hcode (spkSavedRegs_step hs)
    · unfold SpkSavedArea; sep_frame
  · simp only [hc3, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 cap3 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc3 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2dc
    sym_call (dealloc_no_refund_in_runtime_ctx m ptr3 cap3 paCur saCur hdpl
      hext.runtimeCtx hext.mallocCtx)
    have hcs_call : CalleeSavedPreserved _ _ := ‹_›
    have hs_call := spkSavedRegs_after_call hs hcs_call
    apply reaches_perm_from_2nd
    · exact spk_err_ret_at_2e0 m errPtr slicePtr dqSlice bs paCur saCur physOut slotsOut
        rb hsp hsp224 hsret_bd hpa_rem hsa_rem hcode hs_call
    · unfold SpkSavedArea; sep_frame

private theorem spk_err_free2_at_2b8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (errPtr slicePtr ptr2 ptr3 : BitVec 64) (cap2 cap3 : Nat)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64)
    (hc2_63 : cap2 < 2 ^ 63) (hp2_ne : ptr2 ≠ 0#64)
    (hc3_63 : cap3 < 2 ^ 63) (hp3_ne : ptr3 ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r)
    (hx22 : r.x22 = BitVec.ofNat 64 cap2) (hx23 : r.x23 = ptr2)
    (hx20 : r.x20 = BitVec.ofNat 64 cap3) (hx21 : r.x21 = ptr3) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x2b8#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        (if cap2 = 0 then emp else ptsToUninit ptr2 cap2 ∗ m.Block ptr2 cap2) ∗
        (if cap3 = 0 then emp else ptsToUninit ptr3 cap3 ∗ m.Block ptr3 cap3) ∗
        ptsTo rb.x0 .full (leBytes64 vecNoneNicheWord ++ leBytes64 errPtr) ∗
        ptsToUninit (rb.x0 + 16#64) 72 ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2c8 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2c8
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x20 := BitVec.ofNat 64 cap3, x21 := ptr3,
      x22 := BitVec.ofNat 64 cap2, x23 := ptr2,
      x24 := (rb.sp - 224#64) + 16#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx22 hx23 hx20 hx21
    subst hsp_r hx29_r hx19_r hx24_r hx22 hx23 hx20 hx21; rfl]
  by_cases hc2 : cap2 = 0
  · subst hc2; simp only [↓reduceIte]
    sym_steps to 0x2cc
    apply reaches_perm_from_2nd
    · exact spk_err_free3_at_2cc m errPtr slicePtr ptr3 cap3 dqSlice bs paCur saCur
        physOut slotsOut rb hsp hsp224 hsret_bd hc3_63 hp3_ne hpa_rem hsa_rem hpl hcode hext
        (spkSavedRegs_step hs) rfl rfl
    · unfold SpkSavedArea; sep_frame
  · simp only [hc2, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 cap2 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc2 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2c8
    sym_call (dealloc_no_refund_in_runtime_ctx m ptr2 cap2 paCur saCur hdpl
      hext.runtimeCtx hext.mallocCtx)
    have hcs_call : CalleeSavedPreserved _ _ := ‹_›
    have hs_call := spkSavedRegs_after_call hs hcs_call
    apply reaches_perm_from_2nd
    · exact spk_err_free3_at_2cc m errPtr slicePtr ptr3 cap3 dqSlice bs paCur saCur
        physOut slotsOut rb hsp hsp224 hsret_bd hc3_63 hp3_ne hpa_rem hsa_rem hpl hcode hext
        hs_call rfl rfl
    · unfold SpkSavedArea; sep_frame

set_option maxRecDepth 16384 in
theorem spk_epilogue_err_at_290 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (errPtr slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (herr_nz : errPtr ≠ 0#64)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r) (hx1 : r.x1 = errPtr) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗
        ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs none physOut slotsOut rb) := by
  have hsp0_224 := spk_sub224_bound hsp224
  have hfree_stack : m.freeStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.2.1
  have hv2b4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x2b4
  have hdpl : CliStoresDropPlacement pl := ⟨hpl.runtime, hpl.no_veneers⟩
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨_, _, _, _, _, _, _, _, h16_8, h16_16, h40_8, h40_16, h64_8, h64_16⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := errPtr, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx1
    subst hsp_r hx29_r hx19_r hx24_r hx1; rfl]
  sym_bind_regs rOpen
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 16#64) _ (by sep_frame; exact Entails.rfl)
    fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 40#64) _ (by sep_frame; exact Entails.rfl)
    fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 64#64) _ (by sep_frame; exact Entails.rfl)
    fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
  rw [h16_8, h16_16, h40_8, h40_16, h64_8, h64_16]
  have hp1 := (ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1).symm
  have hp2 := (ptsToU64_pair_eq (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2).symm
  have hp3 := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3).symm
  rw [h16_8] at hp1; rw [h40_8] at hp2; rw [h64_8] at hp3
  sep_rw [Entails.of_eq hp1]; sep_rw [Entails.of_eq hp2]; sep_rw [Entails.of_eq hp3]
  have hsret_split : ptsToUninit rb.x0 88 = (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 72) :=
    ptsToUninit_add (addr := rb.x0) (m := 16) (n := 72) (by decide)
  rw [hsret_split]
  sym_steps; sym_branch hcbz_err
  · exfalso
    simp only [beq_iff_eq] at hcbz_err
    exact herr_nz hcbz_err
  · sym_steps
    refine spk_reaches_clear_vec_buf m.Block ptr1 cap1 rec.publicKey hle1 hbd1
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr2 cap2 rec.privateKey hle2 hbd2
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_clear_vec_buf m.Block ptr3 cap3 rec.signature hle3 hbd3
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 16#64)
      (leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 ptr1) 16 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 32#64)
      (leBytes64 (BitVec.ofNat 64 rec.publicKey.length)) 8 (by simp [leBytes64])
      (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 40#64)
      (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 ptr2) 16 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 56#64)
      (leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 64#64)
      (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 ptr3) 16 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 80#64)
      (leBytes64 (BitVec.ofNat 64 rec.signature.length)) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 88#64)
      (leBytes64 rec.timestamp) 8 (by simp [leBytes64])
      (by sep_frame; exact Entails.rfl) ?_
    refine spk_reaches_forget_any (rb.sp - 224#64 + 96#64)
      (leBytes32 rec.id) 4 (by simp)
      (by unfold ptsToU32; sep_frame; exact Entails.rfl) ?_
    have hmerge160 : ptsToUninit (rb.sp - 224#64) 160 =
        (ptsToUninit (rb.sp - 224#64) 16 ∗ ptsToUninit (rb.sp - 224#64 + 16#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 32#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 40#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 56#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
         ptsToUninit (rb.sp - 224#64 + 80#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 88#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 96#64) 4 ∗ ptsToUninit (rb.sp - 224#64 + 100#64) 4 ∗
         ptsToUninit (rb.sp - 224#64 + 104#64) 56) := by
      have h0 : ptsToUninit (rb.sp - 224#64) 160 = ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by
        rw [BitVec.add_zero]
      rw [h0,
        spk_uninit_split (rb.sp - 224#64) 0 16 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 16 16 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 32 8 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 40 16 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 56 8 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 64 16 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 80 8 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 88 8 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 96 4 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 100 4 160 (by omega) (by omega), BitVec.add_zero]
    by_cases hc1 : cap1 = 0
    · subst hc1; simp only [↓reduceIte]
      sym_steps to 0x2b8
      apply reaches_perm_from_2nd
      · exact spk_err_free2_at_2b8 m errPtr slicePtr ptr2 ptr3 cap2 cap3 dqSlice bs
          paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hc2_63 hp2_ne hc3_63 hp3_ne
          hpa_rem hsa_rem hpl hcode hext (spkSavedRegs_step hs) rfl rfl rfl rfl
      · unfold SpkSavedArea; rw [hmerge160]; sep_frame
    · simp only [hc1, ↓reduceIte]
      have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
      have hc_ne0 : (BitVec.ofNat 64 cap1 == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hc1 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0x2b4
      sym_call (dealloc_no_refund_in_runtime_ctx m ptr1 cap1 paCur saCur hdpl
        hext.runtimeCtx hext.mallocCtx)
      have hcs_call : CalleeSavedPreserved _ _ := ‹_›
      have hs_call := spkSavedRegs_after_call hs hcs_call
      apply reaches_perm_from_2nd
      · exact spk_err_free2_at_2b8 m errPtr slicePtr ptr2 ptr3 cap2 cap3 dqSlice bs
          paCur saCur physOut slotsOut rb hsp hsp224 hsret_bd hc2_63 hp2_ne hc3_63 hp3_ne
          hpa_rem hsa_rem hpl hcode hext hs_call rfl rfl rfl rfl
      · unfold SpkSavedArea; rw [hmerge160]; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 16384 in
theorem spk_epilogue_ok_at_290 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = some rec)
    (hpa_rem : physOut ≤ paCur) (hsa_rem : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hs : SpkSavedRegs rb r) (hx1 : r.x1 = 0#64) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x290#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 56 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  have hsp0_224 := spk_sub224_bound hsp224
  rcases spk_off_eq (rb.sp - 224#64) with
    ⟨_, _, _, _, _, _, h24_64, h24_80, h16_8, h16_16, h40_8, h40_16, h64_8, h64_16⟩
  dsimp only [SpkSavedArea, SpkFieldsStackOwn, SpkDecodePost]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := 0#64, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx1
    subst hsp_r hx29_r hx19_r hx24_r hx1; rfl]
  refine spk_reaches_materialize_any (rb.sp - 224#64 + 100#64) 4 (by sep_frame; exact Entails.rfl)
    fun pad4 hpad4 => ?_
  sym_bind_regs rOpen
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 16#64) _ (by sep_frame; exact Entails.rfl)
    fun cap1 ptr1 _ hle1 hc1_63 hp1_ne hbd1 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 40#64) _ (by sep_frame; exact Entails.rfl)
    fun cap2 ptr2 _ hle2 hc2_63 hp2_ne hbd2 => ?_
  refine spk_reaches_open_vec m.Block (rb.sp - 224#64 + 64#64) _ (by sep_frame; exact Entails.rfl)
    fun cap3 ptr3 _ hle3 hc3_63 hp3_ne hbd3 => ?_
  rw [h16_8, h16_16, h40_8, h40_16, h64_8, h64_16]
  have hp1 := (ptsToU64_pair_eq (rb.sp - 224#64 + 16#64) (BitVec.ofNat 64 cap1) ptr1).symm
  have hp2 := (ptsToU64_pair_eq (rb.sp - 224#64 + 40#64) (BitVec.ofNat 64 cap2) ptr2).symm
  have hp3 := (ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) (BitVec.ofNat 64 cap3) ptr3).symm
  have hp80 := (ptsToU64_pair_eq (rb.sp - 224#64 + 80#64)
    (BitVec.ofNat 64 rec.signature.length) rec.timestamp).symm
  rw [h16_8] at hp1; rw [h40_8] at hp2; rw [h64_8] at hp3
  rw [show (rb.sp - 224#64 + 80#64) + 8#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hp80
  have hp96 : (ptsToU32 (rb.sp - 224#64 + 96#64) .full rec.id ∗
      ptsTo (rb.sp - 224#64 + 100#64) .full pad4) =
      ptsTo (rb.sp - 224#64 + 96#64) .full (leBytes32 rec.id ++ pad4) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 96#64) (dq := .full)
      (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
    rw [show (leBytes32 rec.id).length = 4 by simp,
      show (rb.sp - 224#64 + 96#64) + 4#64 = rb.sp - 224#64 + 100#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hp1]; sep_rw [Entails.of_eq hp2]; sep_rw [Entails.of_eq hp3]
  sep_rw [Entails.of_eq hp80]; sep_rw [Entails.of_eq hp96]
  have hsret_split : ptsToUninit rb.x0 88 =
      (ptsToUninit rb.x0 16 ∗
       ptsToUninit (rb.x0 + 16#64) 16 ∗
       ptsToUninit (rb.x0 + 32#64) 16 ∗
       ptsToUninit (rb.x0 + 48#64) 16 ∗
       ptsToUninit (rb.x0 + 64#64) 16 ∗
       ptsToUninit (rb.x0 + 80#64) 8) := by
    have h0 : ptsToUninit rb.x0 88 = ptsToUninit (rb.x0 + 0#64) (88 - 0) := by rw [BitVec.add_zero]
    rw [h0,
      spk_uninit_split rb.x0 0 16 88 (by omega) hsret_bd,
      spk_uninit_split rb.x0 16 16 88 (by omega) hsret_bd,
      spk_uninit_split rb.x0 32 16 88 (by omega) hsret_bd,
      spk_uninit_split rb.x0 48 16 88 (by omega) hsret_bd,
      spk_uninit_split rb.x0 64 16 88 (by omega) hsret_bd,
      BitVec.add_zero]
  rw [hsret_split]
  sym_steps
  refine spk_reaches_forget_any (rb.sp - 224#64 + 16#64)
    (leBytes64 (BitVec.ofNat 64 cap1) ++ leBytes64 ptr1) 16 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 32#64)
    (leBytes64 (BitVec.ofNat 64 rec.publicKey.length)) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 40#64)
    (leBytes64 (BitVec.ofNat 64 cap2) ++ leBytes64 ptr2) 16 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 56#64)
    (leBytes64 (BitVec.ofNat 64 rec.privateKey.length)) 8 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 64#64)
    (leBytes64 (BitVec.ofNat 64 cap3) ++ leBytes64 ptr3) 16 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 80#64)
    (leBytes64 (BitVec.ofNat 64 rec.signature.length) ++ leBytes64 rec.timestamp) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine spk_reaches_forget_any (rb.sp - 224#64 + 96#64)
    (leBytes32 rec.id ++ pad4) 8 (by simp [hpad4])
    (by sep_frame; exact Entails.rfl) ?_
  have hmerge160 : ptsToUninit (rb.sp - 224#64) 160 =
      (ptsToUninit (rb.sp - 224#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 16#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 32#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 40#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 56#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 104#64) 56) := by
    have h0 : ptsToUninit (rb.sp - 224#64) 160 = ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [h0,
      spk_uninit_split (rb.sp - 224#64) 0 16 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 16 16 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 32 8 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 40 16 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 56 8 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 64 16 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 80 16 160 (by omega) (by omega),
      spk_uninit_split (rb.sp - 224#64) 96 8 160 (by omega) (by omega),
      BitVec.add_zero]
  have hmerge160_ent :
      (ptsToUninit (rb.sp - 224#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 16#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 32#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 40#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 56#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 64#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 80#64) 16 ∗
       ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 104#64) 56) ⊢
      ptsToUninit (rb.sp - 224#64) 160 := Entails.of_eq hmerge160.symm
  refine Reaches.mono_pre (by sep_rw [hmerge160_ent]; exact Entails.rfl) ?_
  sym_stack_free
  sym_bind_regs rEnd
  refine Carbon.Reaches.ret (Q := fun _ =>
    StackBelow rb.sp (224 + spkDecodeSubStack m) ∗
    (SignedPreKeyDecodeResultOwn m.Block rb.x0 (some rec) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap physOut slotsOut)) rfl (spk_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have hq0_rt := Carbon.Pure.leBytes128_append rec.timestamp (BitVec.ofNat 64 rec.signature.length)
  have hx9_rt : leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (leBytes32 rec.id ++ pad4) 0 8) 0) =
      leBytes32 rec.id ++ pad4 := by
    have hl8 : (leBytes32 rec.id ++ pad4).length = 8 := by simp [hpad4]
    rw [Carbon.Pure.readSlice_zero_exact hl8, Carbon.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero]
    exact List.take_of_length_le (Nat.le_of_eq hl8)
  rw [Nat.add_comm (spkDecodeSubStack m) 224, hq0_rt, hx9_rt]
  have hs0 := ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1
  have hs16 := ptsToU64_pair_eq (rb.x0 + 16#64) (BitVec.ofNat 64 rec.publicKey.length)
    (BitVec.ofNat 64 cap2)
  have hs32 := ptsToU64_pair_eq (rb.x0 + 32#64) ptr2 (BitVec.ofNat 64 rec.privateKey.length)
  have hs48 := ptsToU64_pair_eq (rb.x0 + 48#64) (BitVec.ofNat 64 cap3) ptr3
  have hs64 := ptsToU64_pair_eq (rb.x0 + 64#64) (BitVec.ofNat 64 rec.signature.length) rec.timestamp
  rw [show (rb.x0 + 16#64) + 8#64 = rb.x0 + 24#64 by bv_omega] at hs16
  rw [show (rb.x0 + 32#64) + 8#64 = rb.x0 + 40#64 by bv_omega] at hs32
  rw [show (rb.x0 + 48#64) + 8#64 = rb.x0 + 56#64 by bv_omega] at hs48
  rw [show (rb.x0 + 64#64) + 8#64 = rb.x0 + 72#64 by bv_omega] at hs64
  have hs80 : ptsTo (rb.x0 + 80#64) .full (leBytes32 rec.id ++ pad4) =
      (ptsToU32 (rb.x0 + 80#64) .full rec.id ∗ ptsTo (rb.x0 + 84#64) .full pad4) := by
    have h := ptsTo_append (addr := rb.x0 + 80#64) (dq := .full)
      (bs1 := leBytes32 rec.id) (bs2 := pad4) (by simp [hpad4])
    rwa [show (leBytes32 rec.id).length = 4 by simp,
      show (rb.x0 + 80#64) + 4#64 = rb.x0 + 84#64 by bv_omega] at h
  rw [hs0, hs16, hs32, hs48, hs64, hs80]
  have hv1 : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap1) ∗
      ptsToU64 (rb.x0 + 8#64) .full ptr1 ∗
      ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 rec.publicKey.length) ∗
      (if cap1 = 0 then emp else ptsTo ptr1 .full rec.publicKey ∗
        (if (Dfrac.full : Dfrac) = .full then
           ptsToUninit (ptr1 + BitVec.ofNat 64 rec.publicKey.length) (cap1 - rec.publicKey.length) ∗
           m.Block ptr1 cap1 else emp))) ⊢
      RustVecU8Own m.Block rb.x0 .full rec.publicKey := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap1)
    refine Entails.trans ?_ (sepExists_intro _ ptr1)
    exact pure_sepConj_intro_left ⟨by omega, hle1, hc1_63, hp1_ne, hbd1⟩ Entails.rfl
  have hv2 : (ptsToU64 (rb.x0 + 24#64) .full (BitVec.ofNat 64 cap2) ∗
      ptsToU64 (rb.x0 + 32#64) .full ptr2 ∗
      ptsToU64 (rb.x0 + 40#64) .full (BitVec.ofNat 64 rec.privateKey.length) ∗
      (if cap2 = 0 then emp else ptsTo ptr2 .full rec.privateKey ∗
        (if (Dfrac.full : Dfrac) = .full then
           ptsToUninit (ptr2 + BitVec.ofNat 64 rec.privateKey.length) (cap2 - rec.privateKey.length) ∗
           m.Block ptr2 cap2 else emp))) ⊢
      RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey := by
    have h24_bd : (rb.x0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rb.x0.toNat + 24 < 2 ^ 64)]; omega
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap2)
    refine Entails.trans ?_ (sepExists_intro _ ptr2)
    rw [show (rb.x0 + 24#64) + 8#64 = rb.x0 + 32#64 by bv_omega,
        show (rb.x0 + 24#64) + 16#64 = rb.x0 + 40#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h24_bd, hle2, hc2_63, hp2_ne, hbd2⟩ Entails.rfl
  have hv3 : (ptsToU64 (rb.x0 + 48#64) .full (BitVec.ofNat 64 cap3) ∗
      ptsToU64 (rb.x0 + 56#64) .full ptr3 ∗
      ptsToU64 (rb.x0 + 64#64) .full (BitVec.ofNat 64 rec.signature.length) ∗
      (if cap3 = 0 then emp else ptsTo ptr3 .full rec.signature ∗
        (if (Dfrac.full : Dfrac) = .full then
           ptsToUninit (ptr3 + BitVec.ofNat 64 rec.signature.length) (cap3 - rec.signature.length) ∗
           m.Block ptr3 cap3 else emp))) ⊢
      RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature := by
    have h48_bd : (rb.x0 + 48#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rb.x0.toNat + 48 < 2 ^ 64)]; omega
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap3)
    refine Entails.trans ?_ (sepExists_intro _ ptr3)
    rw [show (rb.x0 + 48#64) + 8#64 = rb.x0 + 56#64 by bv_omega,
        show (rb.x0 + 48#64) + 16#64 = rb.x0 + 64#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨h48_bd, hle3, hc3_63, hp3_ne, hbd3⟩ Entails.rfl
  have hrec_pack :
      (RustVecU8Own m.Block rb.x0 .full rec.publicKey ∗
       RustVecU8Own m.Block (rb.x0 + 24#64) .full rec.privateKey ∗
       RustVecU8Own m.Block (rb.x0 + 48#64) .full rec.signature ∗
       ptsToU64 (rb.x0 + 72#64) .full rec.timestamp ∗
       ptsToU32 (rb.x0 + 80#64) .full rec.id ∗
       ptsTo (rb.x0 + 84#64) .full pad4) ⊢
      SignedPreKeyDecodeResultOwn m.Block rb.x0 (some rec) := by
    unfold SignedPreKeyDecodeResultOwn SignedPreKeyRecordStructureOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ Entails.rfl
  have hmono := m.Heap_mono hpa_rem hsa_rem
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]
  sep_rw [hrec_pack]; sep_rw [hmono]
  sep_frame

set_option maxRecDepth 16384 in
theorem spk_push_err_at_288 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (errPtr msgPtr fieldPtr fieldLen slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = none)
    (hpa_push : IO_STEP_PHYS ≤ paCur) (hsa_push : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 224#64 + 112#64)
    (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = 27#64)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x288#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
        ptsToU64 (rb.sp - 224#64 + 112#64) .full errPtr ∗
        ptsToUninit (rb.sp - 224#64 + 120#64) 40 ∗
        CliProstDecodeErr0Own m.Block errPtr ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  have hpa_after : physOut ≤ prostPushPhysAfter 0 0 paCur := by
    have hp : prostPushPhysAfter 0 0 paCur = paCur - 137216 := by
      unfold prostPushPhysAfter prostGrowPhysAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [show mallocPhysCost (32 * Nat.max 4 (2 * 0)) = 137216 by decide]
    rw [hp]; exact Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ prostPushSlotsAfter 0 0 saCur := by
    have hs0 : prostPushSlotsAfter 0 0 saCur = saCur - 32 := by
      unfold prostPushSlotsAfter prostGrowSlotsAfter prostRawVecGrowOneCap
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [show mallocSlotsCost (32 * Nat.max 4 (2 * 0)) = 32 by decide]
    rw [hs0]; exact Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have hsp0_224 := spk_sub224_bound hsp224
  have hpush_stack : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.2.1
  have hv288 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x288
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := rb.sp - 224#64 + 112#64, x1 := msgPtr, x2 := 27#64, x3 := fieldPtr, x4 := fieldLen,
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx0 hx1 hx2 hx3 hx4
    subst hsp_r hx29_r hx19_r hx24_r hx0 hx1 hx2 hx3 hx4; rfl]
  sym_open_inv [CliProstDecodeErr0Own] as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry := ⟨msgPtr, 27#64, fieldPtr, fieldLen⟩
  have hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length paCur saCur := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    have hc128 : mallocPhysCost (32 * Nat.max 4 (2 * 0)) = 137216 ∧
        mallocSlotsCost (32 * Nat.max 4 (2 * 0)) = 32 := by decide
    rw [hc128.1, hc128.2]
    exact ⟨by decide, Nat.le_trans (by decide) hpa_push, Nat.le_trans (by decide) hsa_push⟩
  have hcall := hext.wire.prost_err_push_ok (rb.sp - 224#64 + 112#64) .full errPtr kindBytes
    0 [] entry paCur saCur
  sym_call hcall
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := spkSavedRegs_after_call hs hcs_call
  have hpeek := prostDecodeErrorInner_peek_nz m.Block errPtr kindBytes
    (prostPushCapAfter 0 0) [entry]
  refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  have hbox := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := errPtr)
    (es := [entry]) hkind (by decide : prostPushCapAfter 0 0 ≤ 4)
  sep_rw [hbox]
  sym_steps
  refine spk_reaches_forget_any (rb.sp - 224#64 + 112#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
  have hm56 : ptsToUninit (rb.sp - 224#64 + 104#64) 56 =
      (ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
       ptsToUninit (rb.sp - 224#64 + 120#64) 40) := by
    rw [spk_uninit_split (rb.sp - 224#64) 104 8 160 (by omega) (by omega),
        spk_uninit_split (rb.sp - 224#64) 112 8 160 (by omega) (by omega)]
  apply reaches_perm_from_2nd
  · exact spk_epilogue_err_at_290 m errPtr slicePtr rec dqSlice bs
      (prostPushPhysAfter 0 0 paCur) (prostPushSlotsAfter 0 0 saCur) physOut slotsOut
      rb hsp hsp224 hsret_bd herr_nz hpa_after hsa_after hpl hcode hext
      (spkSavedRegs_step hs_call) rfl
  · unfold SpkSavedArea; rw [hm56]; sep_frame

set_option maxRecDepth 16384 in
theorem spk_from_err_at_174 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (kindWord slicePtr : BitVec 64) (k : Nat)
    (tail40 : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = none)
    (hk11 : k < 11) (hkw : kindWord = speTagBaseWord + BitVec.ofNat 64 k)
    (htail40 : tail40.length = 40)
    (hpa_from : IO_STEP_PHYS ≤ paCur) (hsa_from : IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - IO_STEP_PHYS) (hsa_rem : slotsOut ≤ saCur - IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r) (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x174#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 120#64) .full tail40 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  subst hopt
  have hpa72 : mallocPhysCost 72 ≤ paCur := Nat.le_trans (by decide) hpa_from
  have hsa72 : mallocSlotsCost 72 ≤ saCur := Nat.le_trans (by decide) hsa_from
  have hpa_after : physOut ≤ paCur - mallocPhysCost 72 :=
    Nat.le_trans hpa_rem (Nat.sub_le_sub_left (by decide) paCur)
  have hsa_after : slotsOut ≤ saCur - mallocSlotsCost 72 :=
    Nat.le_trans hsa_rem (Nat.sub_le_sub_left (by decide) saCur)
  have hsp0_224 := spk_sub224_bound hsp224
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.1
  have hv17c := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x17c
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x8 := kindWord, x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r hx8
    subst hsp_r hx29_r hx19_r hx24_r hx8; rfl]
  sym_steps to 0x17c
  have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
  have hcomb : (ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 kindWord) ∗
      ptsTo (rb.sp - 224#64 + 120#64) .full tail40) =
      ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 kindWord ++ tail40) := by
    have h := ptsTo_append (addr := rb.sp - 224#64 + 112#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := tail40) (by simp [leBytes64, htail40])
    rw [show (leBytes64 kindWord).length = 8 by simp,
      show (rb.sp - 224#64 + 112#64) + 8#64 = rb.sp - 224#64 + 120#64 by bv_omega] at h
    exact h.symm
  sep_rw [Entails.of_eq hcomb]
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [leBytes64, htail40]
  sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full
    (leBytes64 kindWord ++ tail40) paCur saCur)
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := spkSavedRegs_after_call hs hcs_call
  sym_bind_regs rFrom
  have hkind_ok : ProstKindNonOwning (leBytes64 kindWord ++ tail40) :=
    prostKindNonOwning_of_word tail40 htail40 hk11 hkw
  have hpeek := prostDecodeErrorInner_peek_nz m.Block rFrom.x0 (leBytes64 kindWord ++ tail40) 0 []
  refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
  sym_open_inv as ⟨herr_nz⟩
  have hbox := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := rFrom.x0) (cap := 0) (es := [])
    hkind_ok (by decide)
  sep_rw [hbox]
  sym_steps to 0x290
  refine spk_reaches_forget_any (rb.sp - 224#64 + 112#64) (leBytes64 kindWord ++ tail40) 48
    hlen48 (by sep_frame; exact Entails.rfl) ?_
  have hm56 : ptsToUninit (rb.sp - 224#64 + 104#64) 56 =
      (ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗ ptsToUninit (rb.sp - 224#64 + 112#64) 48) := by
    rw [spk_uninit_split (rb.sp - 224#64) 104 8 160 (by omega) (by omega)]
  apply reaches_perm_from_2nd
  · exact spk_epilogue_err_at_290 m rFrom.x0 slicePtr rec dqSlice bs
      (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
      rb hsp hsp224 hsret_bd herr_nz hpa_after hsa_after hpl hcode hext
      (spkSavedRegs_step hs_call) rfl
  · unfold SpkSavedArea; rw [hm56]; sep_frame

end LibsignalBinary.Proofs.Cli.ParseProstDecode1
