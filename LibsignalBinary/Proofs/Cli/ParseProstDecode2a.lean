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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstDecode1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ParseProstSkip1
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.ParseProstBytes
import LibsignalBinary.Proofs.Cli.ParseProstDecode1

/-!
# `SignedPreKeyRecordStructure::decode` Continuations & `bytes::merge` Tags (`Cli.ParseProstDecode2a`)

Proves `SpkLoopIH`, the `+0x05c` loop-continuation check, the `+0x260` `DecodeError::from` +
`DecodeError::push` error path, and field tags `2, 3, 4` (`bytes::merge`) of
`<SignedPreKeyRecordStructure as prost::Message>::decode` (`206i`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstDecode2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit regsOwn Reaches
  pure_sepConj_intro_left ptsToUninit_add ptsTo_uninit_of_full sepConj_mono_left bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open CryptoVerification.RecordCodecs (decodeFieldsLoop SignedPreKeyRecordStructure)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstKindNonOwning)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn
  cliProstDecodeErr0Own_of_inner cliProstDecodeErr0Own_peek_nz
  ptsToU64_pair_eq reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Cli.ParseProstSkip1 (drop_chain)
open LibsignalBinary.Proofs.Cli.ParseProstBytes1 (
  bytesMergeStepPhys cliBytesMergeSubStack
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseProstBytes (cli_prost_bytes_merge_atom_ok)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1a (
  cliSignedPreKeyDecodeAtom spkDecodeSubStack spkDecodeSubStack_bounds
  spkLoopPhys spkLoopSlots spkBytesMergeStepPhys_le_two_ioStep
  mergeBytes_some_suffix
  SpkSavedRegs spkSavedRegs_step spkSavedRegs_after_call
  SpkSavedArea SpkFieldsStackOwn SpkDecodePost
  spk_sub224_bound spk_off_eq
)
open LibsignalBinary.Proofs.Cli.StoresDefs (spkDecodeSteps)
open LibsignalBinary.Proofs.Cli.ParseProstDecode1 (
  spk_epilogue_ok_at_290 spk_push_err_at_288
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_5Atom
  lanon_003f00a79e91920624d59726495b7b90_7Atom
  lanon_003f00a79e91920624d59726495b7b90_8Atom
  lanon_003f00a79e91920624d59726495b7b90_9Atom
  lanon_003f00a79e91920624d59726495b7b90_10Atom
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  cliProstBytesMergeSpec_frameX16 cliProstBytesMergeSpec_frameX30

attribute [local irreducible] spkDecodeSubStack cliBytesMergeSubStack

/-! ## 1. Loop-Continuation Hypothesis & `+0x05c` / `+0x260` Shared Continuations -/

/-- Inductive continuation type at loop head `+0x068` for strictly shorter remaining slices. -/
@[expose] def SpkLoopIH {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (opt : Option SignedPreKeyRecordStructure)
    (curLen physOut slotsOut : Nat) (rb : MachineRegs) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (rec' : SignedPreKeyRecordStructure) (paNext saNext : Nat),
    nextBs.length < curLen →
    1 ≤ nextBs.length →
    nextBs.length ≤ bs.length →
    nextBs = bs.drop (bs.length - nextBs.length) →
    opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs →
    spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext →
    spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext →
    physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) →
    slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) →
    ∀ (rLoop : MachineRegs), SpkSavedRegs rb rLoop →
      Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x68#64)
        (ctx ∗ regsOwn rLoop ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
          SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec' ∗
          CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
          ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
          ptsToUninit rb.x0 88 ∗
          ptsTo slicePtr dqSlice bs ∗
          m.Heap paNext saNext)
        (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb)

def callPreRegs {rMid rPost : MachineRegs}
    (_ : CalleeSavedPreserved rMid rPost) : MachineRegs := rMid

theorem uninit48_split_8_40 (sp0 : BitVec 64) (hbd : sp0.toNat + 224 ≤ 2 ^ 64) :
    ptsToUninit (sp0 + 112#64) 48 =
      (ptsToUninit (sp0 + 112#64) 8 ∗ ptsToUninit (sp0 + 120#64) 40) := by
  have h112 : (sp0 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp0.toNat + 112 < 2 ^ 64)]; omega
  have h := ptsToUninit_add (addr := sp0 + 112#64) (m := 8) (n := 40) (by decide)
  rwa [show (sp0 + 112#64) + 8#64 = sp0 + 120#64 by bv_omega] at h

theorem uninit56_of_8_48 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 104#64) 8 ∗ ptsToUninit (sp0 + 112#64) 48) =
      ptsToUninit (sp0 + 104#64) 56 := by
  have h := ptsToUninit_add (addr := sp0 + 104#64) (m := 8) (n := 48) (by decide)
  rw [show (sp0 + 104#64) + 8#64 = sp0 + 112#64 by bv_omega] at h
  exact h.symm

theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) :
    Reaches onExit pc P post := by
  rw [← hlen] at hk
  exact Reaches.mono_pre hextract
    (Reaches.bupd_left
      (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)) hk)

theorem spk_bm_budget {stepPhys curSteps paCur saCur physOut slotsOut : Nat}
    (hstep : stepPhys ≤ 2 * IO_STEP_PHYS) (hpos : 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * stepPhys ≤ paCur ∧ 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - 2 * stepPhys ∧ IO_STEP_SLOTS ≤ saCur - 72 ∧
    physOut ≤ paCur - 2 * stepPhys - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - 72 - IO_STEP_SLOTS ∧
    (∀ nextSteps, nextSteps + 1 ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur - 2 * stepPhys ∧
      spkLoopSlots nextSteps ≤ saCur - 72 ∧
      physOut ≤ (paCur - 2 * stepPhys) - spkLoopPhys nextSteps ∧
      slotsOut ≤ (saCur - 72) - spkLoopSlots nextSteps) := by
  have h5p : 5 * IO_STEP_PHYS ≤ spkLoopPhys curSteps :=
    Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have h5s : 5 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps :=
    Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  have hs36 : IO_STEP_SLOTS = 36 := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hlt1 => ?_⟩
  have hdp : spkLoopPhys nextSteps + 4 * IO_STEP_PHYS ≤ spkLoopPhys curSteps := by
    unfold spkLoopPhys; rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have hds : spkLoopSlots nextSteps + 4 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps := by
    unfold spkLoopSlots; rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spk_step1_budget {curSteps paCur saCur physOut slotsOut : Nat}
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps) :
    2 * IO_STEP_PHYS ≤ paCur ∧ 2 * IO_STEP_SLOTS ≤ saCur ∧
    physOut ≤ paCur - 2 * IO_STEP_PHYS ∧ slotsOut ≤ saCur - 2 * IO_STEP_SLOTS ∧
    mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur ∧
    IO_STEP_PHYS ≤ paCur - mallocPhysCost 72 ∧ IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72 ∧
    physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS ∧
    slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS ∧
    physOut ≤ paCur - mallocPhysCost 72 ∧ slotsOut ≤ saCur - mallocSlotsCost 72 ∧
    (∀ nextSteps, nextSteps ≤ curSteps →
      spkLoopPhys nextSteps ≤ paCur ∧ spkLoopSlots nextSteps ≤ saCur ∧
      physOut ≤ paCur - spkLoopPhys nextSteps ∧ slotsOut ≤ saCur - spkLoopSlots nextSteps) := by
  have h2p : 2 * IO_STEP_PHYS ≤ spkLoopPhys curSteps :=
    Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have h2s : 2 * IO_STEP_SLOTS ≤ spkLoopSlots curSteps :=
    Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, fun nextSteps hle => ?_⟩
  have hdp : spkLoopPhys nextSteps ≤ spkLoopPhys curSteps :=
    Nat.mul_le_mul_right IO_STEP_PHYS (by omega)
  have hds : spkLoopSlots nextSteps ≤ spkLoopSlots curSteps :=
    Nat.mul_le_mul_right IO_STEP_SLOTS (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem forget_cursor_and_slice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (sp0 dPtr dLen : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : rest ⊢
      (ptsToU64 (sp0 + 104#64) .full sp0 ∗
       ptsToU64 sp0 .full dPtr ∗
       ptsToU64 (sp0 + 8#64) .full dLen) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((ptsToUninit sp0 16 ∗ ptsToUninit (sp0 + 104#64) 8) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ hextract)) ?_
  have hp := (ptsToU64_pair_eq sp0 dPtr dLen).symm
  sep_rw [Entails.of_eq hp]
  refine reaches_forget_any sp0 (leBytes64 dPtr ++ leBytes64 dLen) 16 (by simp [leBytes64])
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_any (sp0 + 104#64) (leBytes64 sp0) 8 (by simp [leBytes64])
    (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) hk

theorem spk_after_field_at_5c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (rec' : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs nextBs : List (BitVec 8))
    (curLen paNext saNext physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hbs_cap : bs.length ≤ FILE_CAP)
    (hlt : nextBs.length < curLen) (hle_bs : nextBs.length ≤ bs.length)
    (hdrop : nextBs = bs.drop (bs.length - nextBs.length))
    (hopt : opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs)
    (hpa_next : spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs) ≤ paNext)
    (hsa_next : spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs) ≤ saNext)
    (hpa_rem : physOut ≤ paNext - spkLoopPhys (spkDecodeSteps nextBs.length rec' nextBs))
    (hsa_rem : slotsOut ≤ saNext - spkLoopSlots (spkDecodeSteps nextBs.length rec' nextBs))
    (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x5c#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec' ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paNext saNext)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hoff56 := (spk_off_eq (rb.sp - 224#64)).1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  sym_open_inv [CliProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hnext_bd⟩
  sym_steps; sym_branch hcbz_rem
  · have hlen0 : nextBs.length = 0 := by
      simp only [beq_iff_eq] at hcbz_rem
      have ht := congrArg BitVec.toNat hcbz_rem
      unfold FILE_CAP at hbs_cap
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nextBs.length < 2 ^ 64)] at ht
    have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    have hopt_some : opt = some rec' := hopt
    sym_steps to 0x290
    refine forget_cursor_and_slice (rb.sp - 224#64) _ _
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact spk_epilogue_ok_at_290 m slicePtr rec' opt dqSlice bs paNext saNext physOut slotsOut
        rb hsp hsp224 hsret_bd hopt_some (by omega) (by omega) hcode (spkSavedRegs_step hs) rfl
    · unfold SpkSavedArea
      rw [← uninit56_of_8_48 (rb.sp - 224#64)]
      sep_frame
  · have hpos : 1 ≤ nextBs.length := by
      by_contra h0
      have hz : nextBs.length = 0 := by omega
      rw [hz] at hcbz_rem; simp at hcbz_rem
    have hpack_cur :
        (ptsToU64 (rb.sp - 224#64 + 104#64) .full (rb.sp - 224#64) ∗
         ptsToU64 (rb.sp - 224#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) ∗
         ptsToU64 (rb.sp - 224#64 + 8#64) .full (BitVec.ofNat 64 nextBs.length)) ⊢
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs :=
      pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnext_bd⟩ Entails.rfl
    apply reaches_perm_from_2nd
    · exact ih nextBs rec' paNext saNext hlt hpos hle_bs hdrop hopt
        hpa_next hsa_next hpa_rem hsa_rem _ (spkSavedRegs_step hs)
    · unfold SpkSavedArea
      sep_rw [hpack_cur]
      sep_frame

theorem spk_from_and_push_at_260 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (kindBytes : List (BitVec 8)) (rec : SignedPreKeyRecordStructure)
    (opt : Option SignedPreKeyRecordStructure) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hopt : opt = none)
    (hkind : ProstKindNonOwning kindBytes)
    (hpa_in : 2 * IO_STEP_PHYS ≤ paCur) (hsa_in : 2 * IO_STEP_SLOTS ≤ saCur)
    (hpa_rem : physOut ≤ paCur - 2 * IO_STEP_PHYS)
    (hsa_rem : slotsOut ≤ saCur - 2 * IO_STEP_SLOTS)
    (hpl : CliParsePlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (hs : SpkSavedRegs rb r) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x260#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        ptsToUninit (rb.sp - 224#64) 16 ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full kindBytes ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hsp0_224 := spk_sub224_bound hsp224
  have hfrom_stack : 32 + m.mallocStackNeed ≤ spkDecodeSubStack m :=
    (spkDecodeSubStack_bounds m).2.2.2.1
  have hv264 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x264
  have hoff48 := (spk_off_eq (rb.sp - 224#64)).2.1
  dsimp only [SpkSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  sym_steps to 0x264
  have h112_bd : (rb.sp - 224#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
  have hm72 : mallocPhysCost 72 ≤ IO_STEP_PHYS ∧ mallocSlotsCost 72 ≤ IO_STEP_SLOTS := by decide
  have hpa72 : mallocPhysCost 72 ≤ paCur := by have := hm72.1; omega
  have hsa72 : mallocSlotsCost 72 ≤ saCur := by have := hm72.2; omega
  have hpa_push : IO_STEP_PHYS ≤ paCur - mallocPhysCost 72 := by have := hm72.1; omega
  have hsa_push : IO_STEP_SLOTS ≤ saCur - mallocSlotsCost 72 := by have := hm72.2; omega
  have hpa_after : physOut ≤ paCur - mallocPhysCost 72 - IO_STEP_PHYS := by have := hm72.1; omega
  have hsa_after : slotsOut ≤ saCur - mallocSlotsCost 72 - IO_STEP_SLOTS := by have := hm72.2; omega
  have hkind_len : kindBytes.length = 48 := hkind.1
  sym_call (hext.wire.prost_err_from_ok (rb.sp - 224#64 + 112#64) .full kindBytes paCur saCur)
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := spkSavedRegs_after_call hs hcs_call
  sym_bind_regs rFrom
  have herr0 := cliProstDecodeErr0Own_of_inner m.Block rFrom.x0 kindBytes hkind
  sep_rw [herr0]
  refine reaches_forget_any (rb.sp - 224#64 + 112#64) kindBytes 48 hkind.1
    (by sep_frame; exact Entails.rfl) ?_
  rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
  sym_steps to 0x288
  apply reaches_perm_from_2nd
  · exact spk_push_err_at_288 m rFrom.x0
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_10Atom.id) 9#64 slicePtr
      rec opt dqSlice bs (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut
      rb hsp hsp224 hsret_bd hopt hpa_push hsa_push hpa_after hsa_after hpl hcode hext
      (spkSavedRegs_step hs_call) hoff48 rfl rfl rfl rfl
  · unfold SpkSavedArea ptsToU64; sep_frame

/-! ## 2. Per-Tag Field Merge Branches (`tags 1, 2, 3, 4, 5` & `skip_field`) -/

theorem spk_branch_tag3_at_4c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hsteps_pos : 1 ≤ curSteps)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 3 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x4c#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hv54 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x54
  have hbm_stack : 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m := by
    have hb2 := (spkDecodeSubStack_bounds m).2.1
    unfold cliBytesMergeSubStack; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, _, _, h24_24, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hstep_le, hmax_le⟩ := spkBytesMergeStepPhys_le_two_ioStep (Nat.le_trans hrest_le hbs_cap)
  rcases spk_bm_budget hstep_le hsteps_pos hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_bm, hsa_bm, hpa_e1, hsa_e1, hpa_e2, hsa_e2, hnext_bud⟩
  have hr62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hsplit_bs : ptsTo slicePtr dqSlice bs =
      (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) :=
    LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  sym_steps to 0x54
  let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * rest.length))
  sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 40#64)
    (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.privateKey rest
    paCur saCur hpl hctx hext)
  have hcs_bm : CalleeSavedPreserved _ _ := ‹_›
  have hs_bm := spkSavedRegs_after_call hs hcs_bm
  sym_bind_regs rBm
  cases hm : mergeBytes wt rest with
  | some p =>
    rcases p with ⟨valBs, nextBs⟩
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨_, hnext1, hnext_drop⟩ := mergeBytes_some_suffix hm
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop (by omega) hnext_drop
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
    sym_branch hcbnz
    · exfalso; rw [hx0_0] at hcbnz; simp at hcbnz
    · rcases hnext_bud _ hopt_step.2 with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr { rec with privateKey := valBs } opt
          dqSlice bs nextBs curLen (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_bm)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
  | none =>
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rBm.x0
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbnz
    · rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x288
      apply reaches_perm_from_2nd
      · exact spk_push_err_at_288 m rBm.x0
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_8Atom.id) 11#64 slicePtr
          rec opt dqSlice bs (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hopt_step hpa_e1 hsa_e1 hpa_e2 hsa_e2
          hpl hcode hext (spkSavedRegs_step hs_bm) hoff48 rfl rfl rfl rfl
      · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame
    · exfalso
      simp only [bne_eq_false_iff_eq] at hcbnz
      exact herr_nz hcbnz

theorem spk_branch_tag2_at_ec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hsteps_pos : 1 ≤ curSteps)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 2 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0xec#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hvf4 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0xf4
  have hbm_stack : 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m := by
    have hb2 := (spkDecodeSubStack_bounds m).2.1
    unfold cliBytesMergeSubStack; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hstep_le, hmax_le⟩ := spkBytesMergeStepPhys_le_two_ioStep (Nat.le_trans hrest_le hbs_cap)
  rcases spk_bm_budget hstep_le hsteps_pos hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_bm, hsa_bm, hpa_e1, hsa_e1, hpa_e2, hsa_e2, hnext_bud⟩
  have hr62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hsplit_bs : ptsTo slicePtr dqSlice bs =
      (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) :=
    LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  sym_steps to 0xf4
  let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * rest.length))
  have hrefl16 : rb.sp - 224#64 + 16#64 = rb.sp - 224#64 + 16#64 := rfl
  sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 16#64)
    (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.publicKey rest
    paCur saCur hpl hctx hext)
  have hcs_bm : CalleeSavedPreserved _ _ := ‹_›
  have hs_bm := spkSavedRegs_after_call hs hcs_bm
  sym_bind_regs rBm
  cases hm : mergeBytes wt rest with
  | some p =>
    rcases p with ⟨valBs, nextBs⟩
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨_, hnext1, hnext_drop⟩ := mergeBytes_some_suffix hm
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop (by omega) hnext_drop
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
    sym_branch hcbz
    · rcases hnext_bud _ hopt_step.2 with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr { rec with publicKey := valBs } opt
          dqSlice bs nextBs curLen (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_bm)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · exfalso; rw [hx0_0] at hcbz; simp at hcbz
  | none =>
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rBm.x0
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x288
      apply reaches_perm_from_2nd
      · exact spk_push_err_at_288 m rBm.x0
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_7Atom.id) 10#64 slicePtr
          rec opt dqSlice bs (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hopt_step hpa_e1 hsa_e1 hpa_e2 hsa_e2
          hpl hcode hext (spkSavedRegs_step hs_bm) hoff48 rfl rfl rfl rfl
      · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame

theorem spk_branch_tag4_at_100 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (wt : WireType) (slicePtr : BitVec 64)
    (rec : SignedPreKeyRecordStructure) (opt : Option SignedPreKeyRecordStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (curLen curSteps paCur saCur physOut slotsOut : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + spkDecodeSubStack m ≤ rb.sp.toNat)
    (hsret_bd : rb.x0.toNat + 88 ≤ 2 ^ 64) (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP) (hsteps_pos : 1 ≤ curSteps)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ bs.length)
    (hrest_drop : rest = bs.drop (bs.length - rest.length))
    (hopt_step : match SignedPreKeyRecordStructure.mergeField rec 4 wt rest with
      | none => opt = none
      | some (rec', nextBs) =>
        opt = decodeFieldsLoop SignedPreKeyRecordStructure.mergeField nextBs.length rec' nextBs ∧
          spkDecodeSteps nextBs.length rec' nextBs + 1 ≤ curSteps)
    (hpa_cur : spkLoopPhys curSteps ≤ paCur) (hsa_cur : spkLoopSlots curSteps ≤ saCur)
    (hpa_rem : physOut ≤ paCur - spkLoopPhys curSteps)
    (hsa_rem : slotsOut ≤ saCur - spkLoopSlots curSteps)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m)
    (ih : SpkLoopIH ctx m slicePtr dqSlice bs opt curLen physOut slotsOut rb)
    (hs : SpkSavedRegs rb r) (hx0_wt : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    Reaches onExit (pl.atomAddr cliSignedPreKeyDecodeAtom.id + 0x100#64)
      (ctx ∗ regsOwn r ∗ SpkSavedArea rb (spkDecodeSubStack m) ∗
        SpkFieldsStackOwn m.Block (rb.sp - 224#64) rec ∗
        CliProstBufCursorOwn (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsToUninit (rb.sp - 224#64 + 112#64) 48 ∗
        ptsToUninit rb.x0 88 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (SpkDecodePost m rb.x0 slicePtr dqSlice bs opt physOut slotsOut rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSignedPreKeyDecodeAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hsp0_224 := spk_sub224_bound hsp224
  have hv108 := hpl.no_veneers cliSignedPreKeyDecodeAtom.id 0x108
  have hbm_stack : 224 + cliBytesMergeSubStack m ≤ spkDecodeSubStack m := by
    have hb2 := (spkDecodeSubStack_bounds m).2.1
    unfold cliBytesMergeSubStack; omega
  rcases spk_off_eq (rb.sp - 224#64) with ⟨hoff56, hoff48, _, _, _, h24_48, _, _, _, _, _, _, _, _⟩
  obtain ⟨hstep_le, hmax_le⟩ := spkBytesMergeStepPhys_le_two_ioStep (Nat.le_trans hrest_le hbs_cap)
  rcases spk_bm_budget hstep_le hsteps_pos hpa_cur hsa_cur hpa_rem hsa_rem with
    ⟨hpa_bm, hsa_bm, hpa_e1, hsa_e1, hpa_e2, hsa_e2, hnext_bud⟩
  have hr62 : rest.length < 2 ^ 62 := by unfold FILE_CAP at hbs_cap; omega
  have hsplit_bs : ptsTo slicePtr dqSlice bs =
      (ptsTo slicePtr dqSlice (bs.take (bs.length - rest.length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest) :=
    LibsignalBinary.Proofs.Cli.ParseProstSkip1.ptsTo_split_at_drop (dq := dqSlice) hslice_bd hrest_le hrest_drop
  dsimp only [SpkSavedArea, SpkFieldsStackOwn]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1; have hx24_r := hs.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x0, x24 := (rb.sp - 224#64) + 16#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r hx24_r
    subst hsp_r hx29_r hx19_r hx24_r; rfl]
  rw [hsplit_bs]
  sym_steps to 0x108
  let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * rest.length))
  sym_call (cli_prost_bytes_merge_atom_ok m wt (rb.sp - 224#64 + 64#64)
    (rb.sp - 224#64 + 104#64) (rb.sp - 224#64)
    (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rec.signature rest
    paCur saCur hpl hctx hext)
  have hcs_bm : CalleeSavedPreserved _ _ := ‹_›
  have hs_bm := spkSavedRegs_after_call hs hcs_bm
  sym_bind_regs rBm
  cases hm : mergeBytes wt rest with
  | some p =>
    rcases p with ⟨valBs, nextBs⟩
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    obtain ⟨_, hnext1, hnext_drop⟩ := mergeBytes_some_suffix hm
    obtain ⟨hn_le_bs, hn_drop_bs⟩ := drop_chain hrest_le hrest_drop (by omega) hnext_drop
    sym_open_inv as ⟨hx0_0⟩
    rw [show bs.length - rest.length + (rest.length - nextBs.length) = bs.length - nextBs.length by omega]
    sym_branch hcbz
    · rcases hnext_bud _ hopt_step.2 with ⟨hpa_n, hsa_n, hpa_rn, hsa_rn⟩
      apply reaches_perm_from_2nd
      · exact spk_after_field_at_5c m slicePtr { rec with signature := valBs } opt
          dqSlice bs nextBs curLen (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hbs_cap (by omega) hn_le_bs hn_drop_bs hopt_step.1
          hpa_n hsa_n hpa_rn hsa_rn hcode ih (spkSavedRegs_step hs_bm)
      · unfold SpkSavedArea SpkFieldsStackOwn; sep_frame
    · exfalso; rw [hx0_0] at hcbz; simp at hcbz
  | none =>
    dsimp only []
    sep_rw [Entails.of_eq hsplit_bs.symm]
    dsimp only [SignedPreKeyRecordStructure.mergeField] at hopt_step
    rw [hm] at hopt_step; dsimp only [Option.map] at hopt_step
    have hpeek := cliProstDecodeErr0Own_peek_nz m.Block rBm.x0
    refine Reaches.mono_pre (by sep_rw [hpeek]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · rw [uninit48_split_8_40 (rb.sp - 224#64) hsp0_224]
      refine reaches_forget_any (rb.sp - 224#64 + 104#64) (leBytes64 (rb.sp - 224#64)) 8
        (by simp [leBytes64]) (by unfold ptsToU64; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x288
      apply reaches_perm_from_2nd
      · exact spk_push_err_at_288 m rBm.x0
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_5Atom.id)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_9Atom.id) 9#64 slicePtr
          rec opt dqSlice bs (paCur - 2 * stepPhys) (saCur - 72) physOut slotsOut
          rb hsp hsp224 hsret_bd hopt_step hpa_e1 hsa_e1 hpa_e2 hsa_e2
          hpl hcode hext (spkSavedRegs_step hs_bm) hoff48 rfl rfl rfl rfl
      · unfold SpkSavedArea SpkFieldsStackOwn ptsToU64; sep_frame


end LibsignalBinary.Proofs.Cli.ParseProstDecode2a
