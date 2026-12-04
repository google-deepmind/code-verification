/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsPksm2b
import LibsignalBinary.Proofs.Protocol.CodecsPksm2c

/-!
# `P028` (`PreKeySignalMessage::try_from`) Loop Join & Linear `Vec` Cleanups (`Protocol.CodecsPksm3a`)

Defines `OptVecHeapOwn`, `CleanupVecOwn`, `SomeCleanupVecOwn`, `OptBoxSliceRegOwn`, and
`PksmCleanupEnv` so post-decode error and `Ok` paths in `P028` free up to 4 `Option<Vec<u8>>` slots
linearly without `2 ^ 4` case branching, and proves the `+0x474` decode-error cleanup and shared
post-decode cleanup ladders (`+0x6c0`, `+0x83c`, `+0x84c`, `+0x888` -> `+0x51c`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add bupd_intro bupd_mono bupd_frame_l bupd_frame_r sepConj_assoc sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  sepExists_sepConj_right pure_sepConj_intro_left pure_sepConj_elim_left pers_dup)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage)
open LibsignalBinary.Generated.Protocol (cst16_off560Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolCodecsCtx ro_alias_cst16_off560)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord
  RustVecU8Own OptVecU8Own ProstDecodeErrorBoxOwn)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueDecodeErrorBoxSpec_frameX16
  dropGlueDecodeErrorBoxSpec_frameX30 drop_glue_decode_error_box_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt FlatU32WordAt optU32Tag optU32WordAt_to_flat)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (Simd9To15Eq smSubStackNeed
  mallocPhysCost_le_stepPhys reallocPhysCost_le_stepPhys mallocSlotsCost_le_32 reallocSlotsCost_le_36)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (pksmPostPhys pksmPostSlots pksmSubStackNeed
  PksmCalleeSavedArea PksmProtoFieldsOwn PksmPostLoopRegs simd9To15Eq_after_call
  sub1_cmn3_hi_niche sub1_cmn3_hi_zero sub1_cmn3_hi_pos reaches_with_roData pksmOptNone_of_copyTag)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (reaches_with_regs reaches_sep_pure reaches_materialize_any)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (add_off_bd pksm_epilogue_at_51c)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

/-! ## 1. `OptVecHeapOwn`, `CleanupVecOwn`, `SomeCleanupVecOwn`, & Budget Lemmas -/

@[expose] def OptVecHeapOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) : SepProp :=
  match opt with
  | none => ⌜capW = vecNoneNicheWord⌝ ∗ emp
  | some bs => ∃ₛ cap : Nat,
      ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64⌝ ∗
      (if cap = 0 then emp else ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap)

@[expose] def CleanupVecOwn (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

@[expose] def SomeCleanupVecOwn (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) : SepProp :=
  ∃ₛ allocCap : Nat,
    ⌜(allocCap = 0 ∧ capW = 0#64) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)

@[expose] def OptBoxSliceRegOwn (block : BitVec 64 → Nat → SepProp)
    (ptrW lenW : BitVec 64) (opt : Option KyberPayload) : SepProp :=
  match opt with | none => ⌜ptrW = 0#64⌝ ∗ emp | some kp => BoxSliceRetOwn block ptrW lenW kp.ciphertext

@[expose] def PksmFrameAt84c (spF ptrBk ptrIk : BitVec 64) : SepProp :=
  ptsToUninit spF 80 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗
  ptsToUninit (spF + 0x58#64) 408 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk

@[expose] def PksmFrameAtAac (spF ptrBk ptrMsg ptrIk : BitVec 64) : SepProp :=
  ptsToUninit spF 80 ∗ ptsToU64 (spF + 0x50#64) .full ptrBk ∗ ptsToU64 (spF + 0x58#64) .full ptrMsg ∗
  ptsToUninit (spF + 0x60#64) 400 ∗ ptsToU64 (spF + 0x1f8#64) .full ptrIk

@[expose] def PksmRetPost (rb0 : MachineRegs) (stackCap : Nat) (PostBody : SepProp) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ PostBody

structure PksmCleanupEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) where
  rb0 : MachineRegs
  pa : Nat
  sa : Nat
  stackCap : Nat
  PostBody : SepProp
  hpl : ProtocolPlacementCore pl
  hcodecs : ctx ⊢ ProtocolCodecsCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hsp_al : rb0.sp.toNat % 16 = 0
  h608_sp : 608 ≤ rb0.sp.toNat
  h608_cap : 608 ≤ stackCap
  hfree_stk : m.freeStackNeed ≤ stackCap - 608

@[expose] def PksmCleanupEnv.spF {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmCleanupEnv ctx m) : BitVec 64 := e.rb0.sp - 608#64

@[expose] def PksmCleanupEnv.retPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmCleanupEnv ctx m) : BitVec 64 → SepProp :=
  PksmRetPost e.rb0 e.stackCap e.PostBody

theorem PksmCleanupEnv.sp608_bd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmCleanupEnv ctx m) :
    e.spF.toNat + 608 ≤ 2 ^ 64 := by
  have hle : (608#64 : BitVec 64) ≤ e.rb0.sp := by rw [BitVec.le_def]; change 608 ≤ e.rb0.sp.toNat; exact e.h608_sp
  have hlt := e.rb0.sp.isLt; dsimp only [PksmCleanupEnv.spF]; rw [BitVec.toNat_sub_of_le hle]
  change e.rb0.sp.toNat - 608 + 608 ≤ 2 ^ 64; omega

theorem PksmCleanupEnv.spF_al {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (e : PksmCleanupEnv ctx m) :
    e.spF.toNat % 16 = 0 := by
  have hle : (608#64 : BitVec 64) ≤ e.rb0.sp := by rw [BitVec.le_def]; change 608 ≤ e.rb0.sp.toNat; exact e.h608_sp
  have h0 := e.hsp_al; dsimp only [PksmCleanupEnv.spF]; rw [BitVec.toNat_sub_of_le hle]
  change (e.rb0.sp.toNat - 608) % 16 = 0; omega

theorem pksm_post_subStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {smStack subStack : Nat} (hsub : pksmSubStackNeed m smStack ≤ subStack) :
    m.freeStackNeed ≤ subStack ∧ 32 + m.freeStackNeed ≤ subStack ∧ 32 ≤ subStack ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ subStack ∧
    m.mallocStackNeed ≤ subStack ∧ 96 ≤ subStack ∧ smStack ≤ subStack ∧ 48 + m.mallocStackNeed ≤ subStack := by
  have hsm_le : smSubStackNeed m ≤ subStack := by unfold pksmSubStackNeed at hsub; exact (Nat.le_max_left _ _).trans hsub
  have hcall_sm : smStack ≤ subStack := by unfold pksmSubStackNeed at hsub; exact (Nat.le_max_right _ _).trans hsub
  unfold smSubStackNeed at hsm_le
  have hmax : Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ 64 + m.freeStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hcall_sm, by omega⟩

theorem pksm_post_heap_bounds {bsLen : Nat} (kct : List (BitVec 8)) (hkct : kct.length ≤ bsLen) :
    mallocPhysCost 68 ≤ pksmPostPhys bsLen ∧ mallocSlotsCost 68 ≤ pksmPostSlots ∧
    mallocPhysCost 54 ≤ pksmPostPhys bsLen ∧ mallocSlotsCost 54 ≤ pksmPostSlots ∧
    vecIntoBoxedPhysCost kct + (if bsLen = 0 then 0 else mallocPhysCost bsLen) ≤ pksmPostPhys bsLen ∧
    vecIntoBoxedSlotsCost kct + (if bsLen = 0 then 0 else mallocSlotsCost bsLen) ≤ pksmPostSlots := by
  unfold pksmPostPhys pksmPostSlots vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  have h68p := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) ((by decide : 68 ≤ 72).trans (Nat.le_max_left 72 bsLen))
  have h54p := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) ((by decide : 54 ≤ 72).trans (Nat.le_max_left 72 bsLen))
  have hkctp := reallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) (hkct.trans (Nat.le_max_right 72 bsLen))
  have hbsp := mallocPhysCost_le_stepPhys (maxReq := Nat.max 72 bsLen) (Nat.le_max_right 72 bsLen)
  have h68s := mallocSlotsCost_le_32 68; have h54s := mallocSlotsCost_le_32 54
  have hkcts := reallocSlotsCost_le_36 kct.length; have hbss := mallocSlotsCost_le_32 bsLen
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩ <;> (split <;> split <;> omega)

private theorem split_bytes16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    bs = leBytes64 (Arm64.word64OfBytesLE bs 0) ++ leBytes64 (Arm64.word64OfBytesLE bs 8) := by
  have ht := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  have hd := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := 0) (by simp [h])
  have hoff8 : Arm64.word64OfBytesLE (bs.drop 8) 0 = Arm64.word64OfBytesLE bs 8 := by
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h; rfl
  rw [List.drop_zero] at ht hd; rw [List.take_of_length_le (by simp [h]), hoff8] at hd
  conv => lhs; rw [← List.take_append_drop 8 bs]
  rw [ht, hd]

theorem optVecU8_to_words (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecU8Own block slot .full opt ⊢ ∃ₛ capW : BitVec 64, ∃ₛ ptrW : BitVec 64, ∃ₛ lenW : BitVec 64,
      ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length)⌝ ∗
      ptsTo slot .full (leBytes64 capW ++ leBytes64 ptrW) ∗ ptsToU64 (slot + 16#64) .full lenW ∗ OptVecHeapOwn block capW ptrW opt := by
  let Body : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun cW pW lW =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lW = BitVec.ofNat 64 bs.length)⌝ ∗
    ptsTo slot .full (leBytes64 cW ++ leBytes64 pW) ∗ ptsToU64 (slot + 16#64) .full lW ∗ OptVecHeapOwn block cW pW opt
  cases opt with
  | none =>
    dsimp only [OptVecU8Own]; refine sepExists_elim fun tail16 => pure_sepConj_elim_left fun ⟨hs24, ht16⟩ => ?_
    let pW := Arm64.word64OfBytesLE tail16 0; let lW := Arm64.word64OfBytesLE tail16 8
    have ht_split : ptsTo (slot + 8#64) .full tail16 = (ptsToU64 (slot + 8#64) .full pW ∗ ptsToU64 (slot + 16#64) .full lW) := by
      conv => lhs; rw [split_bytes16 tail16 ht16]
      rw [ptsTo_append (by dsimp [leBytes64]; omega), show (leBytes64 pW).length = 8 from rfl, show (slot + 8#64) + 8#64 = slot + 16#64 by bv_omega]; rfl
    have h01 : (ptsToU64 slot .full vecNoneNicheWord ∗ ptsToU64 (slot + 8#64) .full pW) = ptsTo slot .full (leBytes64 vecNoneNicheWord ++ leBytes64 pW) := by
      have h := (ptsTo_append (addr := slot) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord) (bs2 := leBytes64 pW) (by dsimp [leBytes64]; omega)).symm
      rwa [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at h
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (Body vecNoneNicheWord pW) lW)
      (Entails.trans (sepExists_intro (fun p => sepExists (Body vecNoneNicheWord p)) pW) (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) vecNoneNicheWord)))
    dsimp only [Body, OptVecHeapOwn]; rw [ht_split, ← sepConj_assoc, h01]
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs : List (BitVec 8), (none : Option (List (BitVec 8))) = some bs → lW = BitVec.ofNat 64 bs.length := ⟨hs24, fun _ h => nomatch h⟩
    have hp2 : vecNoneNicheWord = vecNoneNicheWord := rfl; sep_frame
  | some bs =>
    dsimp only [OptVecU8Own, RustVecU8Own]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hs24, hle, hc63, hnz, hbnd⟩ => ?_
    let cW := BitVec.ofNat 64 cap; let lW := BitVec.ofNat 64 bs.length
    have h01 : (ptsToU64 slot .full cW ∗ ptsToU64 (slot + 8#64) .full bufPtr) = ptsTo slot .full (leBytes64 cW ++ leBytes64 bufPtr) := by
      have h := (ptsTo_append (addr := slot) (dq := .full) (bs1 := leBytes64 cW) (bs2 := leBytes64 bufPtr) (by dsimp [leBytes64]; omega)).symm
      rwa [show (leBytes64 cW).length = 8 from rfl] at h
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (Body cW bufPtr) lW)
      (Entails.trans (sepExists_intro (fun p => sepExists (Body cW p)) bufPtr) (sepExists_intro (fun c => sepExists fun p => sepExists (Body c p)) cW)))
    dsimp only [Body, OptVecHeapOwn]
    let H : Nat → SepProp := fun c => ⌜cW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + c ≤ 2 ^ 64⌝ ∗
      (if c = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block bufPtr c)
    have hheap : (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        (if (Dfrac.full : Dfrac) = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢ sepExists H := by
      simp only [↓reduceIte]; exact Entails.trans (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl) (sepExists_intro H cap)
    rw [← sepConj_assoc, h01]
    have hp1 : slot.toNat + 24 ≤ 2 ^ 64 ∧ ∀ bs' : List (BitVec 8), some bs = some bs' → lW = BitVec.ofNat 64 bs'.length :=
      ⟨hs24, fun _ h => by injection h with h'; subst h'; rfl⟩
    sep_rw [hheap]; sep_frame

theorem optVecHeapOwn_some_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢ |==> SomeCleanupVecOwn block capW ptrW := by
  let C : Nat → SepProp := fun allocCap =>
    ⌜(allocCap = 0 ∧ capW = 0#64) ∨ (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
    (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap)
  dsimp only [OptVecHeapOwn, SomeCleanupVecOwn]
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  by_cases hc0 : cap = 0
  · subst hc0; simp only [↓reduceIte] at hcw ⊢
    exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  · simp only [hc0, ↓reduceIte]
    have hdem : (ptsTo ptrW .full bs ∗ ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap) ⊢ |==> (ptsToUninit ptrW cap ∗ block ptrW cap) := by
      refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptrW bs)) (bupd_frame_r _ _)) (bupd_mono ?_)
      rw [← sepConj_assoc, ← ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl
    refine Entails.trans hdem (bupd_mono ?_)
    have hp : (cap = 0 ∧ capW = 0#64) ∨ (1 ≤ cap ∧ cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64) := Or.inr ⟨by omega, hc63, hcw, hnz, hbnd⟩
    exact Entails.trans (by dsimp only [C]; rw [ite_eq_right_iff.mpr fun h => False.elim (hc0 h)]; exact pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro C cap)

theorem someCleanup_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    SomeCleanupVecOwn block capW ptrW ⊢ CleanupVecOwn block capW ptrW := by
  unfold SomeCleanupVecOwn CleanupVecOwn; refine sepExists_elim fun allocCap => pure_sepConj_elim_left fun hor => ?_
  let C : Nat → SepProp := fun ac =>
    ⌜(ac = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗
    (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
  exact Entails.trans (pure_sepConj_intro_left (hor.imp (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩) id) Entails.rfl) (sepExists_intro C allocCap)

theorem optVecHeapOwn_to_cleanup (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢ |==> CleanupVecOwn block capW ptrW := by
  cases opt with
  | none =>
    let C : Nat → SepProp := fun ac =>
      ⌜(ac = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨ (1 ≤ ac ∧ ac < 2 ^ 63 ∧ capW = BitVec.ofNat 64 ac ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + ac ≤ 2 ^ 64)⌝ ∗
      (if ac = 0 then emp else ptsToUninit ptrW ac ∗ block ptrW ac)
    dsimp only [OptVecHeapOwn, CleanupVecOwn]; refine pure_sepConj_elim_left fun hcw => ?_
    exact Entails.trans (pure_sepConj_intro_left (Or.inl ⟨rfl, Or.inl hcw⟩) Entails.rfl) (Entails.trans (sepExists_intro C 0) (bupd_intro _))
  | some bs => exact Entails.trans (optVecHeapOwn_some_to_cleanup block capW ptrW bs) (bupd_mono (someCleanup_to_cleanup block capW ptrW))

theorem repack_rustVecU8_from_heapOwn (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW : BitVec 64} {bs : List (BitVec 8)} (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (OptVecHeapOwn block capW ptrW (some bs) ∗ ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length)) ⊢ RustVecU8Own block hdr .full bs := by
  unfold OptVecHeapOwn; dsimp only; rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  subst hcw; unfold RustVecU8Own
  let V : Nat → BitVec 64 → SepProp := fun c p =>
    ⌜hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdr .full (BitVec.ofNat 64 c) ∗ ptsToU64 (hdr + 8#64) .full p ∗ ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp else ptsTo p .full bs ∗ (if (Dfrac.full : Dfrac) = .full then ptsToUninit (p + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block p c else emp))
  refine Entails.trans ?_ (Entails.trans (sepExists_intro (V cap) ptrW) (sepExists_intro (fun c => sepExists (V c)) cap))
  dsimp only [V]
  have hp : hdr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 := ⟨hhdr, hle, hc63, hnz, hbnd⟩
  simp only [↓reduceIte]; sep_frame

/-! ## 2. `ctx ∗ regsOwn r`-Preserving Spatial Unpack, Forget, & Cleanup Combinators -/

theorem reaches_rw_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx Rest : SepProp}
    {r r' : MachineRegs} {post : BitVec 64 → SepProp} (h : r = r')
    (hk : Reaches onExit pc (ctx ∗ regsOwn r' ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by subst h; exact hk

theorem reaches_bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest Rest' : SepProp} {post : BitVec 64 → SepProp}
    (h : Rest ⊢ |==> Rest') (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest') post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  Reaches.bupd_left (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right _ h) (bupd_frame_l _ _))) (bupd_frame_l _ _)) hk

theorem reaches_entails_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest Rest' : SepProp} {post : BitVec 64 → SepProp}
    (h : Rest ⊢ Rest') (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest') post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _ h)) hk

theorem reaches_forget_bytes_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat) (hlen : bs.length = len) (hperm : Rest ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr len ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  have hu : ptsTo addr .full bs ⊢ |==> ptsToUninit addr len := by rw [← hlen]; exact ptsTo_uninit_of_full addr bs
  exact reaches_bupd_rest (Entails.trans hperm (Entails.trans (sepConj_mono_left F hu) (bupd_frame_r _ F))) hk

theorem reaches_forget_u64_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (addr w : BitVec 64) (hperm : Rest ⊢ ptsToU64 addr .full w ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr 8 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  reaches_forget_bytes_r addr (leBytes64 w) 8 (by simp [leBytes64]) (by dsimp [ptsToU64] at hperm; exact hperm) hk

theorem reaches_forget_u32_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (w : BitVec 32) (hperm : Rest ⊢ ptsToU32 addr .full w ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr 4 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  reaches_forget_bytes_r addr (leBytes32 w) 4 (by simp [leBytes32]) (by dsimp [ptsToU32] at hperm; exact hperm) hk

theorem reaches_merge_uninit_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    (hperm : Rest ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr (m + n) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  reaches_entails_rest (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_optU32_to_flat_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (slot : BitVec 64) (opt : Option (BitVec 32)) (hperm : Rest ⊢ OptU32WordAt slot .full opt ∗ F)
    (hk : ∀ w1 : BitVec 32, slot.toNat + 8 ≤ 2 ^ 64 → (∀ v, opt = some v → w1 = v) →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToU32 slot .full (optU32Tag opt) ∗ ptsToU32 (slot + 4#64) .full w1 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest (Entails.trans hperm (sepConj_mono_left F (optU32WordAt_to_flat slot .full opt))) ?_
  unfold FlatU32WordAt; rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun w1 => reaches_sep_pure (slot.toNat + 8 ≤ 2 ^ 64 ∧ (∀ v, opt = some v → w1 = v))
    (by sep_frame; exact Entails.rfl) fun ⟨hbnd, hinv⟩ => Reaches.mono_pre (by sep_perm) (hk w1 hbnd hinv)

theorem reaches_forget_optU32_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (slot : BitVec 64) (opt : Option (BitVec 32)) (hperm : Rest ⊢ OptU32WordAt slot .full opt ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit slot 8 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_optU32_to_flat_r slot opt hperm fun w1 _ _ => ?_
  refine reaches_forget_u32_r slot (optU32Tag opt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_r (slot + 4#64) w1 (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit_r slot 4 4 (by decide) (by sep_frame) hk

theorem reaches_optVecU8_unpack_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) (opt : Option (List (BitVec 8)))
    (hperm : Rest ⊢ OptVecU8Own block slot .full opt ∗ F)
    (hk : ∀ capW ptrW lenW : BitVec 64, slot.toNat + 24 ≤ 2 ^ 64 → (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length) →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo slot .full (leBytes64 capW ++ leBytes64 ptrW) ∗ ptsToU64 (slot + 16#64) .full lenW ∗ OptVecHeapOwn block capW ptrW opt ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest (Entails.trans hperm (sepConj_mono_left F (optVecU8_to_words block slot opt))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun capW => Reaches.exists_left fun ptrW => Reaches.exists_left fun lenW => ?_
  exact reaches_sep_pure (slot.toNat + 24 ≤ 2 ^ 64 ∧ (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length))
    (by sep_frame; exact Entails.rfl) fun ⟨hs24, hlen⟩ => Reaches.mono_pre (by sep_perm) (hk capW ptrW lenW hs24 hlen)

theorem reaches_optVecHeap_to_cleanup_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8)))
    (hperm : Rest ⊢ OptVecHeapOwn block capW ptrW opt ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (CleanupVecOwn block capW ptrW ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  reaches_bupd_rest (Entails.trans hperm (Entails.trans (sepConj_mono_left F (optVecHeapOwn_to_cleanup block capW ptrW opt)) (bupd_frame_r _ F))) hk

theorem reaches_optVecHeap_some_to_cleanup_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (bs : List (BitVec 8))
    (hperm : Rest ⊢ OptVecHeapOwn block capW ptrW (some bs) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (SomeCleanupVecOwn block capW ptrW ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post :=
  reaches_bupd_rest (Entails.trans hperm (Entails.trans (sepConj_mono_left F (optVecHeapOwn_some_to_cleanup block capW ptrW bs)) (bupd_frame_r _ F))) hk

theorem reaches_cleanup_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (hperm : Rest ⊢ CleanupVecOwn block capW ptrW ∗ F)
    (hk0 : (capW = vecNoneNicheWord ∨ capW = 0#64) → Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post)
    (hk1 : ∀ allocCap : Nat, 1 ≤ allocCap → allocCap < 2 ^ 63 → capW = BitVec.ofNat 64 allocCap → ptrW ≠ 0#64 → ptrW.toNat + allocCap ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit ptrW allocCap ∗ block ptrW allocCap ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm ?_; unfold CleanupVecOwn
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocCap => reaches_sep_pure
    ((allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64))
    (by sep_frame; exact Entails.rfl) fun hor => ?_
  rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, hcw, hnz, hbnd⟩
  · simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_frame) (hk0 h0)
  · simp only [show allocCap ≠ 0 by omega, ↓reduceIte]; exact Reaches.mono_pre (by sep_perm) (hk1 allocCap h1 h63 hcw hnz hbnd)

theorem reaches_someCleanup_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) (hperm : Rest ⊢ SomeCleanupVecOwn block capW ptrW ∗ F)
    (hk0 : capW = 0#64 → Reaches onExit pc (ctx ∗ regsOwn r ∗ F) post)
    (hk1 : ∀ allocCap : Nat, 1 ≤ allocCap → allocCap < 2 ^ 63 → capW = BitVec.ofNat 64 allocCap → ptrW ≠ 0#64 → ptrW.toNat + allocCap ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit ptrW allocCap ∗ block ptrW allocCap ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  refine reaches_entails_rest hperm ?_; unfold SomeCleanupVecOwn
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocCap => reaches_sep_pure
    ((allocCap = 0 ∧ capW = 0#64) ∨
      (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64))
    (by sep_frame; exact Entails.rfl) fun hor => ?_
  rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, hcw, hnz, hbnd⟩
  · simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_frame) (hk0 h0)
  · simp only [show allocCap ≠ 0 by omega, ↓reduceIte]; exact Reaches.mono_pre (by sep_perm) (hk1 allocCap h1 h63 hcw hnz hbnd)

theorem bv64_ne_zero_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : (BitVec.ofNat 64 cap == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega

theorem simd9To15_of_v9_15 {rb0 r r' : MachineRegs} (hs : Simd9To15Eq rb0 r)
    (heq : r'.simd.v9 = r.simd.v9 ∧ r'.simd.v10 = r.simd.v10 ∧ r'.simd.v11 = r.simd.v11 ∧ r'.simd.v12 = r.simd.v12 ∧ r'.simd.v13 = r.simd.v13 ∧ r'.simd.v14 = r.simd.v14 ∧ r'.simd.v15 = r.simd.v15) : Simd9To15Eq rb0 r' := by
  rcases hs with ⟨d9, d10, d11, d12, d13, d14, d15⟩; rcases heq with ⟨e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨e9 ▸ d9, e10 ▸ d10, e11 ▸ d11, e12 ▸ d12, e13 ▸ d13, e14 ▸ d14, e15 ▸ d15⟩

theorem simd9To15_of_simd_eq {rb0 r r' : MachineRegs} (hs : Simd9To15Eq rb0 r) (h : r'.simd = r.simd) : Simd9To15Eq rb0 r' := by unfold Simd9To15Eq at hs ⊢; rwa [h]

theorem simd9To15_after_call_v9_15 {rb0 r rPre rb_ret r' : MachineRegs} (hs : Simd9To15Eq rb0 r) (hcs : CalleeSavedPreserved rPre rb_ret)
    (hpre : rPre.simd = r.simd) (heq : r'.simd.v9 = rb_ret.simd.v9 ∧ r'.simd.v10 = rb_ret.simd.v10 ∧ r'.simd.v11 = rb_ret.simd.v11 ∧ r'.simd.v12 = rb_ret.simd.v12 ∧ r'.simd.v13 = rb_ret.simd.v13 ∧ r'.simd.v14 = rb_ret.simd.v14 ∧ r'.simd.v15 = rb_ret.simd.v15) : Simd9To15Eq rb0 r' :=
  simd9To15_of_v9_15 (simd9To15Eq_after_call (simd9To15_of_simd_eq hs hpre) hcs) heq

theorem simd9To15_after_call_simd {rb0 r rPre rb_ret r' : MachineRegs} (hs : Simd9To15Eq rb0 r) (hcs : CalleeSavedPreserved rPre rb_ret)
    (hpre : rPre.simd = r.simd) (hpost : r'.simd = rb_ret.simd) : Simd9To15Eq rb0 r' :=
  simd9To15_of_simd_eq (simd9To15Eq_after_call (simd9To15_of_simd_eq hs hpre) hcs) hpost

theorem bv64_slt1_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : (BitVec.ofNat 64 cap).slt 1#64 = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_false_iff_not]; omega

theorem sub1_cmn3_hi_zero_or_niche {capW : BitVec 64} (h : capW = vecNoneNicheWord ∨ capW = 0#64) : ConditionHolds .HI (Carbon.addPState (capW - 1#64) 3#64) = true := by
  rcases h with rfl | rfl <;> [exact sub1_cmn3_hi_niche; exact sub1_cmn3_hi_zero]

theorem frame84c_to_496_r {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {r : MachineRegs} {Rest F : SepProp} {post : BitVec 64 → SepProp}
    (spF ptrBk ptrIk : BitVec 64) (hperm : Rest ⊢ PksmFrameAt84c spF ptrBk ptrIk ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit spF 496 ∗ ptsToUninit (spF + 0x1f8#64) 8 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ Rest) post := by
  unfold PksmFrameAt84c at hperm; refine reaches_entails_rest hperm ?_
  refine reaches_forget_u64_r (spF + 0x50#64) ptrBk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_r (spF + 0x1f8#64) ptrIk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_r spF 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit_r spF 88 408 (by decide) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm) hk)

/-! ## 3. Shared Post-Decode Cleanup Ladders (`+0x888`, `+0x6c0`, `+0x84c`, `+0x83c` -> `+0x51c`) -/

theorem pksm_dealloc_at_888_to_51c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (bufPtr : BitVec 64) (allocCap : Nat)
    (hsp_r : r.sp = e.spF) (hsimd : Simd9To15Eq e.rb0 r)
    (hx0 : r.x0 = bufPtr) (hx1 : r.x1 = BitVec.ofNat 64 allocCap) (hnz : bufPtr ≠ 0#64)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x888#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 496 ∗ ptsToUninit (e.spF + 0x1f8#64) 8 ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        ptsToUninit bufPtr allocCap ∗ m.Block bufPtr allocCap ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv88c := e.hpl.no_veneers pksmTryFromAtom.id 0x88c; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  refine reaches_rw_regs (show r = { r with x0 := bufPtr, x1 := BitVec.ofNat 64 allocCap, sp := e.spF } by
    cases r; dsimp at hx0 hx1 hsp_r; subst hx0 hx1 hsp_r; rfl) ?_
  sym_steps to 0x88c; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr allocCap e.pa e.sa e.hpl e.hrt e.hm)
  have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x51c
  refine reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by dsimp [PksmCleanupEnv.spF]; sep_perm)
    (pksm_epilogue_at_51c (Out := Out ∗ m.Heap e.pa e.sa) e.rb0 rEnd e.stackCap
      e.hcodecs e.hsp_al e.h608_sp e.h608_cap (by rw [hrEnd]; rfl) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hrEnd])) hOut)

theorem pksm_cleanup_from_6c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs)
    (hsp_r : r.sp = e.spF) (hsimd : Simd9To15Eq e.rb0 r) (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x6c0#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        ptsToUninit e.spF 496 ∗ ptsToUninit (e.spF + 0x1f8#64) 8 ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        CleanupVecOwn m.Block r.x22 r.x0 ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  refine reaches_cleanup_r m.Block r.x22 r.x0 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun allocCap h1 h63 hcw hnz _ => ?_)
  · sym_steps to 0x6c8; sym_branch hb
    · refine reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by dsimp [PksmCleanupEnv.spF]; sep_perm)
        (pksm_epilogue_at_51c (Out := Out ∗ m.Heap e.pa e.sa) e.rb0 rEnd e.stackCap
          e.hcodecs e.hsp_al e.h608_sp e.h608_cap (by rw [hrEnd]; exact hsp_r) (simd9To15_of_simd_eq hsimd (by rw [hrEnd])) hOut)
    · rw [sub1_cmn3_hi_zero_or_niche h0] at hb; cases hb
  · sym_steps to 0x6c8; sym_branch hb
    · rw [hcw, sub1_cmn3_hi_pos h1 h63] at hb; cases hb
    · sym_steps to 0x888; refine reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by sep_perm)
        (pksm_dealloc_at_888_to_51c e rEnd r.x0 allocCap (by rw [hrEnd]; exact hsp_r)
          (simd9To15_of_simd_eq hsimd (by rw [hrEnd])) (by rw [hrEnd]) (by rw [hrEnd]; exact hcw) hnz hOut)

theorem pksm_cleanup_from_84c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrIk : BitVec 64)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hsimd : Simd9To15Eq e.rb0 r)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x84c#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAt84c e.spF ptrBk ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        SomeCleanupVecOwn m.Block r.x26 ptrIk ∗ SomeCleanupVecOwn m.Block r.x23 ptrBk ∗
        CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv85c := e.hpl.no_veneers pksmTryFromAtom.id 0x85c; have hv870 := e.hpl.no_veneers pksmTryFromAtom.id 0x870
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb50 : (e.spF + 0x50#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x50) (by omega)
  have hb1f8 : (e.spF + 0x1f8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x1f8) (by omega)
  have hoff1f8 : (e.spF + 0x200#64) - 0x8#64 = e.spF + 0x1f8#64 := by bv_omega
  let Cont84 (off : BitVec 64) (rK : MachineRegs) (Extra : SepProp) : Prop :=
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + off)
      (ctx ∗ regsOwn rK ∗ StackBelow e.spF (e.stackCap - 608) ∗ PksmFrameAt84c e.spF ptrBk ptrIk ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗ m.Heap e.pa e.sa ∗ Out ∗ Extra) e.retPost
  suffices h860 : ∀ r1 : MachineRegs, r1.sp = e.spF → r1.x23 = r.x23 → r1.x28 = r.x28 → r1.x25 = r.x25 → Simd9To15Eq e.rb0 r1 → Cont84 0x860#64 r1 (SomeCleanupVecOwn m.Block r.x23 ptrBk) by
    refine reaches_someCleanup_r m.Block r.x26 ptrIk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capIk h1 h63 hcw hnz _ => ?_)
    · sym_branch hb
      · exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by sep_perm) (h860 r1 (by rw [hr1]; exact hsp_r) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_of_simd_eq hsimd (by rw [hr1])))
      · simp [h0] at hb
    · sym_branch hb
      · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · unfold PksmFrameAt84c; refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, sp := e.spF } by cases r; dsimp at hx29 hsp_r; subst hx29 hsp_r; rfl) ?_
        sym_steps to 0x85c; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrIk capIk e.pa e.sa e.hpl e.hrt e.hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by unfold PksmFrameAt84c; sep_perm) (h860 r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hr1])))
  intro r1 hsp1 hx23_1 hx28_1 hx25_1 hsimd1
  suffices h874 : ∀ r2 : MachineRegs, r2.sp = e.spF → r2.x28 = r.x28 → r2.x25 = r.x25 → Simd9To15Eq e.rb0 r2 → Cont84 0x874#64 r2 emp by
    dsimp only [Cont84]; refine reaches_someCleanup_r m.Block r.x23 ptrBk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capBk h1 h63 hcw hnz _ => ?_)
    · sym_branch hb
      · exact reaches_with_regs fun r2 hr2 => Reaches.mono_pre (by sep_frame) (h874 r2 (by rw [hr2]; exact hsp1) (by rw [hr2]; exact hx28_1) (by rw [hr2]; exact hx25_1) (simd9To15_of_simd_eq hsimd1 (by rw [hr2])))
      · simp [hx23_1, h0] at hb
    · sym_branch hb
      · rw [hx23_1, hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
      · unfold PksmFrameAt84c; refine reaches_rw_regs (show r1 = { r1 with x23 := r.x23, sp := e.spF } by cases r1; dsimp at hx23_1 hsp1; subst hx23_1 hsp1; rfl) ?_
        sym_steps to 0x870; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrBk capBk e.pa e.sa e.hpl e.hrt e.hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        exact reaches_with_regs fun r2 hr2 => Reaches.mono_pre (by unfold PksmFrameAt84c; sep_frame) (h874 r2 (by rw [hr2]) (by rw [hr2]; exact hx28_1) (by rw [hr2]; exact hx25_1) (simd9To15_after_call_simd hsimd1 hcs rfl (by rw [hr2])))
  intro r2 hsp2 hx28_2 hx25_2 hsimd2; dsimp only [Cont84]
  refine frame84c_to_496_r e.spF ptrBk ptrIk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_cleanup_r m.Block r.x28 r.x25 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capKct h1 h63 hcw hnz _ => ?_)
  · sym_steps to 0x87c; sym_branch hb
    · refine reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by dsimp [PksmCleanupEnv.spF]; sep_frame)
        (pksm_epilogue_at_51c (Out := Out ∗ m.Heap e.pa e.sa) e.rb0 rEnd e.stackCap
          e.hcodecs e.hsp_al e.h608_sp e.h608_cap (by rw [hrEnd]; exact hsp2) (simd9To15_of_simd_eq hsimd2 (by rw [hrEnd])) hOut)
    · rw [hx28_2, sub1_cmn3_hi_zero_or_niche h0] at hb; simp at hb
  · sym_steps to 0x87c; sym_branch hb
    · rw [hx28_2, hcw, sub1_cmn3_hi_pos h1 h63] at hb; cases hb
    · sym_steps to 0x888; refine reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by sep_frame)
        (pksm_dealloc_at_888_to_51c e rEnd r.x25 capKct (by rw [hrEnd]; exact hsp2)
          (simd9To15_of_simd_eq hsimd2 (by rw [hrEnd])) (by rw [hrEnd]; exact hx25_2) (by rw [hrEnd, hx28_2, hcw]) hnz hOut)

theorem pksm_cleanup_from_83c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Out : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (ptrBk ptrIk : BitVec 64)
    (hsp_r : r.sp = e.spF) (hx29 : r.x29 = e.spF + 0x200#64) (hsimd : Simd9To15Eq e.rb0 r)
    (hOut : Out ∗ m.Heap e.pa e.sa ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x83c#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmFrameAt84c e.spF ptrBk ptrIk ∗ PksmCalleeSavedArea e.spF e.rb0 ∗
        SomeCleanupVecOwn m.Block r.x22 r.x0 ∗ SomeCleanupVecOwn m.Block r.x26 ptrIk ∗
        SomeCleanupVecOwn m.Block r.x23 ptrBk ∗ CleanupVecOwn m.Block r.x28 r.x25 ∗
        m.Heap e.pa e.sa ∗ Out) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv848 := e.hpl.no_veneers pksmTryFromAtom.id 0x848; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  refine reaches_someCleanup_r m.Block r.x22 r.x0 (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun capMsg h1 h63 hcw hnz _ => ?_)
  · sym_branch hb
    · refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1], show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_84c e r1 ptrBk ptrIk (by rw [hr1]; exact hsp_r) (by rw [hr1]; exact hx29) (simd9To15_of_simd_eq hsimd (by rw [hr1])) hOut)
    · simp [h0] at hb
  · sym_branch hb
    · rw [hcw, bv64_ne_zero_of_pos h1 h63] at hb; cases hb
    · refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, sp := e.spF } by cases r; dsimp at hx29 hsp_r; subst hx29 hsp_r; rfl) ?_
      sym_steps to 0x848; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m r.x0 capMsg e.pa e.sa e.hpl e.hrt e.hm)
      have hcs : CalleeSavedPreserved _ _ := ‹_›; refine reaches_with_regs fun r1 hr1 => ?_
      rw [show r.x26 = r1.x26 by rw [hr1], show r.x23 = r1.x23 by rw [hr1], show r.x28 = r1.x28 by rw [hr1], show r.x25 = r1.x25 by rw [hr1]]
      exact Reaches.mono_pre (by sep_perm)
        (pksm_cleanup_from_84c e r1 ptrBk ptrIk (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd hcs rfl (by rw [hr1])) hOut)

/-! ## 4. `+0x474` Loop Decode-Error Cleanup (`pksm_loop_err_cleanup_at_474`) -/

theorem merge_474_uninit (spF : BitVec 64) :
    (ptsToUninit spF 280 ∗ ptsToUninit (spF + 0x118#64) 16 ∗
      ptsToUninit (spF + 0x128#64) 16 ∗ ptsToUninit (spF + 0x128#64 + 16#64) 8 ∗
      ptsToUninit (spF + 0x140#64) 16 ∗ ptsToUninit (spF + 0x140#64 + 16#64) 8 ∗
      ptsToUninit (spF + 0x158#64) 16 ∗ ptsToUninit (spF + 0x158#64 + 16#64) 8 ∗
      ptsToUninit (spF + 0x170#64) 16 ∗ ptsToUninit (spF + 0x170#64 + 16#64) 8 ∗
      ptsToUninit (spF + 0x188#64) 8 ∗ ptsToUninit (spF + 0x190#64) 8 ∗
      ptsToUninit (spF + 0x198#64) 8 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
      ptsToUninit (spF + 0x1a8#64) 72) = ptsToUninit spF 496 := by
  rw [ptsToUninit_add (addr := spF) (m := 280) (n := 216) (by decide), ptsToUninit_add (addr := spF + 280#64) (m := 16) (n := 200) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64) (m := 16) (n := 184) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64) (m := 8) (n := 176) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64) (m := 16) (n := 160) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 152) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 136) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 128) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 112) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 104) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 8) (n := 96) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 8#64) (m := 8) (n := 88) (by decide),
    ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 80) (by decide), ptsToUninit_add (addr := spF + 280#64 + 16#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 72) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

attribute [local irreducible] ProstDecodeErrorBoxOwn PreKeySignalMessageOptOwn PksmCalleeSavedArea in
theorem pksm_drop_decode_err_at_508 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r4 : MachineRegs) (sretPtr boxPtr : BitVec 64)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hdrop_stk : 32 + m.freeStackNeed ≤ e.stackCap - 608)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp4 : r4.sp = e.spF) (hx19_4 : r4.x19 = sretPtr) (hx24_4 : r4.x24 = boxPtr) (hsimd4 : Simd9To15Eq e.rb0 r4)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ m.Heap e.pa e.sa ∗ PostRest ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x508#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 496 ∗
        ptsToUninit (e.spF + 0x1f8#64) 8 ∗ PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗
        ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hro560 : ctx ⊢ RODataAtomLoaded cst16_off560Atom pl :=
    Entails.trans (Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)) (ro_alias_cst16_off560 e.hpl)
  have hv50c := e.hpl.no_veneers pksmTryFromAtom.id 0x50c; have hspF_al := e.spF_al
  refine reaches_rw_regs (show r4 = { r4 with x24 := boxPtr, x19 := sretPtr, sp := e.spF } by cases r4; dsimp at hx24_4 hx19_4 hsp4; subst hx24_4 hx19_4 hsp4; rfl) ?_
  have hsret248 : ptsToUninit sretPtr 248 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 40 ∗ ptsToUninit (sretPtr + 0x38#64) 192) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 232) (by decide), ptsToUninit_add (addr := sretPtr + 16#64) (m := 40) (n := 192) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsret248]; sym_steps to 0x50c
  sym_call (drop_glue_decode_error_box_atom_ok m boxPtr 4 e.pa e.sa e.hpl halloc e.hrt e.hm)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_roData hcode hro560 rfl rfl
    (by refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm)) fun hsub hcode' _ => ?_
  have _ := hcode'; sym_steps to 0x51c
  refine reaches_materialize_any (sretPtr + 16#64) 40 (by sep_frame; exact Entails.rfl) fun p40 hp40 => ?_
  refine reaches_materialize_any (sretPtr + 0x38#64) 192 (by sep_frame; exact Entails.rfl) fun t192 ht192 => ?_
  have hcst560 : ptsTo sretPtr .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice cst16_off560Atom.bytes 0 16) 0)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 2)) := by
    have hbytes : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice cst16_off560Atom.bytes 0 16) 0) =
        leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 2) := by decide
    rw [hbytes, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]; rfl
  have hpack := pksmOptNone_of_copyTag m.Block sretPtr 2 p40 t192 hsret (by decide) hp40 ht192
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ (StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 496 ∗ ptsToUninit (e.spF + 0x1f8#64) 8 ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ (PreKeySignalMessageOptOwn m.Block sretPtr none ∗ m.Heap e.pa e.sa ∗ PostRest)) by
      sep_rw [hsub]; sep_rw [Entails.of_eq hcst560]; sep_rw [hpack]; sep_frame) ?_
  exact reaches_with_regs fun rEnd hrEnd => Reaches.mono_pre (by dsimp [PksmCleanupEnv.spF]; sep_perm)
    (pksm_epilogue_at_51c (Out := PreKeySignalMessageOptOwn m.Block sretPtr none ∗ m.Heap e.pa e.sa ∗ PostRest)
      e.rb0 rEnd e.stackCap e.hcodecs e.hsp_al e.h608_sp e.h608_cap (by rw [hrEnd]; rfl) (simd9To15_after_call_v9_15 hsimd4 hcs rfl (by rw [hrEnd]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hPost)

set_option maxHeartbeats 400000 in
attribute [local irreducible] ProstDecodeErrorBoxOwn PreKeySignalMessageOptOwn PksmCalleeSavedArea in
theorem pksm_loop_err_cleanup_at_474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx PostRest : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (e : PksmCleanupEnv ctx m) (r : MachineRegs) (sretPtr slicePtr : BitVec 64)
    (bsLen : Nat) (verByte : BitVec 8) (pErr : ProtoPreKeySignalMessage)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hdrop_stk : 32 + m.freeStackNeed ≤ e.stackCap - 608)
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hregs : PksmPostLoopRegs e.rb0 r e.spF sretPtr slicePtr bsLen verByte) (hx24_nz : r.x24 ≠ 0#64)
    (hPost : PreKeySignalMessageOptOwn m.Block sretPtr none ∗ m.Heap e.pa e.sa ∗ PostRest ⊢ e.PostBody) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x474#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF (e.stackCap - 608) ∗
        PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit e.spF 280 ∗ ptsToUninit (e.spF + 0x118#64) 16 ∗
        PksmProtoFieldsOwn m.Block e.spF pErr ∗ ptsToUninit (e.spF + 0x1a8#64) 72 ∗
        ptsToUninit (e.spF + 0x1f8#64) 8 ∗ ptsToUninit sretPtr 248 ∗
        ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗ m.Heap e.pa e.sa ∗ PostRest) e.retPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl := Entails.trans e.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv4a8 := e.hpl.no_veneers pksmTryFromAtom.id 0x4a8; have hv4c4 := e.hpl.no_veneers pksmTryFromAtom.id 0x4c4
  have hv4dc := e.hpl.no_veneers pksmTryFromAtom.id 0x4dc; have hv4f4 := e.hpl.no_veneers pksmTryFromAtom.id 0x4f4
  have hsp608 := e.sp608_bd; have hspF_al := e.spF_al; have hfree_stk := e.hfree_stk
  have hb1f8 : (e.spF + 0x1f8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x1f8) (by omega)
  have hoff_d8 : (e.spF + 0x200#64) - 0xd8#64 = e.spF + 0x128#64 := by bv_omega
  have hoff_c0 : (e.spF + 0x200#64) - 0xc0#64 = e.spF + 0x140#64 := by bv_omega
  have hoff_a8 : (e.spF + 0x200#64) - 0xa8#64 = e.spF + 0x158#64 := by bv_omega
  have hoff_90 : (e.spF + 0x200#64) - 0x90#64 = e.spF + 0x170#64 := by bv_omega
  have hoff_1f8 : (e.spF + 0x200#64) - 0x8#64 = e.spF + 0x1f8#64 := by bv_omega
  rcases hregs with ⟨hsp_r, hx29, hx19, _, _, _, hsimd⟩; unfold PksmProtoFieldsOwn
  refine reaches_optVecU8_unpack_r m.Block (e.spF + 0x128#64) pErr.kyberCiphertext (by sep_frame; exact Entails.rfl) fun capKct ptrKct lenKct hb128 _ => ?_
  refine reaches_optVecU8_unpack_r m.Block (e.spF + 0x140#64) pErr.baseKey (by sep_frame; exact Entails.rfl) fun capBk ptrBk lenBk hb140 _ => ?_
  refine reaches_optVecU8_unpack_r m.Block (e.spF + 0x158#64) pErr.identityKey (by sep_frame; exact Entails.rfl) fun capIk ptrIk lenIk hb158 _ => ?_
  refine reaches_optVecU8_unpack_r m.Block (e.spF + 0x170#64) pErr.message (by sep_frame; exact Entails.rfl) fun capMsg ptrMsg lenMsg hb170 _ => ?_
  refine reaches_optVecHeap_to_cleanup_r m.Block capKct ptrKct pErr.kyberCiphertext (by sep_frame; exact Entails.rfl) ?_; refine reaches_optVecHeap_to_cleanup_r m.Block capBk ptrBk pErr.baseKey (by sep_frame; exact Entails.rfl) ?_
  refine reaches_optVecHeap_to_cleanup_r m.Block capIk ptrIk pErr.identityKey (by sep_frame; exact Entails.rfl) ?_; refine reaches_optVecHeap_to_cleanup_r m.Block capMsg ptrMsg pErr.message (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optU32_r (e.spF + 0x188#64) pErr.registrationId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_optU32_r (e.spF + 0x190#64) pErr.preKeyId (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optU32_r (e.spF + 0x198#64) pErr.signedPreKeyId (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_optU32_r (e.spF + 0x1a0#64) pErr.kyberPreKeyId (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_r (e.spF + 0x128#64 + 16#64) lenKct (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64_r (e.spF + 0x140#64 + 16#64) lenBk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_r (e.spF + 0x158#64 + 16#64) lenIk (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64_r (e.spF + 0x170#64 + 16#64) lenMsg (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_regs (show r = { r with x29 := e.spF + 0x200#64, x19 := sretPtr, sp := e.spF } by cases r; dsimp at hx29 hx19 hsp_r; subst hx29 hx19 hsp_r; rfl) ?_
  sym_steps to 0x488; sym_branch hcbz
  · exact absurd (beq_iff_eq.mp hcbz) hx24_nz
  · sym_steps to 0x490
    refine reaches_forget_bytes_r (e.spF + 0x128#64) (leBytes64 capKct ++ leBytes64 ptrKct) 16 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_bytes_r (e.spF + 0x140#64) (leBytes64 capBk ++ leBytes64 ptrBk) 16 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_bytes_r (e.spF + 0x158#64) (leBytes64 capIk ++ leBytes64 ptrIk) 16 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_bytes_r (e.spF + 0x170#64) (leBytes64 capMsg ++ leBytes64 ptrMsg) 16 (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_regs fun r0 hr0 => ?_; have hsimd0 : Simd9To15Eq e.rb0 r0 := simd9To15_of_simd_eq hsimd (by rw [hr0])
    let Cont (off : BitVec 64) (rK : MachineRegs) (Extra : SepProp) : Prop :=
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + off) (ctx ∗ regsOwn rK ∗ StackBelow e.spF (e.stackCap - 608) ∗ ptsToUninit e.spF 496 ∗ PksmCalleeSavedArea e.spF e.rb0 ∗ ptsToUninit sretPtr 248 ∗ ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗ m.Heap e.pa e.sa ∗ PostRest ∗ Extra) e.retPost
    suffices h4b0 : ∀ r1 : MachineRegs, r1.sp = e.spF → r1.x29 = e.spF + 0x200#64 → r1.x19 = sretPtr → r1.x20 = ptrMsg → r1.x22 = capMsg → r1.x23 = capBk → r1.x24 = r.x24 → r1.x26 = capIk → r1.x8 = ptrBk → Simd9To15Eq e.rb0 r1 →
        Cont 0x4b0#64 r1 (ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ CleanupVecOwn m.Block capBk ptrBk ∗ CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg) by
      refine reaches_entails_rest (by sep_rw [Entails.of_eq (merge_474_uninit e.spF)]; exact Entails.rfl) (reaches_cleanup_r m.Block capKct ptrKct (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun ac h1 h63 hcw hnz _ => ?_))
      · sym_steps to 0x494; sym_branch hb
        · exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by dsimp [ptsToU64]; sep_perm) (h4b0 r1 (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (by rw [hr1, hr0]) (simd9To15_of_simd_eq hsimd0 (by rw [hr1])))
        · rw [hr0] at hb; dsimp at hb; rcases h0 with rfl | rfl <;> simp [vecNoneNicheWord, BitVec.slt] at hb
      · sym_steps to 0x494; sym_branch hb
        · rw [hr0] at hb; dsimp at hb; rw [hcw, bv64_slt1_pos h1 h63] at hb; cases hb
        · sym_steps to 0x4a8; rw [hr0]; dsimp only; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrKct ac e.pa e.sa e.hpl e.hrt e.hm)
          have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x4b0
          exact reaches_with_regs fun r1 hr1 => Reaches.mono_pre (by dsimp [ptsToU64]; sep_perm) (h4b0 r1 (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (simd9To15_after_call_simd hsimd0 hcs (by rw [hr0]) (by rw [hr1])))
    intro r1 hsp1 hx29_1 hx19_1 hx20_1 hx22_1 hx23_1 hx24_1 hx26_1 hx8_1 hsimd1
    suffices h4c8 : ∀ r2 : MachineRegs, r2.sp = e.spF → r2.x29 = e.spF + 0x200#64 → r2.x19 = sretPtr → r2.x20 = ptrMsg → r2.x22 = capMsg → r2.x24 = r.x24 → r2.x26 = capIk → Simd9To15Eq e.rb0 r2 →
        Cont 0x4c8#64 r2 (ptsToU64 (e.spF + 0x1f8#64) .full ptrIk ∗ CleanupVecOwn m.Block capIk ptrIk ∗ CleanupVecOwn m.Block capMsg ptrMsg) by
      dsimp only [Cont]; refine reaches_rw_regs (show r1 = { r1 with x23 := capBk, x8 := ptrBk, sp := e.spF } by cases r1; dsimp at hx23_1 hx8_1 hsp1; subst hx23_1 hx8_1 hsp1; rfl) ?_
      refine reaches_cleanup_r m.Block capBk ptrBk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun ac h1 h63 hcw hnz _ => ?_)
      · sym_steps to 0x4b4; sym_branch hb
        · exact reaches_with_regs fun r2 hr2 => Reaches.mono_pre (by sep_perm) (h4c8 r2 (by rw [hr2]) (by rw [hr2]; exact hx29_1) (by rw [hr2]; exact hx19_1) (by rw [hr2]; exact hx20_1) (by rw [hr2]; exact hx22_1) (by rw [hr2]; exact hx24_1) (by rw [hr2]; exact hx26_1) (simd9To15_of_simd_eq hsimd1 (by rw [hr2])))
        · rcases h0 with rfl | rfl <;> simp [vecNoneNicheWord, BitVec.slt] at hb
      · sym_steps to 0x4b4; sym_branch hb
        · rw [hcw, bv64_slt1_pos h1 h63] at hb; cases hb
        · sym_steps to 0x4c4; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrBk ac e.pa e.sa e.hpl e.hrt e.hm)
          have hcs : CalleeSavedPreserved _ _ := ‹_›
          exact reaches_with_regs fun r2 hr2 => Reaches.mono_pre (by sep_perm) (h4c8 r2 (by rw [hr2]) (by rw [hr2]; exact hx29_1) (by rw [hr2]; exact hx19_1) (by rw [hr2]; exact hx20_1) (by rw [hr2]; exact hx22_1) (by rw [hr2]; exact hx24_1) (by rw [hr2]; exact hx26_1) (simd9To15_after_call_simd hsimd1 hcs rfl (by rw [hr2])))
    intro r2 hsp2 hx29_2 hx19_2 hx20_2 hx22_2 hx24_2 hx26_2 hsimd2
    suffices h4e0 : ∀ r3 : MachineRegs, r3.sp = e.spF → r3.x19 = sretPtr → r3.x20 = ptrMsg → r3.x22 = capMsg → r3.x24 = r.x24 → Simd9To15Eq e.rb0 r3 →
        Cont 0x4e0#64 r3 (ptsToUninit (e.spF + 0x1f8#64) 8 ∗ CleanupVecOwn m.Block capMsg ptrMsg) by
      dsimp only [Cont]; refine reaches_rw_regs (show r2 = { r2 with x29 := e.spF + 0x200#64, x26 := capIk, sp := e.spF } by cases r2; dsimp at hx29_2 hx26_2 hsp2; subst hx29_2 hx26_2 hsp2; rfl) ?_
      refine reaches_cleanup_r m.Block capIk ptrIk (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun ac h1 h63 hcw hnz _ => ?_)
      · refine reaches_forget_u64_r (e.spF + 0x1f8#64) ptrIk (by sep_frame; exact Entails.rfl) ?_; sym_steps to 0x4cc; sym_branch hb
        · exact reaches_with_regs fun r3 hr3 => Reaches.mono_pre (by sep_perm) (h4e0 r3 (by rw [hr3]) (by rw [hr3]; exact hx19_2) (by rw [hr3]; exact hx20_2) (by rw [hr3]; exact hx22_2) (by rw [hr3]; exact hx24_2) (simd9To15_of_simd_eq hsimd2 (by rw [hr3])))
        · rcases h0 with rfl | rfl <;> simp [vecNoneNicheWord, BitVec.slt] at hb
      · sym_steps to 0x4cc; sym_branch hb
        · rw [hcw, bv64_slt1_pos h1 h63] at hb; cases hb
        · sym_steps to 0x4dc; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrIk ac e.pa e.sa e.hpl e.hrt e.hm)
          have hcs : CalleeSavedPreserved _ _ := ‹_›; refine reaches_forget_u64_r (e.spF + 0x1f8#64) ptrIk (by sep_frame; exact Entails.rfl) ?_
          exact reaches_with_regs fun r3 hr3 => Reaches.mono_pre (by sep_perm) (h4e0 r3 (by rw [hr3]) (by rw [hr3]; exact hx19_2) (by rw [hr3]; exact hx20_2) (by rw [hr3]; exact hx22_2) (by rw [hr3]; exact hx24_2) (simd9To15_after_call_simd hsimd2 hcs rfl (by rw [hr3])))
    intro r3 hsp3 hx19_3 hx20_3 hx22_3 hx24_3 hsimd3
    suffices h508 : ∀ r4 : MachineRegs, r4.sp = e.spF → r4.x19 = sretPtr → r4.x24 = r.x24 → Simd9To15Eq e.rb0 r4 → Cont 0x508#64 r4 (ptsToUninit (e.spF + 0x1f8#64) 8) by
      dsimp only [Cont]; refine reaches_rw_regs (show r3 = { r3 with x22 := capMsg, x20 := ptrMsg, sp := e.spF } by cases r3; dsimp at hx22_3 hx20_3 hsp3; subst hx22_3 hx20_3 hsp3; rfl) ?_
      refine reaches_cleanup_r m.Block capMsg ptrMsg (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun ac h1 h63 hcw hnz _ => ?_)
      · sym_steps to 0x4e4; sym_branch hb
        · exact reaches_with_regs fun r4 hr4 => Reaches.mono_pre (by sep_perm) (h508 r4 (by rw [hr4]) (by rw [hr4]; exact hx19_3) (by rw [hr4]; exact hx24_3) (simd9To15_of_simd_eq hsimd3 (by rw [hr4])))
        · rcases h0 with rfl | rfl <;> simp [vecNoneNicheWord, BitVec.slt] at hb
      · sym_steps to 0x4e4; sym_branch hb
        · rw [hcw, bv64_slt1_pos h1 h63] at hb; cases hb
        · sym_steps to 0x4f4; rw [hcw]; sym_call (dealloc_no_refund_in_runtime_ctx m ptrMsg ac e.pa e.sa e.hpl e.hrt e.hm)
          have hcs : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x508
          exact reaches_with_regs fun r4 hr4 => Reaches.mono_pre (by sep_perm) (h508 r4 (by rw [hr4]) (by rw [hr4]; exact hx19_3) (by rw [hr4]; exact hx24_3) (simd9To15_after_call_simd hsimd3 hcs rfl (by rw [hr4])))
    intro r4 hsp4 hx19_4 hx24_4 hsimd4; dsimp only [Cont]
    exact Reaches.mono_pre (by sep_perm) (pksm_drop_decode_err_at_508 e r4 sretPtr r.x24 halloc hdrop_stk hsret hsp4 hx19_4 hx24_4 hsimd4 hPost)

end LibsignalBinary.Proofs.Protocol.CodecsPksm3a
