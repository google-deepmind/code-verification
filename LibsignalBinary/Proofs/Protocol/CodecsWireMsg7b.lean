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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Shared Epilogue & Cleanup Ladder (`Protocol.CodecsWireMsg7b`)

Proves stack/heap unpacking combinators, the shared `q0` error epilogue (`+0x44c..+0x470`), and
the shared heap-vector deallocation ladder (`+0x660..+0x6c4 -> +0x450`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add Reaches
  sepConj_assoc sepConj_mono_left
  sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag
  SignalMessageResultOwn OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt FlatU32WordAt optU32Tag optU32WordAt_to_flat
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (reaches_forget_any)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom reaches_with_regs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  SmNonDupErr reaches_pack_sm_err16
  OptVecHeapOwn CleanupVecOwn optVecU8_to_words
  hi_cmn3_sub1_of_zero_or_neg1 hi_cmn3_sub1_of_pos_cap
  sm_epilogue_at_450
)

/-! ## 1. Stack/Heap Unpacking, Forget Combinators, & Shared `q0` Epilogue (`+0x44c`) -/

theorem sm_post_stack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    m.freeStackNeed ≤ smSubStackNeed m ∧
    32 + m.freeStackNeed ≤ smSubStackNeed m ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ smSubStackNeed m ∧
    48 + m.mallocStackNeed ≤ smSubStackNeed m := by
  unfold smSubStackNeed
  have hmax : Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤
      64 + m.freeStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

theorem simd9To15_after_call {rb0 rPre rRet : MachineRegs}
    (hs : Simd9To15Eq rb0 rPre) (hcs : CalleeSavedPreserved rPre rRet) :
    Simd9To15Eq rb0 rRet := by
  rcases hs with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hcs.d9_eq.trans d9, hcs.d10_eq.trans d10, hcs.d11_eq.trans d11,
    hcs.d12_eq.trans d12, hcs.d13_eq.trans d13, hcs.d14_eq.trans d14,
    hcs.d15_eq.trans d15⟩

theorem simd9To15_of_eq {rb0 r r' : MachineRegs}
    (hs : Simd9To15Eq rb0 r)
    (heq : r'.simd.v9 = r.simd.v9 ∧ r'.simd.v10 = r.simd.v10 ∧ r'.simd.v11 = r.simd.v11 ∧
           r'.simd.v12 = r.simd.v12 ∧ r'.simd.v13 = r.simd.v13 ∧ r'.simd.v14 = r.simd.v14 ∧
           r'.simd.v15 = r.simd.v15) :
    Simd9To15Eq rb0 r' := by
  rcases hs with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  rcases heq with ⟨e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨by rw [e9]; exact d9, by rw [e10]; exact d10, by rw [e11]; exact d11,
    by rw [e12]; exact d12, by rw [e13]; exact d13, by rw [e14]; exact d14,
    by rw [e15]; exact d15⟩

theorem simd9To15_after_sym_call {rb0 r rPre rb_ret r' : MachineRegs}
    (hs : Simd9To15Eq rb0 r) (hcs : CalleeSavedPreserved rPre rb_ret)
    (hpre : rPre.simd.v9 = r.simd.v9 ∧ rPre.simd.v10 = r.simd.v10 ∧ rPre.simd.v11 = r.simd.v11 ∧
            rPre.simd.v12 = r.simd.v12 ∧ rPre.simd.v13 = r.simd.v13 ∧ rPre.simd.v14 = r.simd.v14 ∧
            rPre.simd.v15 = r.simd.v15)
    (hpost : r'.simd.v9 = rb_ret.simd.v9 ∧ r'.simd.v10 = rb_ret.simd.v10 ∧
             r'.simd.v11 = rb_ret.simd.v11 ∧ r'.simd.v12 = rb_ret.simd.v12 ∧
             r'.simd.v13 = rb_ret.simd.v13 ∧ r'.simd.v14 = rb_ret.simd.v14 ∧
             r'.simd.v15 = rb_ret.simd.v15) :
    Simd9To15Eq rb0 r' :=
  simd9To15_of_eq (simd9To15_after_call (simd9To15_of_eq hs hpre) hcs) hpost

theorem smNonDup_invalidProtobuf : SmNonDupErr .invalidProtobufEncoding :=
  ⟨fun _ _ h => SignalProtocolError.noConfusion h,
   fun _ _ h => SignalProtocolError.noConfusion h,
   fun h => SignalProtocolError.noConfusion h⟩

theorem reaches_merge_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr (m + n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← ptsToUninit_add h]; exact Entails.rfl)) hk

theorem reaches_forget_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr w : BitVec 64) (hperm : P ⊢ ptsToU64 addr .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_any addr (leBytes64 w) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64] at hperm; exact hperm) hk

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (w : BitVec 32) (hperm : P ⊢ ptsToU32 addr .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_any addr (leBytes32 w) 4 (by simp [leBytes32])
    (by dsimp [ptsToU32] at hperm; exact hperm) hk

theorem reaches_optU32_to_flat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (slot : BitVec 64) (opt : Option (BitVec 32))
    (hperm : P ⊢ OptU32WordAt slot .full opt ∗ R)
    (hk : ∀ w1 : BitVec 32, slot.toNat + 8 ≤ 2 ^ 64 → (∀ v, opt = some v → w1 = v) →
      Reaches onExit pc (ptsToU32 slot .full (optU32Tag opt) ∗ ptsToU32 (slot + 4#64) .full w1 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (optU32WordAt_to_flat slot .full opt))) ?_
  unfold FlatU32WordAt
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun w1 => ?_
  simp only [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hbnd, hinv⟩ => hk w1 hbnd hinv

theorem reaches_forget_optU32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (slot : BitVec 64) (opt : Option (BitVec 32))
    (hperm : P ⊢ OptU32WordAt slot .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit slot 8 ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_optU32_to_flat slot opt hperm fun w1 _ _ => ?_
  refine reaches_forget_u32 slot (optU32Tag opt) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (slot + 4#64) w1 (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit slot 4 4 (by decide) (by sep_frame) hk

theorem reaches_optVecU8_unpack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) (opt : Option (List (BitVec 8)))
    (hperm : P ⊢ OptVecU8Own block slot .full opt ∗ R)
    (hk : ∀ capW ptrW lenW : BitVec 64,
      slot.toNat + 24 ≤ 2 ^ 64 →
      (∀ bs, opt = some bs → lenW = BitVec.ofNat 64 bs.length) →
      Reaches onExit pc
        (ptsTo slot .full (leBytes64 capW ++ leBytes64 ptrW) ∗
          ptsToU64 (slot + 16#64) .full lenW ∗
          OptVecHeapOwn block capW ptrW opt ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left R (optVecU8_to_words block slot opt))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun capW => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun ptrW => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun lenW => ?_
  simp only [sepConj_assoc]
  exact Reaches.pure_left fun ⟨hs24, hlen⟩ => hk capW ptrW lenW hs24 hlen

theorem reaches_cleanup_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64)
    (hperm : P ⊢ CleanupVecOwn block capW ptrW ∗ R)
    (hk0 : (capW = vecNoneNicheWord ∨ capW = 0#64) → Reaches onExit pc R post)
    (hk1 : ∀ allocCap : Nat, 1 ≤ allocCap → allocCap < 2 ^ 63 →
      capW = BitVec.ofNat 64 allocCap → ptrW ≠ 0#64 → ptrW.toNat + allocCap ≤ 2 ^ 64 →
      Reaches onExit pc (ptsToUninit ptrW allocCap ∗ block ptrW allocCap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold CleanupVecOwn
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun allocCap => ?_
  simp only [sepConj_assoc]
  refine Reaches.pure_left fun hor => ?_
  rcases hor with ⟨rfl, h0⟩ | ⟨h1, h63, hcw, hnz, hbnd⟩
  · simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_frame) (hk0 h0)
  · have hne0 : allocCap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, sepConj_assoc]; exact hk1 allocCap h1 h63 hcw hnz hbnd

theorem rk_capW_zero_of_none_or_zero {rkCap : Nat} (hc63 : rkCap < 2 ^ 63)
    (h : BitVec.ofNat 64 rkCap = vecNoneNicheWord ∨ BitVec.ofNat 64 rkCap = 0#64) :
    BitVec.ofNat 64 rkCap = 0#64 := by
  rcases h with hneg | hz
  · exfalso
    have ht := congrArg BitVec.toNat hneg
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show vecNoneNicheWord.toNat = 2 ^ 64 - 1 from rfl] at ht
    omega
  · exact hz

theorem bv64_ne_zero_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro heq; rw [beq_iff_eq] at heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
  omega

/-- Shared `+0x44c..+0x470` epilogue (`str q0, [x19]` followed by `sm_epilogue_at_450`). -/
theorem sm_epilogue_q0_at_44c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr : BitVec 64) (tag : Nat)
    (err : SignalProtocolError) (Rest Post : SepProp)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr) (hsimd : Simd9To15Eq rb0 r)
    (hq0 : r.simd.v0 = Arm64.word128OfBytesLE
      (Carbon.Pure.readSlice
        (leBytes64 vecNoneNicheWord ++
          leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0 16) 0)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x44c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit sretPtr 120 ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hsret_split : ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104) :=
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide)
  have hr_eq : r = { r with sp := spF, x19 := sretPtr } := by
    cases r; dsimp at hr_sp hx19; subst hr_sp hx19; rfl
  rw [hsret_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with sp := spF, x19 := sretPtr } ∗
      ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_step
  refine reaches_with_regs fun r450 hr450 => ?_
  have hq0_eq : ({ r with sp := spF, x19 := sretPtr }).simd.v0 =
      Arm64.word128OfBytesLE
        (Carbon.Pure.readSlice
          (leBytes64 vecNoneNicheWord ++
            leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0 16) 0 := hq0
  rw [hq0_eq]
  refine reaches_pack_sm_err16 m.Block sretPtr tag err hsret hcopy hne23 hnd
    (by sep_frame; exact Entails.rfl) ?_
  have hsimd450 : Simd9To15Eq rb0 r450 :=
    simd9To15_of_eq hsimd (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine Reaches.mono_pre ?_
    (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
      (by rw [hr450]) hsimd450)
  sep_rw [hpost]; sep_frame

/-! ## 2. Shared Deallocation Ladder (`+0x660..+0x6c4 -> +0x450`) -/

/-- Shared `+0x6bc..+0x6c4 -> +0x450` single-block dealloc + epilogue tail (`addr` & `.ok` `rk`). -/
theorem sm_dealloc_at_6bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF ptrW : BitVec 64) (allocCap pa sa : Nat)
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hnz : ptrW ≠ 0#64)
    (hr_sp : r.sp = spF) (hx0 : r.x0 = ptrW) (hx1 : r.x1 = BitVec.ofNat 64 allocCap)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x6bc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit ptrW allocCap ∗ m.Block ptrW allocCap ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven6c0 := hpl.no_veneers smTryFromAtom.id 0x6c0
  have hsb := (sm_post_stack_bounds m).1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hr_eq : r = { r with sp := spF, x0 := ptrW, x1 := BitVec.ofNat 64 allocCap } := by
    cases r; dsimp at hr_sp hx0 hx1; subst hr_sp hx0 hx1; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with sp := spF, x0 := ptrW, x1 := BitVec.ofNat 64 allocCap } ∗
      StackBelow spF (smSubStackNeed m) ∗
      ptsToUninit ptrW allocCap ∗ m.Block ptrW allocCap ∗ m.Heap pa sa ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  have hpure_free : ptrW = ptrW ∧ ptrW ≠ 0#64 := ⟨rfl, hnz⟩
  sym_call (dealloc_no_refund_in_runtime_ctx m ptrW allocCap pa sa hpl hrt hm)
  have hcs_d : CalleeSavedPreserved _ _ := ‹_›
  sym_steps to 0x450
  refine reaches_with_regs fun r450 hr450 => ?_
  have hsimd450 : Simd9To15Eq rb0 r450 :=
    simd9To15_after_sym_call hsimd hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine Reaches.mono_pre ?_
    (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
      (by rw [hr450]) hsimd450)
  sep_rw [hpost]; sep_frame

/-- Shared `+0x68c..+0x6c4 -> +0x450` cleanup of `pq` and `addr` (`[spF+0x48]`, `[spF+0x40]`). -/
theorem sm_cleanup_from_68c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (pa sa : Nat) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hr_sp : r.sp = spF) (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x68c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven6a4 := hpl.no_veneers smTryFromAtom.id 0x6a4
  have hsb := (sm_post_stack_bounds m).1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  suffices h6a8 : ∀ (rA : MachineRegs),
      rA.sp = spF → rA.x22 = addrCapW → Simd9To15Eq rb0 rA →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x6a8#64)
        (ctx ∗ regsOwn rA ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 64 ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
          ptsToUninit (spF + 0x48#64) 248 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          CleanupVecOwn m.Block addrCapW addrPtrW ∗
          m.Heap pa sa ∗ Rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
    have hr_eq : r = { r with sp := spF, x25 := pqCapW, x22 := addrCapW } := by
      cases r; dsimp at hr_sp hx25 hx22; subst hr_sp hx25 hx22; rfl
    refine reaches_cleanup_elim m.Block pqCapW pqPtrW (by sep_frame; exact Entails.rfl)
      (fun h0 => ?_) (fun pqCap h1 h63 hcw hnz _hbnd => ?_)
    · refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn { r with sp := spF, x25 := pqCapW, x22 := addrCapW } ∗
          ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 64 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
          ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          CleanupVecOwn m.Block addrCapW addrPtrW ∗ m.Heap pa sa ∗ Rest by
          sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
      sym_steps; sym_branch hhi
      · refine reaches_with_regs fun rA hrA => ?_
        refine reaches_forget_u64 (spF + 0x48#64) pqPtrW (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x48#64) 8 240 (by decide)
          (by rw [show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre (by sep_frame)
          (h6a8 rA (by rw [hrA]) (by rw [hrA])
            (simd9To15_of_eq hsimd (by rw [hrA]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      · rw [hi_cmn3_sub1_of_zero_or_neg1 h0] at hhi; cases hhi
    · subst hcw
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗
          regsOwn { r with sp := spF, x25 := BitVec.ofNat 64 pqCap, x22 := addrCapW } ∗
          StackBelow spF (smSubStackNeed m) ∗
          ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          ptsToUninit pqPtrW pqCap ∗ m.Block pqPtrW pqCap ∗ m.Heap pa sa ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
          ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          CleanupVecOwn m.Block addrCapW addrPtrW ∗ Rest by
          sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
      sym_steps; sym_branch hhi
      · rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
      · sym_steps
        have hpure_free : pqPtrW = pqPtrW ∧ pqPtrW ≠ 0#64 := ⟨rfl, hnz⟩
        sym_call (dealloc_no_refund_in_runtime_ctx m pqPtrW pqCap pa sa hpl hrt hm)
        have hcs_d : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_with_regs fun rA hrA => ?_
        refine reaches_forget_u64 (spF + 0x48#64) pqPtrW (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x48#64) 8 240 (by decide)
          (by rw [show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        have hsimdA : Simd9To15Eq rb0 rA :=
          simd9To15_after_sym_call hsimd hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrA]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (h6a8 rA (by rw [hrA]) (by rw [hrA]) hsimdA)
  intro rA hrA_sp hx22A hsimdA
  have hrA_eq : rA = { rA with sp := spF, x22 := addrCapW } := by
    cases rA; dsimp at hrA_sp hx22A; subst hrA_sp hx22A; rfl
  refine reaches_cleanup_elim m.Block addrCapW addrPtrW (by sep_frame; exact Entails.rfl)
    (fun h0 => ?_) (fun addrCap h1 h63 hcw hnz _hbnd => ?_)
  · refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { rA with sp := spF, x22 := addrCapW } ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x48#64) 248 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗ m.Heap pa sa ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hrA_eq)]; sep_frame) ?_
    sym_steps; sym_branch hhi
    · refine reaches_with_regs fun r450 hr450 => ?_
      refine reaches_forget_u64 (spF + 0x40#64) addrPtrW (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x40#64) 8 248 (by decide)
        (by rw [show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 64 256 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
          (by rw [hr450])
          (simd9To15_of_eq hsimdA (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      sep_rw [hpost]; sep_frame
    · rw [hi_cmn3_sub1_of_zero_or_neg1 h0] at hhi; cases hhi
  · subst hcw
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { rA with sp := spF, x22 := BitVec.ofNat 64 addrCap } ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x48#64) 248 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit addrPtrW addrCap ∗ m.Block addrPtrW addrCap ∗ m.Heap pa sa ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hrA_eq)]; sep_frame) ?_
    sym_steps; sym_branch hhi
    · rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
    · sym_steps to 0x6bc
      refine reaches_with_regs fun r6bc hr6bc => ?_
      refine reaches_forget_u64 (spF + 0x40#64) addrPtrW (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x40#64) 8 248 (by decide)
        (by rw [show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 64 256 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_frame)
        (sm_dealloc_at_6bc m rb0 r6bc spF addrPtrW addrCap pa sa Rest Post
          hpl hcodecs hrt hm hsp0 h432_le hspF_def hnz
          (by rw [hr6bc]) (by rw [hr6bc]) (by rw [hr6bc])
          (simd9To15_of_eq hsimdA (by rw [hr6bc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          hpost)

/-- Shared `+0x670..+0x6c4 -> +0x450` cleanup of `ct`, `pq`, and `addr`. -/
theorem sm_cleanup_from_670 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (pa sa : Nat) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hr_sp : r.sp = spF) (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x670#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven688 := hpl.no_veneers smTryFromAtom.id 0x688
  have hsb := (sm_post_stack_bounds m).1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hr_eq : r = { r with sp := spF, x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx27 hx28 hx25 hx22; subst hr_sp hx27 hx28 hx25 hx22; rfl
  refine reaches_cleanup_elim m.Block ctCapW ctPtrW (by sep_frame; exact Entails.rfl)
    (fun h0 => ?_) (fun ctCap h1 h63 hcw hnz _hbnd => ?_)
  · refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { r with sp := spF, x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
        StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗ ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗ CleanupVecOwn m.Block addrCapW addrPtrW ∗
        m.Heap pa sa ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps; sym_branch hhi
    · refine reaches_with_regs fun rNext hrNext => ?_
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_68c m rb0 rNext spF pqCapW pqPtrW addrCapW addrPtrW pa sa Rest Post
          hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext])
          (simd9To15_of_eq hsimd (by rw [hrNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          hpost)
    · rw [hi_cmn3_sub1_of_zero_or_neg1 h0] at hhi; cases hhi
  · subst hcw
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { r with sp := spF, x27 := BitVec.ofNat 64 ctCap, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToUninit ctPtrW ctCap ∗ m.Block ctPtrW ctCap ∗ m.Heap pa sa ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗ CleanupVecOwn m.Block addrCapW addrPtrW ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps; sym_branch hhi
    · rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
    · sym_steps
      have hpure_free : ctPtrW = ctPtrW ∧ ctPtrW ≠ 0#64 := ⟨rfl, hnz⟩
      sym_call (dealloc_no_refund_in_runtime_ctx m ctPtrW ctCap pa sa hpl hrt hm)
      have hcs_d : CalleeSavedPreserved _ _ := ‹_›
      refine reaches_with_regs fun rNext hrNext => ?_
      have hsimdN : Simd9To15Eq rb0 rNext :=
        simd9To15_after_sym_call hsimd hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_68c m rb0 rNext spF pqCapW pqPtrW addrCapW addrPtrW pa sa Rest Post
          hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext]) hsimdN hpost)

/-- Shared `+0x660..+0x6c4 -> +0x450` cleanup of `rk` (`Some`), `ct`, `pq`, and `addr`. -/
theorem sm_cleanup_from_660 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (rkCap pa sa : Nat) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hrk63 : rkCap < 2 ^ 63)
    (hr_sp : r.sp = spF) (hx1 : r.x1 = BitVec.ofNat 64 rkCap) (hx23 : r.x23 = rkPtrW)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hx25 : r.x25 = pqCapW) (hx22 : r.x22 = addrCapW)
    (hsimd : Simd9To15Eq rb0 r)
    (hpost : m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x660#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗
        CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗
        m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven66c := hpl.no_veneers smTryFromAtom.id 0x66c
  have hsb := (sm_post_stack_bounds m).1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have hr_eq : r =
      { r with sp := spF, x1 := BitVec.ofNat 64 rkCap, x23 := rkPtrW,
               x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
    cases r; dsimp at hr_sp hx1 hx23 hx27 hx28 hx25 hx22
    subst hr_sp hx1 hx23 hx27 hx28 hx25 hx22; rfl
  refine reaches_cleanup_elim m.Block (BitVec.ofNat 64 rkCap) rkPtrW
    (by sep_frame; exact Entails.rfl) (fun h0 => ?_) (fun allocCap h1 h63 hcw hnz _hbnd => ?_)
  · have hz := rk_capW_zero_of_none_or_zero hrk63 h0
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { r with sp := spF, x1 := BitVec.ofNat 64 rkCap, x23 := rkPtrW,
                         x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
        StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 64 ∗ ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗ ptsToUninit (spF + 0x50#64) 240 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗ CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗ m.Heap pa sa ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_branch hcbz
    · refine reaches_with_regs fun rNext hrNext => ?_
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_670 m rb0 rNext spF ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW
          pa sa Rest Post hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext])
          (simd9To15_of_eq hsimd (by rw [hrNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          hpost)
    · rw [hz] at hcbz; simp at hcbz
  · refine Reaches.mono_pre
      (show _ ⊢ ctx ∗
        regsOwn { r with sp := spF, x1 := BitVec.ofNat 64 allocCap, x23 := rkPtrW,
                         x27 := ctCapW, x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToUninit rkPtrW allocCap ∗ m.Block rkPtrW allocCap ∗ m.Heap pa sa ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block ctCapW ctPtrW ∗ CleanupVecOwn m.Block pqCapW pqPtrW ∗
        CleanupVecOwn m.Block addrCapW addrPtrW ∗ Rest by
        rw [← hcw]; sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_branch hcbz
    · rw [bv64_ne_zero_of_pos h1 h63] at hcbz; cases hcbz
    · sym_steps
      have hpure_free : rkPtrW = rkPtrW ∧ rkPtrW ≠ 0#64 := ⟨rfl, hnz⟩
      sym_call (dealloc_no_refund_in_runtime_ctx m rkPtrW allocCap pa sa hpl hrt hm)
      have hcs_d : CalleeSavedPreserved _ _ := ‹_›
      refine reaches_with_regs fun rNext hrNext => ?_
      have hsimdN : Simd9To15Eq rb0 rNext :=
        simd9To15_after_sym_call hsimd hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrNext]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (sm_cleanup_from_670 m rb0 rNext spF ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW
          pa sa Rest Post hpl hcodecs hrt hm hsp0 h432_le hspF_def
          (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext]) (by rw [hrNext])
          hsimdN hpost)

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
