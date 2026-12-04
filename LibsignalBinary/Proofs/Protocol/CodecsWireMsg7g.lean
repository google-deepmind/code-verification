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
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `PublicKey` Scratch Copy & Required-Field Checks (`CodecsWireMsg7g`)

Proves `pack_spe_copy2_at` and `sm_pk_copy_at_510` (`+0x510..+0x59c`): copies the deserialized
32-byte `PublicKey` into stack scratch slots, checks `pOut.counter` (`None -> +0x620`), computes
`pOut.previousCounter.getD 0`, checks `pOut.ciphertext` (`None -> +0x6c8`), drops temporary
`SignalProtocolError` stack tags, and chains into `sm_ok_from_5a0` (`+0x5a0`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7g

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
  sepExists sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (PublicKey ProtoSignalMessage SignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolAllocDropCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal
  SignalProtocolErrorValOwn SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  drop_glue_spe_val_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smPostPhys smPostSlots
  SmCalleeSavedArea Simd9To15Eq smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom add_off_bd reaches_with_regs reaches_sep_pure
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  OptVecHeapOwn CleanupVecOwn reaches_optVecHeap_to_cleanup optVec_capW_add1_ne_zero_of_cap
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq
  reaches_merge_uninit reaches_forget_u64 reaches_forget_u32
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7d (
  sm_counter_none_at_620 sm_ct_none_at_6c8
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7e (
  SmPkScratchOwn list_len32_ex zext64_trunc8 trunc8_zext64_zext32
  trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64
  getD_singleton
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7f (
  optVecHeap_some_peek add1_cond_of_cap sm_ok_from_5a0
)

attribute [local simp]
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-! ## 1. `SignalProtocolErrorValOwn` Copy-Tag-`2` Packer & `SmPkScratchOwn` Intro -/

theorem pack_spe_copy2_at (block : BitVec 64 → Nat → SepProp)
    {slot : BitVec 64} {pad40 : List (BitVec 8)}
    (hbnd : slot.toNat + 48 ≤ 2 ^ 64) (hp40 : pad40.length = 40) :
    (ptsToU64 slot .full 0x8000000000000002#64 ∗ ptsTo (slot + 8#64) .full pad40) ⊢
      SignalProtocolErrorValOwn block slot .full (.copy 2 pad40) := by
  unfold SignalProtocolErrorValOwn
  have hc : isSpeCopyTag 2 = true := by decide
  have hw : (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 2 := rfl
  rw [hw]
  exact pure_sepConj_intro_left ⟨hbnd, hc, hp40⟩ Entails.rfl

private theorem reaches_forget_auto {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_any addr bs n hlen hperm hk

private theorem pack_pk_scratch (spF : BitVec 64) (rkCap : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
     s9 s10 s11 s12 s13 s14 s15 s22 s23 s31 : BitVec 8) :
    (ptsTo spF .full (leBytes32 (p7.zeroExtend 32) ++ leBytes32 (p8.zeroExtend 32)) ∗
      ptsToU64 (spF + 0x30#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsTo (spF + 0x50#64) .full
        [p23, p24, p25, p26, p27, p28, p29, p30, p31,
         s9, s10, s11, s12, s13, s14, s15, p9, p10, p11, p12, p13, p14, s22, s23,
         p0, p1, p2, p3, p4, p5, p6, s31]) ⊢
      SmPkScratchOwn spF rkCap
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] := by
  have h30_join :
      (ptsToU64 (spF + 0x30#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap)) =
      ptsTo (spF + 0x30#64) .full
        (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++
         leBytes64 (BitVec.ofNat 64 rkCap)) := by
    have h := (ptsTo_append (addr := spF + 0x30#64) (dq := .full)
      (bs1 := leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0))
      (bs2 := leBytes64 (BitVec.ofNat 64 rkCap)) (by dsimp [leBytes64]; omega)).symm
    rw [show (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0)).length = 8 from rfl,
        show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega] at h
    exact h
  unfold SmPkScratchOwn
  change _ ⊢
    ∃ₛ x9 x10 x11 x12 x13 x14 x15 x22 x23 x31 : BitVec 8,
      ptsTo spF .full (leBytes32 (p7.zeroExtend 32) ++ leBytes32 (p8.zeroExtend 32)) ∗
      ptsTo (spF + 0x30#64) .full
        (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++
         leBytes64 (BitVec.ofNat 64 rkCap)) ∗
      ptsTo (spF + 0x50#64) .full
        [p23, p24, p25, p26, p27, p28, p29, p30, p31,
         x9, x10, x11, x12, x13, x14, x15, p9, p10, p11, p12, p13, p14, x22, x23,
         p0, p1, p2, p3, p4, p5, p6, x31]
  refine Entails.trans ?_ (sepExists_intro _ s9)
  refine Entails.trans ?_ (sepExists_intro _ s10)
  refine Entails.trans ?_ (sepExists_intro _ s11)
  refine Entails.trans ?_ (sepExists_intro _ s12)
  refine Entails.trans ?_ (sepExists_intro _ s13)
  refine Entails.trans ?_ (sepExists_intro _ s14)
  refine Entails.trans ?_ (sepExists_intro _ s15)
  refine Entails.trans ?_ (sepExists_intro _ s22)
  refine Entails.trans ?_ (sepExists_intro _ s23)
  refine Entails.trans ?_ (sepExists_intro _ s31)
  sep_rw [Entails.of_eq h30_join]; sep_frame

private theorem reaches_curveOk_unpack {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) (pk : PublicKey)
    (hperm : P ⊢ CurvePubKeyResultOwn ptr .full (.ok pk) ∗ R)
    (hk : ∀ pad7 : List (BitVec 8), pad7.length = 7 →
      Reaches onExit pc
        (ptsToU8 ptr .full 0#8 ∗ ptsTo (ptr + 1#64) .full pk.bytes.toList ∗
          ptsTo (ptr + 33#64) .full pad7 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [CurvePubKeyResultOwn, DefsLayout.PublicKeyAt]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad7 => ?_
  refine reaches_sep_pure (ptr.toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7)
    (by sep_frame; exact Entails.rfl) fun ⟨_, hp7⟩ => ?_
  refine reaches_sep_pure ((ptr + 1#64).toNat + 32 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun _ => ?_
  exact Reaches.mono_pre (by sep_frame) (hk pad7 hp7)

private theorem reaches_forget_pk_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (rkCap : Nat) (p : List (BitVec 8))
    (hperm : P ⊢ SmPkScratchOwn spF rkCap p ∗ R)
    (hk : Reaches onExit pc
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToUninit (spF + 0x50#64) 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold SmPkScratchOwn
  iterate 10 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  have h30_sp :
      ptsTo (spF + 0x30#64) .full
        (leBytes64 (Arm64.word64OfBytesLE
          [p.getD 15 0#8, p.getD 16 0#8, p.getD 17 0#8, p.getD 18 0#8,
           p.getD 19 0#8, p.getD 20 0#8, p.getD 21 0#8, p.getD 22 0#8] 0) ++
         leBytes64 (BitVec.ofNat 64 rkCap)) =
      (ptsToU64 (spF + 0x30#64) .full
        (Arm64.word64OfBytesLE
          [p.getD 15 0#8, p.getD 16 0#8, p.getD 17 0#8, p.getD 18 0#8,
           p.getD 19 0#8, p.getD 20 0#8, p.getD 21 0#8, p.getD 22 0#8] 0) ∗
       ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap)) := by
    rw [ptsTo_append (by dsimp [leBytes64]; omega),
      show (leBytes64 _).length = 8 from rfl,
      show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega]; rfl
  rw [h30_sp]
  refine reaches_forget_auto spF 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes32]) ?_
  refine reaches_forget_auto (spF + 0x30#64) 8
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
  refine reaches_forget_auto (spF + 0x50#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  exact Reaches.mono_pre (by sep_frame) hk

/-! ## 2. `sm_ct_check_at_57c` (`+0x57c..+0x59c`) & `sm_pk_copy_at_510` (`+0x510..+0x59c`) -/

set_option maxHeartbeats 400000 in
private theorem sm_ct_check_at_57c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa sa physOut slotsOut : Nat)
    (verByte : BitVec 8) (cnt prevValW : BitVec 32)
    (pk : PublicKey) (pOut : ProtoSignalMessage) (bs : List (BitVec 8))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hp_bnd : SmFieldsBounded bs.length pOut)
    (hcnt : pOut.counter = some cnt)
    (hprev_inv : ∀ v, pOut.previousCounter = some v → prevValW = v)
    (hct_len : ∀ l, pOut.ciphertext = some l → ctLenW = BitVec.ofNat 64 l.length)
    (hpq_len : ∀ l, pOut.pqRatchet = some l → pqLenW = BitVec.ofNat 64 l.length)
    (haddr_len : ∀ l, pOut.addresses = some l → addrLenW = BitVec.ofNat 64 l.length)
    (hpa : smPostPhys bs.length + physOut ≤ pa)
    (hsa : smPostSlots + slotsOut ≤ sa)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr)
    (hx20 : r.x20 = BitVec.ofNat 64 bs.length) (hx21 : r.x21 = slicePtr)
    (hx22 : r.x22 = addrCapW) (hx23 : r.x23 = rkPtrW)
    (hx24 : r.x24 = 0x8000000000000002#64)
    (hx25 : r.x25 = pqCapW) (hx26 : r.x26 = verByte.zeroExtend 64)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hsimd : Simd9To15Eq rb0 r)
    (herr_post : (pOut.counter = none ∨ pOut.ciphertext = none) →
      SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest ⊢ Post)
    (hok_post : ∀ (cnt' : BitVec 32) (ctBs : List (BitVec 8)) (pa3 sa3 : Nat),
      pOut.counter = some cnt' → pOut.ciphertext = some ctBs →
      physOut ≤ pa3 → slotsOut ≤ sa3 →
      SignalMessageOwn m.Block sretPtr .full
        { messageVersion := verByte >>> 4
          senderRatchetKey := pk
          counter := cnt'
          previousCounter := pOut.previousCounter.getD 0
          ciphertext := ctBs
          pqRatchet := pOut.pqRatchet.getD []
          addresses := pOut.addresses
          serialized := bs } pOut.addresses ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x57c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        SmPkScratchOwn spF rkCap pk.bytes.toList ∗
        ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
        ptsToU32 (spF + 0x14#64) .full cnt ∗
        ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
        ptsTo (spF + 0x28#64) .full
          (leBytes32 (optU32Tag pOut.previousCounter) ++ leBytes32 prevValW) ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x70#64) 40 ∗
        ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 40 ∗
        ptsToUninit (spF + 0xc8#64) 120 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
        OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
        OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven59c := hpl.no_veneers smTryFromAtom.id 0x59c
  have hsb_spe := (sm_post_stack_bounds m).2.1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have h98_bd48 : (spF + 0x98#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x98) (by omega)
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
               x21 := slicePtr, x22 := addrCapW, x23 := rkPtrW,
               x24 := 0x8000000000000002#64, x25 := pqCapW,
               x26 := verByte.zeroExtend 64, x27 := ctCapW, x28 := ctPtrW } := by
    cases r; dsimp at hr_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
    subst hr_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
                       x21 := slicePtr, x22 := addrCapW, x23 := rkPtrW,
                       x24 := 0x8000000000000002#64, x25 := pqCapW,
                       x26 := verByte.zeroExtend 64, x27 := ctCapW, x28 := ctPtrW } ∗
      ptsTo (spF + 0x28#64) .full
        (leBytes32 (optU32Tag pOut.previousCounter) ++ leBytes32 prevValW) ∗
      ptsToUninit (spF + 0x98#64) 8 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      SmPkScratchOwn spF rkCap pk.bytes.toList ∗
      ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
      ptsToU32 (spF + 0x14#64) .full cnt ∗
      ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x70#64) 40 ∗ ptsToUninit (spF + 0xa0#64) 40 ∗
      ptsToUninit (spF + 0xc8#64) 120 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x590
  cases hct : pOut.ciphertext with
  | none =>
    have hnone_ct : OptVecHeapOwn m.Block ctCapW ctPtrW none =
        (⌜ctCapW = vecNoneNicheWord⌝ ∗ emp) := rfl
    rw [hnone_ct]
    refine reaches_sep_pure (ctCapW = vecNoneNicheWord)
      (by sep_frame; exact Entails.rfl) fun hct_cw => ?_
    subst hct_cw
    sym_step
    refine reaches_with_regs fun r6c8 hr6c8 => ?_
    refine reaches_forget_pk_scratch spF rkCap pk.bytes.toList
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block pqCapW pqPtrW pOut.pqRatchet
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block addrCapW addrPtrW pOut.addresses
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x08#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x14#64) cnt (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x18#64) ctLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x20#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_auto (spF + 0x28#64) 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes32]) ?_
    refine reaches_forget_auto (spF + 0x98#64) 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 16 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 20 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 32 40 (by decide)
      (by rw [show (spF + 0x50#64) + 32#64 = spF + 0x70#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 72 8 (by decide)
      (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 80 40 (by decide)
      (by rw [show (spF + 0x50#64) + 80#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 120 120 (by decide)
      (by rw [show (spF + 0x50#64) + 120#64 = spF + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (sm_ct_none_at_6c8 m rb0 r6c8 spF sretPtr rkPtrW pqCapW pqPtrW addrCapW addrPtrW
        rkCap pa sa (ptsTo slicePtr dqSlice bs ∗ Rest) Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        (by rw [hr6c8]) (by rw [hr6c8]) (by rw [hr6c8]) (by rw [hr6c8]) (by rw [hr6c8])
        (simd9To15_of_eq hsimd (by rw [hr6c8]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (by sep_rw [herr_post (Or.inr hct)]; sep_frame))
    sep_frame
  | some ctBs =>
    have hctl := hct_len ctBs hct; subst hctl
    have hct_le : ctBs.length ≤ bs.length := hp_bnd.2.1 ctBs hct
    refine reaches_sep_pure (∃ cap : Nat, cap < 2 ^ 63 ∧ ctCapW = BitVec.ofNat 64 cap)
      (by sep_rw [optVecHeap_some_peek m.Block ctCapW ctPtrW ctBs]; sep_frame; exact Entails.rfl)
      fun ⟨ctCap, hct63, hct_cw⟩ => ?_
    sym_branch heq_ct
    · rw [hct_cw, optVec_capW_add1_ne_zero_of_cap hct63] at heq_ct; cases heq_ct
    · refine reaches_forget_auto (spF + 0x28#64) 8
        (by sep_frame; exact Entails.rfl) (by simp [leBytes32]) ?_
      have h28_split : ptsToUninit (spF + 0x28#64) 8 =
          (ptsToUninit (spF + 0x28#64) 4 ∗ ptsToUninit (spF + 0x2c#64) 4) := by
        rw [ptsToUninit_add (addr := spF + 0x28#64) (m := 4) (n := 4) (by decide),
          show (spF + 0x28#64) + 4#64 = spF + 0x2c#64 by bv_omega]
      rw [h28_split]
      refine reaches_materialize_any (spF + 0xa0#64) 40 (by sep_frame; exact Entails.rfl)
        fun padSpe2 hpadSpe2 => ?_
      sym_steps to 0x59c
      have h98_spe2 : (ptsTo (spF + 0x98#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsTo (spF + 0xa0#64) .full padSpe2) ⊢
          SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe2) := by
        rw [show spF + 0xa0#64 = (spF + 0x98#64) + 8#64 by bv_omega]
        exact pack_spe_copy2_at m.Block h98_bd48 hpadSpe2
      have hprev_eq :
          BitVec.truncate 32
            (if (optU32Tag pOut.previousCounter).getLsbD 0 = true then
               BitVec.zeroExtend 64 prevValW
             else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) =
          pOut.previousCounter.getD 0 := by
        cases hpv : pOut.previousCounter with
        | none => rfl
        | some pv =>
          have hpv_eq := (hprev_inv pv hpv).symm; subst hpv_eq
          simp only [optU32Tag, Option.getD_some,
            show (1#32 : BitVec 32).getLsbD 0 = true from rfl, ↓reduceIte]
          bv_omega
      rw [hprev_eq]
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
          SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe2) ∗
          m.Heap pa sa ∗
          SmPkScratchOwn spF rkCap pk.bytes.toList ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
          ptsToU32 (spF + 0x14#64) .full cnt ∗
          ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 ctBs.length) ∗
          ptsToU64 (spF + 0x20#64) .full pqLenW ∗
          ptsToUninit (spF + 0x28#64) 4 ∗
          ptsToU32 (spF + 0x2c#64) .full (pOut.previousCounter.getD 0) ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          ptsToUninit (spF + 0x70#64) 40 ∗ ptsToUninit (spF + 0xc8#64) 120 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          OptVecHeapOwn m.Block ctCapW ctPtrW (some ctBs) ∗
          OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
          OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
          CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
          sep_rw [h98_spe2]; dsimp [ptsToU32]; sep_frame) ?_
      have hpure_spe2 : spF + 0x98#64 = spF + 0x98#64 := rfl
      sym_call (drop_glue_spe_val_atom_ok m (spF + 0x98#64) (.copy 2 padSpe2) pa sa hpl hadrop hrt hm)
      have hcs_s2 : CalleeSavedPreserved _ _ := ‹_›
      refine reaches_with_regs fun r5a0 hr5a0 => ?_
      have h70_40 : ptsToUninit (spF + 0x70#64) 40 =
          (ptsToUninit (spF + 0x70#64) 24 ∗ ptsToUninit (spF + 0x88#64) 16) := by
        rw [ptsToUninit_add (addr := spF + 0x70#64) (m := 24) (n := 16) (by decide),
          show (spF + 0x70#64) + 24#64 = spF + 0x88#64 by bv_omega]
      have h98_48' : ptsToUninit (spF + 0x98#64) 48 =
          (ptsToUninit (spF + 0x98#64) 24 ∗ ptsToUninit (spF + 0xb0#64) 24) := by
        rw [ptsToUninit_add (addr := spF + 0x98#64) (m := 24) (n := 24) (by decide),
          show (spF + 0x98#64) + 24#64 = spF + 0xb0#64 by bv_omega]
      rw [h70_40, h98_48']
      refine reaches_merge_uninit (spF + 0xb0#64) 24 120 (by decide)
        (by rw [show (spF + 0xb0#64) + 24#64 = spF + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      have hsimd5a0 : Simd9To15Eq rb0 r5a0 :=
        simd9To15_after_sym_call hsimd hcs_s2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hr5a0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have haddr_both : ∀ l, pOut.addresses = some l →
          addrLenW = BitVec.ofNat 64 l.length ∧ l.length ≤ bs.length :=
        fun l hl => ⟨haddr_len l hl, hp_bnd.2.2.2 l hl⟩
      refine Reaches.mono_pre ?_
        (sm_ok_from_5a0 m rb0 r5a0 spF sretPtr slicePtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
          pqLenW addrCapW addrPtrW addrLenW dqSlice rkCap pa sa physOut slotsOut verByte
          cnt (pOut.previousCounter.getD 0) pk ctBs bs pOut.pqRatchet pOut.addresses Rest Post
          hpl hcodecs hadrop hratchet hrt hm hshrink hsp0 h432_le hspF_def hspF hsret
          hbs9 hbs32 hslice_bd hrk63 hct_le hpq_len haddr_both hpa hsa
          (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0])
          (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0]) (by rw [hr5a0])
          hsimd5a0 (fun pa3 sa3 hpa3 hsa3 => hok_post cnt ctBs pa3 sa3 hcnt hct hpa3 hsa3))
      sep_frame

set_option maxHeartbeats 400000 in
/-- Copies `pk : PublicKey` from `CurvePubKeyResultOwn (spF + 0x98) .full (.ok pk)` into stack
scratch slots (`+0x510..+0x570`), validates `pOut.counter` (`+0x560`) and `pOut.ciphertext`
(`+0x590`), and chains into `sm_ok_from_5a0` (`+0x5a0`). -/
theorem sm_pk_copy_at_510 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs)
    (spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW : BitVec 64)
    (dqSlice : Dfrac) (rkCap pa sa physOut slotsOut : Nat)
    (verByte : BitVec 8) (cntValW prevValW : BitVec 32)
    (pk : PublicKey) (pOut : ProtoSignalMessage) (bs : List (BitVec 8))
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrk63 : rkCap < 2 ^ 63)
    (hp_bnd : SmFieldsBounded bs.length pOut)
    (hcnt_inv : ∀ v, pOut.counter = some v → cntValW = v)
    (hprev_inv : ∀ v, pOut.previousCounter = some v → prevValW = v)
    (hct_len : ∀ l, pOut.ciphertext = some l → ctLenW = BitVec.ofNat 64 l.length)
    (hpq_len : ∀ l, pOut.pqRatchet = some l → pqLenW = BitVec.ofNat 64 l.length)
    (haddr_len : ∀ l, pOut.addresses = some l → addrLenW = BitVec.ofNat 64 l.length)
    (hpa : smPostPhys bs.length + physOut ≤ pa)
    (hsa : smPostSlots + slotsOut ≤ sa)
    (hr_sp : r.sp = spF) (hx19 : r.x19 = sretPtr)
    (hx20 : r.x20 = BitVec.ofNat 64 bs.length) (hx21 : r.x21 = slicePtr)
    (hx22 : r.x22 = addrCapW) (hx23 : r.x23 = rkPtrW)
    (hx25 : r.x25 = pqCapW) (hx26 : r.x26 = verByte.zeroExtend 64)
    (hx27 : r.x27 = ctCapW) (hx28 : r.x28 = ctPtrW)
    (hsimd : Simd9To15Eq rb0 r)
    (herr_post : (pOut.counter = none ∨ pOut.ciphertext = none) →
      SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest ⊢ Post)
    (hok_post : ∀ (cnt : BitVec 32) (ctBs : List (BitVec 8)) (pa3 sa3 : Nat),
      pOut.counter = some cnt → pOut.ciphertext = some ctBs →
      physOut ≤ pa3 → slotsOut ≤ sa3 →
      SignalMessageOwn m.Block sretPtr .full
        { messageVersion := verByte >>> 4
          senderRatchetKey := pk
          counter := cnt
          previousCounter := pOut.previousCounter.getD 0
          ciphertext := ctBs
          pqRatchet := pOut.pqRatchet.getD []
          addresses := pOut.addresses
          serialized := bs } pOut.addresses ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa3 sa3 ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x510#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 8 ∗
        ptsToU64 (spF + 0x08#64) .full addrLenW ∗
        ptsToUninit (spF + 0x10#64) 4 ∗
        ptsToU32 (spF + 0x14#64) .full cntValW ∗
        ptsToU64 (spF + 0x18#64) .full ctLenW ∗
        ptsToU64 (spF + 0x20#64) .full pqLenW ∗
        ptsToU32 (spF + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
        ptsToU32 (spF + 0x2c#64) .full prevValW ∗
        ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.counter) ∗
        ptsToUninit (spF + 0x34#64) 4 ∗
        ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
        ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 72 ∗
        CurvePubKeyResultOwn (spF + 0x98#64) .full (.ok pk) ∗
        ptsToUninit (spF + 0xc0#64) 128 ∗
        ptsToUninit (spF + 0x148#64) 8 ∗
        CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
        OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
        OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven578 := hpl.no_veneers smTryFromAtom.id 0x578
  have hven59c := hpl.no_veneers smTryFromAtom.id 0x59c
  have hsb_spe := (sm_post_stack_bounds m).2.1
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  have h98_bd48 : (spF + 0x98#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x98) (by omega)
  -- Unpack `CurvePubKeyResultOwn (spF + 0x98) .full (.ok pk)`:
  refine reaches_curveOk_unpack (spF + 0x98#64) pk (by sep_frame; exact Entails.rfl)
    fun padPk7 hpadPk7 => ?_
  rw [show (spF + 0x98#64) + 1#64 = spF + 0x99#64 by bv_omega,
      show (spF + 0x98#64) + 33#64 = spF + 0xb9#64 by bv_omega]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
          p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk32⟩ :=
    list_len32_ex pk.bytes.toList_length
  rw [hpk32]
  -- Split `ptsToUninit (spF + 0x50#64) 72` = `32 + 40`, materialize `32` B scratch at `spF + 0x50`:
  have h50_split : ptsToUninit (spF + 0x50#64) 72 =
      (ptsToUninit (spF + 0x50#64) 32 ∗ ptsToUninit (spF + 0x70#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 0x50#64) (m := 32) (n := 40) (by decide),
      show (spF + 0x50#64) + 32#64 = spF + 0x70#64 by bv_omega]
  rw [h50_split]
  refine reaches_materialize_any (spF + 0x50#64) 32 (by sep_frame; exact Entails.rfl)
    fun scratch32 hscr32 => ?_
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
          s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, hscr⟩ :=
    list_len32_ex hscr32
  subst hscr
  have hr_eq : r =
      { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length, x21 := slicePtr,
               x22 := addrCapW, x23 := rkPtrW, x25 := pqCapW, x26 := verByte.zeroExtend 64,
               x27 := ctCapW, x28 := ctPtrW } := by
    cases r; dsimp at hr_sp hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27 hx28
    subst hr_sp hx19 hx20 hx21 hx22 hx23 hx25 hx26 hx27 hx28; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗
      regsOwn { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
                       x21 := slicePtr, x22 := addrCapW, x23 := rkPtrW, x25 := pqCapW,
                       x26 := verByte.zeroExtend 64, x27 := ctCapW, x28 := ctPtrW } ∗
      ptsToU32 (spF + 0x30#64) .full (optU32Tag pOut.counter) ∗
      ptsTo (spF + 0x50#64) .full
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15,
         s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] ∗
      ptsTo (spF + 0x99#64) .full
        [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
         p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] ∗
      ptsToU8 (spF + 0x98#64) .full 0#8 ∗ ptsTo (spF + 0xb9#64) .full padPk7 ∗
      ptsToUninit (spF + 0xc0#64) 128 ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 8 ∗ ptsToU64 (spF + 0x08#64) .full addrLenW ∗
      ptsToUninit (spF + 0x10#64) 4 ∗ ptsToU32 (spF + 0x14#64) .full cntValW ∗
      ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
      ptsToU32 (spF + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
      ptsToU32 (spF + 0x2c#64) .full prevValW ∗
      ptsToUninit (spF + 0x34#64) 4 ∗
      ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
      ptsToUninit (spF + 0x70#64) 40 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
      OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
      OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
      OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
      ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  -- Step `+0x510..+0x558` (`19` instructions):
  iterate 19 (sym_step; norm_sm_slice)
  -- Reclaim `[spF + 0x98 .. +0xc8)` (`48` B = `8` B + `40` B) for `+0x55c: str x10, [sp, #0x98]`:
  refine reaches_forget_any (spF + 0x98#64) [0#8] 1 rfl
    (by dsimp [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_auto (spF + 0x99#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_any (spF + 0xb9#64) padPk7 7 hpadPk7 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x98#64) 1 32 (by decide)
    (by rw [show (spF + 0x98#64) + 1#64 = spF + 0x99#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x98#64) 33 7 (by decide)
    (by rw [show (spF + 0x98#64) + 33#64 = spF + 0xb9#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hc0_split : ptsToUninit (spF + 0xc0#64) 128 =
      (ptsToUninit (spF + 0xc0#64) 8 ∗ ptsToUninit (spF + 0xc8#64) 120) := by
    rw [ptsToUninit_add (addr := spF + 0xc0#64) (m := 8) (n := 120) (by decide),
      show (spF + 0xc0#64) + 8#64 = spF + 0xc8#64 by bv_omega]
  rw [hc0_split]
  refine reaches_merge_uninit (spF + 0x98#64) 40 8 (by decide)
    (by rw [show (spF + 0x98#64) + 40#64 = spF + 0xc0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have h98_48 : ptsToUninit (spF + 0x98#64) 48 =
      (ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 0x98#64) (m := 8) (n := 40) (by decide),
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega]
  rw [h98_48]
  sym_step -- `+0x55c: str x10, [sp, #0x98]`
  -- `+0x560: b.ne +0x620` (`pOut.counter` check):
  cases hcnt : pOut.counter with
  | none =>
    have htag_none : optU32Tag none = 0#32 := rfl
    rw [htag_none]
    sym_step
    refine reaches_with_regs fun r620 hr620 => ?_
    refine reaches_optVecHeap_to_cleanup m.Block ctCapW ctPtrW pOut.ciphertext
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block pqCapW pqPtrW pOut.pqRatchet
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_optVecHeap_to_cleanup m.Block addrCapW addrPtrW pOut.addresses
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x08#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x14#64) cntValW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x18#64) ctLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x20#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x28#64) (optU32Tag pOut.previousCounter)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x2c#64) prevValW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u32 (spF + 0x30#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_auto (spF + 0x50#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_auto (spF + 0x98#64) 8 (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 16 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 20 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 40 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 44 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 48 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 52 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 32 40 (by decide)
      (by rw [show (spF + 0x50#64) + 32#64 = spF + 0x70#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 72 8 (by decide)
      (by rw [show (spF + 0x50#64) + 72#64 = spF + 0x98#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 80 40 (by decide)
      (by rw [show (spF + 0x50#64) + 80#64 = spF + 0xa0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x50#64) 120 120 (by decide)
      (by rw [show (spF + 0x50#64) + 120#64 = spF + 0xc8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_frame)
      (sm_counter_none_at_620 m rb0 r620 spF sretPtr rkPtrW ctCapW ctPtrW pqCapW pqPtrW
        addrCapW addrPtrW rkCap pa sa (ptsTo slicePtr dqSlice bs ∗ Rest) Post
        hpl hcodecs hrt hm hsp0 h432_le hspF_def hsret hrk63
        (by rw [hr620]) (by rw [hr620]) (by rw [hr620]) (by rw [hr620]) (by rw [hr620])
        (by rw [hr620]) (by rw [hr620])
        (simd9To15_of_eq hsimd (by rw [hr620]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        (by sep_rw [herr_post (Or.inl hcnt)]; sep_frame))
  | some cnt =>
    have hcnt_eq := (hcnt_inv cnt hcnt).symm; subst hcnt_eq
    have htag_some : optU32Tag (some cnt) = 1#32 := rfl
    rw [htag_some]
    sym_step
    · -- `counter = some cnt`: prepare `spF + 0x30` (`8` B) & `SignalProtocolErrorValOwn` (`+0x98`):
      refine reaches_forget_u32 (spF + 0x30#64) 1#32 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x30#64) 4 4 (by decide)
        (by rw [show (spF + 0x30#64) + 4#64 = spF + 0x34#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_materialize_any (spF + 0xa0#64) 40 (by sep_frame; exact Entails.rfl)
        fun padSpe1 hpadSpe1 => ?_
      sym_steps to 0x578
      have h98_spe1 : (ptsTo (spF + 0x98#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsTo (spF + 0xa0#64) .full padSpe1) ⊢
          SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe1) := by
        rw [show spF + 0xa0#64 = (spF + 0x98#64) + 8#64 by bv_omega]
        exact pack_spe_copy2_at m.Block h98_bd48 hpadSpe1
      have h30_rs :
          Carbon.Pure.readSlice
            [p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31]
            0 8 = [p15, p16, p17, p18, p19, p20, p21, p22] := rfl
      have h28_join :
          (ptsToU32 (spF + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
            ptsToU32 (spF + 0x2c#64) .full prevValW) =
          ptsTo (spF + 0x28#64) .full
            (leBytes32 (optU32Tag pOut.previousCounter) ++ leBytes32 prevValW) := by
        have h := (ptsTo_append (addr := spF + 0x28#64) (dq := .full)
          (bs1 := leBytes32 (optU32Tag pOut.previousCounter))
          (bs2 := leBytes32 prevValW) (by dsimp [leBytes32]; omega)).symm
        rw [show (leBytes32 (optU32Tag pOut.previousCounter)).length = 4 from rfl,
            show (spF + 0x28#64) + 4#64 = spF + 0x2c#64 by bv_omega] at h
        exact h
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow spF (smSubStackNeed m) ∗
          SignalProtocolErrorValOwn m.Block (spF + 0x98#64) .full (.copy 2 padSpe1) ∗
          m.Heap pa sa ∗
          ptsTo (spF + 0x28#64) .full
            (leBytes32 (optU32Tag pOut.previousCounter) ++ leBytes32 prevValW) ∗
          SmPkScratchOwn spF rkCap pk.bytes.toList ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToU64 (spF + 0x08#64) .full addrLenW ∗ ptsToUninit (spF + 0x10#64) 4 ∗
          ptsToU32 (spF + 0x14#64) .full cnt ∗
          ptsToU64 (spF + 0x18#64) .full ctLenW ∗ ptsToU64 (spF + 0x20#64) .full pqLenW ∗
          ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
          ptsToUninit (spF + 0x70#64) 40 ∗ ptsToUninit (spF + 0xc8#64) 120 ∗
          ptsToUninit (spF + 0x148#64) 8 ∗
          CleanupVecOwn m.Block (BitVec.ofNat 64 rkCap) rkPtrW ∗
          OptVecHeapOwn m.Block ctCapW ctPtrW pOut.ciphertext ∗
          OptVecHeapOwn m.Block pqCapW pqPtrW pOut.pqRatchet ∗
          OptVecHeapOwn m.Block addrCapW addrPtrW pOut.addresses ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ Rest by
          rw [h30_rs, hpk32]
          sep_rw [Entails.of_eq h28_join]
          sep_rw [h98_spe1]
          sep_rw [pack_pk_scratch spF rkCap p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
            p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
            s9 s10 s11 s12 s13 s14 s15 s22 s23 s31]
          dsimp [ptsToU64]; sep_frame) ?_
      have hpure_spe1 : spF + 0x98#64 = spF + 0x98#64 := rfl
      sym_call (drop_glue_spe_val_atom_ok m (spF + 0x98#64) (.copy 2 padSpe1) pa sa hpl hadrop hrt hm)
      have hcs_s1 : CalleeSavedPreserved _ _ := ‹_›
      refine reaches_with_regs fun r57c hr57c => ?_
      rw [h98_48]
      have hsimd57c : Simd9To15Eq rb0 r57c :=
        simd9To15_after_sym_call hsimd hcs_s1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hr57c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine Reaches.mono_pre ?_
        (sm_ct_check_at_57c m rb0 r57c spF sretPtr slicePtr rkPtrW ctCapW ctPtrW ctLenW
          pqCapW pqPtrW pqLenW addrCapW addrPtrW addrLenW dqSlice rkCap pa sa physOut slotsOut
          verByte cnt prevValW pk pOut bs Rest Post
          hpl hcodecs hadrop hratchet hrt hm hshrink hsp0 h432_le hspF_def hspF hsret
          hbs9 hbs32 hslice_bd hrk63 hp_bnd hcnt hprev_inv hct_len hpq_len haddr_len hpa hsa
          (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c])
          (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c]) (by rw [hr57c])
          (by rw [hr57c])
          hsimd57c herr_post hok_post)
      sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7g
