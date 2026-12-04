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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue

/-!
# `MessageKeyGenerator::generate_keys` Post-Extract Continuation (`Protocol.RatchetKeys3a`)

Shared post-`GenericHkdf::extract` continuation (`+0x68..+0x1a0`) for
`MessageKeyGenerator::generate_keys` (`P111`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append pers_dup
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (
  Salt hkdf hkdfExtract hkdfExpand whisperMessageKeys deriveMessageKeys
)
open CryptoGames.LibsignalSession (
  ShaCompress MessageKeyGenerator
)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_step simdCsEq_v8_15
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  mkgGenerateKeysAtom MessageKeyGeneratorOwn MessageKeysAt
  keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16
  slt_one_eq_true_iff leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  dealloc_no_refund_ok split_hmac144_9 pack_hmac144_dst
  ptsTo_bytes32_split16 leBytes128_readSlice32_0 leBytes128_readSlice32_16
  leBytes128_readSlice32_pair leBytes128_pair_len
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
)

theorem simdCsEq_trans_csp {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : Carbon.CalleeSavedPreserved r1' r2)
    (hv8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (hv9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (hv10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (hv11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (hv12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (hv13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (hv14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (hv15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  dsimp only [SimdCsEq] at h1 ⊢
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  rw [hv8] at d8; rw [hv9] at d9; rw [hv10] at d10; rw [hv11] at d11
  rw [hv12] at d12; rw [hv13] at d13; rw [hv14] at d14; rw [hv15] at d15
  exact ⟨d8.trans e8, d9.trans e9, d10.trans e10, d11.trans e11,
    d12.trans e12, d13.trans e13, d14.trans e14, d15.trans e15⟩

/-- `.seed g` specialization (`rfl`-identical to `Cli.SpqrSendExtDeps.messageKeyGenGenerateKeysCallSpec`). -/
@[expose] def messageKeyGenGenerateKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (salt.map List.Vector.toList) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F salt) ∗
      ptsToUninit mkgPtr 0x58 ∗
      ptsToUninit optKeyPtr 24 ∗
      heap physAfter slotsAfter

@[simp] theorem messageKeyGenGenerateKeysCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (pa sa sn : Nat) :
    (messageKeyGenGenerateKeysCallSpec F heap block mkgPtr optKeyPtr sretPtr mkg salt pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem messageKeyGenGenerateKeysCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (pa sa sn : Nat) :
    (messageKeyGenGenerateKeysCallSpec F heap block mkgPtr optKeyPtr sretPtr mkg salt pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem hkdfExtractRawBytes_eq_hkdfExtract (F : ShaCompress) (salt : Salt)
    (ikm : List (BitVec 8)) :
    hkdfExtractRawBytes F (salt.map List.Vector.toList) ikm = hkdfExtract F salt ikm :=
  rfl

private theorem whisperMessageKeys_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.bytes = whisperMessageKeys := by
  decide

private theorem intro_ro_whisperMessageKeys {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id).toNat + 18 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id)
          .discarded whisperMessageKeys) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  have hro : ctx ⊢ RODataAtomLoaded a pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 18 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← Carbon.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 18 := rfl; omega)]; exact Entails.rfl)
  have hbnd : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 18 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    Carbon.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperMessageKeys := by
    rw [← whisperMessageKeys_ro_bytes]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

private theorem hkdfExpand_length_80 (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 80).length = 80 := by
  unfold hkdfExpand
  have hfl : (CryptoGames.HKDF.hkdfBlocks F prk info 3).flatten.length = 96 := by
    simp [CryptoGames.HKDF.hkdfBlocks]
  rw [show (80 + 31) / 32 = 3 by decide, List.length_take, hfl]
  omega

private theorem split_bytes80 (bs : List (BitVec 8)) (h : bs.length = 80) :
    bs = bs.take 32 ++ (bs.drop 32).take 32 ++ (bs.drop 64).take 16 := by
  have h64 : (bs.drop 64).take 16 = bs.drop 64 := List.take_of_length_le (by simp [h])
  rw [h64, List.append_assoc]
  have hd : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    conv_lhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]
  rw [← hd, List.take_append_drop]

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

set_option maxHeartbeats 400000 in
/-- Shared continuation from `+0x68` (`0x26b024`, immediately after `GenericHkdf::extract` returns)
through `expand_multi_info`, `Hmac::drop` zeroize, `MessageKeys` store, and `seed`/`salt` drops. -/
theorem mkg_after_extract_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (rb0 rb1 : MachineRegs) (mkg : MessageKeyGenerator) (salt : Salt)
    (pad4 tail52 : List (BitVec 8)) (seedCap : Nat) (seedPtr : BitVec 64)
    (optW0 optW1 optW2 : BitVec 64)
    (saltDropOwn : SepProp)
    (physAvail slotsAvail minStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hexpand : ∀ hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen,
      AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
        (hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail) hkdfPtr infoCellPtr infoPtr okmPtr
          dqHkdf dqCell dqInfo prk info okmLen))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hmin : 496 + max 5120 m.freeStackNeed ≤ minStack)
    (hsp496 : 496 ≤ rb0.sp.toNat)
    (hsret84 : rb0.x8.toNat + 0x54 ≤ 2 ^ 64)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hsLe : mkg.seed.length ≤ seedCap) (hs63 : seedCap < 2 ^ 63) (hsNe : seedPtr ≠ 0#64)
    (hrb1_sp : rb1.sp = rb0.sp - 496#64)
    (hrb1_29 : rb1.x29 = (rb0.sp - 496#64) + 0x190#64)
    (hrb1_19 : rb1.x19 = rb0.x8)
    (hrb1_20 : rb1.x20 = optW0)
    (hrb1_21 : rb1.x21 = optW1)
    (hrb1_22 : rb1.x22 = BitVec.ofNat 64 seedCap)
    (hrb1_23 : rb1.x23 = seedPtr)
    (hrb1_24 : rb1.x24.truncate 32 = mkg.counter)
    (hrb1_27 : rb1.x27 = rb0.x27)
    (hs1 : SimdCsEq rb0 rb1)
    (hsalt_drop :
      (salt = none ∧ (optW0 = vecNoneNicheWord ∨ optW0 = 0#64) ∧ saltDropOwn = emp) ∨
      (∃ saltBs : List (BitVec 8), ∃ saltCap : Nat,
        ((saltBs = [] ∧ salt = none) ∨
          ∃ s32 : List.Vector (BitVec 8) 32, saltBs = s32.toList ∧ salt = some s32) ∧
        1 ≤ saltCap ∧ saltBs.length ≤ saltCap ∧ saltCap < 2 ^ 63 ∧ optW1 ≠ 0#64 ∧
        optW0 = BitVec.ofNat 64 saltCap ∧
        saltDropOwn = (ptsTo optW1 .full saltBs ∗
          ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length) ∗
          m.Block optW1 saltCap))) :
    let sp := rb0.sp - 496#64
    let prk := hkdfExtractRawBytes F (salt.map List.Vector.toList) mkg.seed
    Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id + 0x68#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp (minStack - 496) ∗
        ptsTo sp .full (leBytes128 0#128) ∗
        ptsTo (sp + 16#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp + 48#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsToUninit (sp + 80#64) 144 ∗
        ptsTo (sp + 0xe0#64) .full prk ∗
        HmacSha256Own F ((sp + 0xe0#64) + 32#64) prk [] ∗
        ptsTo (sp + 0x190#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp + 0x1a0#64) .full (leBytes64 rb0.x28) ∗
        ptsToUninit (sp + 0x1a8#64) 8 ∗
        ptsTo (sp + 0x1b0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (sp + 0x1c0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp + 0x1d0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp + 0x1e0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToUninit rb0.x8 0x54 ∗
        ptsToU32 rb0.x0 .full 1#32 ∗ ptsTo (rb0.x0 + 4#64) .full pad4 ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
        ptsToU64 (rb0.x0 + 16#64) .full seedPtr ∗
        ptsToU64 (rb0.x0 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
        ptsTo seedPtr .full mkg.seed ∗
        (if seedCap = 0 then emp
         else ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
           (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) ∗
        ptsToU32 (rb0.x0 + 0x20#64) .full mkg.counter ∗
        ptsTo (rb0.x0 + 0x24#64) .full tail52 ∗
        ptsToU64 rb0.x1 .full optW0 ∗
        ptsToU64 (rb0.x1 + 8#64) .full optW1 ∗
        ptsToU64 (rb0.x1 + 16#64) .full optW2 ∗
        saltDropOwn ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp minStack ∗
        (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block rb0.x0 rb0.x1 rb0.x8
          mkg salt physAvail slotsAvail minStack).post rb0 rb') := by
  intro sp prk
  have hrb1_eq : rb1 =
      { rb1 with
        sp := rb0.sp - 496#64, x29 := (rb0.sp - 496#64) + 0x190#64, x19 := rb0.x8,
        x20 := optW0, x21 := optW1, x22 := BitVec.ofNat 64 seedCap,
        x23 := seedPtr, x27 := rb0.x27 } := by
    cases rb1; dsimp only at hrb1_sp hrb1_29 hrb1_19 hrb1_20 hrb1_21 hrb1_22 hrb1_23 hrb1_27 ⊢
    rw [hrb1_sp, hrb1_29, hrb1_19, hrb1_20, hrb1_21, hrb1_22, hrb1_23, hrb1_27]
  rw [hrb1_eq]
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded
        whisperMessageKeys ⊢
      CodeAtomLoaded mkgGenerateKeysAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hcode2 :
      ctx ∗ ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded
        whisperMessageKeys ∗ ctx ⊢
      CodeAtomLoaded mkgGenerateKeysAtom pl :=
    Entails.trans (Carbon.sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hcode3 :
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded
        whisperMessageKeys ∗ ctx ⊢
      CodeAtomLoaded mkgGenerateKeysAtom pl :=
    Entails.trans (Carbon.sepConj_mono Entails.rfl hcode) (by sep_cancel)
  have vc0 := hpl.no_veneers mkgGenerateKeysAtom.id 0xc0
  have v130 := hpl.no_veneers mkgGenerateKeysAtom.id 0x130
  have v148 := hpl.no_veneers mkgGenerateKeysAtom.id 0x148
  have hsp_lt := rb0.sp.isLt
  have hprk32 : prk.length = 32 :=
    hkdfExtractRawBytes_length F (salt.map List.Vector.toList) mkg.seed
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, hb144, hpad63⟩
  have h100 : (sp + 0xe0#64) + 32#64 = sp + 0x100#64 := by bv_omega
  rw [h100] at hb144 ⊢
  have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad hpad63
  rw [split_hmac144_9 (sp + 0x100#64) (hmacSha256Bytes F prk [] bufPad) hhmac144 hb144,
      ptsTo_bytes32_split16 (sp + 0xe0#64) prk hprk32]
  refine Reaches.mono_pre (by sep_rw [intro_ro_whisperMessageKeys hrat]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfoBnd⟩
  dsimp only [sp]
  sym_steps
  repeat rw [leBytes128_readSlice32_pair]
  refine reaches_forget_ptsTo sp 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 16#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
  refine reaches_forget_ptsTo (sp + 48#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
  refine reaches_merge_uninit sp 16 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit sp 48 32 (by decide)
    (by rw [show sp + BitVec.ofNat 64 48 = sp + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (by sep_rw [pack_hmac144_dst F ((rb0.sp - 496#64) + 0x50#64) prk bufPad
          (by bv_omega) (by bv_omega) hhmac144 (by simpa using hpad63)]; exact Entails.rfl) ?_
  have hexp := hexpand ((rb0.sp - 496#64) + 0x50#64) ((rb0.sp - 496#64) + 0xe0#64)
    (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) (rb0.sp - 496#64)
    .full .full .discarded prk whisperMessageKeys 80
  rw [show ((rb0.sp - 496#64) + 0x190#64) - 0xb0#64 = (rb0.sp - 496#64) + 0xe0#64 by bv_omega,
      ← ptsToU64_pair_eq ((rb0.sp - 496#64) + 0xe0#64),
      show ((rb0.sp - 496#64) + 0xe0#64) + 8#64 = (rb0.sp - 496#64) + 0xe8#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 18#64) =
        BitVec.ofNat 64 whisperMessageKeys.length from rfl]
  have _hcap_exp : 5120 ≤ minStack - 496 := by have := Nat.le_max_left 5120 m.freeStackNeed; omega
  sym_call hexp
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  clear ‹Carbon.CalleeSavedPreserved _ _›
  have hdrop_ro :
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id)
        .discarded whisperMessageKeys ⊢ emp := by
    sep_perm
  refine Reaches.mono_pre (by sep_rw [hdrop_ro]; exact Entails.rfl) ?_
  dsimp only [HmacSha256At]
  sym_open_inv as ⟨bp2, _, _, hbp2⟩
  have hhmac2_144 : (hmacSha256Bytes F prk [] bp2).length = 144 :=
    hmacSha256Bytes_length F prk [] bp2 hbp2
  rw [show (rb0.sp - 496#64) + 0x50#64 = sp + 0x50#64 from rfl,
      show rb0.sp - 496#64 = sp from rfl,
      show (rb0.sp - 496#64) + 0xe0#64 = sp + 0xe0#64 from rfl,
      show (rb0.sp - 496#64) + 0xe8#64 = sp + 0xe8#64 from rfl,
      show (rb0.sp - 496#64 + 224#64) + 16#64 = sp + 0xf0#64 by dsimp [sp]; bv_omega,
      show (rb0.sp - 496#64 + 256#64) + 16#64 = sp + 0x110#64 by dsimp [sp]; bv_omega,
      show (rb0.sp - 496#64 + 256#64) + 48#64 = sp + 0x130#64 by dsimp [sp]; bv_omega,
      show (rb0.sp - 496#64 + 256#64) + 80#64 = sp + 0x150#64 by dsimp [sp]; bv_omega,
      show (rb0.sp - 496#64 + 256#64) + 96#64 = sp + 0x160#64 by dsimp [sp]; bv_omega,
      show (rb0.sp - 496#64 + 256#64) + 128#64 = sp + 0x180#64 by dsimp [sp]; bv_omega]
  refine reaches_forget_ptsTo (sp + 0x50#64) 144 (by sep_frame; exact Entails.rfl) hhmac2_144 ?_
  refine reaches_forget_ptsTo (sp + 0xe0#64) 8 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes64_length _) ?_
  refine reaches_forget_ptsTo (sp + 0xe8#64) 8 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes64_length _) ?_
  refine reaches_forget_ptsTo (sp + 0xf0#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x100#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x110#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
  refine reaches_forget_ptsTo (sp + 0x130#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
  refine reaches_forget_ptsTo (sp + 0x150#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_forget_ptsTo (sp + 0x160#64) 32 (by sep_frame; exact Entails.rfl) (leBytes128_pair_len _ _) ?_
  refine reaches_forget_ptsTo (sp + 0x180#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 144 8 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 144 = sp + 0xe0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 152 8 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 152 = sp + 0xe8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 160 16 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 160 = sp + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 176 16 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 176 = sp + 0x100#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 192 32 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 192 = sp + 0x110#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 224 32 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 224 = sp + 0x130#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 256 16 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 256 = sp + 0x150#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 272 32 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 272 = sp + 0x160#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x50#64) 304 16 (by decide) (by rw [show (sp + 0x50#64) + BitVec.ofNat 64 304 = sp + 0x180#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  set okm := hkdfExpand F prk whisperMessageKeys 80
  have hokm80 : okm.length = 80 := hkdfExpand_length_80 F prk whisperMessageKeys
  have hc32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm80]; omega
  have hm32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm80]; omega
  have hiv16 : ((okm.drop 64).take 16).length = 16 := by
    rw [List.length_take, List.length_drop, hokm80]; omega
  have hiv_chunks :
      (okm.drop 64).take 16 = leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0) := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := (okm.drop 64).take 16) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq hiv16)]
  rw [split_bytes80 okm hokm80, List.append_assoc,
      ptsTo_append (bs1 := okm.take 32) (by rw [hc32, List.length_append, hm32, hiv16]; decide), hc32,
      ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hm32, hiv16]; decide), hm32,
      show sp + BitVec.ofNat 64 32 = sp + 32#64 by bv_omega,
      show (sp + 32#64) + BitVec.ofNat 64 32 = sp + 64#64 by bv_omega,
      ← leBytes128_pair_of_len32 hc32, ← leBytes128_pair_of_len32 hm32]
  conv in ptsTo (sp + 64#64) .full _ => rw [hiv_chunks]
  dsimp only [sp]
  sym_steps
  repeat rw [leBytes128_readSlice32_0]
  repeat rw [leBytes128_readSlice32_16]
  repeat rw [BitVec.add_assoc]
  rw [hrb1_24]
  let PostFrame : SepProp :=
    ptsTo sp .full (leBytes128 (word128OfBytesLE (okm.take 32) 0) ++
      leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
    ptsTo (sp + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0) ++
      leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
    ptsTo (sp + 64#64) .full
      (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0)) ∗
    ptsTo (sp + 0x50#64) .full (leBytes128 0#128) ∗
    ptsTo (sp + 0x60#64) .full (leBytes128 0#128) ∗
    ptsTo (sp + 0x70#64) .full (leBytes128 0#128) ∗
    ptsTo (sp + 0x80#64) .full (leBytes128 0#128) ∗
    ptsToUninit (sp + 0x90#64) 80 ∗
    ptsTo (sp + 0xe0#64) .full
      (leBytes128 (word128OfBytesLE (okm.take 32) 0) ++
        leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
    ptsTo (sp + 0x100#64) .full
      (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0) ++
        leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
    ptsTo (sp + 0x120#64) .full
      (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0)) ∗
    ptsToUninit (sp + 0x130#64) 96 ∗
    ptsTo (sp + 0x190#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (sp + 0x1a0#64) .full (leBytes64 rb0.x28) ∗
    ptsToUninit (sp + 0x1a8#64) 8 ∗
    ptsTo (sp + 0x1b0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
    ptsTo (sp + 0x1c0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (sp + 0x1d0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (sp + 0x1e0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
    ptsTo rb0.x8 .full (leBytes128 (word128OfBytesLE (okm.take 32) 0) ++
      leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
    ptsTo (rb0.x8 + 0x20#64) .full
      (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0) ++
        leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
    ptsTo (rb0.x8 + 0x40#64) .full
      (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0)) ∗
    ptsToU32 (rb0.x8 + 0x50#64) .full mkg.counter ∗
    ptsToU32 rb0.x0 .full 1#32 ∗ ptsTo (rb0.x0 + 4#64) .full pad4 ∗
    ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
    ptsToU64 (rb0.x0 + 16#64) .full seedPtr ∗
    ptsToU64 (rb0.x0 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
    ptsToU32 (rb0.x0 + 0x20#64) .full mkg.counter ∗
    ptsTo (rb0.x0 + 0x24#64) .full tail52 ∗
    ptsToU64 rb0.x1 .full optW0 ∗
    ptsToU64 (rb0.x1 + 8#64) .full optW1 ∗
    ptsToU64 (rb0.x1 + 16#64) .full optW2 ∗
    m.Heap physAvail slotsAvail
  have hfinish_184 :
      ∀ (rbE : MachineRegs),
        rbE.sp = sp → rbE.x27 = rb0.x27 → SimdCsEq rb0 rbE →
        Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id + 0x184#64)
          (ctx ∗ regsOwn rbE ∗ StackBelow sp (minStack - 496) ∗ PostFrame)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp minStack ∗
            (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block rb0.x0 rb0.x1 rb0.x8
              mkg salt physAvail slotsAvail minStack).post rb0 rb') := by
    intro rbE hspE hx27E hsimdE
    have hrbE_eq : rbE = { rbE with sp := sp, x27 := rb0.x27 } := by
      cases rbE; dsimp only at hspE hx27E ⊢; rw [hspE, hx27E]
    rw [hrbE_eq]
    dsimp only [PostFrame, sp]
    sym_steps
    refine reaches_forget_ptsTo rb0.x0 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 4#64) 4 (by sep_frame; exact Entails.rfl) hp4 ?_
    refine reaches_forget_ptsTo (rb0.x0 + 8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 16#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 24#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 0x20#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 0x24#64) 52 (by sep_frame; exact Entails.rfl) ht52 ?_
    refine reaches_forget_ptsTo rb0.x1 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x1 + 8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x1 + 16#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit rb0.x0 4 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 16 8 (by decide)
      (by rw [show rb0.x0 + BitVec.ofNat 64 16 = rb0.x0 + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 8 (by decide)
      (by rw [show rb0.x0 + BitVec.ofNat 64 24 = rb0.x0 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 32 4 (by decide)
      (by rw [show rb0.x0 + BitVec.ofNat 64 32 = rb0.x0 + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 36 52 (by decide)
      (by rw [show rb0.x0 + BitVec.ofNat 64 36 = rb0.x0 + 0x24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x1 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x1 16 8 (by decide)
      (by rw [show rb0.x1 + BitVec.ofNat 64 16 = rb0.x1 + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    dsimp only [sp] at hspE ⊢
    sym_stack_free
    rw [leBytes128_pair_of_len32 hc32, leBytes128_pair_of_len32 hm32, ← hiv_chunks]
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimdE
    sym_ret
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩, emp_sepConj]
    dsimp only [MessageKeysAt, MessageKeyGenerator.generateKeys, deriveMessageKeys, hkdf]
    have hprk_eq : prk = hkdfExtract F salt mkg.seed :=
      hkdfExtractRawBytes_eq_hkdfExtract F salt mkg.seed
    rw [← hprk_eq, keyToBytes32_bytesToKey32_of_len32 hc32,
        keyToBytes32_bytesToKey32_of_len32 hm32,
        blockToBytesLE_bytesToBlock_of_len16 hiv16,
        pure_eq_emp hsret84, emp_sepConj]
    sep_frame
  have hdrop_salt_134 :
      ∀ (rbS : MachineRegs),
        rbS.sp = sp → rbS.x20 = optW0 → rbS.x21 = optW1 → rbS.x27 = rb0.x27 →
        SimdCsEq rb0 rbS →
        Reaches onExit (pl.atomAddr mkgGenerateKeysAtom.id + 0x134#64)
          (ctx ∗ regsOwn rbS ∗ StackBelow sp (minStack - 496) ∗ PostFrame ∗ saltDropOwn)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp minStack ∗
            (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block rb0.x0 rb0.x1 rb0.x8
              mkg salt physAvail slotsAvail minStack).post rb0 rb') := by
    intro rbS hspS hx20S hx21S hx27S hsimdS
    have hrbS_eq : rbS = { rbS with sp := sp, x20 := optW0, x21 := optW1, x27 := rb0.x27 } := by
      cases rbS; dsimp only at hspS hx20S hx21S hx27S ⊢; rw [hspS, hx20S, hx21S, hx27S]
    rw [hrbS_eq]
    dsimp only [PostFrame, sp] at hspS ⊢
    rcases hsalt_drop with ⟨_, hw0, hsd⟩ | ⟨saltBs, saltCap, _, hsc1, hscLen, hsc63, hw1Ne, hw0, hsd⟩
    · rcases hw0 with rfl | rfl <;>
      · subst hsd; simp only [Carbon.sepConj_emp]
        sym_step
        sym_branch hbr_opt
        sym_bind_regs rbE
        exact Reaches.mono_pre (by dsimp only [PostFrame]; sep_frame) (hfinish_184 rbE rfl rfl (simdCsEq_v8_15 hsimdS))
    · subst hw0 hsd
      sym_step
      sym_branch hbr_opt
      · exfalso; rw [slt_one_eq_true_iff hsc63] at hbr_opt; omega
      · sym_steps
        refine reaches_forget_ptsTo optW1 saltBs.length (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit optW1 saltBs.length (saltCap - saltBs.length) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show saltBs.length + (saltCap - saltBs.length) = saltCap by omega]
        have hdealloc_salt := dealloc_no_refund_ok m optW1 saltCap physAvail slotsAvail hpl hrt hm
        sym_call hdealloc_salt
        have hs4 := simdCsEq_trans_csp hsimdS ‹_›
        sym_step
        sym_bind_regs rbE
        exact Reaches.mono_pre (by dsimp only [PostFrame]; sep_frame) (hfinish_184 rbE rfl rfl (simdCsEq_v8_15 hs4))
  by_cases hsc0 : seedCap = 0
  · subst hsc0
    have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hpts_nil : ptsTo seedPtr .full mkg.seed = emp := by rw [hnil, Carbon.ptsTo_nil]
    rw [hpts_nil]; simp only [↓reduceIte, emp_sepConj]
    sym_branch hbr_sc
    sym_bind_regs rbS
    exact Reaches.mono_pre (by dsimp only [PostFrame]; sep_frame)
      (hdrop_salt_134 rbS rfl rfl rfl rfl (simdCsEq_v8_15 hs2))
  · simp only [hsc0, ↓reduceIte]
    sym_branch hbr_sc
    · exfalso
      rw [beq_iff_eq] at hbr_sc
      have ht := congrArg BitVec.toNat hbr_sc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact hsc0 ht
    · sym_steps
      refine reaches_forget_ptsTo seedPtr mkg.seed.length (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_merge_uninit seedPtr mkg.seed.length (seedCap - mkg.seed.length)
        (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show mkg.seed.length + (seedCap - mkg.seed.length) = seedCap by omega]
      have hdealloc_seed := dealloc_no_refund_ok m seedPtr seedCap physAvail slotsAvail hpl hrt hm
      sym_call hdealloc_seed
      have hs4 := simdCsEq_trans_csp hs2 ‹_›
      sym_bind_regs rbS
      exact Reaches.mono_pre (by dsimp only [PostFrame]; sep_frame)
        (hdrop_salt_134 rbS rfl rfl rfl rfl hs4)

end LibsignalBinary.Proofs.Protocol.RatchetKeys3a
