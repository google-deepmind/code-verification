/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import

/-!
# Hardware ARMv8 AES-256-CBC Encryption Loop & Epilogue (`LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops`)

Helper lemmas, stack-frame partitioning, full-block CBC encryption loop (`+0x0148..+0x0184`),
and tail-block + `Drop` + epilogue (`+0x01d4..+0x0454`) for `aes256CbcEncryptAtom`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow
  ptsTo ptsToUninit ptsToU8 ptsToU64 ptsToU128
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro bupd_mono bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE bytesToBlock padLen)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (aesCbcEncrypt)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (
  armv8Encrypt15Atom armv8_encrypt15_aes256Enc_inplace_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom dropDecryptorAes256Atom
  leBytes128_eq_u128ToBytesLE u128ToBytesLE_bytesToU128LE
  roundKeys15At_eq_ptsTo
  dropDecryptorHwUninitSpec_frameX16 dropDecryptorHwUninitSpec_frameX30
  drop_decryptor_aes256_uninit_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (Armv8ExpandKeyCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptAtom AesCbcPlacement AesCbcHwCtx
  bytesToKey_eq_bytesToKey32 u128ToBytesLE_eq_blockToBytesLE bytesToU128LE_eq_bytesToBlock
  cbcEncBlocks cbcChain ptFullBlocks
  ptFullBlocks_take_all cbcEncBlocks_take_succ_flatMap cbcChain_take_succ
  length_cbcEncBlocks_flatMap
  pkcs7TailBytes aesCbcEncrypt_split_tail AesCbcEncResultOwn
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  u128ToBytesLE armv8ExpandKey roundKeys15At roundKeys15Bytes
)

/-- Named in-place `encrypt::<15>` `AbiSpec` so `sym_call` finds `FrameX16` / `FrameX30`. -/
@[expose] def aesEnc15InPlaceSpec (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ekPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = blkPtr⌝ ∗
    (roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗ ptsToU128 blkPtr .full blk)
  post := fun _ _ =>
    roundKeys15At ekPtr dqEk (armv8ExpandKey keyBytes) ∗
    ptsToU128 blkPtr .full (aes256Enc (bytesToKey32 keyBytes) blk)

theorem aesEnc15InPlaceSpec_frameX16 (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) :
    (aesEnc15InPlaceSpec ekPtr blkPtr dqEk keyBytes blk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem aesEnc15InPlaceSpec_frameX30 (ekPtr blkPtr : BitVec 64) (dqEk : Dfrac)
    (keyBytes : List (BitVec 8)) (blk : BitVec 128) :
    (aesEnc15InPlaceSpec ekPtr blkPtr dqEk keyBytes blk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp]
  dropDecryptorHwUninitSpec_frameX16 dropDecryptorHwUninitSpec_frameX30
  aesEnc15InPlaceSpec_frameX16 aesEnc15InPlaceSpec_frameX30

/-! ## 1. Context Extraction & Pure BitVec Helpers -/

theorem ctx_enc_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded aes256CbcEncryptAtom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem ctx_enc15_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded armv8Encrypt15Atom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem ctx_inv_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded armv8InvExpandedKeysAtom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem ctx_drop_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded dropDecryptorAes256Atom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem ctx_expand_ctx {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ Armv8ExpandKeyCtx pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left h

theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ B ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A Rest : SepProp} {rbCur : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (A ∗ regsOwn rbNext ∗ Rest) post) :
    Reaches onExit pc (A ∗ regsOwn rbCur ∗ Rest) post :=
  h rbCur rfl

theorem reaches_apply_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (hu : A ⊢ |==> B)
    (hframe : P ⊢ A ∗ R)
    (hcont : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left R hu) (bupd_frame_r B R)) hcont)

macro "prove_cs_preserved" : tactic => `(tactic|
  (repeat cases ‹Carbon.CalleeSavedPreserved _ _›
   try dsimp only at *
   refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))

theorem and_align16_eq {n : Nat} (hlt : (n / 16 + 1) * 16 < 2 ^ 63) :
    BitVec.ofNat 64 n &&& 0x7ffffffffffffff0#64 = BitVec.ofNat 64 (16 * (n / 16)) := by
  have _ : n < 2 ^ 63 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat 64 n, BitVec.getLsbD_ofNat 64 (16 * (n / 16))]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hi4 : i < 4
  · have hm : (0x7ffffffffffffff0#64 : BitVec 64).getLsbD i = false := by
      interval_cases i <;> decide
    have hr : (16 * (n / 16)).testBit i = false := by
      rw [show 16 * (n / 16) = (n / 16) * 2 ^ 4 by omega, Nat.mul_comm,
          Nat.testBit_two_pow_mul]; simp [show ¬ (4 ≤ i) by omega]
    rw [hm, hr, Bool.and_false]
  · by_cases hi63 : i < 63
    · have hm : (0x7ffffffffffffff0#64 : BitVec 64).getLsbD i = true := by
        interval_cases i <;> decide
      have hr : (16 * (n / 16)).testBit i = n.testBit i := by
        rw [show 16 * (n / 16) = 2 ^ 4 * (n / 16) by omega, Nat.testBit_two_pow_mul]
        simp only [show 4 ≤ i by omega, decide_true, Bool.true_and]
        rw [show n / 16 = n >>> 4 by omega, Nat.testBit_shiftRight,
            Nat.add_sub_cancel' (by omega)]
      rw [hm, hr, Bool.and_true]
    · have hi_eq : i = 63 := by omega
      subst hi_eq
      have hm : (0x7ffffffffffffff0#64 : BitVec 64).getLsbD 63 = false := by decide
      have hr : (16 * (n / 16)).testBit 63 = false :=
        Nat.testBit_lt_two_pow (by omega)
      rw [hm, hr, Bool.and_false]

theorem and_mod16_eq (n : Nat) :
    BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (n % 2 ^ 64) &&& (2 ^ 4 - 1) = (n % 16) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; omega

theorem lsr4_eq {n : Nat} (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem adds_outLen_eq (n : Nat) :
    BitVec.ofNat 64 (16 * (n / 16)) + 16#64 = BitVec.ofNat 64 ((n / 16 + 1) * 16) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  congr 1; omega

theorem adds_outLen_msb_false {n : Nat} (hlt : (n / 16 + 1) * 16 < 2 ^ 63) :
    (BitVec.ofNat 64 ((n / 16 + 1) * 16)).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem bfxil4_aligned16_eq {base : BitVec 64} {n : Nat} (halign : base.toNat % 16 = 0) :
    evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 = base + BitVec.ofNat 64 (n % 16) := by
  dsimp only [evalBitfield]
  change (base &&& ~~~15#64) ||| ((BitVec.ofNat 64 n >>> 0) &&& 15#64) =
    base + BitVec.ofNat 64 (n % 16)
  have hbase_low : base &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change base.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; exact halign
  have hbase_mask : base &&& ~~~15#64 = base := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hz := congrArg (·.getLsbD i) hbase_low
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    simp only [hi]
    cases hb : base.getLsbD i <;> cases hm : (15#64 : BitVec 64).getLsbD i <;> simp_all
  have hdisj : base &&& BitVec.ofNat 64 (n % 16) = 0#64 := by
    rw [← and_mod16_eq, ← BitVec.and_assoc, BitVec.and_comm base, BitVec.and_assoc,
        hbase_low, BitVec.and_zero]
  rw [BitVec.ushiftRight_zero, and_mod16_eq, hbase_mask,
      ← BitVec.add_eq_or_of_and_eq_zero base (BitVec.ofNat 64 (n % 16)) hdisj]

theorem sub16_mod16_eq (n : Nat) :
    16#64 - BitVec.ofNat 64 (n % 16) = BitVec.ofNat 64 (padLen n) := by
  unfold padLen; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem truncate8_padLen_eq (n : Nat) :
    (BitVec.ofNat 64 (padLen n)).truncate 8 = BitVec.ofNat 8 (padLen n) := by
  unfold padLen; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem sp_frame_no_wrap {sp0 : BitVec 64} (h : 4336 ≤ sp0.toNat) :
    (sp0 - 4336#64).toNat + 4336 ≤ 2 ^ 64 := by
  have := sp0.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  change sp0.toNat - 4336 + 4336 ≤ 2 ^ 64; omega

theorem sp_prologue_sub_eq (sp0 : BitVec 64) :
    ((sp0 - 96#64) - 4096#64) - 144#64 = sp0 - 4336#64 := by
  rw [BitVec.sub_sub, BitVec.sub_sub]; rfl

theorem sp_epilogue_add_eq (sp0 : BitVec 64) :
    (sp0 - 4336#64) + 4240#64 = sp0 - 96#64 := by
  rw [show (4336#64 : BitVec 64) = 96#64 + 4240#64 from rfl,
      ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem sp_epilogue_pop96_eq (sp0 : BitVec 64) :
    (sp0 - 96#64) + 96#64 = sp0 :=
  BitVec.sub_add_cancel sp0 96#64

/-! ## 2. Stack Frame Splitting & Uninit Conversion Lemmas -/

theorem split_workspace_4240 (fp : BitVec 64) :
    ptsToUninit fp 4240 =
      (ptsToUninit fp 16 ∗
       ptsToUninit (fp + 16#64) 976 ∗
       ptsToUninit (fp + 992#64) 480 ∗
       ptsToUninit (fp + 1472#64) 480 ∗
       ptsToUninit (fp + 1952#64) 240 ∗
       ptsToUninit (fp + 2192#64) 960 ∗
       ptsToUninit (fp + 3152#64) 16 ∗
       ptsToUninit (fp + 3168#64) 240 ∗
       ptsToUninit (fp + 3408#64) 240 ∗
       ptsToUninit (fp + 3648#64) 480 ∗
       ptsToUninit (fp + 4128#64) 16 ∗
       ptsToUninit (fp + 4144#64) 96) := by
  rw [show (4240 : Nat) = 16 + (976 + (480 + (480 + (240 + (960 + (16 + (240 + (240 + (480 + (16 + 96)))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

theorem split_prologue_4336 (sp0 : BitVec 64) :
    ptsToUninit (sp0 - 4336#64) 4336 =
      (ptsToUninit (sp0 - 4336#64) 144 ∗
       ptsToUninit ((sp0 - 96#64) - 4096#64) 8 ∗
       ptsToUninit ((sp0 - 4336#64) + 152#64) 4088 ∗
       ptsToUninit (sp0 - 96#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 16#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 32#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 48#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 64#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 80#64) 16) := by
  have h144 : (sp0 - 4336#64) + 144#64 = (sp0 - 96#64) - 4096#64 := by
    rw [show (4336#64 : BitVec 64) = (96#64 + 4096#64) + 144#64 from rfl,
        ← BitVec.sub_sub, BitVec.sub_add_cancel, BitVec.sub_sub]
  have h96 : (sp0 - 4336#64) + 4240#64 = sp0 - 96#64 := sp_epilogue_add_eq sp0
  have hs1 : ptsToUninit (sp0 - 4336#64) 4336 =
      (ptsToUninit (sp0 - 4336#64) 4240 ∗ ptsToUninit (sp0 - 96#64) 96) := by
    change ptsToUninit (sp0 - 4336#64) (4240 + 96) = _
    rw [ptsToUninit_add (by decide), h96]
  have hs2 : ptsToUninit (sp0 - 4336#64) 4240 =
      (ptsToUninit (sp0 - 4336#64) 144 ∗
       ptsToUninit ((sp0 - 96#64) - 4096#64) 8 ∗
       ptsToUninit ((sp0 - 4336#64) + 152#64) 4088) := by
    change ptsToUninit (sp0 - 4336#64) (144 + (8 + 4088)) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), BitVec.add_assoc, h144]; rfl
  have hs3 : ptsToUninit (sp0 - 96#64) 96 =
      (ptsToUninit (sp0 - 96#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 16#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 32#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 48#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 64#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 80#64) 16) := by
    change ptsToUninit (sp0 - 96#64) (16 + (16 + (16 + (16 + (16 + 16))))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hs1, hs2, hs3]; simp only [Carbon.sepConj_assoc]

theorem forget_prologue_str (sp0 : BitVec 64) :
    (ptsToUninit (sp0 - 4336#64) 144 ∗
     ptsTo ((sp0 - 96#64) - 4096#64) .full (Arm64.leBytes64 0#64) ∗
     ptsToUninit ((sp0 - 4336#64) + 152#64) 4088) ⊢
      |==> ptsToUninit (sp0 - 4336#64) 4240 := by
  have h144 : (sp0 - 4336#64) + 144#64 = (sp0 - 96#64) - 4096#64 := by
    rw [show (4336#64 : BitVec 64) = (96#64 + 4096#64) + 144#64 from rfl,
        ← BitVec.sub_sub, BitVec.sub_add_cancel, BitVec.sub_sub]
  rw [← h144]
  have h8 : ptsTo ((sp0 - 4336#64) + 144#64) .full (Arm64.leBytes64 0#64) ⊢
      |==> ptsToUninit ((sp0 - 4336#64) + 144#64) 8 :=
    ptsTo_uninit_of_full ((sp0 - 4336#64) + 144#64) (Arm64.leBytes64 0#64)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h8)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine bupd_mono (Entails.of_eq ?_)
  have hmerge1 : (ptsToUninit ((sp0 - 4336#64) + 144#64) 8 ∗
      ptsToUninit ((sp0 - 4336#64) + 152#64) 4088) =
      ptsToUninit ((sp0 - 4336#64) + 144#64) 4096 := by
    rw [show (4096 : Nat) = 8 + 4088 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  rw [hmerge1, show (4240 : Nat) = 144 + 4096 from rfl, ptsToUninit_add (by decide)]

/-! ## 3. Hardware Full-Block CBC Loop (`+0x0148..+0x0184 -> +0x01d4`) -/

theorem pt_split_loop_step {pt : List (BitVec 8)} {ptPtr : BitVec 64} {dqPt : Dfrac}
    {i : Nat} (hi : i < pt.length / 16) (hbnd : ptPtr.toNat + pt.length < 2 ^ 64) :
    ptsTo (ptPtr + BitVec.ofNat 64 (16 * i)) dqPt (pt.drop (16 * i)) =
      (ptsToU128 (ptPtr + BitVec.ofNat 64 (16 * i)) dqPt
         (bytesToBlock ((pt.drop (16 * i)).take 16)) ∗
       ptsTo (ptPtr + BitVec.ofNat 64 (16 * (i + 1))) dqPt (pt.drop (16 * (i + 1)))) := by
  have _ := hbnd
  have hdiv : 16 * (pt.length / 16) ≤ pt.length := Nat.mul_div_le pt.length 16
  have hi16 : 16 * (i + 1) ≤ 16 * (pt.length / 16) := Nat.mul_le_mul_left 16 hi
  conv_lhs => rw [← List.take_append_drop 16 (pt.drop (16 * i))]
  have htake_len : ((pt.drop (16 * i)).take 16).length = 16 := by
    rw [List.length_take, List.length_drop]; omega
  rw [ptsTo_append (by simp only [List.length_take, List.length_drop]; omega), htake_len,
      List.drop_drop, show 16 * i + 16 = 16 * (i + 1) by omega]
  have ha : (ptPtr + BitVec.ofNat 64 (16 * i)) + BitVec.ofNat 64 16 =
      ptPtr + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * i + 16 = 16 * (i + 1) by omega]
  rw [ha]
  dsimp only [ptsToU128]
  rw [leBytes128_eq_u128ToBytesLE, ← bytesToU128LE_eq_bytesToBlock htake_len,
      u128ToBytesLE_bytesToU128LE htake_len]

theorem pt_rejoin_loop {pt : List (BitVec 8)} {ptPtr : BitVec 64} {dqPt : Dfrac}
    {k : Nat} (hk : k ≤ pt.length / 16) (hbnd : ptPtr.toNat + pt.length < 2 ^ 64) :
    (ptsTo ptPtr dqPt (pt.take (16 * k)) ∗
     ptsTo (ptPtr + BitVec.ofNat 64 (16 * k)) dqPt (pt.drop (16 * k))) =
    ptsTo ptPtr dqPt pt := by
  have _ := hbnd
  have hdiv : 16 * (pt.length / 16) ≤ pt.length := Nat.mul_div_le pt.length 16
  have hk16 : 16 * k ≤ 16 * (pt.length / 16) := Nat.mul_le_mul_left 16 hk
  conv_rhs => rw [← List.take_append_drop (16 * k) pt]
  rw [ptsTo_append (by rw [List.length_take, List.length_drop]; omega),
      List.length_take, Nat.min_eq_left (by omega)]

set_option maxHeartbeats 400000 in
theorem enc_hw_cbc_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    {fp ptPtr outPtr sretPtr : BitVec 64} {dqPt dqSt : Dfrac}
    {pt keyBytes : List (BitVec 8)} (hkey : keyBytes.length = 32)
    {ivBlk : BitVec 128}
    (hptBnd : ptPtr.toNat + pt.length < 2 ^ 64)
    (houtBnd : outPtr.toNat + (pt.length / 16 + 1) * 16 ≤ 2 ^ 64)
    (hfpBnd : fp.toNat + 4336 ≤ 2 ^ 64)
    (hsp_align : fp.toNat % 16 = 0)
    {capRem : Nat} {rb0 : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp} :
    ∀ (rem : Nat) (_hle : rem ≤ pt.length / 16) (scratch : BitVec 128) (rbL : MachineRegs),
      rbL.sp = fp →
      rbL.x19 = sretPtr →
      rbL.x20 = ptPtr + BitVec.ofNat 64 (16 * (pt.length / 16 - rem)) →
      rbL.x21 = BitVec.ofNat 64 ((pt.length / 16 + 1) * 16) →
      rbL.x22 = outPtr →
      rbL.x23 = outPtr + BitVec.ofNat 64 (16 * (pt.length / 16)) →
      rbL.x24 = outPtr + BitVec.ofNat 64 (16 * (pt.length / 16 - rem)) →
      rbL.x25 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym) →
      rbL.x26 = fp + 3168#64 →
      rbL.x27 = BitVec.ofNat 64 rem →
      Carbon.CalleeSavedPreserved rb0
        { rbL with
          sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28 } →
      (∀ (scratchFinal : BitVec 128) (rbEnd : MachineRegs),
        rbEnd.sp = fp →
        rbEnd.x19 = sretPtr →
        rbEnd.x21 = BitVec.ofNat 64 ((pt.length / 16 + 1) * 16) →
        rbEnd.x22 = outPtr →
        rbEnd.x23 = outPtr + BitVec.ofNat 64 (16 * (pt.length / 16)) →
        rbEnd.x25 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym) →
        rbEnd.x26 = fp + 3168#64 →
        Carbon.CalleeSavedPreserved rb0
          { rbEnd with
            sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
            x27 := rb0.x27, x28 := rb0.x28 } →
        Reaches onExit (pl.atomAddr aes256CbcEncryptAtom.id + 0x1d4#64)
          (CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx ∗ regsOwn rbEnd ∗
            StackBelow fp capRem ∗
            roundKeys15At (fp + 3168#64) .full (armv8ExpandKey keyBytes) ∗
            ptsToU128 (fp + 1952#64) .full scratchFinal ∗
            ptsToU128 (fp + 4128#64) .full
              (cbcChain (aes256Enc (bytesToKey32 keyBytes)) ivBlk (ptFullBlocks pt)) ∗
            ptsTo ptPtr dqPt pt ∗
            ptsTo outPtr .full
              ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) ivBlk
                (ptFullBlocks pt)).flatMap blockToBytesLE) ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (pt.length / 16))) 16 ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
            Rest) post) →
      Reaches onExit
        (pl.atomAddr aes256CbcEncryptAtom.id + (if rem = 0 then 0x1d4#64 else 0x148#64))
        (CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx ∗ regsOwn rbL ∗
          StackBelow fp capRem ∗
          roundKeys15At (fp + 3168#64) .full (armv8ExpandKey keyBytes) ∗
          ptsToU128 (fp + 1952#64) .full scratch ∗
          ptsToU128 (fp + 4128#64) .full
            (cbcChain (aes256Enc (bytesToKey32 keyBytes)) ivBlk
              ((ptFullBlocks pt).take (pt.length / 16 - rem))) ∗
          ptsTo ptPtr dqPt (pt.take (16 * (pt.length / 16 - rem))) ∗
          ptsTo (ptPtr + BitVec.ofNat 64 (16 * (pt.length / 16 - rem))) dqPt
            (pt.drop (16 * (pt.length / 16 - rem))) ∗
          ptsTo outPtr .full
            ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) ivBlk
              ((ptFullBlocks pt).take (pt.length / 16 - rem))).flatMap blockToBytesLE) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (pt.length / 16 - rem)))
            (16 * (rem + 1)) ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
          Rest) post := by
  have _ := houtBnd
  have _ := hfpBnd
  intro rem
  have hcode_enc := ctx_enc_code hc
  have hven16c := hpl.ven_enc_16c
  induction rem with
  | zero =>
    intro _hle scratch rbL hsp hx19 _hx20 hx21 hx22 hx23 _hx24 hx25 hx26 _hx27 hcs hcont
    simp only [Nat.sub_zero, ↓reduceIte, Nat.zero_add, Nat.mul_one]
    rw [ptFullBlocks_take_all]
    sep_rw [Entails.of_eq (pt_rejoin_loop (Nat.le_refl _) hptBnd)]
    refine Reaches.mono_pre ?_ (hcont scratch rbL hsp hx19 hx21 hx22 hx23 hx25 hx26 hcs)
    sep_perm
  | succ rem ih =>
    intro hle scratch rbL hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hcs hcont
    let i := pt.length / 16 - (rem + 1)
    have hi_def : pt.length / 16 - (rem + 1) = i := rfl
    have hi_lt : i < pt.length / 16 := by omega
    have hdiv_pt : 16 * (pt.length / 16) ≤ pt.length := Nat.mul_div_le pt.length 16
    have hrem_lt64 : rem + 1 < 2 ^ 64 := by omega
    have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
    simp only [hne0, ↓reduceIte, hi_def] at hx20 hx24 ⊢
    have hrbL : rbL =
        { rbL with
          sp := fp, x19 := sretPtr,
          x20 := ptPtr + BitVec.ofNat 64 (16 * i),
          x21 := BitVec.ofNat 64 ((pt.length / 16 + 1) * 16),
          x22 := outPtr,
          x23 := outPtr + BitVec.ofNat 64 (16 * (pt.length / 16)),
          x24 := outPtr + BitVec.ofNat 64 (16 * i),
          x25 := Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym),
          x26 := fp + 3168#64,
          x27 := BitVec.ofNat 64 (rem + 1) } := by
      cases rbL; dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 ⊢
      subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27; rfl
    rw [hrbL]; clear hrbL
    sep_rw [Entails.of_eq (pt_split_loop_step hi_lt hptBnd)]
    rw [show 16 * (rem + 1 + 1) = 16 + 16 * (rem + 1) by omega,
        ptsToUninit_add (by omega : 16 + 16 * (rem + 1) ≤ 2 ^ 64)]
    have hout_next : (outPtr + BitVec.ofNat 64 (16 * i)) + 16#64 =
        outPtr + BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * i + 16 = 16 * (i + 1) by omega]
    have hi_add16 : 16 * i + 16 = 16 * (i + 1) := by omega
    rw [hout_next]
    let blk_i := bytesToBlock ((pt.drop (16 * i)).take 16)
    let prev_i := cbcChain (aes256Enc (bytesToKey32 keyBytes)) ivBlk ((ptFullBlocks pt).take i)
    have henc : AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) ctx
        (aesEnc15InPlaceSpec (fp + 3168#64) (fp + 1952#64) .full keyBytes (blk_i ^^^ prev_i)) :=
      AbiCallOk.mono_ctx (ctx_enc15_code hc)
        (armv8_encrypt15_aes256Enc_inplace_ok onExit pl (fp + 3168#64) (fp + 1952#64) .full
          keyBytes hkey (blk_i ^^^ prev_i))
    sym_steps
    sym_call henc
    sym_steps
    have hrem_sub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]; omega
    have hc_step : cbcChain (aes256Enc (bytesToKey32 keyBytes)) ivBlk
        ((ptFullBlocks pt).take (i + 1)) =
        aes256Enc (bytesToKey32 keyBytes) (blk_i ^^^ prev_i) :=
      cbcChain_take_succ _ ivBlk pt hi_lt
    have hi16_le : 16 * (i + 1) ≤ 16 * (pt.length / 16) := Nat.mul_le_mul_left 16 hi_lt
    have hout_merge :
        (ptsTo outPtr .full
           ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) ivBlk
             ((ptFullBlocks pt).take i)).flatMap blockToBytesLE) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (16 * i)) .full
           (Arm64.leBytes128 (aes256Enc (bytesToKey32 keyBytes) (blk_i ^^^ prev_i)))) =
        ptsTo outPtr .full
          ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) ivBlk
            ((ptFullBlocks pt).take (i + 1))).flatMap blockToBytesLE) := by
      rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
          cbcEncBlocks_take_succ_flatMap _ ivBlk pt hi_lt,
          ptsTo_append (by
            rw [length_cbcEncBlocks_flatMap, List.length_take,
                CbcDefs.length_ptFullBlocks, CbcDefs.length_blockToBytesLE]; omega),
          length_cbcEncBlocks_flatMap, List.length_take, CbcDefs.length_ptFullBlocks,
          Nat.min_eq_left (by omega)]
    have hpt_merge :
        (ptsTo ptPtr dqPt (pt.take (16 * i)) ∗
         ptsToU128 (ptPtr + BitVec.ofNat 64 (16 * i)) dqPt blk_i) =
        ptsTo ptPtr dqPt (pt.take (16 * (i + 1))) := by
      have htake_step : pt.take (16 * (i + 1)) =
          pt.take (16 * i) ++ (pt.drop (16 * i)).take 16 := by
        rw [show 16 * (i + 1) = 16 * i + 16 by omega, List.take_add]
      have htake_len : ((pt.drop (16 * i)).take 16).length = 16 := by
        rw [List.length_take, List.length_drop]; omega
      rw [htake_step, ptsTo_append (by rw [List.length_take, htake_len]; omega),
          List.length_take, Nat.min_eq_left (by omega)]
      dsimp only [ptsToU128, blk_i]
      rw [leBytes128_eq_u128ToBytesLE, ← bytesToU128LE_eq_bytesToBlock htake_len,
          u128ToBytesLE_bytesToU128LE htake_len]
    have hi_succ : pt.length / 16 - rem = i + 1 := by omega
    sym_branch hbne
    · -- `rem ≠ 0`: loop back to `+0x0148`
      have hrem_ne : rem ≠ 0 := by
        intro hr0; subst hr0; simp at hbne
      refine bind_regs2 fun rbNext hrb => ?_
      have hih := ih (by omega) (aes256Enc (bytesToKey32 keyBytes) (blk_i ^^^ prev_i)) rbNext
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb]; dsimp only; rw [hi_add16, hi_succ])
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb])
        (by rw [hrb]; dsimp only; rw [hi_add16, hi_succ])
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb, hrem_sub])
        (by rw [hrb]; clear hrb; prove_cs_preserved) hcont
      simp only [hrem_ne, ↓reduceIte, hi_succ] at hih
      refine Reaches.mono_pre ?_ hih
      rw [← hout_merge, ← hpt_merge, ← hc_step]
      dsimp only [ptsToU128, blk_i]; sep_perm
    · -- `rem = 0`: fall through `+0x0184: b +0x01d4`
      have hr0 : rem = 0 := by
        rw [bne_eq_false_iff_eq] at hbne
        have := congrArg BitVec.toNat hbne
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt64] at this
        change rem + 1 = 1 at this; omega
      subst hr0
      sym_steps
      refine bind_regs2 fun rbNext hrb => ?_
      have hih := ih (by omega) (aes256Enc (bytesToKey32 keyBytes) (blk_i ^^^ prev_i)) rbNext
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb]; dsimp only; rw [hi_add16, hi_succ])
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb])
        (by rw [hrb]; dsimp only; rw [hi_add16, hi_succ])
        (by rw [hrb]) (by rw [hrb]) (by rw [hrb, hrem_sub])
        (by rw [hrb]; clear hrb; prove_cs_preserved) hcont
      rw [hi_succ] at hih
      refine Reaches.mono_pre ?_ hih
      rw [← hout_merge, ← hpt_merge, ← hc_step]
      dsimp only [ptsToU128, blk_i]; sep_perm

/-! ## 4. Hardware Tail Block + Drop + Epilogue (`+0x01d4..+0x0454`) -/

private theorem forget_workspace_4240 (fp : BitVec 64)
    (b0 : BitVec 128) (bs16 : List (BitVec 8)) (h16 : bs16.length = 976)
    (bs992 : List (BitVec 8)) (h992 : bs992.length = 960)
    (b1952 : BitVec 128)
    (bs2192 : List (BitVec 8)) (h2192 : bs2192.length = 976) :
    (ptsToU128 fp .full b0 ∗
     ptsTo (fp + 16#64) .full bs16 ∗
     ptsTo (fp + 992#64) .full bs992 ∗
     ptsToU128 (fp + 1952#64) .full b1952 ∗
     ptsToUninit (fp + 1968#64) 224 ∗
     ptsTo (fp + 2192#64) .full bs2192 ∗
     ptsToUninit (fp + 3168#64) 976 ∗
     ptsToUninit (fp + 4144#64) 96) ⊢
    |==> ptsToUninit fp 4240 := by
  have u0 : ptsToU128 fp .full b0 ⊢ |==> ptsToUninit fp 16 :=
    ptsTo_uninit_of_full fp (Arm64.leBytes128 b0)
  have u16 : ptsTo (fp + 16#64) .full bs16 ⊢ |==> ptsToUninit (fp + 16#64) 976 := by
    have h := ptsTo_uninit_of_full (fp + 16#64) bs16; rwa [h16] at h
  have u992 : ptsTo (fp + 992#64) .full bs992 ⊢ |==> ptsToUninit (fp + 992#64) 960 := by
    have h := ptsTo_uninit_of_full (fp + 992#64) bs992; rwa [h992] at h
  have u1952 : ptsToU128 (fp + 1952#64) .full b1952 ⊢ |==> ptsToUninit (fp + 1952#64) 16 :=
    ptsTo_uninit_of_full (fp + 1952#64) (Arm64.leBytes128 b1952)
  have u2192 : ptsTo (fp + 2192#64) .full bs2192 ⊢ |==> ptsToUninit (fp + 2192#64) 976 := by
    have h := ptsTo_uninit_of_full (fp + 2192#64) bs2192; rwa [h2192] at h
  have m2 : ∀ {P Q P' Q' : SepProp}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
    fun h1 h2 => Entails.trans (sepConj_mono h1 h2) (Carbon.bupd_sepConj _ _)
  have hperm :
      (ptsToU128 fp .full b0 ∗
       ptsTo (fp + 16#64) .full bs16 ∗
       ptsTo (fp + 992#64) .full bs992 ∗
       ptsToU128 (fp + 1952#64) .full b1952 ∗
       ptsToUninit (fp + 1968#64) 224 ∗
       ptsTo (fp + 2192#64) .full bs2192 ∗
       ptsToUninit (fp + 3168#64) 976 ∗
       ptsToUninit (fp + 4144#64) 96) =
      ((ptsToU128 fp .full b0 ∗
        (ptsTo (fp + 16#64) .full bs16 ∗
         (ptsTo (fp + 992#64) .full bs992 ∗
          (ptsToU128 (fp + 1952#64) .full b1952 ∗
           ptsTo (fp + 2192#64) .full bs2192)))) ∗
       (ptsToUninit (fp + 1968#64) 224 ∗
        ptsToUninit (fp + 3168#64) 976 ∗
        ptsToUninit (fp + 4144#64) 96)) := by sep_perm
  rw [hperm]
  have hall := m2 u0 (m2 u16 (m2 u992 (m2 u1952 u2192)))
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hall) (bupd_frame_r _ _)) (bupd_mono ?_)
  have hsplit : ptsToUninit fp 4240 =
      (ptsToUninit fp 16 ∗
       ptsToUninit (fp + 16#64) 976 ∗
       ptsToUninit (fp + 992#64) 960 ∗
       ptsToUninit (fp + 1952#64) 16 ∗
       ptsToUninit (fp + 1968#64) 224 ∗
       ptsToUninit (fp + 2192#64) 976 ∗
       ptsToUninit (fp + 3168#64) 976 ∗
       ptsToUninit (fp + 4144#64) 96) := by
    rw [show (4240 : Nat) = 16 + (976 + (960 + (16 + (224 + (976 + (976 + 96)))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hsplit]; sep_perm

private theorem forget_3168_976 (fp : BitVec 64)
    (ek : Vector (BitVec 128) 15) (rest720 : List (BitVec 8)) (hr : rest720.length = 720)
    (chain : BitVec 128) :
    (roundKeys15At (fp + 3168#64) .full ek ∗
     ptsTo (fp + 3408#64) .full rest720 ∗
     ptsToU128 (fp + 4128#64) .full chain) ⊢
    |==> ptsToUninit (fp + 3168#64) 976 := by
  rw [roundKeys15At_eq_ptsTo]
  have u1 : ptsTo (fp + 3168#64) .full (roundKeys15Bytes ek) ⊢
      |==> ptsToUninit (fp + 3168#64) 240 := by
    have hlen : (roundKeys15Bytes ek).length = 240 := by
      dsimp only [roundKeys15Bytes]
      have hl : ek.toList.length = 15 := by simp
      have : ∀ l : List (BitVec 128), (l.map u128ToBytesLE).flatten.length = 16 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp [u128ToBytesLE, ih]; omega
      rw [this, hl]
    have h := ptsTo_uninit_of_full (fp + 3168#64) (roundKeys15Bytes ek)
    rwa [hlen] at h
  have u2 : ptsTo (fp + 3408#64) .full rest720 ⊢ |==> ptsToUninit (fp + 3408#64) 720 := by
    have h := ptsTo_uninit_of_full (fp + 3408#64) rest720; rwa [hr] at h
  have u3 : ptsToU128 (fp + 4128#64) .full chain ⊢ |==> ptsToUninit (fp + 4128#64) 16 :=
    ptsTo_uninit_of_full (fp + 4128#64) (Arm64.leBytes128 chain)
  refine Entails.trans (sepConj_mono u1 (Entails.trans (sepConj_mono u2 u3)
    (Carbon.bupd_sepConj _ _))) ?_
  refine Entails.trans (Carbon.bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_))
  rw [show (976 : Nat) = 240 + (720 + 16) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem forget_epilogue_4336 (rb0 : MachineRegs) :
    (ptsToUninit (rb0.sp - 4336#64) 4240 ∗
     (ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
      (ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
       (ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
        (ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
         (ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
          ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19))))))) ⊢
    |==> ptsToUninit (rb0.sp - 4336#64) 4336 := by
  have m2 : ∀ {P Q P' Q' : SepProp}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
    fun h1 h2 => Entails.trans (sepConj_mono h1 h2) (Carbon.bupd_sepConj _ _)
  have s0 := ptsTo_uninit_of_full (rb0.sp - 96#64) (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30)
  have s1 := ptsTo_uninit_of_full ((rb0.sp - 96#64) + 16#64) (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27)
  have s2 := ptsTo_uninit_of_full ((rb0.sp - 96#64) + 32#64) (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25)
  have s3 := ptsTo_uninit_of_full ((rb0.sp - 96#64) + 48#64) (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23)
  have s4 := ptsTo_uninit_of_full ((rb0.sp - 96#64) + 64#64) (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21)
  have s5 := ptsTo_uninit_of_full ((rb0.sp - 96#64) + 80#64) (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)
  have hall := m2 s0 (m2 s1 (m2 s2 (m2 s3 (m2 s4 s5))))
  refine Entails.trans (Entails.trans (Carbon.sepConj_mono_right _ hall) (bupd_frame_l _ _))
    (bupd_mono (Entails.of_eq ?_))
  have hs1 : ptsToUninit (rb0.sp - 4336#64) 4336 =
      (ptsToUninit (rb0.sp - 4336#64) 4240 ∗ ptsToUninit (rb0.sp - 96#64) 96) := by
    change ptsToUninit (rb0.sp - 4336#64) (4240 + 96) = _
    rw [ptsToUninit_add (by decide), sp_epilogue_add_eq rb0.sp]
  have hs2 : ptsToUninit (rb0.sp - 96#64) 96 =
      (ptsToUninit (rb0.sp - 96#64) 16 ∗
       (ptsToUninit ((rb0.sp - 96#64) + 16#64) 16 ∗
        (ptsToUninit ((rb0.sp - 96#64) + 32#64) 16 ∗
         (ptsToUninit ((rb0.sp - 96#64) + 48#64) 16 ∗
          (ptsToUninit ((rb0.sp - 96#64) + 64#64) 16 ∗
           ptsToUninit ((rb0.sp - 96#64) + 80#64) 16))))) := by
    change ptsToUninit (rb0.sp - 96#64) (16 + (16 + (16 + (16 + (16 + 16))))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  simp only [List.length_append, show ∀ x, (Arm64.leBytes64 x).length = 8 from fun _ => rfl]
  rw [hs1, hs2]

set_option maxHeartbeats 400000 in
theorem enc_hw_tail_and_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr outPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes state976 cipher960 rest720 : List (BitVec 8))
    (physAvail slotsAvail cap : Nat)
    (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 4336 ≤ rb0.sp.toNat)
    (hcap : 4352 ≤ cap)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hs976_len : state976.length = 976)
    (hc960_len : cipher960.length = 960)
    (hr720_len : rest720.length = 720)
    (hout_ne0 : outPtr ≠ 0#64)
    (hout_bnd : outPtr.toNat + (pt.length / 16 + 1) * 16 ≤ 2 ^ 64)
    (scratchFinal : BitVec 128) (rbEnd : MachineRegs)
    (he_sp : rbEnd.sp = rb0.sp - 4336#64)
    (he_x19 : rbEnd.x19 = sretPtr)
    (he_x21 : rbEnd.x21 = BitVec.ofNat 64 ((pt.length / 16 + 1) * 16))
    (he_x22 : rbEnd.x22 = outPtr)
    (he_x23 : rbEnd.x23 = outPtr + BitVec.ofNat 64 (16 * (pt.length / 16)))
    (he_x25 : rbEnd.x25 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym))
    (he_x26 : rbEnd.x26 = (rb0.sp - 4336#64) + 3168#64)
    (he_cs : Carbon.CalleeSavedPreserved rb0
      { rbEnd with
        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28 }) :
    Reaches onExit (pl.atomAddr aes256CbcEncryptAtom.id + 0x1d4#64)
      (CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx ∗ regsOwn rbEnd ∗
        StackBelow (rb0.sp - 4336#64) (cap - 4336) ∗
        roundKeys15At ((rb0.sp - 4336#64) + 3168#64) .full (armv8ExpandKey keyBytes) ∗
        ptsToU128 ((rb0.sp - 4336#64) + 1952#64) .full scratchFinal ∗
        ptsToU128 ((rb0.sp - 4336#64) + 4128#64) .full
          (cbcChain (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
            (ptFullBlocks pt)) ∗
        ptsTo ptPtr dqPt pt ∗
        ptsTo outPtr .full
          ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
            (ptFullBlocks pt)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (pt.length / 16))) 16 ∗
        ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
        (ptsToU128 (rb0.sp - 4336#64) .full (bytesToBlock (pkcs7TailBytes pt)) ∗
         ptsTo ((rb0.sp - 4336#64) + 16#64) .full state976 ∗
         ptsTo ((rb0.sp - 4336#64) + 992#64) .full cipher960 ∗
         ptsToUninit ((rb0.sp - 4336#64) + 1968#64) 224 ∗
         ptsTo ((rb0.sp - 4336#64) + 2192#64) .full state976 ∗
         ptsTo ((rb0.sp - 4336#64) + 3408#64) .full rest720 ∗
         ptsToUninit ((rb0.sp - 4336#64) + 4144#64) 96 ∗
         ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
         ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
         ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
         ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
         ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
         ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
         ptsToUninit sretPtr 24 ∗
         block outPtr ((pt.length / 16 + 1) * 16) ∗
         ptsTo keyPtr dqKey keyBytes ∗
         ptsToU128 ivPtr dqIv (bytesToBlock ivBytes) ∗
         heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
           (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16))))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          (AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗
            ptsTo ptPtr dqPt pt ∗
            ptsTo keyPtr dqKey keyBytes ∗
            ptsTo ivPtr dqIv ivBytes ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
            heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
              (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16)))) := by
  have _ := hcap
  let outLen := (pt.length / 16 + 1) * 16
  have hcode_enc := ctx_enc_code hc
  have hfp_align : (rb0.sp - 4336#64).toNat % 16 = 0 :=
    Armv8ExpandBase.sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hven1fc := hpl.ven_enc_1fc
  have hven300 := hpl.ven_enc_300
  have hrbEnd : rbEnd =
      { rbEnd with
        sp := rb0.sp - 4336#64, x19 := sretPtr, x21 := BitVec.ofNat 64 outLen,
        x22 := outPtr, x23 := outPtr + BitVec.ofNat 64 (16 * (pt.length / 16)),
        x25 := Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym),
        x26 := (rb0.sp - 4336#64) + 3168#64 } := by
    cases rbEnd
    dsimp only at he_sp he_x19 he_x21 he_x22 he_x23 he_x25 he_x26 ⊢
    subst he_sp he_x19 he_x21 he_x22 he_x23 he_x25 he_x26; rfl
  rw [hrbEnd]; clear hrbEnd
  dsimp only [featuresAesStorageSym]
  let prevFinal := cbcChain (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
    (ptFullBlocks pt)
  let tailBlk := bytesToBlock (pkcs7TailBytes pt)
  have henc_tail : AbiCallOk onExit (pl.atomAddr armv8Encrypt15Atom.id) ctx
      (aesEnc15InPlaceSpec ((rb0.sp - 4336#64) + 3168#64) ((rb0.sp - 4336#64) + 1952#64) .full keyBytes
        (prevFinal ^^^ tailBlk)) :=
    AbiCallOk.mono_ctx (ctx_enc15_code hc)
      (armv8_encrypt15_aes256Enc_inplace_ok onExit pl ((rb0.sp - 4336#64) + 3168#64)
        ((rb0.sp - 4336#64) + 1952#64) .full keyBytes hkey (prevFinal ^^^ tailBlk))
  sym_steps
  sym_call henc_tail
  sym_steps to 0x300
  have hdiv_pt : 16 * (pt.length / 16) ≤ pt.length := Nat.mul_div_le pt.length 16
  have hct_done :
      (ptsTo outPtr .full
         ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
           (ptFullBlocks pt)).flatMap blockToBytesLE) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (16 * (pt.length / 16))) .full
         (Arm64.leBytes128 (aes256Enc (bytesToKey32 keyBytes) (prevFinal ^^^ tailBlk)))) =
      ptsTo outPtr .full
        (aesCbcEncrypt aes256Enc (CryptoVerification.LibsignalAesCbc.bytesToKey keyBytes)
          (bytesToBlock ivBytes) pt) := by
    rw [bytesToKey_eq_bytesToKey32, aesCbcEncrypt_split_tail,
        leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE,
        BitVec.xor_comm prevFinal tailBlk,
        ptsTo_append (by
          rw [length_cbcEncBlocks_flatMap, CbcDefs.length_ptFullBlocks,
              CbcDefs.length_blockToBytesLE]; omega),
        length_cbcEncBlocks_flatMap, CbcDefs.length_ptFullBlocks]
  sep_rw [Entails.of_eq hct_done]
  refine reaches_apply_bupd
    (forget_3168_976 (rb0.sp - 4336#64) (armv8ExpandKey keyBytes) rest720 hr720_len
      (aes256Enc (bytesToKey32 keyBytes) (prevFinal ^^^ tailBlk)))
    (by dsimp only [ptsToU128]; sep_cancel; exact Entails.rfl) ?_
  have hdrop : AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id) ctx
      (Armv8ExpandBase.dropDecryptorHwUninitSpec
        (pl.symAddr "_RNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGE")
        ((rb0.sp - 4336#64) + 3168#64) dqSt) :=
    AbiCallOk.mono_ctx (ctx_drop_code hc)
      (drop_decryptor_aes256_uninit_atom_ok onExit pl ((rb0.sp - 4336#64) + 3168#64) dqSt)
  sym_call hdrop
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (by decide : 16 + 8 ≤ 2 ^ 64))]
  refine reaches_apply_bupd
    (forget_workspace_4240 (rb0.sp - 4336#64) tailBlk state976 hs976_len
      cipher960 hc960_len
      (aes256Enc (bytesToKey32 keyBytes) (prevFinal ^^^ tailBlk))
      state976 hs976_len)
    (by dsimp only [ptsToU128]; sep_cancel; exact Entails.rfl) ?_
  sym_steps to 0x43c
  rw [show BitVec.ofNat 64 (4096 + 144) = 4240#64 from rfl, sp_epilogue_add_eq rb0.sp]
  sym_steps to 0x454
  refine reaches_apply_bupd (forget_epilogue_4336 rb0) (by sep_cancel; exact Entails.rfl) ?_
  have hstp64 : ∀ (p : BitVec 64) (a b : BitVec 64),
      ptsTo p .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
        (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
    intro p a b
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
        show (Arm64.leBytes64 a).length = 8 from rfl]; rfl
  sep_rw [Entails.of_eq (hstp64 sretPtr (BitVec.ofNat 64 outLen) outPtr)]
  have hiv_u128 : ptsToU128 ivPtr dqIv (bytesToBlock ivBytes) = ptsTo ivPtr dqIv ivBytes := by
    dsimp only [ptsToU128]
    rw [leBytes128_eq_u128ToBytesLE, ← bytesToU128LE_eq_bytesToBlock hiv,
        u128ToBytesLE_bytesToU128LE hiv]
  sep_rw [Entails.of_eq hiv_u128]
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  dsimp only [AesCbcEncResultOwn, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ outPtr)
  refine Entails.trans ?_ (Carbon.pure_sepConj_intro_left hout_ne0 Entails.rfl)
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops
