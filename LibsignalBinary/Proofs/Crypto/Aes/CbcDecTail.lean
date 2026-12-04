/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17

/-!
# Hardware ARMv8 AES-256-CBC Decryption Epilogue & PKCS#7 Unpadding (`LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail`)

Proves the shared epilogue (`+0x0414..+0x0430`), bad-length fast-return (`+0x0078..+0x0090`), and
PKCS#7 unpadding + drop + dealloc/return exit (`+0x05d0..+0x0664`) for `aes256CbcDecryptAtom` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches ExecAt Entails
  CodeAtomLoaded regsOwn StackBelow CalleeSavedPreserved
  ptsTo ptsToUninit ptsToU8 ptsToU64 sepExists_intro
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_mono bupd_intro bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (bytesToBlock pkcs7Unpad)
open CryptoGames.LibsignalSession (aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom dropDecryptorAes256Atom sp_sub_mod16 dropDecryptorHwUninitSpec
  dropDecryptorHwUninitSpec_frameX16 dropDecryptorHwUninitSpec_frameX30
  drop_decryptor_aes256_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcDecryptAtom aesDecFailedErrAtom aesDecBadLenErrAtom
  AesCbcPlacement AesCbcHwCtx bytesToKey_eq_bytesToKey32
  aesCbcDecrypt_of_badLen aesCbcDecrypt_of_aligned
  cbcPrefixBytes cbcPrefixBytes_full cbcPrefixBytes_length
  pkcs7Unpad_of_bad_last pkcs7Unpad_of_mismatch pkcs7Unpad_of_all_eq AesCbcDecResultOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17 (
  ptr_off_len_le ctx_dec_code reaches_bind_regs reaches_apply_bupd)

attribute [local simp]
  dropDecryptorHwUninitSpec_frameX16 dropDecryptorHwUninitSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

attribute [local irreducible] aes256Dec

/-! ## 1. Context Projections, Stack Workspace Lemmas, & Shared Epilogue (`+0x0414..+0x0430`) -/

@[expose] def CsPreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved rb0 { rb with
    sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
    x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
    x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
    x27 := rb0.x27, x28 := rb0.x28 }

@[expose] def DecPost (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (storageAddr sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (bSt : BitVec 8) (ct keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail : Nat) (rb0 : MachineRegs) (cap : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
      (∃ₛ (physAvail' slotsAvail' : Nat),
        ⌜physAvail - mallocPhysCost ct.length ≤ physAvail' ∧
          slotsAvail - mallocSlotsCost ct.length ≤ slotsAvail'⌝ ∗
        (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗
          ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
          ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 storageAddr dqSt bSt ∗ heap physAvail' slotsAvail'))

theorem ctx_inv_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded armv8InvExpandedKeysAtom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

private theorem ctx_drop_code {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded dropDecryptorAes256Atom pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem ctx_expand_ctx {pl : LinkPlacement} {ctx : SepProp} (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ Armv8Expand.Armv8ExpandKeyCtx pl :=
  Entails.trans hc (by unfold AesCbcHwCtx; sep_cancel)

theorem dup_code_dec {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hc : ctx ⊢ AesCbcHwCtx pl) : ctx ⊢ CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx := by
  have hd : ctx ⊢ ctx ∗ ctx := by sep_cancel
  exact Entails.trans hd (sepConj_mono_left _ (ctx_dec_code hc))

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (addr : BitVec 64) (n : Nat) {P R : SepProp} {post : BitVec 64 → SepProp}
    (hframe : P ⊢ ptsToUninit addr n ∗ R)
    (hcont : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hframe ?_
  rw [Reaches.iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit addr n fun bs hbs => ?_
  rw [← sepConj_assoc, ← Reaches.iff_execAt]; exact hcont bs hbs

theorem reaches_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left h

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

theorem lsl4_eq {n : Nat} (hlt : 16 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem sp_epilogue_add_3920 (sp0 : BitVec 64) :
    (sp0 - 4016#64) + 3920#64 = sp0 - 96#64 := by
  rw [show (4016#64 : BitVec 64) = 96#64 + 3920#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem hstp64 (p a b : BitVec 64) :
    ptsTo p .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide), show (Arm64.leBytes64 a).length = 8 from rfl]; rfl

@[expose] def savedRegs96 (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

theorem split_prologue_4016 (sp0 : BitVec 64) :
    ptsToUninit (sp0 - 4016#64) 4016 =
      (ptsToUninit ((sp0 - 96#64) - 3920#64) 8 ∗ ptsToUninit ((sp0 - 4016#64) + 8#64) 3912 ∗
       ptsToUninit (sp0 - 96#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 16#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 32#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 48#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 64#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 80#64) 16) := by
  have h0 : (sp0 - 96#64) - 3920#64 = sp0 - 4016#64 := by rw [BitVec.sub_sub]; rfl
  have hs1 : ptsToUninit (sp0 - 4016#64) 4016 =
      (ptsToUninit (sp0 - 4016#64) 3920 ∗ ptsToUninit (sp0 - 96#64) 96) := by
    change ptsToUninit (sp0 - 4016#64) (3920 + 96) = _; rw [ptsToUninit_add (by decide), sp_epilogue_add_3920 sp0]
  have hs2 : ptsToUninit (sp0 - 4016#64) 3920 =
      (ptsToUninit ((sp0 - 96#64) - 3920#64) 8 ∗ ptsToUninit ((sp0 - 4016#64) + 8#64) 3912) := by
    change ptsToUninit (sp0 - 4016#64) (8 + 3912) = _; rw [ptsToUninit_add (by decide), h0]
  have hs3 : ptsToUninit (sp0 - 96#64) 96 =
      (ptsToUninit (sp0 - 96#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 16#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 32#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 48#64) 16 ∗
       ptsToUninit ((sp0 - 96#64) + 64#64) 16 ∗ ptsToUninit ((sp0 - 96#64) + 80#64) 16) := by
    change ptsToUninit (sp0 - 96#64) (16 + (16 + (16 + (16 + (16 + 16))))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hs1, hs2, hs3]; simp only [sepConj_assoc]

private theorem forget_epilogue_4016 (rb0 : MachineRegs) :
    (ptsToUninit (rb0.sp - 4016#64) 3920 ∗ savedRegs96 rb0) ⊢ |==> ptsToUninit (rb0.sp - 4016#64) 4016 := by
  dsimp only [savedRegs96]
  have m2 : ∀ {P Q P' Q' : SepProp}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
    fun h1 h2 => Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)
  have hall := m2 (ptsTo_uninit_of_full (rb0.sp - 96#64) (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30))
    (m2 (ptsTo_uninit_of_full ((rb0.sp - 96#64) + 16#64) (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27))
    (m2 (ptsTo_uninit_of_full ((rb0.sp - 96#64) + 32#64) (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25))
    (m2 (ptsTo_uninit_of_full ((rb0.sp - 96#64) + 48#64) (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23))
    (m2 (ptsTo_uninit_of_full ((rb0.sp - 96#64) + 64#64) (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21))
        (ptsTo_uninit_of_full ((rb0.sp - 96#64) + 80#64) (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19))))))
  refine Entails.trans (Entails.trans (sepConj_mono_right _ hall) (bupd_frame_l _ _)) (bupd_mono (Entails.of_eq ?_))
  have hs1 : ptsToUninit (rb0.sp - 4016#64) 4016 =
      (ptsToUninit (rb0.sp - 4016#64) 3920 ∗ ptsToUninit (rb0.sp - 96#64) 96) := by
    change ptsToUninit (rb0.sp - 4016#64) (3920 + 96) = _; rw [ptsToUninit_add (by decide), sp_epilogue_add_3920 rb0.sp]
  have hs2 : ptsToUninit (rb0.sp - 96#64) 96 =
      (ptsToUninit (rb0.sp - 96#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) + 16#64) 16 ∗
       ptsToUninit ((rb0.sp - 96#64) + 32#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) + 48#64) 16 ∗
       ptsToUninit ((rb0.sp - 96#64) + 64#64) 16 ∗ ptsToUninit ((rb0.sp - 96#64) + 80#64) 16) := by
    change ptsToUninit (rb0.sp - 96#64) (16 + (16 + (16 + (16 + (16 + 16))))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  simp only [List.length_append, show ∀ x, (Arm64.leBytes64 x).length = 8 from fun _ => rfl]
  rw [hs1, hs2]

private theorem aesDecEpilogue_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rbEnd : MachineRegs) (cap : Nat) (PostFrame : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat) (hcap : 4016 ≤ cap)
    (he_sp : rbEnd.sp = rb0.sp - 4016#64) (he_cs : CsPreserved rb0 rbEnd) :
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x414#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 4016#64) (cap - 4016) ∗
        ptsToUninit (rb0.sp - 4016#64) 3920 ∗ savedRegs96 rb0 ∗ PostFrame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ PostFrame) := by
  have hfp_align : (rb0.sp - 4016#64).toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  dsimp only [CsPreserved] at he_cs
  have hrbEnd : rbEnd = { rbEnd with sp := rb0.sp - 4016#64 } := by
    cases rbEnd; dsimp only at he_sp ⊢; subst he_sp; rfl
  rw [hrbEnd]; clear hrbEnd
  dsimp only [savedRegs96]
  sym_steps to 0x418
  rw [sp_epilogue_add_3920 rb0.sp]
  sym_steps to 0x430
  refine reaches_apply_bupd (forget_epilogue_4016 rb0) (by dsimp only [savedRegs96]; sep_cancel; exact Entails.rfl) ?_
  sym_stack_free
  sym_ret

/-! ## 2. Bad-Length Fast-Return (`+0x0078..+0x0090`) & PKCS#7 Unpad Exit (`+0x05d0..+0x0664`) -/

theorem aesDecBadLen_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (storageAddr sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (bSt : BitVec 8) (ct keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail cap : Nat) (rb0 rbB : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat) (hcap : 4016 ≤ cap)
    (hbad : ct.length = 0 ∨ ct.length % 16 ≠ 0)
    (hb_sp : rbB.sp = rb0.sp - 4016#64) (hb_x8 : rbB.x8 = sretPtr) (hb_cs : CsPreserved rb0 rbB) :
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x78#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbB ∗ StackBelow (rb0.sp - 4016#64) (cap - 4016) ∗
        ptsTo (rb0.sp - 4016#64) .full (Arm64.leBytes64 0#64) ∗
        ptsToUninit ((rb0.sp - 4016#64) + 8#64) 3912 ∗ savedRegs96 rb0 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 storageAddr dqSt bSt ∗ heap physAvail slotsAvail)
      (DecPost pl heap block storageAddr sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv bSt ct keyBytes ivBytes physAvail slotsAvail rb0 cap) := by
  have hrbB : rbB = { rbB with sp := rb0.sp - 4016#64, x8 := sretPtr } := by
    cases rbB; dsimp only at hb_sp hb_x8 ⊢; subst hb_sp hb_x8; rfl
  rw [hrbB]; clear hrbB
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (by decide : 8 + 16 ≤ 2 ^ 64))]
  sym_steps to 0x414
  have hu3920 : (ptsTo (rb0.sp - 4016#64) .full (Arm64.leBytes64 0#64) ∗
      ptsToUninit ((rb0.sp - 4016#64) + 8#64) 3912) ⊢ |==> ptsToUninit (rb0.sp - 4016#64) 3920 := by
    refine Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) (bupd_frame_r _ _))
      (bupd_mono (Entails.of_eq ?_))
    change (ptsToUninit (rb0.sp - 4016#64) 8 ∗ ptsToUninit ((rb0.sp - 4016#64) + 8#64) 3912) = _
    rw [← ptsToUninit_add (by decide)]
  refine reaches_apply_bupd hu3920 (by sep_cancel; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (hstp64 (sretPtr + 8#64) (pl.atomAddr aesDecBadLenErrAtom.id) 51#64)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbEnd hrbE => ?_
  refine Reaches.conseq ?_ ?_
    (aesDecEpilogue_reaches rb0 rbEnd cap
      (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
       ptsToU64 (sretPtr + 8#64) .full (pl.atomAddr aesDecBadLenErrAtom.id) ∗
       ptsToU64 (sretPtr + 16#64) .full 51#64 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
       ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 storageAddr dqSt bSt ∗ heap physAvail slotsAvail)
      hsp0 hsp_bound hcap (by rw [hrbE]) (by subst hrbE; prove_cs_preserved))
  · dsimp only [ptsToU64]; sep_perm
  · intro pc'
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine Carbon.pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ ?_
    simp only [AesCbcDecResultOwn, aesCbcDecrypt_of_badLen _ _ _ hbad, hbad, ↓reduceIte]; sep_perm

private theorem forget_workspace_3920 (fp v0 v1 : BitVec 64) :
    (ptsTo fp .full (Arm64.leBytes64 v0) ∗ ptsTo (fp + 8#64) .full (Arm64.leBytes64 v1) ∗
     ptsToUninit (fp + 16#64) 2912 ∗ ptsToUninit (fp + 2928#64) 976 ∗
     ptsToUninit (fp + 3904#64) 16) ⊢ |==> ptsToUninit fp 3920 := by
  rw [← sepConj_assoc]
  have u01 : (ptsTo fp .full (Arm64.leBytes64 v0) ∗ ptsTo (fp + 8#64) .full (Arm64.leBytes64 v1)) ⊢
      |==> (ptsToUninit fp 8 ∗ ptsToUninit (fp + 8#64) 8) :=
    Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_sepConj _ _)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ u01) (bupd_frame_r _ _)) (bupd_mono (Entails.of_eq ?_))
  rw [show (3920 : Nat) = 8 + (8 + (2912 + (976 + 16))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, sepConj_assoc]; rfl

private theorem aesDecFail60c_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr outPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (numBlocks physAvail slotsAvail deallocStack cap : Nat)
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (rb0 rbX : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat)
    (hcap : 4016 + Nat.max 16 deallocStack ≤ cap)
    (hct_eq : ct.length = 16 * numBlocks) (hnb : ¬ (ct.length = 0 ∨ ct.length % 16 ≠ 0))
    (hout_ne0 : outPtr ≠ 0#64) (hnone : pkcs7Unpad (cbcPrefixBytes keyBytes ivBytes ct numBlocks) = none)
    (hx_sp : rbX.sp = rb0.sp - 4016#64) (hx_x19 : rbX.x19 = BitVec.ofNat 64 ct.length)
    (hx_x20 : rbX.x20 = outPtr) (hx_cs : CsPreserved rb0 rbX) :
    let fp := rb0.sp - 4016#64
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x60c#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbX ∗ StackBelow fp (cap - 4016) ∗
        ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗ ptsToU64 (fp + 8#64) .full sretPtr ∗
        ptsToUninit (fp + 16#64) 2912 ∗ ptsToUninit (fp + 2928#64) 976 ∗
        ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct numBlocks) ∗ block outPtr ct.length ∗
        heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
      (DecPost pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail rb0 cap) := by
  intro fp
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hven610 := hpl.ven_dec_610; have hven620 := hpl.ven_dec_620
  have hrbX : rbX = { rbX with sp := fp, x19 := BitVec.ofNat 64 ct.length, x20 := outPtr } := by
    cases rbX; dsimp only at hx_sp hx_x19 hx_x20 ⊢; subst hx_sp hx_x19 hx_x20; rfl
  rw [hrbX]; clear hrbX
  have hdrop : AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id) ctx
      (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) (fp + 2928#64) dqSt) :=
    AbiCallOk.mono_ctx (ctx_drop_code hc) (drop_decryptor_aes256_uninit_atom_ok onExit pl (fp + 2928#64) dqSt)
  sym_steps to 0x610
  sym_call hdrop
  have hu_out : ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct numBlocks) ⊢
      |==> ptsToUninit outPtr ct.length := by
    have hlen : (cbcPrefixBytes keyBytes ivBytes ct numBlocks).length = ct.length := by
      rw [cbcPrefixBytes_length (by omega), hct_eq]
    have h := ptsTo_uninit_of_full outPtr (cbcPrefixBytes keyBytes ivBytes ct numBlocks); rwa [hlen] at h
  refine reaches_apply_bupd hu_out (by sep_cancel; exact Entails.rfl) ?_
  sym_steps to 0x620
  dsimp only [rustDeallocSym] at hdealloc
  sym_call (hdealloc outPtr (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length))
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (by decide : 8 + 16 ≤ 2 ^ 64))]
  dsimp only [ptsToU64]
  sym_steps to 0x414
  refine reaches_apply_bupd (forget_workspace_3920 fp (BitVec.ofNat 64 numBlocks) sretPtr)
    (by sep_cancel; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (hstp64 (sretPtr + 8#64) (pl.atomAddr aesDecFailedErrAtom.id) 17#64)]
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbEnd hrbE => ?_
  refine Reaches.conseq ?_ ?_
    (aesDecEpilogue_reaches rb0 rbEnd cap
      (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
       ptsToU64 (sretPtr + 8#64) .full (pl.atomAddr aesDecFailedErrAtom.id) ∗
       ptsToU64 (sretPtr + 16#64) .full 17#64 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
       ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
       heap (physAvail - mallocPhysCost ct.length + freePhysRefund ct.length)
         (slotsAvail - mallocSlotsCost ct.length))
      hsp0 hsp_bound (by omega) (by rw [hrbE]) (by subst hrbE; prove_cs_preserved))
  · dsimp only [ptsToU64]; sep_cancel
  · intro pc'
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost ct.length + freePhysRefund ct.length))
    refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost ct.length))
    refine Carbon.pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ ?_
    dsimp only [AesCbcDecResultOwn, featuresAesStorageSym]
    have hdec_eq : aesCbcDecrypt aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) ct = none := by
      rw [aesCbcDecrypt_of_aligned _ _ _ hnb, bytesToKey_eq_bytesToKey32,
          ← cbcPrefixBytes_full, show ct.length / 16 = numBlocks by omega, hnone]
    simp only [hdec_eq, hnb, ↓reduceIte]; sep_perm

private theorem bad_last_blo_iff (last : BitVec 8) :
    decide ((BitVec.zeroExtend 32 last - BitVec.truncate 32 17#64).toNat +
      (BitVec.truncate 32 16#64).toNat < 4294967296) =
      decide (¬ (1 ≤ last.toNat ∧ last.toNat ≤ 16)) := by
  revert last; decide

private theorem sub16_zext_eq : ∀ (b : BitVec 8), b.toNat ≤ 16 →
    BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) - BitVec.zeroExtend 64 b =
      BitVec.ofNat 64 (16 - b.toNat) := by
  decide

private theorem zext32_inj {a b : BitVec 8}
    (h : (a.zeroExtend 64).truncate 32 = (b.zeroExtend 64).truncate 32) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbit := congrArg (·.getLsbD i) h
  simpa [hi, show i < 32 by omega, show i < 64 by omega] using hbit

private theorem ptsTo_split_byte_at {ptr : BitVec 64} {bs : List (BitVec 8)} {j : Nat}
    (hj : j < bs.length) (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo ptr .full bs =
      (ptsTo ptr .full (bs.take j) ∗ ptsTo (ptr + BitVec.ofNat 64 j) .full [bs.getD j 0#8] ∗
       ptsTo (ptr + BitVec.ofNat 64 (j + 1)) .full (bs.drop (j + 1))) := by
  have hsplit : bs = bs.take j ++ ([bs.getD j 0#8] ++ bs.drop (j + 1)) := by
    conv => lhs; rw [← List.take_append_drop j bs]
    congr 1
    rcases List.exists_cons_of_length_pos (by rw [List.length_drop]; omega : 0 < (bs.drop j).length) with ⟨x, xs, hxs⟩
    have hdrop_j : bs[j]? = (bs.drop j)[0]? := by simp
    have hget : bs.getD j 0#8 = x := by
      rw [List.getD_eq_getElem?_getD, hdrop_j, hxs]; rfl
    have hd1 : bs.drop (j + 1) = xs := by
      rw [← List.drop_drop, hxs]; rfl
    rw [hxs, hget, hd1]; rfl
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), List.length_take_of_le (by omega),
      show ([bs.getD j 0#8] : List (BitVec 8)).length = 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem aesDecUnpadScan_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (blkPtr : BitVec 64) (lastBlk : List (BitVec 8)) (R : SepProp) (post : BitVec 64 → SepProp)
    (hblk_len : lastBlk.length = 16) (hblk_bnd : blkPtr.toNat + 16 ≤ 2 ^ 64)
    (_hlo : 1 ≤ (lastBlk.getD 15 0#8).toNat) (_hhi : (lastBlk.getD 15 0#8).toNat ≤ 16) :
    let last := lastBlk.getD 15 0#8
    ∀ (rem j : Nat), 16 - last.toNat ≤ j → j + rem = 15 →
      (∀ i, 16 - last.toNat ≤ i → i < j → lastBlk.getD i 0#8 = last) →
      ∀ (rb0 rbS : MachineRegs), rbS.x9 = blkPtr → rbS.x10 = last.zeroExtend 64 →
        rbS.x12 = BitVec.ofNat 64 j → CsPreserved rb0 rbS →
        (∀ rbOk : MachineRegs, rbOk.sp = rbS.sp → rbOk.x8 = rbS.x8 → rbOk.x11 = rbS.x11 →
          rbOk.x19 = rbS.x19 → rbOk.x20 = rbS.x20 → CsPreserved rb0 rbOk →
          (∀ i, 16 - last.toNat ≤ i → i < 15 → lastBlk.getD i 0#8 = last) →
          Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x644#64)
            (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbOk ∗ ptsTo blkPtr .full lastBlk ∗ R) post) →
        (∀ rbBad : MachineRegs, rbBad.sp = rbS.sp → rbBad.x19 = rbS.x19 → rbBad.x20 = rbS.x20 →
          CsPreserved rb0 rbBad →
          (∃ i, 16 - last.toNat ≤ i ∧ i < 15 ∧ lastBlk.getD i 0#8 ≠ last) →
          Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x60c#64)
            (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbBad ∗ ptsTo blkPtr .full lastBlk ∗ R) post) →
        Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x5f4#64)
          (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbS ∗ ptsTo blkPtr .full lastBlk ∗ R) post := by
  intro last rem
  induction rem with
  | zero =>
    intro j _ hj_sum hall rb0 rbS hx9 hx10 hx12 hcs hok _hfail
    have hj15 : j = 15 := by omega
    subst hj15
    have hrbS : rbS = { rbS with x9 := blkPtr, x10 := last.zeroExtend 64, x12 := 15#64 } := by
      cases rbS; dsimp only at hx9 hx10 hx12 ⊢; subst hx9 hx10 hx12; rfl
    rw [hrbS]; clear hrbS
    sym_steps to 0x5f8
    sym_branch hbeq
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbOk hrbOk => ?_
    refine Reaches.mono_pre ?_
      (hok rbOk (by rw [hrbOk]) (by rw [hrbOk]) (by rw [hrbOk]) (by rw [hrbOk]) (by rw [hrbOk])
        (by subst hrbOk; prove_cs_preserved) hall)
    sep_cancel
  | succ rem' ih =>
    intro j hj_lo hj_sum hall rb0 rbS hx9 hx10 hx12 hcs hok hfail
    have hj_lt : j < 15 := by omega
    have hrbS : rbS = { rbS with x9 := blkPtr, x10 := last.zeroExtend 64, x12 := BitVec.ofNat 64 j } := by
      cases rbS; dsimp only at hx9 hx10 hx12 ⊢; subst hx9 hx10 hx12; rfl
    rw [hrbS]; clear hrbS
    sym_steps to 0x5f8
    sym_branch hbeq
    · exfalso
      have hto : (BitVec.ofNat 64 j).toNat = 15 :=
        congrArg BitVec.toNat (by simpa using hbeq : BitVec.ofNat 64 j = 15#64)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; omega
    · have hsplit := ptsTo_split_byte_at (ptr := blkPtr) (bs := lastBlk) (j := j) (by omega)
        (by rw [hblk_len]; exact hblk_bnd)
      rw [hsplit]
      sym_steps to 0x608
      sep_rw [Entails.of_eq hsplit.symm]
      have hx12_next : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      sym_branch hcmp
      · have hbj_eq : lastBlk.getD j 0#8 = last := by
          have hc' : ((lastBlk.getD j 0#8).zeroExtend 64).truncate 32 = (last.zeroExtend 64).truncate 32 := by
            simpa [List.getD_eq_getElem?_getD] using hcmp
          exact zext32_inj hc'
        have hall' : ∀ i, 16 - last.toNat ≤ i → i < j + 1 → lastBlk.getD i 0#8 = last := by
          intro i hi1 hi2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi2) with hlt | rfl
          · exact hall i hi1 hlt
          · exact hbj_eq
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbN hrbN => ?_
        refine Reaches.mono_pre ?_
          (ih (j + 1) (by omega) (by omega) hall' rb0 rbN
            (by rw [hrbN]) (by rw [hrbN]) (by rw [hrbN, hx12_next]) (by subst hrbN; prove_cs_preserved)
            (fun rbOk h1 h2 h3 h4 h5 hcsOk hAll =>
              hok rbOk (h1.trans (by rw [hrbN])) (h2.trans (by rw [hrbN]))
                (h3.trans (by rw [hrbN])) (h4.trans (by rw [hrbN])) (h5.trans (by rw [hrbN])) hcsOk hAll)
            (fun rbBad h1 h2 h3 hcsBad hEx =>
              hfail rbBad (h1.trans (by rw [hrbN])) (h2.trans (by rw [hrbN]))
                (h3.trans (by rw [hrbN])) hcsBad hEx))
        sep_cancel
      · have hbj_ne : lastBlk.getD j 0#8 ≠ last := by
          intro heq; simp [List.getD_eq_getElem?_getD] at heq; simp [heq] at hcmp
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbBad hrbBad => ?_
        refine Reaches.mono_pre ?_
          (hfail rbBad (by rw [hrbBad]) (by rw [hrbBad]) (by rw [hrbBad])
            (by subst hrbBad; prove_cs_preserved) ⟨j, hj_lo, hj_lt, hbj_ne⟩)
        sep_cancel

set_option maxHeartbeats 400000 in
theorem aesDecUnpadExit_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr outPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (numBlocks physAvail slotsAvail deallocStack cap : Nat)
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (rb0 rbF : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat)
    (hcap : 4016 + Nat.max 16 deallocStack ≤ cap)
    (hnb_pos : 0 < numBlocks) (hct_eq : ct.length = 16 * numBlocks) (hct_lt : ct.length < 2 ^ 63)
    (hnb : ¬ (ct.length = 0 ∨ ct.length % 16 ≠ 0))
    (hout_ne0 : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64)
    (hf_sp : rbF.sp = rb0.sp - 4016#64) (hf_x19 : rbF.x19 = BitVec.ofNat 64 ct.length)
    (hf_x20 : rbF.x20 = outPtr) (hf_x26 : rbF.x26 = BitVec.ofNat 64 numBlocks)
    (hf_cs : CsPreserved rb0 rbF) :
    let fp := rb0.sp - 4016#64
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x5d0#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbF ∗ StackBelow fp (cap - 4016) ∗
        ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗ ptsToU64 (fp + 8#64) .full sretPtr ∗
        ptsToUninit (fp + 16#64) 2912 ∗ ptsToUninit (fp + 2928#64) 976 ∗
        ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct numBlocks) ∗ block outPtr ct.length ∗
        heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
      (DecPost pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail rb0 cap) := by
  intro fp
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hven654 := hpl.ven_dec_654
  let rawPt := cbcPrefixBytes keyBytes ivBytes ct numBlocks
  have hraw_len : rawPt.length = 16 * numBlocks := cbcPrefixBytes_length (by omega)
  let lastOff := 16 * (numBlocks - 1)
  let blkPtr := outPtr + BitVec.ofNat 64 lastOff
  let lastBlk := rawPt.drop lastOff
  have hblk_len : lastBlk.length = 16 := by dsimp [lastBlk, lastOff]; rw [List.length_drop, hraw_len]; omega
  have hblk_bnd : blkPtr.toNat + 16 ≤ 2 ^ 64 :=
    ptr_off_len_le (total := ct.length) hout_bnd (by dsimp [lastOff]; omega)
  have hsplit_raw : ptsTo outPtr .full rawPt =
      (ptsTo outPtr .full (rawPt.take lastOff) ∗ ptsTo blkPtr .full lastBlk) := by
    conv => lhs; rw [← List.take_append_drop lastOff rawPt]
    rw [ptsTo_append (by rw [List.length_take_of_le (by omega), hblk_len]; omega), List.length_take_of_le (by omega)]
  have hget_lastBlk : ∀ i, lastBlk.getD i 0#8 = rawPt.getD (lastOff + i) 0#8 := by
    intro i; dsimp [lastBlk]; simp [List.getD_eq_getElem?_getD]
  have hrbF : rbF = { rbF with
      sp := fp, x19 := BitVec.ofNat 64 ct.length, x20 := outPtr, x26 := BitVec.ofNat 64 numBlocks } := by
    cases rbF; dsimp only at hf_sp hf_x19 hf_x20 hf_x26 ⊢; subst hf_sp hf_x19 hf_x20 hf_x26; rfl
  rw [hrbF]; clear hrbF
  have hx8_sub : BitVec.ofNat 64 numBlocks - 1#64 = BitVec.ofNat 64 (numBlocks - 1) := by
    conv => lhs; rw [show numBlocks = (numBlocks - 1) + 1 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ 1#64
  have hx9_eq : outPtr + (BitVec.ofNat 64 (numBlocks - 1) <<< 4) = blkPtr := by rw [lsl4_eq (by omega)]
  rw [hsplit_raw]
  have hsplit15 := ptsTo_split_byte_at (ptr := blkPtr) (bs := lastBlk) (j := 15) (by omega)
    (by rw [hblk_len]; exact hblk_bnd)
  have hdrop16 : lastBlk.drop 16 = [] := List.drop_eq_nil_of_le (by omega)
  rw [hsplit15, hdrop16, Carbon.ptsTo_nil]
  sym_steps to 0x5d8
  rw [hx8_sub, hx9_eq]
  sym_steps to 0x5e4
  have hmerge15 : (ptsTo blkPtr .full (lastBlk.take 15) ∗
      ptsTo (blkPtr + 15#64) .full [lastBlk.getD 15 0#8]) = ptsTo blkPtr .full lastBlk := by
    have h := hsplit15; rw [hdrop16, Carbon.ptsTo_nil] at h; symm; rw [h]; sep_perm
  sep_rw [Entails.of_eq hmerge15]
  let last := lastBlk.getD 15 0#8
  sym_branch hblo
  · rw [bad_last_blo_iff, decide_eq_true_eq] at hblo
    have hnone := pkcs7Unpad_of_bad_last hraw_len hnb_pos (by rwa [← hget_lastBlk 15])
    sep_rw [Entails.of_eq hsplit_raw.symm]
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbX hrbX => ?_
    refine Reaches.mono_pre ?_
      (aesDecFail60c_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr outPtr
        dqSt dqCt dqKey dqIv ct keyBytes ivBytes numBlocks physAvail slotsAvail deallocStack cap
        hdealloc rb0 rbX hsp0 hsp_bound hcap hct_eq hnb hout_ne0 hnone
        (by rw [hrbX]) (by rw [hrbX]) (by rw [hrbX]) (by subst hrbX; prove_cs_preserved))
    sep_perm
  · rw [bad_last_blo_iff, decide_eq_false_iff_not] at hblo
    have hgood : 1 ≤ last.toNat ∧ last.toNat ≤ 16 := Classical.not_not.mp hblo
    sym_steps to 0x5f4
    have hx11_eq :
        BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) - BitVec.zeroExtend 64 (lastBlk.getD 15 0#8) =
          BitVec.ofNat 64 (16 - last.toNat) :=
      sub16_zext_eq (lastBlk.getD 15 0#8) hgood.2
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbS hrbS => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbS ∗ ptsTo blkPtr .full lastBlk ∗
        (ctx ∗ StackBelow fp (cap - 4016) ∗ ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗
         ptsToU64 (fp + 8#64) .full sretPtr ∗ ptsToUninit (fp + 16#64) 2912 ∗
         ptsToUninit (fp + 2928#64) 976 ∗ ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗
         ptsTo outPtr .full (rawPt.take lastOff) ∗ block outPtr ct.length ∗
         heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
         ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
         ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8))
      (by sep_perm) ?_
    refine aesDecUnpadScan_reaches blkPtr lastBlk _ _ hblk_len hblk_bnd hgood.1 hgood.2
      (last.toNat - 1) (16 - last.toNat) (Nat.le_refl _) (by omega)
      (fun _ hi1 hi2 => absurd hi2 (Nat.not_lt_of_ge hi1)) rb0 rbS
      (by rw [hrbS]) (by rw [hrbS]) (by rw [hrbS, hx11_eq]) (by subst hrbS; prove_cs_preserved)
      (fun rbOk hok_sp hok_x8 hok_x11 hok_x19 hok_x20 hcsOk hall => ?_)
      (fun rbBad hbad_sp hbad_x19 hbad_x20 hcsBad ⟨j, hj1, hj2, hne⟩ => ?_)
    · have hall_raw : ∀ j, 16 - (rawPt.getD (16 * (numBlocks - 1) + 15) 0#8).toNat ≤ j → j < 15 →
          rawPt.getD (16 * (numBlocks - 1) + j) 0#8 = rawPt.getD (16 * (numBlocks - 1) + 15) 0#8 := by
        intro j hj1 hj2; rw [← hget_lastBlk 15] at hj1 ⊢; rw [← hget_lastBlk j]; exact hall j hj1 hj2
      have hsome := pkcs7Unpad_of_all_eq hraw_len hnb_pos
        (by rw [← hget_lastBlk 15]; exact hgood.1) (by rw [← hget_lastBlk 15]; exact hgood.2) hall_raw
      rw [← hget_lastBlk 15] at hsome
      let pt := rawPt.take (16 * numBlocks - last.toNat)
      have hpt_len : pt.length = ct.length - last.toNat := by
        dsimp [pt]; rw [List.length_take_of_le (by omega), hct_eq]
      have hpt_lt : pt.length < ct.length := by omega
      sep_rw [Entails.of_eq hsplit_raw.symm]
      have hrbOk : rbOk = { rbOk with
          sp := fp, x8 := BitVec.ofNat 64 (numBlocks - 1), x11 := BitVec.ofNat 64 (16 - last.toNat),
          x19 := BitVec.ofNat 64 ct.length, x20 := outPtr } := by
        have hsp' : rbOk.sp = fp := hok_sp.trans (by rw [hrbS])
        have hx8' : rbOk.x8 = BitVec.ofNat 64 (numBlocks - 1) := hok_x8.trans (by rw [hrbS])
        have hx11' : rbOk.x11 = BitVec.ofNat 64 (16 - last.toNat) := hok_x11.trans (by rw [hrbS, hx11_eq])
        have hx19' : rbOk.x19 = BitVec.ofNat 64 ct.length := hok_x19.trans (by rw [hrbS])
        have hx20' : rbOk.x20 = outPtr := hok_x20.trans (by rw [hrbS])
        cases rbOk; dsimp only at hsp' hx8' hx11' hx19' hx20' ⊢; subst hsp' hx8' hx11' hx19' hx20'; rfl
      rw [hrbOk]; clear hrbOk
      have hx21_pt : BitVec.ofNat 64 (16 - last.toNat) + (BitVec.ofNat 64 (numBlocks - 1) <<< 4) =
          BitVec.ofNat 64 pt.length := by rw [lsl4_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega
      sym_steps to 0x64c
      rw [hx21_pt]
      sym_branch hbhi
      · exfalso
        have hgt : (BitVec.ofNat 64 ct.length).toNat < (BitVec.ofNat 64 pt.length).toNat := by
          simpa [BitVec.lt_def] using hbhi
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hgt
        omega
      · have hdrop : AbiCallOk onExit (pl.atomAddr dropDecryptorAes256Atom.id) ctx
            (dropDecryptorHwUninitSpec (pl.symAddr featuresAesStorageSym) (fp + 2928#64) dqSt) :=
          AbiCallOk.mono_ctx (ctx_drop_code hc) (drop_decryptor_aes256_uninit_atom_ok onExit pl (fp + 2928#64) dqSt)
        sym_steps to 0x654
        sym_call hdrop
        have hsplit_pt : ptsTo outPtr .full rawPt ⊢
            |==> (ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length)) := by
          have hrw : ptsTo outPtr .full rawPt =
              (ptsTo outPtr .full pt ∗
               ptsTo (outPtr + BitVec.ofNat 64 pt.length) .full (rawPt.drop (16 * numBlocks - last.toNat))) := by
            conv => lhs; rw [← List.take_append_drop (16 * numBlocks - last.toNat) rawPt]
            rw [ptsTo_append (by rw [List.length_take_of_le (by omega), List.length_drop, hraw_len]; omega), hpt_len]
          rw [hrw]
          have htail : ptsTo (outPtr + BitVec.ofNat 64 pt.length) .full (rawPt.drop (16 * numBlocks - last.toNat)) ⊢
              |==> ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) := by
            have h := ptsTo_uninit_of_full (outPtr + BitVec.ofNat 64 pt.length) (rawPt.drop (16 * numBlocks - last.toNat))
            rwa [List.length_drop, hraw_len, show 16 * numBlocks - (16 * numBlocks - last.toNat) = ct.length - pt.length by omega] at h
          exact Entails.trans (sepConj_mono_right _ htail) (bupd_frame_l _ _)
        refine reaches_apply_bupd hsplit_pt (by sep_cancel; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq (ptsToUninit_add (addr := sretPtr) (by decide : 16 + 8 ≤ 2 ^ 64))]
        dsimp only [ptsToU64]
        sym_steps to 0x414
        refine reaches_apply_bupd (forget_workspace_3920 fp (BitVec.ofNat 64 numBlocks) sretPtr)
          (by sep_cancel; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq (hstp64 sretPtr (BitVec.ofNat 64 ct.length) outPtr)]
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbEnd hrbE => ?_
        refine Reaches.conseq ?_ ?_
          (aesDecEpilogue_reaches rb0 rbEnd cap
            (ptsToU64 sretPtr .full (BitVec.ofNat 64 ct.length) ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
             ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 pt.length) ∗ block outPtr ct.length ∗
             ptsTo outPtr .full pt ∗ ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ct.length - pt.length) ∗
             ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
             ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
             heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length))
            hsp0 hsp_bound (by omega) (by rw [hrbE]) (by subst hrbE; prove_cs_preserved))
        · dsimp only [ptsToU64]; sep_cancel
        · intro pc'
          refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost ct.length))
          refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost ct.length))
          refine Carbon.pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
          dsimp only [AesCbcDecResultOwn, featuresAesStorageSym]
          have hdec_some : aesCbcDecrypt aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) ct = some pt := by
            rw [aesCbcDecrypt_of_aligned _ _ _ hnb, bytesToKey_eq_bytesToKey32,
                ← cbcPrefixBytes_full, show ct.length / 16 = numBlocks by omega, hsome]
          rw [hdec_some]; dsimp only
          rw [Carbon.sepExists_sepConj_left]
          refine Entails.trans ?_ (sepExists_intro _ outPtr)
          simp only [sepConj_assoc]
          exact Carbon.pure_sepConj_intro_left ⟨hout_ne0, hpt_lt⟩ (by sep_perm)
    · have hnone : pkcs7Unpad rawPt = none :=
        pkcs7Unpad_of_mismatch hraw_len hnb_pos
          (by rw [← hget_lastBlk 15]; exact hgood.1) (by rw [← hget_lastBlk 15]; exact hgood.2)
          (by rw [← hget_lastBlk 15]; exact hj1) hj2 (by rw [← hget_lastBlk j, ← hget_lastBlk 15]; exact hne)
      sep_rw [Entails.of_eq hsplit_raw.symm]
      refine Reaches.mono_pre ?_
        (aesDecFail60c_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr outPtr
          dqSt dqCt dqKey dqIv ct keyBytes ivBytes numBlocks physAvail slotsAvail deallocStack cap
          hdealloc rb0 rbBad hsp0 hsp_bound hcap hct_eq hnb hout_ne0 hnone
          (hbad_sp.trans (by rw [hrbS])) (hbad_x19.trans (by rw [hrbS])) (hbad_x20.trans (by rw [hrbS])) hcsBad)
      sep_perm

end LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail
