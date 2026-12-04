/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecBody
import LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody

/-!
# Hardware ARMv8 AES-256-CBC Decryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcDec`)

Proves layout-generic `AbiCallOk` contracts in `GeneratedLean.ProtocolAtoms`
(`LibsignalBinary`) for
`signal_crypto::aes_cbc::aes_256_cbc_decrypt` (`aes256CbcDecryptAtom`, `431` insns):
1. `aes_256_cbc_decrypt_hw1_atom_ok` (`STORAGE = 1#8` with fractional `dqSt`),
2. `aes_256_cbc_decrypt_hw1_sym_ok` (symbol-addressed `STORAGE = 1#8` corollary),
3. `aes_256_cbc_decrypt_atom_ok` / `aes_256_cbc_decrypt_uninit_atom_ok`,
4. `aes_256_cbc_decrypt_sym_ok` / `aes_256_cbc_decrypt_uninit_sym_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow CalleeSavedPreserved
  ptsTo ptsToUninit ptsToU8 ptsToU64 sepExists_intro
  sepConj_mono_left sepConj_mono_right ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec
  MuslRustLeavesPlacement MuslRustLeavesCtx
  MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym rustDeallocSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Dec)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  AesHwStorageInv featuresAesInitInnerHwSpec
  featuresAesInitInnerHwSpec_frameX16 featuresAesInitInnerHwSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (sp_sub_mod16)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcDecryptSym aes256CbcDecryptAtom AesCbcPlacement AesCbcHwCtx
  AesCbcDecResultOwn aes256CbcDecryptHw1Spec aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody (
  rdlAllocUninitSpec rdlAllocUninitSpec_eq_rdlAllocSpec abiCallOk_rdlAllocUninit_of_zeroed)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17 (
  reaches_bind_regs reaches_pure_4th)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail (
  DecPost savedRegs96 dup_code_dec and_mod16_eq split_prologue_4016 aesDecBadLen_reaches)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecBody (aesDecFrom0a4_reaches)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local simp]
  featuresAesInitInnerHwSpec_frameX16 featuresAesInitInnerHwSpec_frameX30

attribute [local irreducible] aes256Dec

/-! ## 4. Public `AbiCallOk` Contracts (`hw1_atom_ok`, `hw1_sym_ok`, `atom_ok`, `sym_ok`) -/

private theorem reaches_pure_6th_drop2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B D E : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ D ∗ E ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ B ∗ D ∗ E ∗ (⌜φ⌝ ∗ R)) post := by
  have hdrop : (A ∗ B ∗ B ∗ D ∗ E ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ D ∗ E ∗ R) := by
    have hp : (A ∗ B ∗ B ∗ D ∗ E ∗ (⌜φ⌝ ∗ R)) = ((B ∗ B) ∗ (⌜φ⌝ ∗ (A ∗ D ∗ E ∗ R))) := by sep_perm
    have hq : (B ∗ (⌜φ⌝ ∗ (A ∗ D ∗ E ∗ R))) = (⌜φ⌝ ∗ (A ∗ B ∗ D ∗ E ∗ R)) := by sep_perm
    rw [hp, ← hq]; exact sepConj_mono_left _ (Carbon.sepConj_elim_left B B)
  exact Reaches.mono_pre hdrop (Reaches.pure_left h)

private theorem reaches_extract_storage {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {addr : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hframe : P ⊢ (∃ₛ b : BitVec 8, ptsToU8 addr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗ R)
    (hcont : ∀ b : BitVec 8, (b = 0xff#8 ∨ b = 1#8) →
      Reaches onExit pc (ptsToU8 addr .full b ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hframe ?_
  rw [Carbon.sepExists_sepConj_left]
  refine Reaches.exists_left fun b => ?_
  have hp : ((ptsToU8 addr .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗ R) =
      (⌜b = 0xff#8 ∨ b = 1#8⌝ ∗ (ptsToU8 addr .full b ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left (hcont b)

set_option maxHeartbeats 400000 in
private theorem aes_256_cbc_decrypt_hw1_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqSt dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes
        maxReq physAvail slotsAvail allocStack deallocStack) := by
  intro rb0 cap hsp0 hcap
  dsimp only [aes256CbcDecryptHw1Spec] at hcap ⊢
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5,
      hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩ => ?_
  sep_rw [dup_code_dec hc]
  have hrb0 : rb0 = { rb0 with
      x8 := sretPtr, x0 := ctPtr, x1 := BitVec.ofNat 64 ct.length,
      x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } := by
    cases rb0; dsimp only at hx8 hx0 hx1 hx2 hx3 hx4 hx5 ⊢
    subst hx8 hx0 hx1 hx2 hx3 hx4 hx5; rfl
  rw [hrb0]; clear hrb0
  sym_stack_alloc 4016
  have hsp_bound : 4016 ≤ rb0.sp.toNat := ‹4016 ≤ _›
  have hfp_align : (rb0.sp - 4016#64).toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  sep_rw [Entails.of_eq (split_prologue_4016 rb0.sp)]
  sym_steps to 0x24
  simp only [BitVec.sub_sub, show (96#64 : BitVec 64) + 3920#64 = 4016#64 from rfl]
  sym_branch hcbz1
  · have hct0 : ct.length = 0 := by
      have hto := congrArg BitVec.toNat (by simpa using hcbz1 : BitVec.ofNat 64 ct.length = 0#64)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbB hrbB => ?_
    refine Reaches.mono_pre ?_
      (aesDecBadLen_reaches heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail cap
        { rb0 with
          x8 := sretPtr, x0 := ctPtr, x1 := BitVec.ofNat 64 ct.length,
          x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } rbB
        hsp0 hsp_bound (by omega) (Or.inl hct0) (by rw [hrbB]) (by rw [hrbB]) (by subst hrbB; constructor <;> rfl))
    dsimp only [savedRegs96]; sep_cancel
  · sym_steps to 0x30; rw [and_mod16_eq]
    sym_branch hcbnz9
    · have hmod_ne0 : ct.length % 16 ≠ 0 := by intro hz; rw [hz] at hcbnz9; simp at hcbnz9
      refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbB hrbB => ?_
      refine Reaches.mono_pre ?_
        (aesDecBadLen_reaches heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
          dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail cap
          { rb0 with
            x8 := sretPtr, x0 := ctPtr, x1 := BitVec.ofNat 64 ct.length,
            x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } rbB
          hsp0 hsp_bound (by omega) (Or.inr hmod_ne0) (by rw [hrbB]) (by rw [hrbB]) (by subst hrbB; constructor <;> rfl))
      dsimp only [savedRegs96]; sep_cancel
    · have hct_ne0 : ct.length ≠ 0 := by intro hz; rw [hz] at hcbz1; simp at hcbz1
      have hmod0 : ct.length % 16 = 0 := by
        have hto := congrArg BitVec.toNat (by simpa using hcbnz9 : BitVec.ofNat 64 (ct.length % 16) = 0#64)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
      have hsplit_3912 : ptsToUninit ((rb0.sp - 4016#64) + 8#64) 3912 =
          (ptsToUninit ((rb0.sp - 4016#64) + 8#64) 8 ∗ ptsToUninit ((rb0.sp - 4016#64) + 16#64) 3904) := by
        change ptsToUninit ((rb0.sp - 4016#64) + 8#64) (8 + 3904) = _
        rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      sep_rw [Entails.of_eq hsplit_3912]
      dsimp only [featuresAesStorageSym]
      sym_steps to 0xa4
      refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbM hrbM => ?_
      refine Reaches.mono_pre ?_
        (aesDecFrom0a4_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr
          dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
          allocStack deallocStack cap hmemcpy hshim halloc hdealloc
          { rb0 with
            x8 := sretPtr, x0 := ctPtr, x1 := BitVec.ofNat 64 ct.length,
            x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } rbM
          hsp0 hsp_bound hcap hkey hiv (by omega) hct_lt hct_max hct_bnd hslots hphys
          (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
          (by rw [hrbM]; rfl) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
          (by subst hrbM; constructor <;> rfl))
      dsimp only [featuresAesStorageSym, savedRegs96, ptsToU64]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem aes_256_cbc_decrypt_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) := by
  intro rb0 cap hsp0 hcap
  dsimp only [aes256CbcDecryptSpec, AesHwStorageInv] at hcap ⊢
  refine reaches_pure_4th
    fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩ => ?_
  refine reaches_extract_storage (by sep_cancel; exact Entails.rfl) fun b hb => ?_
  have hcap_le : 4016 + Nat.max 256 (Nat.max allocStack deallocStack) ≤ cap :=
    Nat.le_trans (Nat.add_le_add_left
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_left deallocStack 48) (Nat.le_max_right _ _)⟩)
          (Nat.le_max_right _ _)⟩) 4016) hcap
  have hpost_inv : ∀ (r0 : MachineRegs) (b' : BitVec 8), (b' = 0xff#8 ∨ b' = 1#8) → ∀ pc',
      DecPost pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        .full dqCt dqKey dqIv b' ct keyBytes ivBytes physAvail slotsAvail r0 cap pc' ⊢
      (⌜pc' = r0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved r0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow r0.sp cap ∗
        (∃ₛ (physAvail' slotsAvail' : Nat),
          ⌜physAvail - mallocPhysCost ct.length ≤ physAvail' ∧
            slotsAvail - mallocSlotsCost ct.length ≤ slotsAvail'⌝ ∗
          (AesCbcDecResultOwn pl block sretPtr keyBytes ivBytes ct ∗
            ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
            (∃ₛ b'' : BitVec 8, ptsToU8 (pl.symAddr featuresAesStorageSym) .full b'' ∗ ⌜b'' = 0xff#8 ∨ b'' = 1#8⌝) ∗
            heap physAvail' slotsAvail'))) := by
    intro r0 b' hb' pc'
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Carbon.sepExists_mono fun p' => Carbon.sepExists_mono fun s' => sepConj_mono_right _ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ ?_))))
    exact Entails.trans (Carbon.pure_sepConj_intro_right hb' Entails.rfl)
      (sepExists_intro
        (fun b'' => ptsToU8 (pl.symAddr featuresAesStorageSym) .full b'' ∗ ⌜b'' = 0xff#8 ∨ b'' = 1#8⌝) b')
  rcases hb with rfl | rfl
  · sep_rw [dup_code_dec hc]
    let r0 : MachineRegs := { rb0 with
      x8 := sretPtr, x0 := ctPtr, x1 := BitVec.ofNat 64 ct.length,
      x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 }
    have hrb0 : rb0 = r0 := by
      cases rb0; dsimp only [r0] at hx8 hx0 hx1 hx2 hx3 hx4 hx5 ⊢
      subst hx8 hx0 hx1 hx2 hx3 hx4 hx5; rfl
    rw [hrb0]; clear hrb0
    sym_stack_alloc 4016
    have hsp_bound : 4016 ≤ rb0.sp.toNat := ‹4016 ≤ _›
    have hfp_align : (rb0.sp - 4016#64).toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
    sep_rw [Entails.of_eq (split_prologue_4016 rb0.sp)]
    sym_steps to 0x24
    simp only [BitVec.sub_sub, show (96#64 : BitVec 64) + 3920#64 = 4016#64 from rfl]
    sym_branch hcbz1
    · have hct0 : ct.length = 0 := by
        have hto := congrArg BitVec.toNat (by simpa using hcbz1 : BitVec.ofNat 64 ct.length = 0#64)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
      refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbB hrbB => ?_
      refine Reaches.conseq ?_ (hpost_inv r0 0xff#8 (Or.inl rfl))
        (aesDecBadLen_reaches heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
          .full dqCt dqKey dqIv 0xff#8 ct keyBytes ivBytes physAvail slotsAvail cap
          r0 rbB
          hsp0 hsp_bound (by omega) (Or.inl hct0) (by rw [hrbB]) (by rw [hrbB]) (by subst hrbB; constructor <;> rfl))
      dsimp only [savedRegs96]; sep_cancel
    · sym_steps to 0x30; rw [and_mod16_eq]
      sym_branch hcbnz9
      · have hmod_ne0 : ct.length % 16 ≠ 0 := by intro hz; rw [hz] at hcbnz9; simp at hcbnz9
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbB hrbB => ?_
        refine Reaches.conseq ?_ (hpost_inv r0 0xff#8 (Or.inl rfl))
          (aesDecBadLen_reaches heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
            .full dqCt dqKey dqIv 0xff#8 ct keyBytes ivBytes physAvail slotsAvail cap
            r0 rbB
            hsp0 hsp_bound (by omega) (Or.inr hmod_ne0) (by rw [hrbB]) (by rw [hrbB]) (by subst hrbB; constructor <;> rfl))
        dsimp only [savedRegs96]; sep_cancel
      · have hct_ne0 : ct.length ≠ 0 := by intro hz; rw [hz] at hcbz1; simp at hcbz1
        have hmod0 : ct.length % 16 = 0 := by
          have hto := congrArg BitVec.toNat (by simpa using hcbnz9 : BitVec.ofNat 64 (ct.length % 16) = 0#64)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
        have hven98 := hpl.ven_dec_98
        have hsplit_3912 : ptsToUninit ((rb0.sp - 4016#64) + 8#64) 3912 =
            (ptsToUninit ((rb0.sp - 4016#64) + 8#64) 8 ∗ ptsToUninit ((rb0.sp - 4016#64) + 16#64) 3904) := by
          change ptsToUninit ((rb0.sp - 4016#64) + 8#64) (8 + 3904) = _
          rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
        sep_rw [Entails.of_eq hsplit_3912]
        dsimp only [featuresAesStorageSym]
        sym_steps to 0x98
        sep_rw [Entails.of_eq (hheap_errno physAvail slotsAvail)]
        dsimp only [featuresAesStorageSym, featuresAesInitInnerSym] at hinit
        sym_call hinit
        refine reaches_pure_6th_drop2 fun hx0_one => ?_
        rw [hx0_one]
        sep_rw [Entails.of_eq (hheap_errno physAvail slotsAvail).symm]
        sym_steps to 0xa4
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbM hrbM => ?_
        have hbody := aesDecFrom0a4_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr
          .full dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
          allocStack deallocStack cap hmemcpy hshim halloc hdealloc
          r0 rbM
          hsp0 hsp_bound hcap_le hkey hiv (by omega) hct_lt hct_max hct_bnd hslots hphys
          (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
          (by rw [hrbM]; rfl) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
          (by subst hrbM; prove_cs_preserved)
        have hp1 := hpost_inv r0 1#8 (Or.inr rfl)
        dsimp only [featuresAesStorageSym] at hbody hp1 ⊢
        refine Reaches.conseq ?_ hp1 hbody
        dsimp only [savedRegs96, ptsToU64]; sep_cancel
  · have hok := aes_256_cbc_decrypt_hw1_core_ok hpl hc heap block sretPtr ctPtr keyPtr ivPtr
      .full dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack
      hmemcpy hshim halloc hdealloc rb0 cap hsp0 hcap_le
    dsimp only [aes256CbcDecryptHw1Spec] at hok
    have hperm_ok :
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
          (⌜rb0.x8 = sretPtr ∧ rb0.x0 = ctPtr ∧ rb0.x1 = BitVec.ofNat 64 ct.length ∧
            rb0.x2 = keyPtr ∧ rb0.x3 = 32#64 ∧ rb0.x4 = ivPtr ∧ rb0.x5 = 16#64 ∧
            keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
            ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧ ctPtr.toNat + ct.length < 2 ^ 64 ∧
            mallocSlotsCost ct.length ≤ slotsAvail ∧ mallocPhysCost ct.length ≤ physAvail⌝ ∗
          (ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
            ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
            heap physAvail slotsAvail))) =
        (⌜rb0.x8 = sretPtr ∧ rb0.x0 = ctPtr ∧ rb0.x1 = BitVec.ofNat 64 ct.length ∧
            rb0.x2 = keyPtr ∧ rb0.x3 = 32#64 ∧ rb0.x4 = ivPtr ∧ rb0.x5 = 16#64 ∧
            keyBytes.length = 32 ∧ ivBytes.length = 16 ∧
            ct.length < 2 ^ 63 ∧ ct.length ≤ maxReq ∧ ctPtr.toNat + ct.length < 2 ^ 64 ∧
            mallocSlotsCost ct.length ≤ slotsAvail ∧ mallocPhysCost ct.length ≤ physAvail⌝ ∗
          (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
            (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
              ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
              ptsTo ivPtr dqIv ivBytes ∗ heap physAvail slotsAvail))) := by sep_perm
    rw [hperm_ok] at hok
    exact Reaches.conseq
      (Carbon.pure_sepConj_intro_left
        ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hkey, hiv, hct_lt, hct_max, hct_bnd, hslots, hphys⟩
        (by sep_perm))
      (hpost_inv rb0 1#8 (Or.inr rfl)) hok

/-- `aes256CbcDecryptAtom` satisfies `aes256CbcDecryptHw1Spec` when `STORAGE = 1#8` (`0-sorry`). -/
theorem aes_256_cbc_decrypt_hw1_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqSt dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes
        maxReq physAvail slotsAvail allocStack deallocStack) :=
  aes_256_cbc_decrypt_hw1_core_ok hpl hc heap block sretPtr ctPtr keyPtr ivPtr
    dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
    allocStack deallocStack hmemcpy hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hdealloc

/-- Symbol-addressed `STORAGE = 1#8` corollary for `aes_256_cbc_decrypt`. -/
theorem aes_256_cbc_decrypt_hw1_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqSt dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptHw1Spec pl heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ctPtr keyPtr ivPtr dqSt dqCt dqKey dqIv ct keyBytes ivBytes
        maxReq physAvail slotsAvail allocStack deallocStack) := by
  rw [hpl.sym_aes_cbc_decrypt]
  exact aes_256_cbc_decrypt_hw1_atom_ok hpl hc heap block sretPtr ctPtr keyPtr ivPtr
    dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
    allocStack deallocStack hmemcpy hshim halloc hdealloc

/-- Lazy-init `AbiCallOk` for `aes256CbcDecryptAtom` under `AesHwStorageInv pl` (`0-sorry`). -/
theorem aes_256_cbc_decrypt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack 48) :=
  aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack deallocStack
    hmemcpy hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hdealloc hinit

/-- Lazy-init `AbiCallOk` for `aes256CbcDecryptAtom` up to `MAX_MALLOC_REQ` over uninitialized
`rdlAllocSpec` on `pl.symAddr rustAllocZeroedSym`. -/
theorem aes_256_cbc_decrypt_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack deallocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcDecryptAtom.id) ctx
      (aes256CbcDecryptSpec pl heap block sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail
        allocStack deallocStack 48) := by
  rw [← rdlAllocUninitSpec_eq_rdlAllocSpec] at halloc
  exact aes_256_cbc_decrypt_core_ok hpl hc heap heapCore block hheap_errno
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    MAX_MALLOC_REQ physAvail slotsAvail allocStack deallocStack
    hmemcpy hshim halloc hdealloc hinit

/-- Symbol-addressed turnkey `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_decrypt`
    instantiated against `MallocngIface`, `MuslRustLeavesPlacement`, and `RuntimeSatisfiesModule`. -/
@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_decrypt"]
theorem aes_256_cbc_decrypt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail
        (Nat.max 48 callocStack) m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  have hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs =>
      AbiCallOk.mono_ctx
        (Entails.trans hleaves
          (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
        (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack
    hrt_ctx hcalloc
  have hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr ct.length p s m.freeStackNeed) :=
    fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx
  exact aes_256_cbc_decrypt_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) m.freeStackNeed
    hmemcpy hshim halloc hdealloc hinit

/-- Symbol-addressed `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_decrypt` up to
`MAX_MALLOC_REQ` over uninitialized `rdlAllocSpec` on `pl.symAddr rustAllocZeroedSym`. -/
theorem aes_256_cbc_decrypt_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (hm_ctx : ctx ⊢ m.Ctx)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64) (dqCt dqKey dqIv : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcDecryptSym) ctx
      (aes256CbcDecryptSpec pl m.Heap m.Block sretPtr ctPtr keyPtr ivPtr
        dqCt dqKey dqIv ct keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail
        allocStack m.freeStackNeed 48) := by
  rw [hpl.sym_aes_cbc_decrypt]
  have hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs =>
      AbiCallOk.mono_ctx
        (Entails.trans hleaves
          (Entails.trans (MuslRustLeavesCtx_allocDeps pl) (by unfold MuslAllocDepsCtx; sep_cancel)))
        (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr ct.length p s m.freeStackNeed) :=
    fun ptr p s => hrt.rust_dealloc_block_ok m ptr ct.length p s hrt_ctx hm_ctx
  exact aes_256_cbc_decrypt_uninit_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ctPtr keyPtr ivPtr dqCt dqKey dqIv ct keyBytes ivBytes
    physAvail slotsAvail allocStack m.freeStackNeed
    hmemcpy hshim halloc hdealloc hinit

end LibsignalBinary.Proofs.Crypto.Aes.CbcDec
