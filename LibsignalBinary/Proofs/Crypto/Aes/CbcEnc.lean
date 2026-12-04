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
import LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops
import LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody

/-!
# Hardware ARMv8 AES-256-CBC Encryption (`LibsignalBinary.Proofs.Crypto.Aes.CbcEnc`)

Proves layout-generic `AbiCallOk` contracts in `GeneratedLean.ProtocolAtoms`
([LibsignalBinary](../../../../README.md))
for
`signal_crypto::aes_cbc::aes_256_cbc_encrypt` (`aes256CbcEncryptAtom`, `293` insns):
1. `aes_256_cbc_encrypt_hw1_atom_ok` / `aes_256_cbc_encrypt_hw1_uninit_atom_ok`,
2. `aes_256_cbc_encrypt_atom_ok` / `aes_256_cbc_encrypt_uninit_atom_ok`,
3. `aes_256_cbc_encrypt_sym_ok` / `aes_256_cbc_encrypt_uninit_sym_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEnc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow ptsTo ptsToUninit ptsToU8
  sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (ErrnoOwn memcpyUninitSpec memsetUninitSpec
  MuslRustLeavesPlacement MuslRustLeavesCtx muslRust_memset_uninit_ok
  MuslRustLeavesCtx_allocDeps MuslAllocDepsCtx memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec)
open CryptoGames.AES256 (aes256Enc)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym featuresAesInitInnerSym
  AesHwStorageInv featuresAesInitInnerHwSpec
  featuresAesInitInnerHwSpec_frameX16 featuresAesInitInnerHwSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (sp_sub_mod16)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSym aes256CbcEncryptAtom
  AesCbcPlacement AesCbcHwCtx aes256CbcEncryptHw1Spec aes256CbcEncryptSpec)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops (ctx_enc_code
  reaches_pure_4th reaches_apply_bupd split_prologue_4336 forget_prologue_str)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody (rdlAllocUninitSpec
  rdlAllocUninitSpec_eq_rdlAllocSpec abiCallOk_rdlAllocUninit_of_zeroed
  reaches_bind_regs enc_from_0x320_reaches)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)

attribute [local simp]
  featuresAesInitInnerHwSpec_frameX16 featuresAesInitInnerHwSpec_frameX30

attribute [local irreducible] aes256Enc

/-! ## Public `AbiCallOk` Contracts (`STORAGE = 1#8`, Lazy-Init, & Symbol-Addressed) -/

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

private theorem dup_code_enc {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hc : ctx ⊢ AesCbcHwCtx pl) :
    ctx ⊢ CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx := by
  have hd : ctx ⊢ ctx ∗ ctx := by sep_cancel
  exact Entails.trans hd (sepConj_mono_left _ (ctx_enc_code hc))

private theorem intro_pure_4th {A B C P R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ A ∗ B ∗ C ∗ R) :
    P ⊢ A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R) :=
  Entails.trans (Carbon.pure_sepConj_intro_left hφ h) (by sep_perm)

private theorem aes_256_cbc_encrypt_hw1_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack) := by
  have hcode_enc := ctx_enc_code hc
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [aes256CbcEncryptHw1Spec]
  refine reaches_pure_4th
    fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hkey, hiv, hout63, houtMax, hptBnd, hslots, hphys⟩ => ?_
  have hrb0 : rb0 =
      { rb0 with
        x8 := sretPtr, x0 := ptPtr, x1 := BitVec.ofNat 64 pt.length,
        x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } := by
    cases rb0; dsimp only at hx8 hx0 hx1 hx2 hx3 hx4 hx5 ⊢
    subst hx8 hx0 hx1 hx2 hx3 hx4 hx5; rfl
  rw [hrb0]; clear hrb0
  sym_stack_alloc 4336
  have hsp_bound : 4336 ≤ rb0.sp.toNat := ‹4336 ≤ _›
  sep_rw [Entails.of_eq (split_prologue_4336 rb0.sp)]
  dsimp only [featuresAesStorageSym]
  sym_steps to 0x320
  refine reaches_apply_bupd (forget_prologue_str rb0.sp) (by sep_cancel; exact Entails.rfl) ?_
  sep_rw [dup_code_enc hc]
  refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbM hrbM => ?_
  have hbody := enc_from_0x320_reaches hpl hc heap block sretPtr ptPtr keyPtr ivPtr
    dqSt dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack
    (4336 + Nat.max 256 allocStack) hmemcpy hmemset hshim halloc
    { rb0 with
      x8 := sretPtr, x0 := ptPtr, x1 := BitVec.ofNat 64 pt.length,
      x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } rbM
    hsp0 hsp_bound (Nat.le_refl _) hkey hiv hout63 houtMax hptBnd hslots hphys
    (by rw [hrbM]; simp only [BitVec.sub_sub]; rfl)
    (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
    (by rw [hrbM]) (by rw [hrbM]; rfl) (by rw [hrbM])
    (by rw [hrbM]; constructor <;> rfl)
  dsimp only [featuresAesStorageSym] at hbody
  refine Reaches.mono_pre ?_ hbody
  sep_perm

private theorem aes_256_cbc_encrypt_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) := by
  have hcode_enc := ctx_enc_code hc
  have hven314 := hpl.ven_enc_314
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [aes256CbcEncryptSpec, AesHwStorageInv]
  refine reaches_pure_4th
    fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hkey, hiv, hout63, houtMax, hptBnd, hslots, hphys⟩ => ?_
  refine reaches_extract_storage (by sep_cancel; exact Entails.rfl) fun b hb => ?_
  rcases hb with rfl | rfl
  · have hrb0 : rb0 =
        { rb0 with
          x8 := sretPtr, x0 := ptPtr, x1 := BitVec.ofNat 64 pt.length,
          x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } := by
      cases rb0; dsimp only at hx8 hx0 hx1 hx2 hx3 hx4 hx5 ⊢
      subst hx8 hx0 hx1 hx2 hx3 hx4 hx5; rfl
    rw [hrb0]; clear hrb0
    sym_stack_alloc 4336
    have hsp_bound : 4336 ≤ rb0.sp.toNat := ‹4336 ≤ _›
    have hfp_align : (rb0.sp - 4336#64).toNat % 16 = 0 :=
      sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
    sep_rw [Entails.of_eq (split_prologue_4336 rb0.sp)]
    dsimp only [featuresAesStorageSym]
    sym_steps
    simp only [BitVec.sub_sub]
    change _ = _ at *
    rw [show (96#64 : BitVec 64) + 4096#64 + 144#64 = 4336#64 from rfl]
    sep_rw [Entails.of_eq (hheap_errno physAvail slotsAvail)]
    dsimp only [featuresAesStorageSym, featuresAesInitInnerSym] at hinit
    sym_call hinit
    refine reaches_pure_4th fun hx0_one => ?_
    rw [hx0_one]
    sep_rw [Entails.of_eq (hheap_errno physAvail slotsAvail).symm]
    sym_steps to 0x320
    refine reaches_apply_bupd (forget_prologue_str rb0.sp) (by sep_cancel; exact Entails.rfl) ?_
    sep_rw [dup_code_enc hc]
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbM hrbM => ?_
    have hcap_le : 4336 + Nat.max 256 allocStack ≤ 4336 + Nat.max 256 (Nat.max allocStack 48) :=
      Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) 4336
    have hbody := enc_from_0x320_reaches hpl hc heap block sretPtr ptPtr keyPtr ivPtr
      .full dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack
      (4336 + Nat.max 256 (Nat.max allocStack 48)) hmemcpy hmemset hshim halloc
      { rb0 with
        x8 := sretPtr, x0 := ptPtr, x1 := BitVec.ofNat 64 pt.length,
        x2 := keyPtr, x3 := 32#64, x4 := ivPtr, x5 := 16#64 } rbM
      hsp0 hsp_bound hcap_le hkey hiv hout63 houtMax hptBnd hslots hphys
      (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM])
      (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl) (by rw [hrbM])
      (by
        rw [hrbM]; clear hrbM
        repeat cases ‹Carbon.CalleeSavedPreserved _ _›
        dsimp only at *
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [*])
    dsimp only [featuresAesStorageSym] at hbody ⊢
    refine Reaches.mono_pre ?_ hbody
    sep_perm
  · have hcap_le : 4336 + Nat.max 256 allocStack ≤ 4336 + Nat.max 256 (Nat.max allocStack 48) :=
      Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) 4336
    have hok := aes_256_cbc_encrypt_hw1_core_ok hpl hc heap block sretPtr ptPtr keyPtr ivPtr
      .full dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack
      hmemcpy hmemset hshim halloc rb0 (4336 + Nat.max 256 (Nat.max allocStack 48)) hsp0
      hcap_le
    dsimp only [aes256CbcEncryptHw1Spec] at hok
    exact Reaches.mono_pre
      (intro_pure_4th
        ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hkey, hiv, hout63, houtMax, hptBnd, hslots, hphys⟩
        (by sep_perm))
      hok

/-- `aes256CbcEncryptAtom` satisfies `aes256CbcEncryptHw1Spec` (`STORAGE = 1#8`, fractional `dqSt`). -/
theorem aes_256_cbc_encrypt_hw1_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
        pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack) :=
  aes_256_cbc_encrypt_hw1_core_ok hpl hc heap block sretPtr ptPtr keyPtr ivPtr
    dqSt dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack
    hmemcpy hmemset hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc)

/-- Uninitialized-allocation `STORAGE = 1#8` contract up to `MAX_MALLOC_REQ`. -/
theorem aes_256_cbc_encrypt_hw1_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptHw1Spec heap block (pl.symAddr featuresAesStorageSym)
        sretPtr ptPtr keyPtr ivPtr dqSt dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack) := by
  rw [← rdlAllocUninitSpec_eq_rdlAllocSpec] at halloc
  exact aes_256_cbc_encrypt_hw1_core_ok hpl hc heap block sretPtr ptPtr keyPtr ivPtr
    dqSt dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack
    hmemcpy hmemset hshim halloc

/-- Lazy-init `AbiCallOk` for `aes256CbcEncryptAtom` under `AesHwStorageInv pl` (`0xff#8` or `1#8`),
borrowing `ErrnoOwn` from `heap` via `hheap_errno` when `STORAGE = 0xff#8`. -/
theorem aes_256_cbc_encrypt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail allocStack 48) :=
  aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail allocStack
    hmemcpy hmemset hshim (abiCallOk_rdlAllocUninit_of_zeroed halloc) hinit

/-- Lazy-init `AbiCallOk` for `aes256CbcEncryptAtom` up to `MAX_MALLOC_REQ` over uninitialized
`rdlAllocSpec` on `pl.symAddr rustAllocZeroedSym`. -/
theorem aes_256_cbc_encrypt_uninit_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap heapCore : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hheap_errno : ∀ p s, heap p s = (ErrnoOwn ∗ heapCore p s))
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (physAvail slotsAvail allocStack : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.atomAddr aes256CbcEncryptAtom.id) ctx
      (aes256CbcEncryptSpec pl heap block sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) := by
  rw [← rdlAllocUninitSpec_eq_rdlAllocSpec] at halloc
  exact aes_256_cbc_encrypt_core_ok hpl hc heap heapCore block hheap_errno
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    MAX_MALLOC_REQ physAvail slotsAvail allocStack hmemcpy hmemset hshim halloc hinit

/-- Symbol-addressed turnkey `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_encrypt`
instantiated against `MallocngIface`, `MuslRustLeavesPlacement`, and `RuntimeSatisfiesModule`. -/
@[fn_spec "_RNvNtCs9gJywVhUl3q_13signal_crypto7aes_cbc19aes_256_cbc_encrypt"]
theorem aes_256_cbc_encrypt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes maxReq physAvail slotsAvail
        (Nat.max 48 callocStack) 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  have hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx
      (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
        (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)
  have hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    muslRust_memset_uninit_ok hmusl hleaves
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  have halloc := hrt.rust_alloc_zeroed_ok m.Heap m.Block maxReq physAvail slotsAvail callocStack
    hrt_ctx hcalloc
  exact aes_256_cbc_encrypt_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    maxReq physAvail slotsAvail (Nat.max 48 callocStack) hmemcpy hmemset hshim halloc hinit

/-- Symbol-addressed `AbiCallOk` for `signal_crypto::aes_cbc::aes_256_cbc_encrypt` up to
`MAX_MALLOC_REQ` over uninitialized `rdlAllocSpec` on `pl.symAddr rustAllocZeroedSym`. -/
theorem aes_256_cbc_encrypt_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (hc : ctx ⊢ AesCbcHwCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (m : MallocngIface onExit pl) (sretPtr ptPtr keyPtr ivPtr : BitVec 64)
    (dqPt dqKey dqIv : Dfrac) (pt keyBytes ivBytes : List (BitVec 8))
    (physAvail slotsAvail allocStack : Nat)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStack))
    (hinit : AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl 0xff#8)) :
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr
        dqPt dqKey dqIv pt keyBytes ivBytes MAX_MALLOC_REQ physAvail slotsAvail allocStack 48) := by
  rw [hpl.sym_aes_cbc_encrypt]
  have hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
    fun dq srcBs => AbiCallOk.mono_ctx
      (Entails.trans hleaves (Entails.trans (MuslRustLeavesCtx_allocDeps pl)
        (by unfold MuslAllocDepsCtx; sep_cancel)))
      (memcpy_uninit_sym_ok dq srcBs hmusl.sym_memcpy)
  have hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    muslRust_memset_uninit_ok hmusl hleaves
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  exact aes_256_cbc_encrypt_uninit_atom_ok hpl hc m.Heap m.HeapCore m.Block m.heap_eq_errno_sep
    sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv pt keyBytes ivBytes
    physAvail slotsAvail allocStack hmemcpy hmemset hshim halloc hinit

end LibsignalBinary.Proofs.Crypto.Aes.CbcEnc
