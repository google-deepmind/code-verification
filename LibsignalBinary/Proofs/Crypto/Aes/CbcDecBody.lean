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
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecLoops

/-!
# Hardware ARMv8 AES-256-CBC Decryption Setup & Loop Dispatch (`LibsignalBinary.Proofs.Crypto.Aes.CbcDecBody`)

Proves the key expansion, union-padding materialization, 5-`memcpy` `Decryptor<Aes256>` frame
construction, output-buffer allocation, 17-division magic multiplier, and dispatch into the 17-block and
1-block hardware loops (`+0x00a4..+0x05d0`) for `aes256CbcDecryptAtom` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDecBody

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow CalleeSavedPreserved
  ptsTo ptsToUninit ptsToU8 ptsToU64 ptsToU128
  sepConj_assoc sepConj_mono sepConj_mono_left bupd_mono bupd_intro bupd_frame_r bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym rustDeallocSym
  rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoGames.AES256 (aes256Dec)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  armv8InvExpandedKeysAtom sp_sub_mod16 leBytes128_eq_u128ToBytesLE
  u128ToBytesLE_length u128ToBytesLE_bytesToU128LE roundKeys15At_eq_ptsTo
  armv8InvExpandedKeys15UninitSpec_frameX16 armv8InvExpandedKeys15UninitSpec_frameX30
  armv8_inv_expanded_keys15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8_expand_key15_uninit_atom_ok
  armv8ExpandKey15UninitSpec_frameX16 armv8ExpandKey15UninitSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcDecryptAtom AesCbcPlacement AesCbcHwCtx cbcChainAt cbcPrefixBytes)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody (
  rdlAllocUninitSpec rdlAllocUninitSpec_frameX16 rdlAllocUninitSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17 (
  ptr_off_toNat_eq sp_frame_off_le align16_or8_eq_add8 div17_magic_nat
  reaches_bind_regs reaches_apply_bupd)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecLoops (
  cbcDecPar17Phase_reaches cbcDecRem1Phase_reaches)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecTail (
  CsPreserved DecPost savedRegs96 ctx_inv_code ctx_expand_ctx
  reaches_materialize_uninit reaches_pure_5th lsr4_eq lsl4_eq aesDecUnpadExit_reaches)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  bytesToU128LE u128ToBytesLE armv8ExpandKey armv8InvExpandedKeys roundKeys15At roundKeys15Bytes)

attribute [local simp]
  armv8ExpandKey15UninitSpec_frameX16 armv8ExpandKey15UninitSpec_frameX30
  armv8InvExpandedKeys15UninitSpec_frameX16 armv8InvExpandedKeys15UninitSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocUninitSpec_frameX16 rdlAllocUninitSpec_frameX30
  freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30

attribute [local irreducible] aes256Dec

/-! ## 3. Hardware Key Setup, Buffer Allocation, & Loop Dispatch (`+0x00a4..+0x05d0`) -/

private theorem roundKeys15Bytes_length (rk : Vector (BitVec 128) 15) :
    (roundKeys15Bytes rk).length = 240 := by
  dsimp only [roundKeys15Bytes]
  have hmap : ∀ l : List (BitVec 128), (l.map u128ToBytesLE).flatten.length = 16 * l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [u128ToBytesLE, ih]; omega
  rw [hmap]; simp

private theorem leBytes128_split64 (v : BitVec 128) :
    Arm64.leBytes128 v = Arm64.leBytes64 (v.truncate 64) ++ Arm64.leBytes64 ((v >>> 64).truncate 64) := by
  have hlo : BitVec.extractLsb' 0 64 v = v.truncate 64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  have hhi : BitVec.extractLsb' 64 64 v = (v >>> 64).truncate 64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]
  dsimp only [Arm64.leBytes128, Arm64.leBytes64, List.append]
  rw [hlo, hhi]

private theorem unfold_2688_rk (fp : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (fp + 2688#64) .full ek =
      (ptsTo (fp + 2688#64) .full (Arm64.leBytes128 ek[0]) ∗ ptsTo (fp + 2704#64) .full (Arm64.leBytes128 ek[1]) ∗
       ptsTo (fp + 2720#64) .full (Arm64.leBytes128 ek[2]) ∗ ptsTo (fp + 2736#64) .full (Arm64.leBytes128 ek[3]) ∗
       ptsTo (fp + 2752#64) .full (Arm64.leBytes128 ek[4]) ∗ ptsTo (fp + 2768#64) .full (Arm64.leBytes128 ek[5]) ∗
       ptsTo (fp + 2784#64) .full (Arm64.leBytes128 ek[6]) ∗ ptsTo (fp + 2800#64) .full (Arm64.leBytes128 ek[7]) ∗
       ptsTo (fp + 2816#64) .full (Arm64.leBytes128 ek[8]) ∗ ptsTo (fp + 2832#64) .full (Arm64.leBytes128 ek[9]) ∗
       ptsTo (fp + 2848#64) .full (Arm64.leBytes128 ek[10]) ∗ ptsTo (fp + 2864#64) .full (Arm64.leBytes128 ek[11]) ∗
       ptsTo (fp + 2880#64) .full (Arm64.leBytes128 ek[12]) ∗ ptsTo (fp + 2896#64) .full (Arm64.leBytes128 ek[13]) ∗
       ptsTo (fp + 2912#64) .full (Arm64.leBytes128 ek[14])) := by
  dsimp only [roundKeys15At, ptsToU128]; simp only [BitVec.add_assoc]; rfl

private theorem unfold_2208_rk_pairs (fp : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (fp + 2208#64) .full ek =
      (ptsTo (fp + 2208#64) .full (Arm64.leBytes128 ek[0] ++ Arm64.leBytes128 ek[1]) ∗
       ptsTo (fp + 2240#64) .full (Arm64.leBytes128 ek[2]) ∗
       ptsTo (fp + 2256#64) .full (Arm64.leBytes128 ek[3] ++ Arm64.leBytes128 ek[4]) ∗
       ptsTo (fp + 2288#64) .full (Arm64.leBytes128 ek[5]) ∗ ptsTo (fp + 2304#64) .full (Arm64.leBytes128 ek[6]) ∗
       ptsTo (fp + 2320#64) .full (Arm64.leBytes128 ek[7]) ∗ ptsTo (fp + 2336#64) .full (Arm64.leBytes128 ek[8]) ∗
       ptsTo (fp + 2352#64) .full (Arm64.leBytes128 ek[9]) ∗ ptsTo (fp + 2368#64) .full (Arm64.leBytes128 ek[10]) ∗
       ptsTo (fp + 2384#64) .full (Arm64.leBytes128 ek[11]) ∗ ptsTo (fp + 2400#64) .full (Arm64.leBytes128 ek[12]) ∗
       ptsTo (fp + 2416#64) .full (Arm64.leBytes128 ek[13]) ∗ ptsTo (fp + 2432#64) .full (Arm64.leBytes128 ek[14])) := by
  have hp128 : ∀ (a : BitVec 64) (x y : BitVec 128),
      ptsTo a .full (Arm64.leBytes128 x ++ Arm64.leBytes128 y) =
        (ptsTo a .full (Arm64.leBytes128 x) ∗ ptsTo (a + 16#64) .full (Arm64.leBytes128 y)) := fun a x y => by
    rw [ptsTo_append (by simp [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]),
        leBytes128_eq_u128ToBytesLE, u128ToBytesLE_length]
  dsimp only [roundKeys15At, ptsToU128]; simp only [hp128, BitVec.add_assoc, sepConj_assoc]; rfl

private theorem split_2208_240 (fp : BitVec 64) :
    ptsToUninit (fp + 2208#64) 240 =
      (ptsToUninit (fp + 2208#64) 32 ∗ ptsToUninit (fp + 2240#64) 16 ∗ ptsToUninit (fp + 2256#64) 32 ∗
       ptsToUninit (fp + 2288#64) 16 ∗ ptsToUninit (fp + 2304#64) 16 ∗ ptsToUninit (fp + 2320#64) 16 ∗
       ptsToUninit (fp + 2336#64) 16 ∗ ptsToUninit (fp + 2352#64) 16 ∗ ptsToUninit (fp + 2368#64) 16 ∗
       ptsToUninit (fp + 2384#64) 16 ∗ ptsToUninit (fp + 2400#64) 16 ∗ ptsToUninit (fp + 2416#64) 16 ∗
       ptsToUninit (fp + 2432#64) 16) := by
  rw [show (240 : Nat) = 32 + (16 + (32 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem split_workspace_3904 (fp : BitVec 64) :
    ptsToUninit (fp + 16#64) 3904 =
      (ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968 ∗
       ptsToUninit (fp + 1248#64) 960 ∗ ptsToUninit (fp + 2208#64) 240 ∗
       ptsToUninit (fp + 2448#64) 240 ∗ ptsToUninit (fp + 2688#64) 240 ∗
       ptsToUninit (fp + 2928#64) 480 ∗ ptsToUninit (fp + 3408#64) 480 ∗
       ptsToUninit (fp + 3888#64) 16 ∗ ptsToUninit (fp + 3904#64) 16) := by
  rw [show (3904 : Nat) = 264 + (968 + (960 + (240 + (240 + (240 + (480 + (480 + (16 + 16)))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem pack_2208_keys (fp : BitVec 64) (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15At (fp + 2688#64) .full ek ∗ roundKeys15At (fp + 2208#64) .full ek ∗
     roundKeys15At (fp + 2448#64) .full dk) ⊢
    |==> (ptsToUninit (fp + 2688#64) 240 ∗ ptsTo (fp + 2208#64) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk)) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo]
  have hm : (ptsTo (fp + 2208#64) .full (roundKeys15Bytes ek) ∗ ptsTo (fp + 2448#64) .full (roundKeys15Bytes dk)) =
      ptsTo (fp + 2208#64) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk) := by
    rw [ptsTo_append (by rw [roundKeys15Bytes_length, roundKeys15Bytes_length]; decide),
        roundKeys15Bytes_length, BitVec.add_assoc]; rfl
  rw [hm]
  have hu : ptsTo (fp + 2688#64) .full (roundKeys15Bytes ek) ⊢ |==> ptsToUninit (fp + 2688#64) 240 := by
    have h := ptsTo_uninit_of_full (fp + 2688#64) (roundKeys15Bytes ek); rwa [roundKeys15Bytes_length] at h
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

private theorem repack_workspace_3632 (fp : BitVec 64) :
    (ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968 ∗
     ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗
     ptsToUninit (fp + 2208#64) 480 ∗ ptsToUninit (fp + 2688#64) 240 ∗
     ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480) =
    (ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976 ∗
     ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168 ∗
     ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224 ∗
     ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480) := by
  have h1 : (ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968) =
      (ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976) := by
    have a : ptsToUninit (fp + 16#64) 1232 = (ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968) := by
      change ptsToUninit (fp + 16#64) (264 + 968) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    have b : ptsToUninit (fp + 16#64) 1232 = (ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976) := by
      change ptsToUninit (fp + 16#64) (256 + 976) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    exact a.symm.trans b
  have h2 : (ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗ ptsToUninit (fp + 2208#64) 480) =
      (ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168) := by
    have a : ptsToUninit (fp + 1248#64) 1440 =
        (ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗ ptsToUninit (fp + 2208#64) 480) := by
      rw [show (1440 : Nat) = 8 + (952 + 480) from rfl]; repeat rw [ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have b : ptsToUninit (fp + 1248#64) 1440 = (ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168) := by
      change ptsToUninit (fp + 1248#64) (272 + 1168) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    exact a.symm.trans b
  have h3 : ptsToUninit (fp + 2688#64) 240 = (ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224) := by
    change ptsToUninit (fp + 2688#64) (16 + 224) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  let tail4 := ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224 ∗
    ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480
  have step3 : (ptsToUninit (fp + 2688#64) 240 ∗ ptsToUninit (fp + 2928#64) 240 ∗
      ptsToUninit (fp + 3408#64) 480) = tail4 := by
    rw [h3, sepConj_assoc]
  let tail6 := ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168 ∗ tail4
  have step2 : (ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗
      ptsToUninit (fp + 2208#64) 480 ∗ ptsToUninit (fp + 2688#64) 240 ∗
      ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480) = tail6 := by
    rw [step3]
    have hp : (ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗
        ptsToUninit (fp + 2208#64) 480 ∗ tail4) =
      ((ptsToUninit (fp + 1248#64) 8 ∗ ptsToUninit (fp + 1256#64) 952 ∗
        ptsToUninit (fp + 2208#64) 480) ∗ tail4) := by sep_perm
    rw [hp, h2, sepConj_assoc]
  rw [step2]
  have hp1 : (ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968 ∗ tail6) =
      ((ptsToUninit (fp + 16#64) 264 ∗ ptsToUninit (fp + 280#64) 968) ∗ tail6) := by sep_perm
  rw [hp1, h1, sepConj_assoc]

set_option maxHeartbeats 400000 in
private theorem aesDecDispatchLoops_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr outPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (_maxReq physAvail slotsAvail allocStack deallocStack cap : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (rb0 rbD : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat)
    (hcap : 4016 + Nat.max 256 (Nat.max allocStack deallocStack) ≤ cap)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hnb : ¬ (ct.length = 0 ∨ ct.length % 16 ≠ 0))
    (hct_lt : ct.length < 2 ^ 63) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
    (hout_ne0 : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64)
    (hd_sp : rbD.sp = rb0.sp - 4016#64) (hd_x19 : rbD.x19 = BitVec.ofNat 64 ct.length)
    (hd_x20 : rbD.x20 = outPtr) (hd_x21 : rbD.x21 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym))
    (hd_x23 : rbD.x23 = (rb0.sp - 4016#64) + 1248#64) (hd_x24 : rbD.x24 = (rb0.sp - 4016#64) + 2928#64)
    (hd_x25 : rbD.x25 = ctPtr) (hd_x29 : rbD.x29 = rb0.sp - 96#64) (hd_cs : CsPreserved rb0 rbD) :
    let fp := rb0.sp - 4016#64
    let dk := armv8InvExpandedKeys (armv8ExpandKey keyBytes)
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x1c0#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbD ∗ StackBelow fp (cap - 4016) ∗
        ptsToU64 fp .full 0#64 ∗ ptsToU64 (fp + 8#64) .full sretPtr ∗
        ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976 ∗
        ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168 ∗
        ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224 ∗
        ptsToUninit (fp + 2928#64) 240 ∗ roundKeys15At (fp + 3168#64) .full dk ∗
        ptsToUninit (fp + 3408#64) 480 ∗ ptsToU128 (fp + 3888#64) .full (bytesToU128LE ivBytes) ∗
        ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗ ptsToUninit outPtr ct.length ∗ block outPtr ct.length ∗
        heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8)
      (DecPost pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail rb0 cap) := by
  intro fp dk
  let numBlocks := ct.length / 16
  have hct_eq : ct.length = 16 * numBlocks := by
    have h0 : ct.length ≠ 0 ∧ ct.length % 16 = 0 :=
      ⟨fun h => hnb (Or.inl h), Classical.not_not.mp fun h => hnb (Or.inr h)⟩
    dsimp [numBlocks]; omega
  have hnb_pos : 0 < numBlocks := by have : ct.length ≠ 0 := fun h => hnb (Or.inl h); omega
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hrbD : rbD = { rbD with
      sp := fp, x19 := BitVec.ofNat 64 ct.length, x20 := outPtr,
      x21 := Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym),
      x23 := fp + 1248#64, x24 := fp + 2928#64, x25 := ctPtr, x29 := rb0.sp - 96#64 } := by
    cases rbD; dsimp only at hd_sp hd_x19 hd_x20 hd_x21 hd_x23 hd_x24 hd_x25 hd_x29 ⊢
    subst hd_sp hd_x19 hd_x20 hd_x21 hd_x23 hd_x24 hd_x25 hd_x29; rfl
  rw [hrbD]; clear hrbD
  dsimp only [featuresAesStorageSym, ptsToU64]
  sym_steps to 0x1ec
  have hx22_eq :
      BitVec.truncate 64
        ((BitVec.zeroExtend 128 (BitVec.ofNat 64 ct.length) * 17361641481138401521#128) >>> 64) >>> 8 =
      BitVec.ofNat 64 (numBlocks / 17) := by
    apply BitVec.eq_of_toNat_eq
    have hc_mod : (BitVec.ofNat 64 ct.length).toNat = 16 * numBlocks := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hct_eq]
    have hmul_lt : (16 * numBlocks) * 17361641481138401521 < 2 ^ 128 := by omega
    have hshr_lt : ((16 * numBlocks) * 17361641481138401521) / 2 ^ 64 < 2 ^ 64 := by omega
    rw [BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ushiftRight, BitVec.toNat_mul,
        BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hc_mod,
        Nat.mod_eq_of_lt (by omega : 16 * numBlocks < 2 ^ 128),
        show (17361641481138401521#128 : BitVec 128).toNat = 17361641481138401521 from rfl,
        Nat.mod_eq_of_lt hmul_lt]
    repeat rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hshr_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : numBlocks / 17 < 2 ^ 64)]
    exact div17_magic_nat (by omega)
  have hx28_eq :
      BitVec.ofNat 64 (numBlocks / 17) + (BitVec.ofNat 64 (numBlocks / 17) <<< 4) =
      BitVec.ofNat 64 (17 * (numBlocks / 17)) := by
    rw [lsl4_eq (by omega), ← BitVec.ofNat_add]; congr 1; omega
  rw [lsr4_eq (by omega), show ct.length / 16 = numBlocks from rfl, hx22_eq, hx28_eq]
  sym_branch hblo
  · exfalso
    have hlt_blo : (BitVec.ofNat 64 numBlocks).toNat < (BitVec.ofNat 64 (17 * (numBlocks / 17))).toNat := by
      simpa [BitVec.lt_def] using hblo
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt_blo
    have := Nat.mul_div_le numBlocks 17; omega
  · refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbI hrbI => ?_
    have hi_x22 : rbI.x22 = BitVec.ofNat 64 ((ct.length / 16) / 17) := by rw [hrbI]
    have hi_x28 : rbI.x28 = BitVec.ofNat 64 (17 * (numBlocks / 17)) := by rw [hrbI]
    have hi_x27 : rbI.x27 = BitVec.ofNat 64 (numBlocks % 17) := by
      have hstep : rbI.x27 = BitVec.ofNat 64 numBlocks - BitVec.ofNat 64 (17 * (numBlocks / 17)) := by rw [hrbI]
      rw [hstep]; apply BitVec.eq_of_toNat_eq
      have hle : (BitVec.ofNat 64 (17 * (numBlocks / 17))).toNat ≤ (BitVec.ofNat 64 numBlocks).toNat := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact Nat.mul_div_le numBlocks 17
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbI ∗ StackBelow fp (cap - 4016) ∗
        ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
        ptsTo ctPtr dqCt ct ∗ roundKeys15At (fp + 3168#64) .full dk ∗
        ptsToUninit outPtr ct.length ∗ ptsToU128 (fp + 3888#64) .full (bytesToU128LE ivBytes) ∗
        (ptsTo fp .full (Arm64.leBytes64 (BitVec.ofNat 64 numBlocks)) ∗
         ptsTo (fp + 8#64) .full (Arm64.leBytes64 sretPtr) ∗ ptsToUninit (fp + 272#64) 976 ∗
         ptsToUninit (fp + 1520#64) 1168 ∗ ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224 ∗
         ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480 ∗
         ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗ block outPtr ct.length ∗
         heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
         ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
         ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8))
      (by dsimp only [featuresAesStorageSym]; sep_perm) ?_
    refine cbcDecPar17Phase_reaches hpl hc hmemcpy rb0.sp ctPtr outPtr dqCt ct keyBytes ivBytes (cap - 4016) _ _
      hsp0 hsp_bound hkey hiv hct_lt hct_bnd hout_bnd rb0 rbI
      (by rw [hrbI]) (by rw [hrbI]) (by rw [hrbI]) hi_x22 (by rw [hrbI]) (by rw [hrbI]) (by rw [hrbI])
      (by subst hrbI; cases hd_cs; dsimp only at *; constructor <;> first | rfl | assumption)
      fun rbE he_sp he_x19 he_x20 he_x23 he_x24 he_x25 he_x27 he_x28 _he_x29 hcsE => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbE ∗ StackBelow fp (cap - 4016) ∗
        ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗ ptsToUninit (fp + 2688#64) 16 ∗
        ptsTo ctPtr dqCt ct ∗ roundKeys15At (fp + 3168#64) .full dk ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * (numBlocks / 17))) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (17 * (numBlocks / 17))))
          (ct.length - 16 * (17 * (numBlocks / 17))) ∗
        ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * (numBlocks / 17)))) ∗
        (ptsTo (fp + 8#64) .full (Arm64.leBytes64 sretPtr) ∗ ptsToUninit (fp + 16#64) 256 ∗
         ptsToUninit (fp + 272#64) 976 ∗ ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168 ∗
         ptsToUninit (fp + 2704#64) 224 ∗ ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480 ∗
         ptsToUninit (fp + 3904#64) 16 ∗ savedRegs96 rb0 ∗ block outPtr ct.length ∗
         heap (physAvail - mallocPhysCost ct.length) (slotsAvail - mallocSlotsCost ct.length) ∗
         ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
         ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8))
      (by dsimp only [ptsToU64, numBlocks]; sep_perm) ?_
    refine cbcDecRem1Phase_reaches hpl hc rb0.sp ctPtr outPtr dqCt ct keyBytes ivBytes numBlocks (cap - 4016) _ _
      hsp0 hsp_bound hkey hiv hct_eq hct_lt rb0 rbE
      he_sp he_x19 he_x20 he_x23 he_x24 he_x25 (he_x27.trans hi_x27) (he_x28.trans hi_x28) hcsE
      fun rbF hf_sp hf_x19 hf_x20 _hf_x24 hf_x26 _hf_x29 hcsF => ?_
    have hfold_2912 :
        (ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976 ∗ ptsToUninit (fp + 1248#64) 272 ∗
         ptsToUninit (fp + 1520#64) 1168 ∗ ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224) =
        ptsToUninit (fp + 16#64) 2912 := by
      rw [show (2912 : Nat) = 256 + (976 + (272 + (1168 + (16 + 224)))) from rfl]
      repeat rw [ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    have hu_976 :
        (ptsToUninit (fp + 2928#64) 240 ∗ roundKeys15At (fp + 3168#64) .full dk ∗
         ptsToUninit (fp + 3408#64) 480 ∗
         ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct numBlocks))) ⊢
        |==> ptsToUninit (fp + 2928#64) 976 := by
      rw [roundKeys15At_eq_ptsTo]; dsimp only [ptsToU128]
      have m2 : ∀ {P Q P' Q' : SepProp}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
        fun h1 h2 => Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)
      have u_dk : ptsTo (fp + 3168#64) .full (roundKeys15Bytes dk) ⊢ |==> ptsToUninit (fp + 3168#64) 240 := by
        have h := ptsTo_uninit_of_full (fp + 3168#64) (roundKeys15Bytes dk); rwa [roundKeys15Bytes_length] at h
      refine Entails.trans (m2 (bupd_intro _) (m2 u_dk (m2 (bupd_intro _) (ptsTo_uninit_of_full _ _))))
        (bupd_mono (Entails.of_eq ?_))
      rw [show (976 : Nat) = 240 + (240 + (480 + 16)) from rfl]
      repeat rw [ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc]; rfl
    refine reaches_apply_bupd hu_976 (by sep_cancel; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hfold_2912]
    have hcsF0 : CsPreserved rb0 rbF := by
      cases hcsF; dsimp only at *; constructor <;> first | rfl | assumption
    have hcap16 : 4016 + Nat.max 16 deallocStack ≤ cap :=
      Nat.le_trans (Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_trans (by decide : 16 ≤ 256) (Nat.le_max_left _ _),
          Nat.le_trans (Nat.le_max_right allocStack deallocStack) (Nat.le_max_right 256 _)⟩) 4016) hcap
    refine Reaches.mono_pre ?_
      (aesDecUnpadExit_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr outPtr
        dqSt dqCt dqKey dqIv ct keyBytes ivBytes numBlocks physAvail slotsAvail deallocStack cap
        hdealloc rb0 rbF hsp0 hsp_bound hcap16
        hnb_pos hct_eq hct_lt hnb hout_ne0 hout_bnd
        hf_sp hf_x19 hf_x20 hf_x26 hcsF0)
    dsimp only [ptsToU64]; sep_perm

set_option maxHeartbeats 400000 in
theorem aesDecFrom0a4_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ctPtr keyPtr ivPtr : BitVec 64)
    (dqSt dqCt dqKey dqIv : Dfrac) (ct keyBytes ivBytes : List (BitVec 8))
    (maxReq physAvail slotsAvail allocStack deallocStack cap : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (hdealloc : ∀ ptr p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr ct.length p s deallocStack))
    (rb0 rbM : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4016 ≤ rb0.sp.toNat)
    (hcap : 4016 + Nat.max 256 (Nat.max allocStack deallocStack) ≤ cap)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hnb : ¬ (ct.length = 0 ∨ ct.length % 16 ≠ 0))
    (hct_lt : ct.length < 2 ^ 63) (hct_max : ct.length ≤ maxReq) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
    (hslots : mallocSlotsCost ct.length ≤ slotsAvail) (hphys : mallocPhysCost ct.length ≤ physAvail)
    (hm_sp : rbM.sp = rb0.sp - 4016#64) (hm_x2 : rbM.x2 = keyPtr)
    (hm_x19 : rbM.x19 = BitVec.ofNat 64 ct.length) (hm_x20 : rbM.x20 = ivPtr)
    (hm_x21 : rbM.x21 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym))
    (hm_x22 : rbM.x22 = 16#64) (hm_x23 : rbM.x23 = (rb0.sp - 4016#64) + 1248#64)
    (hm_x25 : rbM.x25 = ctPtr) (hm_x29 : rbM.x29 = rb0.sp - 96#64) (hcsM : CsPreserved rb0 rbM) :
    let fp := rb0.sp - 4016#64
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0xa4#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbM ∗ StackBelow fp (cap - 4016) ∗
        ptsToU64 fp .full 0#64 ∗ ptsToU64 (fp + 8#64) .full sretPtr ∗
        ptsToUninit (fp + 16#64) 3904 ∗ savedRegs96 rb0 ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ctPtr dqCt ct ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
        heap physAvail slotsAvail)
      (DecPost pl heap block (pl.symAddr featuresAesStorageSym) sretPtr ctPtr keyPtr ivPtr
        dqSt dqCt dqKey dqIv 1#8 ct keyBytes ivBytes physAvail slotsAvail rb0 cap) := by
  intro fp
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hfp_bnd : fp.toNat + 4016 ≤ 2 ^ 64 := by
    have hlt := rb0.sp.isLt
    have hsub : fp.toNat = rb0.sp.toNat - 4016 :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4016 ≤ rb0.sp.toNat; omega))
    omega
  have hfp_add_lt : ∀ off len : Nat, off + len ≤ 3920 → (fp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
    fun off len hle => sp_frame_off_le hsp_bound (by omega)
  have hvenac := hpl.ven_dec_ac; have hvenbc := hpl.ven_dec_bc
  have hven13c := hpl.ven_dec_13c; have hven154 := hpl.ven_dec_154
  have hven170 := hpl.ven_dec_170; have hven18c := hpl.ven_dec_18c
  have hven190 := hpl.ven_dec_190; have hven19c := hpl.ven_dec_19c; have hven1bc := hpl.ven_dec_1bc
  have hrbM : rbM = { rbM with
      sp := fp, x2 := keyPtr, x19 := BitVec.ofNat 64 ct.length, x20 := ivPtr,
      x21 := Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym),
      x22 := 16#64, x23 := fp + 1248#64, x25 := ctPtr, x29 := rb0.sp - 96#64 } := by
    cases rbM; dsimp only at hm_sp hm_x2 hm_x19 hm_x20 hm_x21 hm_x22 hm_x23 hm_x25 hm_x29 ⊢
    subst hm_sp hm_x2 hm_x19 hm_x20 hm_x21 hm_x22 hm_x23 hm_x25 hm_x29; rfl
  rw [hrbM, split_workspace_3904 fp]; clear hrbM
  refine reaches_materialize_uninit (fp + 3408#64) 480 (by sep_cancel; exact Entails.rfl) fun pad480 hpad480 => ?_
  let ek := armv8ExpandKey keyBytes
  let dk := armv8InvExpandedKeys ek
  have hexp : AbiCallOk onExit (pl.atomAddr Armv8Expand.armv8ExpandKeyAtom.id) ctx
      (Armv8Expand.armv8ExpandKey15UninitSpec (fp + 2688#64) keyPtr dqKey keyBytes) :=
    AbiCallOk.mono_ctx (ctx_expand_ctx hc) (armv8_expand_key15_uninit_atom_ok onExit pl (fp + 2688#64) keyPtr dqKey keyBytes)
  sym_steps to 0xac; sym_call hexp
  have hinv : AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id) ctx
      (Armv8ExpandBase.armv8InvExpandedKeys15UninitSpec (fp + 2448#64) (fp + 2688#64) .full ek) :=
    AbiCallOk.mono_ctx (ctx_inv_code hc) (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl (fp + 2448#64) (fp + 2688#64) .full ek)
  sym_steps to 0xbc; sym_call hinv
  sep_rw [Entails.of_eq (unfold_2688_rk fp ek)]; sep_rw [Entails.of_eq (split_2208_240 fp)]
  sym_steps to 0x13c
  sep_rw [Entails.of_eq (unfold_2688_rk fp ek).symm]; sep_rw [Entails.of_eq (unfold_2208_rk_pairs fp ek).symm]
  let ekDk480 := roundKeys15Bytes ek ++ roundKeys15Bytes dk
  have hekDk_len : ekDk480.length = 480 := by
    dsimp only [ekDk480]; rw [List.length_append, roundKeys15Bytes_length, roundKeys15Bytes_length]
  refine reaches_apply_bupd (pack_2208_keys fp ek dk) (by sep_cancel; exact Entails.rfl) ?_
  have _ := hfp_add_lt 2928 480 (by decide); have _ := hfp_add_lt 2208 480 (by decide)
  sym_call (hmemcpy .full ekDk480)
  let state960 := ekDk480 ++ pad480
  have hst960_len : state960.length = 960 := by dsimp only [state960]; rw [List.length_append, hekDk_len, hpad480]
  have hmerge_2928 : (ptsTo (fp + 2928#64) .full ekDk480 ∗ ptsTo (fp + 3408#64) .full pad480) =
      ptsTo (fp + 2928#64) .full state960 := by
    symm
    rw [show state960 = ekDk480 ++ pad480 from rfl, ptsTo_append (by rw [hekDk_len, hpad480]; decide),
        hekDk_len, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hmerge_2928]
  sym_steps to 0x154
  have _ := hfp_add_lt 1248 960 (by decide); have _ := hfp_add_lt 2928 960 (by decide)
  sym_call (hmemcpy .full state960)
  sym_steps to 0x15c
  sym_branch hbne16
  let w0 := ek[0].truncate 64
  let tail952 := Arm64.leBytes64 ((ek[0] >>> 64).truncate 64) ++
    ((ek.toList.drop 1).map u128ToBytesLE).flatten ++ roundKeys15Bytes dk ++ pad480
  have hstate_split : state960 = Arm64.leBytes64 w0 ++ tail952 := by
    dsimp only [state960, ekDk480, roundKeys15Bytes, w0, tail952]
    have hek_cons : ek.toList = ek[0] :: ek.toList.drop 1 := by
      rcases List.exists_cons_of_length_pos (by simp : 0 < ek.toList.length) with ⟨x, xs, hxs⟩
      have hx : ek[0] = x := by have := congrArg (·[0]?) hxs; simpa using this
      rw [hxs, hx]; rfl
    conv => lhs; rw [hek_cons]
    rw [List.map_cons, List.flatten_cons, ← leBytes128_eq_u128ToBytesLE, leBytes128_split64]
    simp only [List.append_assoc]
  have htail952_len : tail952.length = 952 := by
    have h := congrArg List.length hstate_split
    rw [hst960_len, List.length_append, show (Arm64.leBytes64 w0).length = 8 from rfl] at h; omega
  have hsplit_1248 : ptsTo (fp + 1248#64) .full state960 =
      (ptsTo (fp + 1248#64) .full (Arm64.leBytes64 w0) ∗ ptsTo (fp + 1256#64) .full tail952) := by
    rw [hstate_split, ptsTo_append (by rw [show (Arm64.leBytes64 w0).length = 8 from rfl, htail952_len]; omega),
        show (Arm64.leBytes64 w0).length = 8 from rfl, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hsplit_1248]
  have hu_2928 : ptsTo (fp + 2928#64) .full state960 ⊢
      |==> (ptsToUninit (fp + 2928#64) 952 ∗ ptsToUninit (fp + 3880#64) 8) := by
    have h := ptsTo_uninit_of_full (fp + 2928#64) state960
    rwa [hst960_len, show (960 : Nat) = 952 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc] at h
  refine reaches_apply_bupd hu_2928 (by sep_cancel; exact Entails.rfl) ?_
  have horr_1248 : ((fp + 1248#64) ||| 8#64) = fp + 1256#64 := by
    rw [align16_or8_eq_add8 (by rw [show (1248#64 : BitVec 64) = BitVec.ofNat 64 1248 from rfl, ptr_off_toNat_eq (by omega)]; omega),
        BitVec.add_assoc]; rfl
  sym_steps to 0x170; rw [horr_1248]
  have _ := hfp_add_lt 2928 952 (by decide); have _ := hfp_add_lt 1256 952 (by decide)
  sym_call (hmemcpy .full tail952)
  have hiv_eq : ptsTo ivPtr dqIv ivBytes = ptsTo ivPtr dqIv (Arm64.leBytes128 (bytesToU128LE ivBytes)) := by
    rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_bytesToU128LE hiv]
  sep_rw [Entails.of_eq hiv_eq]
  have hre_3880 : (ptsToUninit (fp + 3880#64) 8 ∗ ptsToUninit (fp + 3888#64) 16) =
      (ptsToUninit (fp + 3880#64) 16 ∗ ptsToUninit (fp + 3896#64) 8) := by
    have h1 : ptsToUninit (fp + 3880#64) 24 = (ptsToUninit (fp + 3880#64) 8 ∗ ptsToUninit (fp + 3888#64) 16) := by
      change ptsToUninit (fp + 3880#64) (8 + 16) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    have h2 : ptsToUninit (fp + 3880#64) 24 = (ptsToUninit (fp + 3880#64) 16 ∗ ptsToUninit (fp + 3896#64) 8) := by
      change ptsToUninit (fp + 3880#64) (16 + 8) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
    exact h1.symm.trans h2
  sep_rw [Entails.of_eq hre_3880]
  sym_steps to 0x18c
  sep_rw [Entails.of_eq hiv_eq.symm]
  let save968 := tail952 ++ Arm64.leBytes128 (bytesToU128LE ivBytes)
  have hsave968_len : save968.length = 968 := by dsimp only [save968]; rw [List.length_append, htail952_len]; rfl
  have hmerge_save : (ptsTo (fp + 2928#64) .full tail952 ∗
      ptsTo (fp + 3880#64) .full (Arm64.leBytes128 (bytesToU128LE ivBytes))) = ptsTo (fp + 2928#64) .full save968 := by
    symm
    rw [show save968 = tail952 ++ _ from rfl,
        ptsTo_append (by rw [htail952_len, show (Arm64.leBytes128 (bytesToU128LE ivBytes)).length = 16 from rfl]; omega),
        htail952_len, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hmerge_save]
  have _ := hfp_add_lt 280 968 (by decide); have _ := hfp_add_lt 2928 968 (by decide)
  sym_call (hmemcpy .full save968)
  dsimp only [rustNoAllocShimSym] at hshim; sym_call hshim
  sym_steps to 0x19c
  have hct_pos : 1 ≤ ct.length := by have : ct.length ≠ 0 := fun h => hnb (Or.inl h); omega
  have hct_toNat : (BitVec.ofNat 64 ct.length).toNat = ct.length := Nat.mod_eq_of_lt (by omega)
  have hp_alloc :
      1 ≤ (BitVec.ofNat 64 ct.length).toNat ∧ (BitVec.ofNat 64 ct.length).toNat ≤ maxReq ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 ct.length).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 ct.length).toNat ≤ physAvail ∧
      mallocSlotsCost (BitVec.ofNat 64 ct.length).toNat ≤ slotsAvail := by
    rw [hct_toNat]; exact ⟨hct_pos, hct_max, by decide, hct_pos, hphys, hslots⟩
  dsimp only [rustAllocZeroedSym] at halloc; sym_call halloc
  rw [hct_toNat]
  refine reaches_pure_5th fun ⟨hout_ne0, _hout_align, _hout_va, hout_bnd⟩ => ?_
  sym_branch hb_null
  · exfalso; simp [hout_ne0] at hb_null
  · have hu_2928_976 : (ptsTo (fp + 2928#64) .full save968 ∗ ptsToUninit (fp + 3896#64) 8) ⊢
        |==> (ptsToUninit (fp + 2928#64) 8 ∗ ptsToUninit (fp + 2936#64) 968) := by
      have h1 : ptsTo (fp + 2928#64) .full save968 ⊢ |==> ptsToUninit (fp + 2928#64) 968 := by
        have h := ptsTo_uninit_of_full (fp + 2928#64) save968; rwa [hsave968_len] at h
      refine Entails.trans (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)) (bupd_mono (Entails.of_eq ?_))
      have ha : ptsToUninit (fp + 2928#64) 976 = (ptsToUninit (fp + 2928#64) 968 ∗ ptsToUninit (fp + 3896#64) 8) := by
        change ptsToUninit (fp + 2928#64) (968 + 8) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      have hb : ptsToUninit (fp + 2928#64) 976 = (ptsToUninit (fp + 2928#64) 8 ∗ ptsToUninit (fp + 2936#64) 968) := by
        change ptsToUninit (fp + 2928#64) (8 + 968) = _; rw [ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
      exact ha.symm.trans hb
    refine reaches_apply_bupd hu_2928_976 (by sep_cancel; exact Entails.rfl) ?_
    have horr_2928 : ((fp + 2928#64) ||| 8#64) = fp + 2936#64 := by
      rw [align16_or8_eq_add8 (by rw [show (2928#64 : BitVec 64) = BitVec.ofNat 64 2928 from rfl, ptr_off_toNat_eq (by omega)]; omega),
          BitVec.add_assoc]; rfl
    sym_steps to 0x1bc; rw [horr_2928]
    have _ := hfp_add_lt 2936 968 (by decide); have _ := hfp_add_lt 280 968 (by decide)
    sym_call (hmemcpy .full save968)
    have hreconstruct_2928 :
        (ptsTo (fp + 2928#64) .full (Arm64.leBytes64 w0) ∗ ptsTo (fp + 2936#64) .full save968) =
        (ptsTo (fp + 2928#64) .full (roundKeys15Bytes ek) ∗ roundKeys15At (fp + 3168#64) .full dk ∗
         ptsTo (fp + 3408#64) .full pad480 ∗ ptsToU128 (fp + 3888#64) .full (bytesToU128LE ivBytes)) := by
      rw [roundKeys15At_eq_ptsTo]; dsimp only [ptsToU128]
      have hlhs : (ptsTo (fp + 2928#64) .full (Arm64.leBytes64 w0) ∗ ptsTo (fp + 2936#64) .full save968) =
          ptsTo (fp + 2928#64) .full (state960 ++ Arm64.leBytes128 (bytesToU128LE ivBytes)) := by
        symm
        rw [hstate_split, List.append_assoc, ← show save968 = tail952 ++ _ from rfl,
            ptsTo_append (by rw [show (Arm64.leBytes64 w0).length = 8 from rfl, hsave968_len]; omega),
            show (Arm64.leBytes64 w0).length = 8 from rfl, BitVec.add_assoc]; rfl
      rw [hlhs]; dsimp only [state960, ekDk480]; simp only [List.append_assoc]
      have hiv16 : (Arm64.leBytes128 (bytesToU128LE ivBytes)).length = 16 := rfl
      rw [ptsTo_append (by rw [roundKeys15Bytes_length, List.length_append, roundKeys15Bytes_length, List.length_append, hpad480, hiv16]; omega),
          ptsTo_append (by rw [roundKeys15Bytes_length, List.length_append, hpad480, hiv16]; omega),
          ptsTo_append (by rw [hpad480, hiv16]; omega),
          roundKeys15Bytes_length, roundKeys15Bytes_length, hpad480]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hreconstruct_2928]
    have hu_temps :
        (ptsToUninit (fp + 16#64) 264 ∗ ptsTo (fp + 280#64) .full save968 ∗
         ptsTo (fp + 1248#64) .full (Arm64.leBytes64 w0) ∗ ptsTo (fp + 1256#64) .full tail952 ∗
         ptsTo (fp + 2208#64) .full ekDk480 ∗ ptsToUninit (fp + 2688#64) 240 ∗
         ptsTo (fp + 2928#64) .full (roundKeys15Bytes ek) ∗ ptsTo (fp + 3408#64) .full pad480) ⊢
        |==> (ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 272#64) 976 ∗
              ptsToUninit (fp + 1248#64) 272 ∗ ptsToUninit (fp + 1520#64) 1168 ∗
              ptsToUninit (fp + 2688#64) 16 ∗ ptsToUninit (fp + 2704#64) 224 ∗
              ptsToUninit (fp + 2928#64) 240 ∗ ptsToUninit (fp + 3408#64) 480) := by
      have m2 : ∀ {P Q P' Q' : SepProp}, (P ⊢ |==> P') → (Q ⊢ |==> Q') → (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
        fun h1 h2 => Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)
      have u280 : ptsTo (fp + 280#64) .full save968 ⊢ |==> ptsToUninit (fp + 280#64) 968 := by
        have h := ptsTo_uninit_of_full (fp + 280#64) save968; rwa [hsave968_len] at h
      have u1248a : ptsTo (fp + 1248#64) .full (Arm64.leBytes64 w0) ⊢ |==> ptsToUninit (fp + 1248#64) 8 :=
        ptsTo_uninit_of_full (fp + 1248#64) (Arm64.leBytes64 w0)
      have u1256 : ptsTo (fp + 1256#64) .full tail952 ⊢ |==> ptsToUninit (fp + 1256#64) 952 := by
        have h := ptsTo_uninit_of_full (fp + 1256#64) tail952; rwa [htail952_len] at h
      have u2208 : ptsTo (fp + 2208#64) .full ekDk480 ⊢ |==> ptsToUninit (fp + 2208#64) 480 := by
        have h := ptsTo_uninit_of_full (fp + 2208#64) ekDk480; rwa [hekDk_len] at h
      have u2928 : ptsTo (fp + 2928#64) .full (roundKeys15Bytes ek) ⊢ |==> ptsToUninit (fp + 2928#64) 240 := by
        have h := ptsTo_uninit_of_full (fp + 2928#64) (roundKeys15Bytes ek); rwa [roundKeys15Bytes_length] at h
      have u3408 : ptsTo (fp + 3408#64) .full pad480 ⊢ |==> ptsToUninit (fp + 3408#64) 480 := by
        have h := ptsTo_uninit_of_full (fp + 3408#64) pad480; rwa [hpad480] at h
      refine Entails.trans
        (m2 (bupd_intro _) (m2 u280 (m2 u1248a (m2 u1256 (m2 u2208 (m2 (bupd_intro _) (m2 u2928 u3408)))))))
        (bupd_mono (Entails.of_eq (repack_workspace_3632 fp)))
    refine reaches_apply_bupd hu_temps (by sep_cancel; exact Entails.rfl) ?_
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbD hrbD => ?_
    refine Reaches.mono_pre ?_
      (aesDecDispatchLoops_reaches hpl hc heap block sretPtr ctPtr keyPtr ivPtr _
        dqSt dqCt dqKey dqIv ct keyBytes ivBytes maxReq physAvail slotsAvail allocStack deallocStack cap
        hmemcpy hdealloc rb0 rbD hsp0 hsp_bound hcap hkey hiv hnb hct_lt hct_bnd hout_ne0 hout_bnd
        (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD])
        (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD]) (by rw [hrbD])
        (by subst hrbD; prove_cs_preserved))
    sep_cancel

end LibsignalBinary.Proofs.Crypto.Aes.CbcDecBody
