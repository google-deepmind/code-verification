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
import LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops

/-!
# Hardware ARMv8 AES-256-CBC Encryption Body (`LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody`)

Defines `rdlAllocUninitSpec` (accepting either uninitialized `rdlAllocSpec` or zeroed
`rdlAllocZeroedSpec` output buffers) and proves `enc_from_0x320_reaches` (`+0x0320..+0x0454`)
for `aes256CbcEncryptAtom` in [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches ExecAt Entails
  CodeAtomLoaded regsOwn StackBelow ptsTo ptsToUninit ptsToU8 ptsToU128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_mono
  bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj bupd_sepExists
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE bytesToBlock padLen)
open CryptoGames.HKDF (bytesToKey32)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (armv8InvExpandedKeysAtom
  sp_sub_mod16 leBytes128_eq_u128ToBytesLE u128ToBytesLE_bytesToU128LE roundKeys15At_eq_ptsTo
  armv8InvExpandedKeys15UninitSpec_frameX16 armv8InvExpandedKeys15UninitSpec_frameX30
  armv8_inv_expanded_keys15_uninit_atom_ok)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand (armv8_expand_key15_uninit_atom_ok
  armv8ExpandKey15UninitSpec_frameX16 armv8ExpandKey15UninitSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptAtom
  AesCbcPlacement AesCbcHwCtx bytesToU128LE_eq_bytesToBlock
  cbcEncBlocks cbcChain ptFullBlocks length_ptFullBlocks ptFullBlocks_take_zero
  pkcs7TailBytes pkcs7TailBytes_length AesCbcEncResultOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CbcEncLoops (ctx_enc_code ctx_inv_code ctx_expand_ctx
  reaches_apply_bupd and_align16_eq and_mod16_eq lsr4_eq
  adds_outLen_eq adds_outLen_msb_false bfxil4_aligned16_eq sub16_mod16_eq truncate8_padLen_eq
  sp_frame_no_wrap split_workspace_4240
  pt_rejoin_loop enc_hw_cbc_loop enc_hw_tail_and_epilogue)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (u128ToBytesLE
  armv8ExpandKey armv8InvExpandedKeys roundKeys15At roundKeys15Bytes)

/-! ## 1. Uninitialized `maxReq`-Parameterized Allocator Contract (`rdlAllocUninitSpec`) -/

/-- Non-OOM contract for `__rust_alloc_zeroed(size, align)` producing `ptsToUninit ptr req` for
`1 ≤ req ≤ maxReq`, definitionally equal to `rdlAllocSpec` at `maxReq = MAX_MALLOC_REQ`. -/
@[expose] def rdlAllocUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem rdlAllocUninitSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdlAllocUninitSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq physAvail slotsAvail stackNeed : Nat) :
    (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdlAllocUninitSpec_eq_rdlAllocSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    rdlAllocUninitSpec heap block MAX_MALLOC_REQ physAvail slotsAvail stackNeed =
      rdlAllocSpec heap block physAvail slotsAvail stackNeed := rfl

/-- Forget zero-initialization in `rdlAllocZeroedSpec` via `|==>` to obtain `rdlAllocUninitSpec`. -/
theorem abiCallOk_rdlAllocUninit_of_zeroed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {maxReq physAvail slotsAvail stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed)) :
    AbiCallOk onExit entry ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed) := by
  intro rb cap hsp hle
  apply Reaches.bupd_post
  refine Reaches.conseq Entails.rfl (fun _ => ?_) (hok rb cap hsp hle)
  have hpost : ∀ rb' : MachineRegs,
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail stackNeed).post rb rb' ⊢
        Carbon.bupd ((rdlAllocUninitSpec heap block maxReq physAvail slotsAvail stackNeed).post rb rb') := by
    intro rb'
    dsimp only [rdlAllocZeroedSpec, rdlAllocUninitSpec]
    have hu : ptsTo rb'.x0 .full (List.replicate rb.x0.toNat 0#8) ⊢
        Carbon.bupd (ptsToUninit rb'.x0 rb.x0.toNat) := by
      have h := ptsTo_uninit_of_full rb'.x0 (List.replicate rb.x0.toNat 0#8)
      rwa [List.length_replicate] at h
    exact Entails.trans
      (sepConj_mono_right _ (sepConj_mono_left _ hu))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _))
  exact Entails.trans
    (sepConj_mono_right _ (sepExists_mono fun rb' =>
      Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb'))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))))
    (Entails.trans (sepConj_mono_right _ (bupd_sepExists _)) (bupd_frame_l _ _))

attribute [local simp]
  armv8ExpandKey15UninitSpec_frameX16 armv8ExpandKey15UninitSpec_frameX30
  armv8InvExpandedKeys15UninitSpec_frameX16 armv8InvExpandedKeys15UninitSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocUninitSpec_frameX16 rdlAllocUninitSpec_frameX30

attribute [local irreducible] armv8ExpandKey armv8InvExpandedKeys aes256Enc

/-! ## 2. Key-Copy Packing & Hardware Body (`+0x0320..+0x0454`) -/

private theorem roundKeys15Bytes_length (rk : Vector (BitVec 128) 15) :
    (roundKeys15Bytes rk).length = 240 := by
  dsimp only [roundKeys15Bytes]
  have hl : rk.toList.length = 15 := by simp
  have hmap : ∀ l : List (BitVec 128), (l.map u128ToBytesLE).flatten.length = 16 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [u128ToBytesLE, ih]; omega
  rw [hmap, hl]

private theorem unfold_1952_rk (fp : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (fp + 1952#64) .full ek =
      (ptsTo (fp + 1952#64) .full (Arm64.leBytes128 ek[0]) ∗ ptsTo (fp + 1968#64) .full (Arm64.leBytes128 ek[1]) ∗
       ptsTo (fp + 1984#64) .full (Arm64.leBytes128 ek[2]) ∗ ptsTo (fp + 2000#64) .full (Arm64.leBytes128 ek[3]) ∗
       ptsTo (fp + 2016#64) .full (Arm64.leBytes128 ek[4]) ∗ ptsTo (fp + 2032#64) .full (Arm64.leBytes128 ek[5]) ∗
       ptsTo (fp + 2048#64) .full (Arm64.leBytes128 ek[6]) ∗ ptsTo (fp + 2064#64) .full (Arm64.leBytes128 ek[7]) ∗
       ptsTo (fp + 2080#64) .full (Arm64.leBytes128 ek[8]) ∗ ptsTo (fp + 2096#64) .full (Arm64.leBytes128 ek[9]) ∗
       ptsTo (fp + 2112#64) .full (Arm64.leBytes128 ek[10]) ∗ ptsTo (fp + 2128#64) .full (Arm64.leBytes128 ek[11]) ∗
       ptsTo (fp + 2144#64) .full (Arm64.leBytes128 ek[12]) ∗ ptsTo (fp + 2160#64) .full (Arm64.leBytes128 ek[13]) ∗
       ptsTo (fp + 2176#64) .full (Arm64.leBytes128 ek[14])) := by
  dsimp only [roundKeys15At, ptsToU128]; simp only [BitVec.add_assoc]; rfl

private theorem unfold_3168_rk (fp : BitVec 64) (ek : Vector (BitVec 128) 15) :
    roundKeys15At (fp + 3168#64) .full ek =
      (ptsTo (fp + 3168#64) .full (Arm64.leBytes128 ek[0]) ∗ ptsTo (fp + 3184#64) .full (Arm64.leBytes128 ek[1]) ∗
       ptsTo (fp + 3200#64) .full (Arm64.leBytes128 ek[2]) ∗ ptsTo (fp + 3216#64) .full (Arm64.leBytes128 ek[3]) ∗
       ptsTo (fp + 3232#64) .full (Arm64.leBytes128 ek[4]) ∗ ptsTo (fp + 3248#64) .full (Arm64.leBytes128 ek[5]) ∗
       ptsTo (fp + 3264#64) .full (Arm64.leBytes128 ek[6]) ∗ ptsTo (fp + 3280#64) .full (Arm64.leBytes128 ek[7]) ∗
       ptsTo (fp + 3296#64) .full (Arm64.leBytes128 ek[8]) ∗ ptsTo (fp + 3312#64) .full (Arm64.leBytes128 ek[9]) ∗
       ptsTo (fp + 3328#64) .full (Arm64.leBytes128 ek[10]) ∗ ptsTo (fp + 3344#64) .full (Arm64.leBytes128 ek[11]) ∗
       ptsTo (fp + 3360#64) .full (Arm64.leBytes128 ek[12]) ∗ ptsTo (fp + 3376#64) .full (Arm64.leBytes128 ek[13]) ∗
       ptsTo (fp + 3392#64) .full (Arm64.leBytes128 ek[14])) := by
  dsimp only [roundKeys15At, ptsToU128]; simp only [BitVec.add_assoc]; rfl

private theorem split_3168_240 (fp : BitVec 64) :
    ptsToUninit (fp + 3168#64) 240 =
      (ptsToUninit (fp + 3168#64) 16 ∗ ptsToUninit (fp + 3184#64) 16 ∗ ptsToUninit (fp + 3200#64) 16 ∗
       ptsToUninit (fp + 3216#64) 16 ∗ ptsToUninit (fp + 3232#64) 16 ∗ ptsToUninit (fp + 3248#64) 16 ∗
       ptsToUninit (fp + 3264#64) 16 ∗ ptsToUninit (fp + 3280#64) 16 ∗ ptsToUninit (fp + 3296#64) 16 ∗
       ptsToUninit (fp + 3312#64) 16 ∗ ptsToUninit (fp + 3328#64) 16 ∗ ptsToUninit (fp + 3344#64) 16 ∗
       ptsToUninit (fp + 3360#64) 16 ∗ ptsToUninit (fp + 3376#64) 16 ∗ ptsToUninit (fp + 3392#64) 16) := by
  rw [show (240 : Nat) =
    16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))))))))))
    from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc]; rfl

private theorem pack_3c0_keys (fp : BitVec 64) (ek dk : Vector (BitVec 128) 15) :
    (roundKeys15At (fp + 1952#64) .full ek ∗
     roundKeys15At (fp + 3168#64) .full ek ∗
     roundKeys15At (fp + 3408#64) .full dk) ⊢
    |==> (ptsToUninit (fp + 1952#64) 240 ∗
          ptsTo (fp + 3168#64) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk)) := by
  rw [roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo, roundKeys15At_eq_ptsTo]
  have hm : (ptsTo (fp + 3168#64) .full (roundKeys15Bytes ek) ∗
      ptsTo (fp + 3408#64) .full (roundKeys15Bytes dk)) =
      ptsTo (fp + 3168#64) .full (roundKeys15Bytes ek ++ roundKeys15Bytes dk) := by
    rw [ptsTo_append (by rw [roundKeys15Bytes_length, roundKeys15Bytes_length]; decide),
        roundKeys15Bytes_length, BitVec.add_assoc]; rfl
  rw [hm]
  have hu : ptsTo (fp + 1952#64) .full (roundKeys15Bytes ek) ⊢
      |==> ptsToUninit (fp + 1952#64) 240 := by
    have h := ptsTo_uninit_of_full (fp + 1952#64) (roundKeys15Bytes ek)
    rwa [roundKeys15Bytes_length] at h
  exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)

private theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (addr : BitVec 64) (n : Nat) {P R : SepProp} {post : BitVec 64 → SepProp}
    (hframe : P ⊢ ptsToUninit addr n ∗ R)
    (hcont : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hframe ?_
  rw [Reaches.iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit addr n fun bs hbs => ?_
  rw [← sepConj_assoc, ← Reaches.iff_execAt]
  exact hcont bs hbs

private theorem reaches_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ R)) := by sep_perm
  rw [hp]; exact Reaches.pure_left h

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rbCur : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hframe : P ⊢ regsOwn rbCur ∗ R)
    (hcont : ∀ rbNext : MachineRegs, rbNext = rbCur →
      Reaches onExit pc (regsOwn rbNext ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe (hcont rbCur rfl)

private theorem bfxil4_raw_eq {base : BitVec 64} {n : Nat} (halign : base.toNat % 16 = 0) :
    (base &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1) |||
      BitVec.ofNat 64 n &&& BitVec.ofNat 64 (Nat.shiftLeft 1 4 - 1)) =
    base + BitVec.ofNat 64 (n % 16) := by
  have h : Arm64.evalBitfield .W64 .BFM base (BitVec.ofNat 64 n) 0 3 =
      (base &&& ~~~15#64) ||| ((BitVec.ofNat 64 n >>> 0) &&& 15#64) := rfl
  have h2 := bfxil4_aligned16_eq (n := n) halign
  rw [h, BitVec.ushiftRight_zero] at h2
  exact h2

private theorem split_1952_tail (fp : BitVec 64) (n : Nat) :
    (ptsTo (fp + 1952#64) .full (Arm64.leBytes64 0#64) ∗
     ptsTo (fp + 1960#64) .full (Arm64.leBytes64 0#64)) ⊢
    |==> (ptsToUninit (fp + 1952#64) (n % 16) ∗
          ptsToUninit ((fp + 1952#64) + BitVec.ofNat 64 (n % 16)) (padLen n)) := by
  have h1 : ptsTo (fp + 1952#64) .full (Arm64.leBytes64 0#64) ⊢ |==> ptsToUninit (fp + 1952#64) 8 :=
    ptsTo_uninit_of_full (fp + 1952#64) (Arm64.leBytes64 0#64)
  have h2 : ptsTo (fp + 1960#64) .full (Arm64.leBytes64 0#64) ⊢ |==> ptsToUninit (fp + 1960#64) 8 :=
    ptsTo_uninit_of_full (fp + 1960#64) (Arm64.leBytes64 0#64)
  refine Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)) ?_
  refine bupd_mono (Entails.of_eq ?_)
  have hm1 : (ptsToUninit (fp + 1952#64) 8 ∗ ptsToUninit (fp + 1960#64) 8) =
      ptsToUninit (fp + 1952#64) 16 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  have hm2 : ptsToUninit (fp + 1952#64) 16 =
      (ptsToUninit (fp + 1952#64) (n % 16) ∗
       ptsToUninit ((fp + 1952#64) + BitVec.ofNat 64 (n % 16)) (padLen n)) := by
    conv => lhs; rw [show (16 : Nat) = n % 16 + padLen n by unfold padLen; omega]
    exact ptsToUninit_add (by unfold padLen; omega)
  exact hm1.trans hm2

set_option maxHeartbeats 400000 in
private theorem enc_from_0x124_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr outPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes state976 cipher960 rest720 : List (BitVec 8))
    (physAvail slotsAvail cap : Nat) (rb0 rbK : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4336 ≤ rb0.sp.toNat) (hcap : 4352 ≤ cap)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hout63 : (pt.length / 16 + 1) * 16 < 2 ^ 63) (hptBnd : ptPtr.toNat + pt.length < 2 ^ 64)
    (hs976_len : state976.length = 976) (hc960_len : cipher960.length = 960)
    (hr720_len : rest720.length = 720)
    (hout_ne0 : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + (pt.length / 16 + 1) * 16 ≤ 2 ^ 64)
    (hk_sp : rbK.sp = rb0.sp - 4336#64) (hk_x19 : rbK.x19 = sretPtr) (hk_x20 : rbK.x20 = ptPtr)
    (hk_x21 : rbK.x21 = BitVec.ofNat 64 ((pt.length / 16 + 1) * 16)) (hk_x22 : rbK.x22 = outPtr)
    (hk_x26 : rbK.x26 = (rb0.sp - 4336#64) + 3168#64) (hk_x27 : rbK.x27 = BitVec.ofNat 64 (pt.length / 16))
    (hk_x28 : rbK.x28 = BitVec.ofNat 64 (16 * (pt.length / 16))) (hk_x29 : rbK.x29 = rb0.sp - 96#64)
    (hcsK : Carbon.CalleeSavedPreserved rb0
      { rbK with
        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28 }) :
    Reaches onExit (pl.atomAddr aes256CbcEncryptAtom.id + 0x124#64)
      (CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx ∗ regsOwn rbK ∗
        StackBelow (rb0.sp - 4336#64) (cap - 4336) ∗
        ptsToUninit (rb0.sp - 4336#64) 16 ∗
        ptsTo ((rb0.sp - 4336#64) + 16#64) .full state976 ∗
        ptsTo ((rb0.sp - 4336#64) + 992#64) .full cipher960 ∗
        ptsToU128 ((rb0.sp - 4336#64) + 1952#64) .full (bytesToBlock (pkcs7TailBytes pt)) ∗
        ptsToUninit ((rb0.sp - 4336#64) + 1968#64) 224 ∗
        ptsTo ((rb0.sp - 4336#64) + 2192#64) .full state976 ∗
        roundKeys15At ((rb0.sp - 4336#64) + 3168#64) .full (armv8ExpandKey keyBytes) ∗
        ptsTo ((rb0.sp - 4336#64) + 3408#64) .full rest720 ∗
        ptsToU128 ((rb0.sp - 4336#64) + 4128#64) .full (bytesToBlock ivBytes) ∗
        ptsToUninit ((rb0.sp - 4336#64) + 4144#64) 96 ∗
        ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsToU128 ivPtr dqIv (bytesToBlock ivBytes) ∗
        ptsTo outPtr .full
          ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
            ((ptFullBlocks pt).take 0)).flatMap blockToBytesLE) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * 0)) (16 * (pt.length / 16 + 1)) ∗
        block outPtr ((pt.length / 16 + 1) * 16) ∗
        ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
        heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
          (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16)))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          (AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗
            ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
            heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
              (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16)))) := by
  have hcode_enc := ctx_enc_code hc
  have hfp_align : (rb0.sp - 4336#64).toNat % 16 = 0 :=
    sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hfp_bnd : (rb0.sp - 4336#64).toNat + 4336 ≤ 2 ^ 64 := sp_frame_no_wrap hsp_bound
  have hrbK : rbK =
      { rbK with
        sp := rb0.sp - 4336#64, x19 := sretPtr, x20 := ptPtr,
        x21 := BitVec.ofNat 64 ((pt.length / 16 + 1) * 16), x22 := outPtr,
        x26 := (rb0.sp - 4336#64) + 3168#64, x27 := BitVec.ofNat 64 (pt.length / 16),
        x28 := BitVec.ofNat 64 (16 * (pt.length / 16)), x29 := rb0.sp - 96#64 } := by
    cases rbK
    dsimp only at hk_sp hk_x19 hk_x20 hk_x21 hk_x22 hk_x26 hk_x27 hk_x28 hk_x29 ⊢
    subst hk_sp hk_x19 hk_x20 hk_x21 hk_x22 hk_x26 hk_x27 hk_x28 hk_x29; rfl
  rw [hrbK]; clear hrbK
  dsimp only [featuresAesStorageSym]
  sym_steps
  have htail_cont := enc_hw_tail_and_epilogue (onExit := onExit) hpl hc heap block sretPtr ptPtr keyPtr ivPtr
    outPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes state976 cipher960 rest720
    physAvail slotsAvail cap rb0 hsp0 hsp_bound hcap hkey hiv
    hs976_len hc960_len hr720_len hout_ne0 hout_bnd
  sym_branch hb_cbz27
  · have hn0 : pt.length / 16 = 0 := by
      have heq : BitVec.ofNat 64 (pt.length / 16) = 0#64 := beq_iff_eq.mp hb_cbz27
      have hto := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto
      exact hto
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbZero hrbZ => ?_
    have hgo := htail_cont (bytesToBlock (pkcs7TailBytes pt)) rbZero
      (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ]) (by rw [hrbZ])
      (by rw [hrbZ]; rfl) (by rw [hrbZ])
      (by rw [hrbZ]; clear hrbZ; cases hcsK; constructor <;> simp only [*])
    dsimp only [featuresAesStorageSym] at hgo
    have hfp0 : ptFullBlocks pt = [] := by
      rw [← List.length_eq_zero_iff, length_ptFullBlocks, hn0]
    rw [hfp0] at hgo
    dsimp only [cbcChain, cbcEncBlocks, List.flatMap_nil] at hgo
    refine Reaches.mono_pre ?_ hgo
    simp only [hn0, ptFullBlocks_take_zero, cbcEncBlocks, List.flatMap_nil,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    dsimp only [ptsToU128]; sep_perm
  · have hn_pos : pt.length / 16 ≠ 0 := by
      intro hz; rw [hz] at hb_cbz27; exact Bool.noConfusion hb_cbz27
    sep_rw [Entails.of_eq (pt_rejoin_loop (k := 0) (Nat.zero_le _) hptBnd).symm]
    sym_steps to 0x148
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbLoop0 hrbL0 => ?_
    have hgo := enc_hw_cbc_loop hpl hc hkey (ivBlk := bytesToBlock ivBytes)
      hptBnd hout_bnd hfp_bnd hfp_align (rb0 := rb0)
      (pt.length / 16) (Nat.le_refl _)
      (bytesToBlock (pkcs7TailBytes pt)) rbLoop0
      (by rw [hrbL0]) (by rw [hrbL0]) (by rw [hrbL0, Nat.sub_self]; simp) (by rw [hrbL0])
      (by rw [hrbL0]) (by rw [hrbL0]) (by rw [hrbL0, Nat.sub_self]; simp)
      (by rw [hrbL0]; rfl) (by rw [hrbL0]) (by rw [hrbL0])
      (by rw [hrbL0]; clear hrbL0; cases hcsK; constructor <;> simp only [*]) htail_cont
    simp only [hn_pos, ↓reduceIte, Nat.sub_self] at hgo
    dsimp only [featuresAesStorageSym, cbcChain, ptFullBlocks_take_zero] at hgo
    refine Reaches.mono_pre ?_ hgo
    dsimp only [ptsToU128]; sep_perm

set_option maxHeartbeats 400000 in
theorem enc_from_0x320_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqSt dqPt dqKey dqIv : Dfrac)
    (pt keyBytes ivBytes : List (BitVec 8)) (maxReq physAvail slotsAvail allocStack cap : Nat)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocUninitSpec heap block maxReq physAvail slotsAvail allocStack))
    (rb0 rbM : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4336 ≤ rb0.sp.toNat)
    (hcap : 4336 + Nat.max 256 allocStack ≤ cap)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hout63 : (pt.length / 16 + 1) * 16 < 2 ^ 63) (houtMax : (pt.length / 16 + 1) * 16 ≤ maxReq)
    (hptBnd : ptPtr.toNat + pt.length < 2 ^ 64)
    (hslots : mallocSlotsCost ((pt.length / 16 + 1) * 16) ≤ slotsAvail)
    (hphys : mallocPhysCost ((pt.length / 16 + 1) * 16) ≤ physAvail)
    (hm_sp : rbM.sp = rb0.sp - 4336#64) (hm_x2 : rbM.x2 = keyPtr) (hm_x19 : rbM.x19 = sretPtr)
    (hm_x20 : rbM.x20 = ptPtr) (hm_x21 : rbM.x21 = ivPtr)
    (hm_x22 : rbM.x22 = 16#64) (hm_x23 : rbM.x23 = BitVec.ofNat 64 pt.length)
    (hm_x25 : rbM.x25 = Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym)) (hm_x29 : rbM.x29 = rb0.sp - 96#64)
    (hcsM : Carbon.CalleeSavedPreserved rb0
      { rbM with
        sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30,
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28 }) :
    Reaches onExit (pl.atomAddr aes256CbcEncryptAtom.id + 0x320#64)
      (CodeAtomLoaded aes256CbcEncryptAtom pl ∗ ctx ∗ regsOwn rbM ∗
        StackBelow (rb0.sp - 4336#64) (cap - 4336) ∗ ptsToUninit (rb0.sp - 4336#64) 4240 ∗
        ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        ptsToUninit sretPtr 24 ∗ ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗
        ptsTo ivPtr dqIv ivBytes ∗ ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
        heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜Carbon.CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          (AesCbcEncResultOwn block sretPtr keyBytes ivBytes pt ∗
            ptsTo ptPtr dqPt pt ∗ ptsTo keyPtr dqKey keyBytes ∗ ptsTo ivPtr dqIv ivBytes ∗
            ptsToU8 (pl.symAddr featuresAesStorageSym) dqSt 1#8 ∗
            heap (physAvail - mallocPhysCost ((pt.length / 16 + 1) * 16))
              (slotsAvail - mallocSlotsCost ((pt.length / 16 + 1) * 16)))) := by
  set fp := rb0.sp - 4336#64
  let outLen := (pt.length / 16 + 1) * 16
  have hcode_enc := ctx_enc_code hc
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hfp_bnd : fp.toNat + 4336 ≤ 2 ^ 64 := sp_frame_no_wrap hsp_bound
  have hdiv_pt : 16 * (pt.length / 16) ≤ pt.length := Nat.mul_div_le pt.length 16
  have hfp_add_lt : ∀ off len : Nat, off + len ≤ 4240 → (fp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
    intro off len hle
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : fp.toNat + off < 2 ^ 64)]; omega
  have hven328 := hpl.ven_enc_328; have hven338 := hpl.ven_enc_338
  have hven3c0 := hpl.ven_enc_3c0; have hven3d0 := hpl.ven_enc_3d0
  have hven88 := hpl.ven_enc_88; have hvena0 := hpl.ven_enc_a0
  have hvenb0 := hpl.ven_enc_b0; have hvenc0 := hpl.ven_enc_c0
  have hvene4 := hpl.ven_enc_e4; have hven108 := hpl.ven_enc_108; have hven120 := hpl.ven_enc_120
  have hrbM : rbM =
      { rbM with
        sp := fp, x2 := keyPtr, x19 := sretPtr, x20 := ptPtr,
        x21 := ivPtr, x22 := 16#64, x23 := BitVec.ofNat 64 pt.length,
        x25 := Arm64.Obj.pageOf (pl.symAddr featuresAesStorageSym),
        x29 := rb0.sp - 96#64 } := by
    cases rbM
    dsimp only at hm_sp hm_x2 hm_x19 hm_x20 hm_x21 hm_x22 hm_x23 hm_x25 hm_x29 ⊢
    subst hm_sp hm_x2 hm_x19 hm_x20 hm_x21 hm_x22 hm_x23 hm_x25 hm_x29; rfl
  rw [hrbM, split_workspace_4240 fp]; clear hrbM
  refine reaches_materialize_uninit (fp + 1472#64) 480 (by sep_cancel; exact Entails.rfl)
    fun pad480 hpad480 => ?_
  -- 1. `+0x0320..+0x0328`: `expand_key::<32, 15>(fp + 1952, keyPtr)`
  let ek := armv8ExpandKey keyBytes
  let dk := armv8InvExpandedKeys ek
  have hexp : AbiCallOk onExit (pl.atomAddr Armv8Expand.armv8ExpandKeyAtom.id) ctx
      (Armv8Expand.armv8ExpandKey15UninitSpec (fp + 1952#64) keyPtr dqKey keyBytes) :=
    AbiCallOk.mono_ctx (ctx_expand_ctx hc)
      (armv8_expand_key15_uninit_atom_ok onExit pl (fp + 1952#64) keyPtr dqKey keyBytes)
  sym_steps
  sym_call hexp
  -- 2. `+0x032c..+0x0338`: `inv_expanded_keys::<15>(fp + 3408, fp + 1952)`
  have hinv : AbiCallOk onExit (pl.atomAddr armv8InvExpandedKeysAtom.id) ctx
      (Armv8ExpandBase.armv8InvExpandedKeys15UninitSpec (fp + 3408#64) (fp + 1952#64) .full ek) :=
    AbiCallOk.mono_ctx (ctx_inv_code hc)
      (armv8_inv_expanded_keys15_uninit_atom_ok onExit pl (fp + 3408#64) (fp + 1952#64) .full ek)
  sym_steps
  sym_call hinv
  -- 3. `+0x033c..+0x03bc`: 15 `ldr q` / `str q` copy `ek` from `fp + 1952` to `fp + 3168`
  sep_rw [Entails.of_eq (unfold_1952_rk fp ek)]
  sep_rw [Entails.of_eq (split_3168_240 fp)]
  sym_steps to 0x3c0
  sep_rw [Entails.of_eq (unfold_1952_rk fp ek).symm]
  sep_rw [Entails.of_eq (unfold_3168_rk fp ek).symm]
  let ekBytes := roundKeys15Bytes ek
  let dkBytes := roundKeys15Bytes dk
  let ekDk480 := ekBytes ++ dkBytes
  have hekDk_len : ekDk480.length = 480 := by
    dsimp only [ekDk480, ekBytes, dkBytes]
    rw [List.length_append, roundKeys15Bytes_length, roundKeys15Bytes_length]
  refine reaches_apply_bupd (pack_3c0_keys fp ek dk) (by sep_cancel; exact Entails.rfl) ?_
  -- 4. `+0x03c0`: `memcpy(fp + 992, fp + 3168, 480)`
  have hp_mc1 : ekDk480.length = (480#64 : BitVec 64).toNat ∧
      (fp + 992#64).toNat + (480#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (fp + 3168#64).toNat + (480#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hekDk_len, hfp_add_lt 992 480 (by decide), hfp_add_lt 3168 480 (by decide)⟩
  sym_call (hmemcpy .full ekDk480)
  let cipher960 := ekDk480 ++ pad480
  have hc960_len : cipher960.length = 960 := by
    dsimp only [cipher960]; rw [List.length_append, hekDk_len, hpad480]
  have hmerge_992 :
      (ptsTo (fp + 992#64) .full ekDk480 ∗ ptsTo (fp + 1472#64) .full pad480) =
      ptsTo (fp + 992#64) .full cipher960 := by
    have h992_le : ekDk480.length + pad480.length ≤ 2 ^ 64 := by rw [hekDk_len, hpad480]; decide
    rw [show cipher960 = ekDk480 ++ pad480 from rfl, ptsTo_append h992_le, hekDk_len, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hmerge_992]
  have hu3168_960 : (ptsTo (fp + 3168#64) .full ekDk480 ∗ ptsToUninit (fp + 3648#64) 480) ⊢
      |==> ptsToUninit (fp + 3168#64) 960 := by
    have h1 : ptsTo (fp + 3168#64) .full ekDk480 ⊢ |==> ptsToUninit (fp + 3168#64) 480 := by
      have h := ptsTo_uninit_of_full (fp + 3168#64) ekDk480; rwa [hekDk_len] at h
    refine Entails.trans (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)) ?_
    refine bupd_mono (Entails.of_eq ?_)
    rw [show (960 : Nat) = 480 + 480 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
  refine reaches_apply_bupd hu3168_960 (by sep_cancel; exact Entails.rfl) ?_
  -- 5. `+0x03c4..+0x03d0`: `memcpy(fp + 3168, fp + 992, 960)`
  sym_steps
  have hp_mc2 : cipher960.length = (960#64 : BitVec 64).toNat ∧
      (fp + 3168#64).toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (fp + 992#64).toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hc960_len, hfp_add_lt 3168 960 (by decide), hfp_add_lt 992 960 (by decide)⟩
  sym_call (hmemcpy .full cipher960)
  -- 6. `+0x03d4..+0x03d8 -> +0x007c..+0x0088`: `memcpy(fp + 2192, fp + 992, 960)`
  sym_steps
  have hp_mc3 : cipher960.length = (960#64 : BitVec 64).toNat ∧
      (fp + 2192#64).toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (fp + 992#64).toNat + (960#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hc960_len, hfp_add_lt 2192 960 (by decide), hfp_add_lt 992 960 (by decide)⟩
  sym_call (hmemcpy .full cipher960)
  -- 7. `+0x008c..+0x00a0`: `ldr q0, [ivPtr]; str q0, [fp + 3152]; memcpy(fp + 16, fp + 2192, 976)`
  have hiv_u128 : ptsTo ivPtr dqIv ivBytes = ptsToU128 ivPtr dqIv (bytesToBlock ivBytes) := by
    dsimp only [ptsToU128]
    rw [leBytes128_eq_u128ToBytesLE, ← bytesToU128LE_eq_bytesToBlock hiv,
        u128ToBytesLE_bytesToU128LE hiv]
  sep_rw [Entails.of_eq hiv_u128]
  sym_steps
  let state976 := cipher960 ++ Arm64.leBytes128 (bytesToBlock ivBytes)
  have hs976_len : state976.length = 976 := by
    dsimp only [state976]; rw [List.length_append, hc960_len]; rfl
  have hmerge_2192 :
      (ptsTo (fp + 2192#64) .full cipher960 ∗
       ptsTo (fp + 3152#64) .full (Arm64.leBytes128 (bytesToBlock ivBytes))) =
      ptsTo (fp + 2192#64) .full state976 := by
    have h2192_le : cipher960.length + (Arm64.leBytes128 (bytesToBlock ivBytes)).length ≤ 2 ^ 64 := by
      rw [hc960_len]; change 960 + 16 ≤ 2 ^ 64; decide
    rw [show state976 = cipher960 ++ Arm64.leBytes128 (bytesToBlock ivBytes) from rfl,
        ptsTo_append h2192_le, hc960_len, BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hmerge_2192]
  have hp_mc4 : state976.length = (976#64 : BitVec 64).toNat ∧
      (fp + 16#64).toNat + (976#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (fp + 2192#64).toNat + (976#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨hs976_len, hfp_add_lt 16 976 (by decide), hfp_add_lt 2192 976 (by decide)⟩
  sym_call (hmemcpy .full state976)
  -- 8. `+0x00a4..+0x00c0`: `and x28; adds x21, x28, #16; b.mi` -> `rust_no_alloc_shim` -> `__rust_alloc_zeroed`
  sym_steps
  rw [and_align16_eq hout63, adds_outLen_eq]
  sym_branch hbmi
  · rw [adds_outLen_eq, adds_outLen_msb_false hout63] at hbmi; exact Bool.noConfusion hbmi
  · sym_call hshim
    sym_steps
    have hout_toNat : (BitVec.ofNat 64 outLen).toNat = outLen :=
      Nat.mod_eq_of_lt (by dsimp [outLen] at hout63 ⊢; omega)
    have hp_alloc :
        1 ≤ (BitVec.ofNat 64 outLen).toNat ∧
        (BitVec.ofNat 64 outLen).toNat ≤ maxReq ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧
        (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 outLen).toNat ∧
        mallocPhysCost (BitVec.ofNat 64 outLen).toNat ≤ physAvail ∧
        mallocSlotsCost (BitVec.ofNat 64 outLen).toNat ≤ slotsAvail := by
      rw [hout_toNat]
      exact ⟨by dsimp [outLen]; omega, houtMax, by decide, by dsimp [outLen]; omega, hphys, hslots⟩
    sym_call halloc
    rw [hout_toNat]
    refine reaches_pure_5th fun ⟨hout_ne0, _hout_align, _hout_va, hout_bnd⟩ => ?_
    -- 9. `+0x00c4..+0x00e4`: `cbz x0`; `cmp x23, x21; b.hi`; `memcpy(fp + 3168, fp + 2192, 976)`
    sym_branch hb_null
    · exfalso; simp [hout_ne0] at hb_null
    · sym_steps
      sym_branch hb_hi
      · exfalso
        have hlt_bv : ¬ (BitVec.ofNat 64 ((pt.length / 16 + 1) * 16) < BitVec.ofNat 64 pt.length) := by
          rw [BitVec.lt_def, show (pt.length / 16 + 1) * 16 = outLen from rfl, hout_toNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [outLen] at hout63; omega)]
          dsimp [outLen]; omega
        have hb_lt : BitVec.ofNat 64 ((pt.length / 16 + 1) * 16) < BitVec.ofNat 64 pt.length := by
          simpa using hb_hi
        exact hlt_bv hb_lt
      · have hu3168_976 : (ptsTo (fp + 3168#64) .full cipher960 ∗ ptsToUninit (fp + 4128#64) 16) ⊢
            |==> ptsToUninit (fp + 3168#64) 976 := by
          have h1 : ptsTo (fp + 3168#64) .full cipher960 ⊢ |==> ptsToUninit (fp + 3168#64) 960 := by
            have h := ptsTo_uninit_of_full (fp + 3168#64) cipher960; rwa [hc960_len] at h
          refine Entails.trans (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)) ?_
          refine bupd_mono (Entails.of_eq ?_)
          rw [show (976 : Nat) = 960 + 16 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl
        refine reaches_apply_bupd hu3168_976 (by sep_cancel; exact Entails.rfl) ?_
        sym_steps
        have hp_mc5 : state976.length = (976#64 : BitVec 64).toNat ∧
            (fp + 3168#64).toNat + (976#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
            (fp + 2192#64).toNat + (976#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
          ⟨hs976_len, hfp_add_lt 3168 976 (by decide), hfp_add_lt 2192 976 (by decide)⟩
        sym_call (hmemcpy .full state976)
        let rest720 := dkBytes ++ pad480
        have hr720_len : rest720.length = 720 := by
          dsimp only [rest720, dkBytes]; rw [List.length_append, roundKeys15Bytes_length, hpad480]
        have hsplit_3168 :
            ptsTo (fp + 3168#64) .full state976 =
              (roundKeys15At (fp + 3168#64) .full ek ∗
               ptsTo (fp + 3408#64) .full rest720 ∗
               ptsToU128 (fp + 4128#64) .full (bytesToBlock ivBytes)) := by
          rw [roundKeys15At_eq_ptsTo]
          have hst_eq : state976 = roundKeys15Bytes ek ++ (rest720 ++ Arm64.leBytes128 (bytesToBlock ivBytes)) := by
            dsimp only [state976, cipher960, ekDk480, ekBytes, rest720]; simp [List.append_assoc]
          have hle1 : (roundKeys15Bytes ek).length + (rest720 ++ Arm64.leBytes128 (bytesToBlock ivBytes)).length ≤ 2 ^ 64 := by
            rw [roundKeys15Bytes_length, List.length_append, hr720_len]; change 240 + (720 + 16) ≤ 2 ^ 64; decide
          have hle2 : rest720.length + (Arm64.leBytes128 (bytesToBlock ivBytes)).length ≤ 2 ^ 64 := by
            rw [hr720_len]; change 720 + 16 ≤ 2 ^ 64; decide
          rw [hst_eq, ptsTo_append hle1, ptsTo_append hle2, roundKeys15Bytes_length, hr720_len]
          dsimp only [ptsToU128]; simp only [BitVec.add_assoc]; rfl
        sep_rw [Entails.of_eq hsplit_3168]
        -- 10. `+0x00e8..+0x0120`: tail `memcpy` + PKCS#7 `memset`
        have hsplit_1952 :
            ptsToUninit (fp + 1952#64) 240 =
              (ptsToUninit (fp + 1952#64) 8 ∗ ptsToUninit (fp + 1960#64) 8 ∗
               ptsToUninit (fp + 1968#64) 224) := by
          rw [show (240 : Nat) = 8 + (8 + 224) from rfl,
              ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
          simp only [BitVec.add_assoc]; rfl
        sep_rw [Entails.of_eq hsplit_1952]
        sym_steps
        rw [and_mod16_eq, lsr4_eq (by dsimp [outLen] at hout63; omega),
            show (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true
                  then BitVec.ofNat 64 (pt.length / 16)
                  else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true
                  then (BitVec.ofNat 64 pt.length).sshiftRight 4
                  else BitVec.ofNat 64 (pt.length / 16) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
                 BitVec.ofNat 64 (pt.length / 16) from rfl]
        sep_rw [Entails.of_eq (pt_rejoin_loop (Nat.le_refl _) hptBnd).symm]
        refine reaches_apply_bupd (split_1952_tail fp pt.length) (by sep_cancel; exact Entails.rfl) ?_
        have hrem_toNat : (BitVec.ofNat 64 (pt.length % 16)).toNat = pt.length % 16 :=
          Nat.mod_eq_of_lt (by omega)
        have hdrop_len : (pt.drop (16 * (pt.length / 16))).length = pt.length % 16 := by
          rw [List.length_drop]; omega
        have hp_mc6 :
            (pt.drop (16 * (pt.length / 16))).length = (BitVec.ofNat 64 (pt.length % 16)).toNat ∧
            (fp + 1952#64).toNat + (BitVec.ofNat 64 (pt.length % 16)).toNat ≤ 2 ^ 64 ∧
            (ptPtr + BitVec.ofNat 64 (16 * (pt.length / 16))).toNat +
              (BitVec.ofNat 64 (pt.length % 16)).toNat ≤ 2 ^ 64 := by
          rw [hrem_toNat]
          refine ⟨hdrop_len, hfp_add_lt 1952 (pt.length % 16) (by omega), ?_⟩
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 16 * (pt.length / 16) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : ptPtr.toNat + 16 * (pt.length / 16) < 2 ^ 64)]
          omega
        rw [← hrem_toNat]
        sym_call (hmemcpy dqPt (pt.drop (16 * (pt.length / 16))))
        rw [hrem_toNat]
        have h1952_align : (fp + 1952#64).toNat % 16 = 0 := by
          rw [BitVec.toNat_add, show (1952#64 : BitVec 64).toNat = 1952 from rfl,
              ← Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
          omega
        sym_steps
        rw [bfxil4_raw_eq h1952_align,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 from rfl,
            sub16_mod16_eq]
        have hpad_toNat : (BitVec.ofNat 64 (padLen pt.length)).toNat = padLen pt.length :=
          Nat.mod_eq_of_lt (by unfold padLen; omega)
        have haddr_1952 :
            (fp + 1952#64) + BitVec.ofNat 64 (pt.length % 16) =
              fp + BitVec.ofNat 64 (1952 + pt.length % 16) := by
          rw [BitVec.add_assoc, show (1952#64 : BitVec 64) = BitVec.ofNat 64 1952 from rfl,
              ← BitVec.ofNat_add]
        have hp_ms :
            ((fp + 1952#64) + BitVec.ofNat 64 (pt.length % 16)).toNat +
              (BitVec.ofNat 64 (padLen pt.length)).toNat ≤ 2 ^ 64 := by
          have hlt1952 : (fp + 1952#64).toNat + 16 ≤ 2 ^ 64 := hfp_add_lt 1952 16 (by decide)
          rw [hpad_toNat, BitVec.toNat_add, hrem_toNat,
              Nat.mod_eq_of_lt (by omega : (fp + 1952#64).toNat + pt.length % 16 < 2 ^ 64)]
          unfold padLen; omega
        have hpre_ms :
            ptsToUninit ((fp + 1952#64) + BitVec.ofNat 64 (pt.length % 16)) (padLen pt.length) =
              ptsToUninit (fp + BitVec.ofNat 64 (1952 + pt.length % 16))
                (BitVec.ofNat 64 (padLen pt.length)).toNat := by
          rw [haddr_1952, hpad_toNat]
        sep_rw [Entails.of_eq hpre_ms]
        rw [haddr_1952] at hp_ms ⊢
        sym_call hmemset
        rw [← haddr_1952, hpad_toNat, truncate8_padLen_eq]
        have hmerge_tail :
            (ptsTo (fp + 1952#64) .full (pt.drop (16 * (pt.length / 16))) ∗
             ptsTo ((fp + 1952#64) + BitVec.ofNat 64 (pt.length % 16)) .full
               (List.replicate (padLen pt.length) (BitVec.ofNat 8 (padLen pt.length)))) =
            ptsToU128 (fp + 1952#64) .full (bytesToBlock (pkcs7TailBytes pt)) := by
          have htl := pkcs7TailBytes_length pt
          dsimp only [ptsToU128]
          rw [leBytes128_eq_u128ToBytesLE, ← bytesToU128LE_eq_bytesToBlock htl,
              u128ToBytesLE_bytesToU128LE htl]
          have hle_t :
              (pt.drop (16 * (pt.length / 16))).length +
                (List.replicate (padLen pt.length) (BitVec.ofNat 8 (padLen pt.length))).length ≤ 2 ^ 64 := by
            rw [hdrop_len, List.length_replicate]; unfold padLen; omega
          unfold pkcs7TailBytes
          rw [ptsTo_append hle_t, hdrop_len]
        sep_rw [Entails.of_eq hmerge_tail]
        sep_rw [Entails.of_eq (pt_rejoin_loop (Nat.le_refl _) hptBnd)]
        -- 11. Prepare output buffer & enter `enc_hw_cbc_loop` -> `enc_hw_tail_and_epilogue`
        have hu_out : ∀ p : BitVec 64,
            ptsToUninit p outLen =
              (ptsTo p .full
                ((cbcEncBlocks (aes256Enc (bytesToKey32 keyBytes)) (bytesToBlock ivBytes)
                  ((ptFullBlocks pt).take 0)).flatMap blockToBytesLE) ∗
               ptsToUninit (p + BitVec.ofNat 64 (16 * 0))
                 (16 * (pt.length / 16 + 1))) := by
          intro p
          simp only [ptFullBlocks_take_zero, cbcEncBlocks, List.flatMap_nil,
            Carbon.ptsTo_nil, Nat.mul_zero, BitVec.add_zero]
          rw [show outLen = 16 * (pt.length / 16 + 1) by dsimp [outLen]; omega]
          sep_perm
        let outPtr := (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hout_ne0
        sep_rw [Entails.of_eq (hu_out outPtr)]
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbK hrbK => ?_
        have hgo := enc_from_0x124_reaches (onExit := onExit) hpl hc heap block sretPtr ptPtr keyPtr ivPtr
          outPtr dqSt dqPt dqKey dqIv pt keyBytes ivBytes state976 cipher960 rest720
          physAvail slotsAvail cap rb0 rbK hsp0 hsp_bound
          (Nat.le_trans (by decide : 4352 ≤ 4336 + 256)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left 256 allocStack) 4336) hcap))
          hkey hiv hout63 hptBnd hs976_len hc960_len hr720_len hout_ne0 hout_bnd
          (by rw [hrbK]) (by rw [hrbK]) (by rw [hrbK]) (by rw [hrbK]) (by rw [hrbK])
          (by rw [hrbK]) (by rw [hrbK]) (by rw [hrbK]) (by rw [hrbK])
          (by
            rw [hrbK]; clear hrbK
            repeat cases ‹Carbon.CalleeSavedPreserved _ _›
            dsimp only at *
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [*])
        refine Reaches.mono_pre ?_ hgo
        dsimp only [fp, outLen, ek]; sep_perm

end LibsignalBinary.Proofs.Crypto.Aes.CbcEncBody
