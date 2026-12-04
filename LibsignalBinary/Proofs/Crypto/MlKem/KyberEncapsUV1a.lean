/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# SIMD-Preserving `memcpy` & `ser11` Loop Setup (`+0x82f4 .. +0x839c`) (`KyberEncapsUV1a`)

1. Proves `memcpyUninitSimdSpec` (`145 ≤ srcBs.length ≤ 4096`, preserving full 128-bit `rb'.simd = rb.simd`
   since `MuslRust` `memcpyAtom` uses only GPR `ldp x / stp x`) and lifts it to `Kyber1024LoadedCtx`
   (`kyberCtx_memcpy_uninit_simd_ok`).
2. Verifies `kyberEncapsNeonAtom` `+0x82f4 .. +0x839c` (`step_enc_ser11_init`): copies `u0..u3`
   (`2048` B) from `spF + 0x70e0` to `spF + 0x3260`, loads `.rodata` bit-packing masks into
   `v8..v12`, and spills the four `compress_11` SIMD constants to `spF + 0x970 .. 0x9a0`
   (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a

open Arm64 (PState leBytes64 leBytes128 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow
  pers_dup ptsTo ptsTo_append ptsToUninit regsOwn sepConj_mono_left sepConj_mono_right subPState
)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded step_atom_pure_noReloc)
open VerifiedLibraries.MuslRust (memcpyAtom)
open scoped VerifiedLibraries.MuslRust.MemcpyTac
open VerifiedLibraries.MuslRust.MemcpyTac (
  DstPrefix dstPrefix_zero dstPrefix_full sub_low_add_lit
)
open CryptoGames.MLKEM (Poly16)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cst8_off138Atom cst8_off138AtomId cst8_off140Atom cst8_off140AtomId
  cst8_off148Atom cst8_off148AtomId
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom dup4x32)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst8_off138_word64 cst8_off140_word64 cst8_off148_word64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (poly16Bytes poly16Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom
  roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon ctx_rodata spF_off_bnd bind_regs_at merge_uninit_sp enter_enc_subAtom exit_enc_subAtom
)

/-! ## 1. SIMD-Preserving `memcpy` Contract (`145 ≤ srcBs.length ≤ 4096`) -/

/-- `memcpy` contract for `145 ≤ srcBs.length ≤ 4096` preserving full 128-bit `rb'.simd = rb.simd`. -/
@[expose] def memcpyUninitSimdSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜145 ≤ srcBs.length ∧ srcBs.length ≤ 4096 ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x1 dq srcBs ∗
    ptsToUninit rb.x0 rb.x2.toNat
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗
    ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝

theorem memcpyUninitSimdSpec_frameX30 (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (memcpyUninitSimdSpec dq srcBs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

private theorem and_not15_eq_sub_and15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64) := by
  have hmask : ∀ j : Fin 64,
      (0xfffffffffffffff0#64 : BitVec 64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  have hlsl : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and, hm]
    by_cases h4 : i < 4 <;> simp [h4, show (4 ≤ i) ↔ ¬(i < 4) by omega]
  have hsum : (x &&& 0xfffffffffffffff0#64) + (x &&& 15#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [hlsl, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, and_15_toNat_eq_mod]
    have hdiv : (x.toNat / 16) * 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
    rw [Nat.mod_eq_of_lt hdiv, show (x.toNat / 16) * 16 = 16 * (x.toNat / 16) by omega,
        Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

private theorem sub_low_eq_add_head_sub16 (base : BitVec 64) {low : Nat} (hlow : low < 16) :
    base - BitVec.ofNat 64 low = base + BitVec.ofNat 64 (16 - low) - 16#64 := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (16 - low) + BitVec.ofNat 64 low := by
    rw [← BitVec.ofNat_add, show (16 - low) + low = 16 by omega]
  rw [h16, ← BitVec.sub_sub, BitVec.add_sub_cancel]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem x3_step_64 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff - 16#64 + 64#64 =
      base + BitVec.ofNat 64 (curOff + 64) - 16#64 := by
  have hsum : (base + BitVec.ofNat 64 curOff - 16#64 + 64#64) + 16#64 =
      base + BitVec.ofNat 64 (curOff + 64) := by
    rw [show (64#64 : BitVec 64) = 16#64 + 48#64 from rfl,
        ← BitVec.add_assoc (base + BitVec.ofNat 64 curOff - 16#64), BitVec.sub_add_cancel,
        BitVec.add_assoc (base + _), show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hsum, BitVec.add_sub_cancel]

private theorem hi_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = true) : c + 1 ≤ len := by
  have hlt : BitVec.ofNat 64 c < x := of_decide_eq_true h
  rwa [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt

private theorem hi_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = false) : len ≤ c := by
  have hnlt : ¬ (BitVec.ofNat 64 c < x) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  exact Nat.not_lt.mp hnlt

private theorem ls_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x ≤ BitVec.ofNat 64 c) = true) : len ≤ c := by
  have hle : x ≤ BitVec.ofNat 64 c := of_decide_eq_true h
  rwa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hle

private theorem step_memcpy_simd_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {rb rb' : MachineRegs}
    (hx30 : rb'.x30 = rb.x30) (hx0 : rb'.x0 = rb.x0) (hsimd : rb'.simd = rb.simd)
    (hcs : CalleeSavedPreserved rb rb') :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x188)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo rb.x1 dq srcBs ∗
        ptsTo rb.x0 .full srcBs ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb'', ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb''.x0 = rb.x0 ∧ rb''.simd = rb.simd⌝)) := by
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl (by decide) (by decide +kernel) (by decide +kernel) rfl
    (inst := .ret .x30) (by decide +kernel) rfl ?_
  change Reaches onExit rb'.x30 _ _; rw [hx30]
  refine Reaches.ret rfl hcs ?_
  sep_cancel

private theorem memcpy_epilogue_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (curOff k : Nat)
    (x1Init x2Init x14Init : BitVec 64) (psInit : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_64 : 64 ≤ srcBs.length) (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k) (hcur_bnd : curOff + 64 ≤ srcBs.length)
    (htail_cov : srcBs.length - 64 ≤ curOff + 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x158)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := x1Init, x2 := x2Init, x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length, x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (Carbon.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (Carbon.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init, pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x158 (srcBs.length - 64) 16
  memcpy_store 0x15c curOff 16
  memcpy_load 0x160 (srcBs.length - 48) 16
  memcpy_store 0x164 (curOff + 16) 16
  memcpy_load 0x168 (srcBs.length - 32) 16
  memcpy_store 0x16c (curOff + 32) 16
  memcpy_load 0x170 (srcBs.length - 16) 16
  memcpy_store 0x174 (curOff + 48) 16
  memcpy_store 0x178 (srcBs.length - 64) 16
  memcpy_store 0x17c (srcBs.length - 48) 16
  memcpy_store 0x180 (srcBs.length - 32) 16
  memcpy_store 0x184 (srcBs.length - 16) 16
  rw [show max (max (max (max (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16))
        ((curOff + 32) + 16)) ((curOff + 48) + 16)) ((srcBs.length - 64) + 16))
        ((srcBs.length - 48) + 16)) ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) =
        srcBs.length by omega, dstPrefix_full]
  exact step_memcpy_simd_ret rfl rfl rfl (by constructor <;> rfl)

private theorem memcpy_loop_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (extra curOff curRem k : Nat)
    (x14Init : BitVec 64) (psInit : PState) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lt : srcBs.length < 2 ^ 64) (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k) (hsum : curOff + 128 + curRem = srcBs.length)
    (hrem_lo : extra * 64 + 1 ≤ curRem) (hrem_hi : curRem ≤ (extra + 1) * 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x130)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := rb.x1 + BitVec.ofNat 64 (curOff + 48), x2 := BitVec.ofNat 64 curRem,
          x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length, x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (Carbon.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (Carbon.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (Carbon.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init, pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝)) := by
  have _ := hdst_bound
  induction extra generalizing curOff curRem k psInit with
  | zero =>
    memcpy_store 0x130 curOff 16; memcpy_load 0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16; memcpy_load 0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16; memcpy_load 0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16; memcpy_load 0x14c (curOff + 112) 16
    sym_steps 1; sym_branch hhi
    · exfalso
      have := hi_true_to_le (by decide)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi; omega
    · rw [x3_step_64]
      refine Reaches.mono_pre ?_
        (memcpy_epilogue_simd rb (curOff + 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (rb.x1 + BitVec.ofNat 64 (curOff + 112))
          (BitVec.ofNat 64 curRem - 64#64) x14Init
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show curOff + 48 + 64 = curOff + 112 by omega,
        show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega]; sep_perm
  | succ extra ih =>
    memcpy_store 0x130 curOff 16; memcpy_load 0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16; memcpy_load 0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16; memcpy_load 0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16; memcpy_load 0x14c (curOff + 112) 16
    sym_steps 1; sym_branch hhi
    · rw [x3_step_64, bv64_ofNat_sub (by omega : 64 ≤ curRem),
          show curOff + 48 + 64 = (curOff + 64) + 48 by omega]
      refine Reaches.mono_pre ?_
        (ih (curOff + 64) (curRem - 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega,
        show (curOff + 64) + 48 = curOff + 112 by omega]; sep_perm
    · exfalso
      have := hi_false_to_le (by decide)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi; omega

private theorem memcpy_uninit_simd_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSimdSpec dq srcBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [memcpyUninitSimdSpec]
  apply Reaches.assert_pure
    (φ := 145 ≤ srcBs.length ∧ srcBs.length ≤ 4096 ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hn_lo, hn_hi, hlen, hdst_bound, _hsrc_bound⟩
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo rb.x1 dq srcBs ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ StackBelow rb.sp 0)
    (by sep_cancel) ?_
  let n := srcBs.length
  have hbv_toNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  have hx2_eq : rb.x2 = BitVec.ofNat 64 n := by dsimp [n]; rw [hlen]; exact hbv_toNat rb.x2
  have hdst_bound' : rb.x0.toNat + n ≤ 2 ^ 64 := by dsimp [n]; omega
  have hn_lt : n < 2 ^ 64 := by omega
  sym_steps 3; sym_branch hgt128
  · rw [← hlen, dstPrefix_zero rb.x0 srcBs n, hx2_eq]
    let low := (rb.x0 &&& 15#64).toNat
    let head := 16 - low
    have hlow_lt : low < 16 := by
      change (rb.x0 &&& 15#64).toNat < 16
      rw [and_15_toNat_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hx14_eq : rb.x0 &&& 15#64 = BitVec.ofNat 64 low := hbv_toNat _
    have hx3_eq : rb.x0 &&& 0xfffffffffffffff0#64 = rb.x0 - BitVec.ofNat 64 low := by
      rw [and_not15_eq_sub_and15, hx14_eq]
    have hx2_add : BitVec.ofNat 64 n + BitVec.ofNat 64 low = BitVec.ofNat 64 (n + low) := by
      rw [← BitVec.ofNat_add]
    memcpy_load 0x100 0 16
    sym_steps 4
    rw [hx14_eq, hx3_eq, hx2_add]
    memcpy_load 0x114 head 16
    memcpy_store 0x118 0 16
    memcpy_load 0x11c (head + 16) 16
    memcpy_load 0x120 (head + 32) 16
    memcpy_load 0x124 (head + 48) 16
    sym_steps 1
    have hm_lt : n + low < 2 ^ 64 := by omega
    have hm_toNat : n + low = (BitVec.ofNat 64 (n + low)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
    sym_branch hle144
    · exfalso
      have := ls_true_to_le (by decide) hm_toNat hle144; omega
    · let rem := (n + low) - 144
      let extra := (rem - 1) / 64
      have hx1_init : rb.x1 - BitVec.ofNat 64 low + 64#64 = rb.x1 + BitVec.ofNat 64 (head + 48) :=
        sub_low_add_lit (by omega) (by omega)
      have hx2_init : BitVec.ofNat 64 (n + low) - 144#64 = BitVec.ofNat 64 rem :=
        bv64_ofNat_sub (by omega)
      rw [sub_low_eq_add_head_sub16 rb.x0 hlow_lt, hx1_init, hx2_init]
      refine Reaches.mono_pre ?_
        (memcpy_loop_simd extra head rem (max 0 (0 + 16))
          (BitVec.ofNat 64 low) (subPState (BitVec.ofNat 64 (n + low)) 144#64) rb
          hdst_bound' hn_lt (by omega) (by omega) (by omega) (by omega) (by omega))
      sep_perm
  · exfalso
    have := hi_false_to_le (c := 128) (by decide) hlen hgt128; omega

theorem kyberCtx_memcpy_uninit_simd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") (Kyber1024LoadedCtx pl) (memcpyUninitSimdSpec dq srcBs) := by
  rw [hpl.sym_memcpy]
  exact AbiCallOk.mono_ctx (by dsimp only [Kyber1024LoadedCtx]; sep_cancel)
    (memcpy_uninit_simd_atom_ok onExit pl dq srcBs)

/-! ## 2. `ser11` Row Invariant & Loop Setup (`+0x82f4 .. +0x839c`) -/

@[expose] def EncSer11RowRegs (spF : BitVec 64) (row : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x19 = spF + 0x2a30#64 ∧
  rb.x20 = spF + 0x3260#64 ∧
  rb.x22 = spF + 0x70e0#64 ∧
  rb.x23 = BitVec.ofNat 64 row ∧
  rb.x24 = spF + 0x7ae0#64 ∧
  rb.x25 = 0x160#64 ∧
  rb.x26 = spF + 0x7e50#64 ∧
  rb.x27 = spF + 0x5a70#64 ∧
  rb.x29 = spF + 0x8120#64 ∧
  rb.simd.v8 = 0x0000000000000000ffff000000000000#128 ∧
  rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128 ∧
  rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128 ∧
  rb.simd.v11 = 0x0000000000000000fffffffe00000000#128 ∧
  rb.simd.v12 = 0x00000000000000000007040100060300#128

@[expose] def ser11ConstSpills (spF : BitVec 64) : SepProp :=
  ptsTo (spF + 0x970#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
  ptsTo (spF + 0x980#64) .full (leBytes128 (dup4x32 1664#32)) ∗
  ptsTo (spF + 0x990#64) .full (leBytes128 (dup4x32 0x07fff800#32)) ∗
  ptsTo (spF + 0x9a0#64) .full (leBytes128 (dup8x16 3329#16))

private def encUCopyPrepBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x82f4 0x24

private def encSer11SetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5302 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x831c 0x80
    relocs := [
      { offset := 0x020, kind := .adrpHi21, target := .atom cst8_off148AtomId 0, addend := 0 },
      { offset := 0x028, kind := .ldst64Lo12, target := .atom cst8_off148AtomId 0, addend := 0 },
      { offset := 0x064, kind := .adrpHi21, target := .atom cst8_off140AtomId 0, addend := 0 },
      { offset := 0x068, kind := .ldst64Lo12, target := .atom cst8_off140AtomId 0, addend := 0 },
      { offset := 0x074, kind := .adrpHi21, target := .atom cst8_off138AtomId 0, addend := 0 },
      { offset := 0x078, kind := .ldst64Lo12, target := .atom cst8_off138AtomId 0, addend := 0 }
    ] }

private theorem encSer11SetupAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encSer11SetupAtom 0x831c = true := by decide +kernel

private def ser11SetupRodata (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst8_off138Atom plSub ∗
  RODataAtomLoaded cst8_off140Atom plSub ∗
  RODataAtomLoaded cst8_off148Atom plSub

private instance instSepPersistentSer11SetupRodata (plSub : LinkPlacement) :
    Carbon.SepPersistent (ser11SetupRodata plSub) := by
  unfold ser11SetupRodata; infer_instance

private theorem rodata_ser11_setup_sub (pl : LinkPlacement) :
    KyberEncapsRodataCtx pl ⊢
      ser11SetupRodata (shiftAtomPl pl kyberEncapsNeonAtom.id encSer11SetupAtom.id 0x831c) := by
  unfold ser11SetupRodata
  rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off138Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off140Atom),
      roDataAtomLoaded_shiftAtomPl_eq (datom := cst8_off148Atom)]
  unfold KyberEncapsRodataCtx
  sep_cancel

theorem ptsTo_quad512_eq (spF : BitVec 64) (off : Nat) (dq : Dfrac)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512) (h3 : b3.length = 512) :
    ptsTo (spF + BitVec.ofNat 64 off) dq (b0 ++ (b1 ++ (b2 ++ b3))) =
      (ptsTo (spF + BitVec.ofNat 64 off) dq b0 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x200)) dq b1 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x400)) dq b2 ∗
       ptsTo (spF + BitVec.ofNat 64 (off + 0x600)) dq b3) := by
  rw [ptsTo_append (by simp [h0, h1, h2, h3]), h0, BitVec.add_assoc, ← BitVec.ofNat_add,
      ptsTo_append (by simp [h1, h2, h3]), h1, BitVec.add_assoc, ← BitVec.ofNat_add,
      ptsTo_append (by simp [h2, h3]), h2, BitVec.add_assoc, ← BitVec.ofNat_add]

section SetupStep
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx poly16Bytes

private theorem step_enc_ser11_setup_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x2a30#64)
    (hx20 : rb.x20 = spF + 0x3260#64) (hx22 : rb.x22 = spF + 0x70e0#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rbOut : MachineRegs,
      EncSer11RowRegs spF 0 rbOut →
      Reaches onExit (plSub.atomAddr encSer11SetupAtom.id + 0x80#64)
        (CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ regsOwn rbOut ∗
          ser11ConstSpills spF ∗
          ptsTo (spF + 0x3258#64) .full (leBytes64 4#64) ∗
          ptsTo (spF + 0x3a60#64) .full (leBytes64 0#64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encSer11SetupAtom.id + 0#64)
      (CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x970#64) 16 ∗ ptsToUninit (spF + 0x980#64) 16 ∗
        ptsToUninit (spF + 0x990#64) 16 ∗ ptsToUninit (spF + 0x9a0#64) 16 ∗
        ptsToUninit (spF + 0x3258#64) 8 ∗ ptsToUninit (spF + 0x3a60#64) 8 ∗ R) post := by
  dsimp only [ser11SetupRodata]
  rw [show rb = { rb with
        sp := spF, x19 := spF + 0x2a30#64, x20 := spF + 0x3260#64,
        x22 := spF + 0x70e0#64, x29 := spF + 0x8120#64 }
      by cases rb; simp_all]
  ntt768_chunk_steps to 0x80
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hregs : EncSer11RowRegs spF 0 rbOut := by
    rw [hrbOut]; unfold EncSer11RowRegs; dsimp only
    rw [cst8_off138_word64, cst8_off140_word64, cst8_off148_word64]
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      by change (spF + 0x7000#64) + 0xae0#64 = _; rw [BitVec.add_assoc]; rfl,
      rfl,
      by change (spF + 0x7000#64) + 0xe50#64 = _; rw [BitVec.add_assoc]; rfl,
      by change (spF + 0x5000#64) + 0xa70#64 = _; rw [BitVec.add_assoc]; rfl,
      rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hc0 : Ntt768SimdBase.dup4x32
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 32188#64) &&& 18446744069414649855#64 ||| 10289152#64)))) =
      dup4x32 10321340#32 := by decide +kernel
  have hc1 : Ntt768SimdBase.dup4x32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 1664#64))) =
      dup4x32 1664#32 := by decide +kernel
  have hc2 : Ntt768SimdBase.dup4x32
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 576451956344616960#64)))) =
      dup4x32 0x07fff800#32 := by decide +kernel
  refine Reaches.mono_pre ?_ (hcont rbOut hregs)
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits,
    show (8#5 == 31#5) = false from rfl, show (9#5 == 31#5) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    ser11SetupRodata, ser11ConstSpills]
  rw [hc0, hc1, hc2]; sep_perm

end SetupStep

/-- Reusable `bl memcpy` stepper for `kyberEncapsNeonAtom` preserving `CalleeSavedPreserved` + `simd`. -/
theorem step_memcpy_simd_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (off endOff n : Nat)
    {spF dstPtr srcPtr : BitVec 64} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrsp : rb.sp = spF) (hx0 : rb.x0 = dstPtr) (hx1 : rb.x1 = srcPtr)
    (hx2 : rb.x2 = BitVec.ofNat 64 n)
    (hn_lo : 145 ≤ n := by decide) (hn_hi : n ≤ 4096 := by decide)
    (hlen : srcBs.length = n)
    (hdst_va : dstPtr.toNat + n ≤ 2 ^ 64) (hsrc_va : srcPtr.toNat + n ≤ 2 ^ 64)
    (hend : off + 4 = endOff := by rfl)
    (hrel : Carbon.ObjLink.relocSiteAt kyberEncapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } :=
      by decide +kernel)
    (hmem : off ∈ KyberEncapsCtx.encapsNeonCallOffs := by decide)
    (hw0 : (Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 :=
      by decide +kernel)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb rb' → rb'.x0 = dstPtr → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 endOff)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr dq srcBs ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        (StackBelow spF 1136 ∗ ptsToUninit dstPtr n ∗ ptsTo srcPtr dq srcBs ∗ R)) post := by
  subst hend
  have hn_bv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine step_call26_kyber (cap := 1136) (off := off)
    (r := { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 dq srcBs) (ctx_encNeon pl) hrel
    (hpl.veneer_encaps off hmem) rfl (kyberCtx_memcpy_uninit_simd_ok hpl dq srcBs)
    (hkind := rfl) (hadd := rfl) (hndef := rfl) (hw0 := hw0) (halign_atom := rfl)
    (hsp := hrsp ▸ hsp_al) (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hrsp, hx0, hx1, hx2, hn_bv, hlen]
      have hφ : 145 ≤ n ∧ n ≤ 4096 ∧ n = n ∧ dstPtr.toNat + n ≤ 2 ^ 64 ∧ srcPtr.toNat + n ≤ 2 ^ 64 :=
        ⟨hn_lo, hn_hi, rfl, hdst_va, hsrc_va⟩
      change _ ⊢ StackBelow spF 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, Carbon.pure_true, Carbon.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rb' hcs => ?_)
  dsimp only [memcpyUninitSimdSpec]; rw [hrsp, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dstPtr ∧ rb'.simd = rb.simd⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
        ptsTo dstPtr .full srcBs ∗ ptsTo srcPtr dq srcBs ∗ R))
    (by sep_cancel)
    (Reaches.pure_left fun ⟨hx0', hsimd'⟩ => hcont rb' hcs hx0' hsimd')

section InitCompose
attribute [local irreducible] Kyber1024LoadedCtx poly16Bytes

/-- Steps `kyberEncapsNeonAtom` `+0x82f4 .. +0x839c`: copies `u0..u3` (`2048` B) from
    `spF + 0x70e0` to `spF + 0x3260` and initializes `EncSer11RowRegs spF 0` + `ser11ConstSpills`. -/
theorem step_enc_ser11_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) {spF : BitVec 64} {u0 u1 u2 u3 : Poly16}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x2a30#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ (rbOut : MachineRegs) (hdrBs : List (BitVec 8)),
      EncSer11RowRegs spF 0 rbOut →
      hdrBs.length = 8 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ser11ConstSpills spF ∗
          ptsTo (spF + 0x3258#64) .full (leBytes64 4#64) ∗
          ptsTo (spF + 0x3260#64) .full (poly16Bytes u0) ∗
          ptsTo (spF + 0x3460#64) .full (poly16Bytes u1) ∗
          ptsTo (spF + 0x3660#64) .full (poly16Bytes u2) ∗
          ptsTo (spF + 0x3860#64) .full (poly16Bytes u3) ∗
          ptsTo (spF + 0x3a60#64) .full (leBytes64 0#64) ∗
          ptsTo (spF + 0x70e0#64) .full hdrBs ∗
          ptsToUninit (spF + 0x70e8#64) 512 ∗
          ptsToUninit (spF + 0x72e8#64) 0x7f8 ∗
          ptsToUninit (spF + 0x7ae0#64) 520 ∗
          ptsToUninit (spF + 0x7ce8#64) 8 ∗
          ptsToUninit (spF + 0x7cf0#64) 352 ∗
          ptsToUninit (spF + 0x7e50#64) 352 ∗
          ptsToUninit (spF + 0x7fb0#64) 0x130 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x970#64) 64 ∗
        ptsToUninit (spF + 0x3258#64) 0x810 ∗
        ptsTo (spF + 0x70e0#64) .full (poly16Bytes u0) ∗
        ptsTo (spF + 0x72e0#64) .full (poly16Bytes u1) ∗
        ptsTo (spF + 0x74e0#64) .full (poly16Bytes u2) ∗
        ptsTo (spF + 0x76e0#64) .full (poly16Bytes u3) ∗
        ptsToUninit (spF + 0x78e0#64) 0x800 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let uAll := poly16Bytes u0 ++ (poly16Bytes u1 ++ (poly16Bytes u2 ++ poly16Bytes u3))
  have huAll_len : uAll.length = 2048 := by simp [uAll, poly16Bytes_length]
  have hu_src := (ptsTo_quad512_eq spF 0x70e0 .full
    (poly16Bytes_length u0) (poly16Bytes_length u1)
    (poly16Bytes_length u2) (poly16Bytes_length u3)).symm
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu_src
  rw [sp_uninit_split spF 0x3258 8 0x808, sp_uninit_split spF 0x3260 2048 8]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [show rb = { rb with sp := spF, x19 := spF + 0x2a30#64, x29 := spF + 0x8120#64 }
      by cases rb; simp_all]
  refine enter_enc_subAtom 5301 0x82f4 0x24 encUCopyPrepBytes ?_; ntt768_chunk_steps to 0x24
  refine exit_enc_subAtom 5301 0x82f4 0x24 0x8318 encUCopyPrepBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs_at fun rb0 hrb0 => ?_
  have hsp_0 : rb0.sp = spF := by subst hrb0; rfl
  have hx0_0 : rb0.x0 = spF + 0x3260#64 := by subst hrb0; rfl
  have hx1_0 : rb0.x1 = spF + 0x70e0#64 := by subst hrb0; rfl
  have hx2_0 : rb0.x2 = 0x800#64 := by subst hrb0; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x3260#64) 2048 ∗
        ptsTo (spF + 0x70e0#64) .full uAll ∗ _))
    (by rw [← hu_src]; sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x8318 0x831c 2048 rb0 hsp_al hsp_0 hx0_0 hx1_0 hx2_0
    (by decide) (by decide) huAll_len (spF_off_bnd hsp_va 0x3260 2048) (spF_off_bnd hsp_va 0x70e0 2048)
    (hcont := fun rb1 hcs1 _ _ => ?_)
  have hsp1 : rb1.sp = spF := hcs1.sp_eq.trans hsp_0
  have hx19_1 : rb1.x19 = spF + 0x2a30#64 := hcs1.x19_eq.trans (by subst hrb0; rfl)
  have hx20_1 : rb1.x20 = spF + 0x3260#64 := hcs1.x20_eq.trans (by subst hrb0; rfl)
  have hx22_1 : rb1.x22 = spF + 0x70e0#64 := hcs1.x22_eq.trans (by subst hrb0; rfl)
  have hx29_1 : rb1.x29 = spF + 0x8120#64 := hcs1.x29_eq.trans (by subst hrb0; rfl)
  have hu_dst := ptsTo_quad512_eq spF 0x3260 .full
    (poly16Bytes_length u0) (poly16Bytes_length u1)
    (poly16Bytes_length u2) (poly16Bytes_length u3)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hu_dst
  have h70e0_split : ptsTo (spF + 0x70e0#64) .full uAll =
      (ptsTo (spF + 0x70e0#64) .full (uAll.take 8) ∗
       ptsTo (spF + 0x70e8#64) .full (uAll.drop 8)) := by
    have ht : (uAll.take 8).length = 8 := by rw [List.length_take, huAll_len]; rfl
    have hd : (uAll.drop 8).length = 2040 := by rw [List.length_drop, huAll_len]
    conv_lhs => rw [← List.take_append_drop 8 uAll]
    rw [ptsTo_append (by omega), ht, BitVec.add_assoc]; rfl
  rw [hu_dst, h70e0_split,
      sp_uninit_split spF 0x970 16 48, sp_uninit_split spF 0x980 16 32,
      sp_uninit_split spF 0x990 16 16]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine forget_ptsTo_at (addr := spF + 0x70e8#64) (bs := uAll.drop 8) ?_
  rw [show (uAll.drop 8).length = 2040 by rw [List.length_drop, huAll_len]]
  refine merge_uninit_sp spF 0x70e8 2040 0x800 0x78e0 0xff8 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x70e8 512 0xdf8, sp_uninit_split spF 0x72e8 0x7f8 0x600,
      sp_uninit_split spF 0x7ae0 520 0x3f8, sp_uninit_split spF 0x7ce8 8 0x3f0,
      sp_uninit_split spF 0x7cf0 352 0x290, sp_uninit_split spF 0x7e50 352 0x130]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encSer11SetupAtom.id 0x831c
  have hc := Carbon.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encSer11SetupAtom_ok))
  have hr := Carbon.extract_pers ((ctx_rodata pl).trans (rodata_ser11_setup_sub pl))
  have hpers : Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded encSer11SetupAtom plSub ∗ ser11SetupRodata plSub ∗ Kyber1024LoadedCtx pl := by
    dsimp only [plSub]; refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_); sep_perm
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x831c#64 =
      plSub.atomAddr encSer11SetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ _) (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_cancel; exact Entails.refl _))
    (step_enc_ser11_setup_sub rb1 hsp_al hsp1 hx19_1 hx20_1 hx22_1 hx29_1 fun rbOut hregs => ?_)
  have hpc_out : plSub.atomAddr encSer11SetupAtom.id + 0x80#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact Carbon.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x831c 0x80
  rw [hpc_out]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right (CodeAtomLoaded encSer11SetupAtom plSub) _) ?_
  refine Reaches.mono_pre (Carbon.sepConj_elim_right (ser11SetupRodata plSub) _) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (uAll.take 8) hregs (by rw [List.length_take, huAll_len]; rfl))

end InitCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a
