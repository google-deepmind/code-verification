/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak8
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Extra-Block Refill Iteration (`KyberKeyGenSampleKeccak3`)

Proves `kg_sample_keccak3_ok : KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`
of `kyberKeyGenNeonAtom`):
- Carves one `0xdc4`-byte relocation-free region (`+0x240c..+0x31d0`) out of `kyberKeyGenNeonAtom`,
  then slices 6 sub-atoms (`preK6`, `kgK6`, `k6ToK7`, `kgK7`, `squeeze1`, `clamp2`) from it so
  `decide +kernel` only traverses the 29 KB parent bytes once.
- Proves Part 1 (`preK6`, `+0x240c → +0x2458`) establishing `kgMidV` (`x8 = 0 ∧ decK6VState`) and
  `kgMidSpills` (`kgK6Mem ∗ kgMidRestSpills`).
- Proves Part 2 (`postK6`, `+0x2458 → +0x31d0 | +0x240c`) composing `kgK6_ok`, `k6ToK7`, `kgK7_ok`,
  `squeeze1` (`+0x2c18 → +0x2dd4`), the abstract `KgSampleRej2Spec` parameter (`+0x2dd4 → +0x30f4`),
  and `kgClamp2_ok` (`+0x30f4 → +0x31d0 | +0x240c`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent MachineRegs SimdRegs Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
  keccakAbsorb keccakPermuteN
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  clampSampled packHalfwordsLE RejSlotRawInv RejSlotClampedInv
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane lane64_dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
  lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRefillHdrOff kgRefillK6Off kgRej2EntryOff kgRej2ExitOff kgPostRefillOff
  KgPostSqzRegs kgScratchUninit spDual spU16 kgExtraHdrVState kgExtraHdrSpills
  KgSampleRej2Spec KgSampleKeccak3Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128BlockAt_of_permute_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a (
  hwRoundLane_0 hwRoundLane_1 hwRoundLane_2 hwRoundLane_3 hwRoundLane_4
  hwRoundLane_5 hwRoundLane_6 hwRoundLane_7 hwRoundLane_8 hwRoundLane_9
  hwRoundLane_10 hwRoundLane_11 hwRoundLane_12 hwRoundLane_13 hwRoundLane_14
  hwRoundLane_15 hwRoundLane_16 hwRoundLane_17 hwRoundLane_18 hwRoundLane_19
  hwRoundLane_20 hwRoundLane_21 hwRoundLane_22 hwRoundLane_23 hwRoundLane_24
  keccakRoundsFrom keccakRoundsFrom_zero keccakRoundsFrom_23 keccakRoundsFrom_step
  bne_8r_ne_0xc0
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  step_seg_keccakRc_ld1r bv64_ofNat_8r_add8
  bind_regs_code3 finish_round_regs reaches_uninit16_at reaches_rw_sp_lane
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak8 (
  decK6VState decK6Keep decK6Keep_refl decK6Keep_trans
  decK7VState decK7Keep decK7Keep_refl decK7Keep_trans
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  ptsToUninit_eq_uninit8Range rate21LanesAt fold_rate21LanesAt
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (
  cnts4 slots4 sqz4 rejSlotRawInv_sampled_le_271 bv64_csel_clamp_decide
  bv64_lt256_iff_clamp bv64_not_lt256_iff_clamp
  bv64_le255_iff_clamp bv64_not_le255_iff_clamp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  ClampKeepGpr cnts4_sp_eq clamp2Simd
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  rej_extra1_clamped RowClampedInv bupd_uninit_at_tail
  enter_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (lane64_zext64_fin0)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (
  enter_clamp2_block exit_clamp2_done_block exit_clamp2_more_block
)

attribute [local irreducible]
  keccakF1600 keccakF1600Round keccakAbsorb
  Arm64.leBytes64 Arm64.leBytes128
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt

/-! ## 1. Tight Region Sub-Atoms (`+0x240c .. +0x31d0`) -/

private theorem kyberKeyGenNeonAtom_bytes_len :
    kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by
  decide +kernel

private def kgRefillRegionAtom : CodeAtom :=
  subAtom 1300 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x240c 0xdc4)

private theorem kgRefillRegion_bytes_eq :
    kgRefillRegionAtom.bytes = (kyberKeyGenNeonAtom.bytes.drop 0x240c).take 0xdc4 := by
  decide +kernel

private theorem kgRefillRegion_norel :
    kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < 0x240c ∨ 0x240c + 0xdc4 ≤ r.offset)) = true := by
  decide +kernel

private theorem kgRefill_subslice_sub {pl : LinkPlacement} {idx rel len : Nat}
    {bs : List (BitVec 8)}
    (hbs : bs = (kgRefillRegionAtom.bytes.drop rel).take len)
    (hrel4 : rel % 4 = 0 := by decide)
    (hlen4 : len % 4 = 0 := by decide)
    (hbnd : rel + len ≤ 0xdc4 := by decide) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (0x240c + rel))) := by
  have hbsFull : bs = (kyberKeyGenNeonAtom.bytes.drop (0x240c + rel)).take len := by
    rw [hbs, kgRefillRegion_bytes_eq, List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (by omega)]
  have hrelSub :
      kyberKeyGenNeonAtom.relocs.all
        (fun r => decide (r.offset < 0x240c + rel ∨ (0x240c + rel) + len ≤ r.offset)) = true := by
    rw [List.all_eq_true]
    intro r hr
    have h0 := of_decide_eq_true (List.all_eq_true.mp kgRefillRegion_norel r hr)
    exact decide_eq_true (by omega)
  exact codeAtomLoaded_subslice_noRelocs (start := 0x240c + rel) (len := len)
    kyberKeyGenNeonAtom_bytes_len hbsFull hlen4 (by omega) rfl (by omega) hrelSub

private def kgExtraPreK6Atom : CodeAtom :=
  subAtom 1301 (kyber_slice_bytes% kgRefillRegionAtom 0x0 0x4c)
private theorem kgExtraPreK6Atom_len : kgExtraPreK6Atom.bytes.length = 0x4c := by decide +kernel
private theorem kgExtraPreK6Atom_norel : kgExtraPreK6Atom.relocs = [] := rfl
private theorem kgExtraPreK6Atom_align : Nat.max kgExtraPreK6Atom.align 4 % 4 = 0 := rfl
private theorem kgExtraPreK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgExtraPreK6Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x240c#64)) :=
  kgRefill_subslice_sub (idx := 1301) (rel := 0x0) (len := 0x4c) (by decide +kernel)

private def kgK6Atom : CodeAtom :=
  subAtom 1302 (kyber_slice_bytes% kgRefillRegionAtom 0x4c 0x338)
private theorem kgK6Atom_len : kgK6Atom.bytes.length = 0x338 := by decide +kernel
private theorem kgK6Atom_norel : kgK6Atom.relocs = [] := rfl
private theorem kgK6Atom_align : Nat.max kgK6Atom.align 4 % 4 = 0 := rfl
private theorem kgK6Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK6Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2458#64)) :=
  kgRefill_subslice_sub (idx := 1302) (rel := 0x4c) (len := 0x338) (by decide +kernel)

private def kgExtraK6ToK7Atom : CodeAtom :=
  subAtom 1303 (kyber_slice_bytes% kgRefillRegionAtom 0x384 0x14c)
private theorem kgExtraK6ToK7Atom_len : kgExtraK6ToK7Atom.bytes.length = 0x14c := by decide +kernel
private theorem kgExtraK6ToK7Atom_norel : kgExtraK6ToK7Atom.relocs = [] := rfl
private theorem kgExtraK6ToK7Atom_align : Nat.max kgExtraK6ToK7Atom.align 4 % 4 = 0 := rfl
private theorem kgExtraK6ToK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgExtraK6ToK7Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2790#64)) :=
  kgRefill_subslice_sub (idx := 1303) (rel := 0x384) (len := 0x14c) (by decide +kernel)

private def kgK7Atom : CodeAtom :=
  subAtom 1304 (kyber_slice_bytes% kgRefillRegionAtom 0x4d0 0x33c)
private theorem kgK7Atom_len : kgK7Atom.bytes.length = 0x33c := by decide +kernel
private theorem kgK7Atom_norel : kgK7Atom.relocs = [] := rfl
private theorem kgK7Atom_align : Nat.max kgK7Atom.align 4 % 4 = 0 := rfl
private theorem kgK7Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgK7Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x28dc#64)) :=
  kgRefill_subslice_sub (idx := 1304) (rel := 0x4d0) (len := 0x33c) (by decide +kernel)

private def kgExtraSqueeze1Atom : CodeAtom :=
  subAtom 1305 (kyber_slice_bytes% kgRefillRegionAtom 0x80c 0x1ac)
private theorem kgExtraSqueeze1Atom_len : kgExtraSqueeze1Atom.bytes.length = 0x1ac := by decide +kernel
private theorem kgExtraSqueeze1Atom_norel : kgExtraSqueeze1Atom.relocs = [] := rfl
private theorem kgExtraSqueeze1Atom_align : Nat.max kgExtraSqueeze1Atom.align 4 % 4 = 0 := rfl
private theorem kgExtraSqueeze1Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgExtraSqueeze1Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x2c18#64)) :=
  kgRefill_subslice_sub (idx := 1305) (rel := 0x80c) (len := 0x1ac) (by decide +kernel)

private def kgClamp2Atom : CodeAtom :=
  subAtom 1306 (kyber_slice_bytes% kgRefillRegionAtom 0xce8 0xdc)
private theorem kgClamp2Atom_len : kgClamp2Atom.bytes.length = 0xdc := by decide +kernel
private theorem kgClamp2Atom_norel : kgClamp2Atom.relocs = [] := rfl
private theorem kgClamp2Atom_align : Nat.max kgClamp2Atom.align 4 % 4 = 0 := rfl
private theorem kgClamp2Atom_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgClamp2Atom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x30f4#64)) :=
  kgRefill_subslice_sub (idx := 1306) (rel := 0xce8) (len := 0xdc) (by decide +kernel)

/-! ## 2. 24-Round Inline NEON `Keccak-f[1600]` Loops `kgK6` & `kgK7` -/

private def kgK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗
  ptsToUninit (sp + 0x800#64) 16 ∗
  ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗
  ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16

private def kgK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗
  ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗
  ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗
  ptsToUninit (sp + 0x900#64) 16

set_option maxHeartbeats 400000 in
private theorem kgK6_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = BitVec.ofNat 64 (8 * r)) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x8 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      decK6VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK6Atom.id + 0x334#64)
        (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK6ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK6Atom.id)
      (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK6Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv1, hv5, hv15, hv11, hv3, hv2, hv27, hv22, hv9, hv31, hv4, hv25, hv26, hv14, hv17, hv12, hv16, hv28, hv23, hv10, hv29, hv24, hv6, hv13⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with
      sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x8 := BitVec.ofNat 64 (8 * r),
      simd := { rb.simd with
        v1 := dualLane s0 s1 0, v5 := dualLane s0 s1 1, v15 := dualLane s0 s1 2,
        v11 := dualLane s0 s1 3, v3 := dualLane s0 s1 4, v2 := dualLane s0 s1 5,
        v27 := dualLane s0 s1 6, v22 := dualLane s0 s1 7, v9 := dualLane s0 s1 8,
        v31 := dualLane s0 s1 9, v4 := dualLane s0 s1 10, v25 := dualLane s0 s1 11,
        v26 := dualLane s0 s1 12, v14 := dualLane s0 s1 13, v17 := dualLane s0 s1 14,
        v12 := dualLane s0 s1 16, v16 := dualLane s0 s1 17, v28 := dualLane s0 s1 18,
        v23 := dualLane s0 s1 19, v10 := dualLane s0 s1 20, v29 := dualLane s0 s1 21,
        v24 := dualLane s0 s1 22, v6 := dualLane s0 s1 23, v13 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv1 hv5 hv15 hv11 hv3 hv2 hv27 hv22 hv9 hv31 hv4 hv25 hv26 hv14 hv17 hv12 hv16 hv28 hv23 hv10 hv29 hv24 hv6 hv13; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold kgK6Mem
  sym_keccak_seg kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align hsp16 to 0x2ac
  apply step_seg_keccakRc_ld1r kgK6Atom_len kgK6Atom_norel kgK6Atom_align
    (by decide) (by decide) rfl
    (rnBits := 9#5) (rm := 0#5) (vt := 1#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align hsp16 to 0x334
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x7d0#64)
  apply reaches_uninit16_at (sp + 0x830#64)
  apply reaches_uninit16_at (sp + 0x840#64)
  apply reaches_uninit16_at (sp + 0x850#64)
  apply reaches_uninit16_at (sp + 0x860#64)
  apply reaches_uninit16_at (sp + 0x8d0#64)
  apply reaches_uninit16_at (sp + 0x8f0#64)
  apply reaches_uninit16_at (sp + 0x900#64)
  apply reaches_rw_sp_lane (sp + 0x7f0#64) _ (hwRoundLane_15 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x800#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x930#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x940#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK6ExitMem; sep_perm
  · rw [hrbFin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]
    exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_1 s0 s1 _, hwRoundLane_2 s0 s1 _,
      hwRoundLane_3 s0 s1 _, hwRoundLane_4 s0 s1 _, hwRoundLane_5 s0 s1 _,
      hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _, hwRoundLane_8 s0 s1 _,
      hwRoundLane_9 s0 s1 _, hwRoundLane_10 s0 s1 _, hwRoundLane_11 s0 s1 _,
      hwRoundLane_12 s0 s1 _, hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _,
      hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _,
      hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _,
      hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK6_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x8 = BitVec.ofNat 64 (8 * (23 - rem)) → decK6VState rb s0 s1 →
        (∀ rb' : MachineRegs, decK6Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x8 = 0xc0#64 → decK6VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK6Atom.id + 0x338#64)
            (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK6ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK6Atom.id)
          (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK6Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK6_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x8 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (decK6Keep_trans hk1 (by rw [hrb']; exact decK6Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold decK6VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK6_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with
            x8 := BitVec.ofNat 64 (8 * (r + 1)),
            pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          unfold kgK6ExitMem; simp only [Carbon.sepConj_assoc]
          apply reaches_uninit16_at (sp + 0x800#64)
          apply reaches_uninit16_at (sp + 0x930#64)
          apply reaches_uninit16_at (sp + 0x940#64)
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold decK6VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb'
                (decK6Keep_trans hk1 (decK6Keep_trans (by rw [hrb2]; exact decK6Keep_refl _) hk'))
                hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by unfold kgK6Mem; sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' →
      rb'.x8 = 0xc0#64 →
      decK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK6Atom.id + 0x338#64)
        (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK6Atom.id)
      (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK6Mem sp s0 s1 ∗ R) post := by
  exact kgK6_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

private def kgK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗
  ptsToUninit (sp + 0x890#64) 16 ∗
  ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗
  ptsToUninit (sp + 0x8c0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16

private abbrev kgK7ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  kgK7Mem sp s0 s1

set_option maxHeartbeats 400000 in
private theorem kgK7_round_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x930 ≤ 2 ^ 64)
    {r : Nat} (hr : r < 24) (s0 s1 : KeccakState)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = BitVec.ofNat 64 (8 * r)) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' →
      let rc := keccakRoundConstants.getD r 0#64
      let s0' := keccakF1600Round s0 rc
      let s1' := keccakF1600Round s1 rc
      rb'.x10 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb'.pstate = Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      decK7VState rb' s0' s1' →
      Reaches onExit (pl.atomAddr kgK7Atom.id + 0x338#64)
        (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK7ExitMem sp s0' s1' ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK7Atom.id)
      (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK7Mem sp s0 s1 ∗ R) post := by
  rcases hv with ⟨hv21, hv28, hv15, hv16, hv27, hv22, hv26, hv7, hv24, hv17, hv10, hv14, hv25, hv18, hv9, hv23, hv19, hv20⟩
  have hsp_orig : rb.sp = sp := hsp
  have hrc_orig : rb.x20 = pl.atomAddr keccakRcAtom.id := hrc
  have hrb : rb = { rb with
      sp := sp, x20 := pl.atomAddr keccakRcAtom.id, x10 := BitVec.ofNat 64 (8 * r),
      simd := { rb.simd with
        v21 := dualLane s0 s1 0, v28 := dualLane s0 s1 6, v15 := dualLane s0 s1 7,
        v16 := dualLane s0 s1 8, v27 := dualLane s0 s1 11, v22 := dualLane s0 s1 12,
        v26 := dualLane s0 s1 13, v7 := dualLane s0 s1 14, v24 := dualLane s0 s1 15,
        v17 := dualLane s0 s1 16, v10 := dualLane s0 s1 17, v14 := dualLane s0 s1 18,
        v25 := dualLane s0 s1 19, v18 := dualLane s0 s1 20, v9 := dualLane s0 s1 21,
        v23 := dualLane s0 s1 22, v19 := dualLane s0 s1 23, v20 := dualLane s0 s1 24 } } := by
    cases rb; rename_i x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp_ pstate fpsr simd
    cases simd; dsimp only at *
    subst hsp hrc hcnt hv21 hv28 hv15 hv16 hv27 hv22 hv26 hv7 hv24 hv17 hv10 hv14 hv25 hv18 hv9 hv23 hv19 hv20; rfl
  rw [hrb]; clear hrb
  let _ := hspBnd
  unfold kgK7Mem
  sym_keccak_seg kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align hsp16 to 0x2e4
  apply step_seg_keccakRc_ld1r kgK7Atom_len kgK7Atom_norel kgK7Atom_align
    (by decide) (by decide) rfl
    (rnBits := 11#5) (rm := 0#5) (vt := 1#5) (by decide +kernel) hr rfl
  sym_keccak_seg kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align hsp16 to 0x338
  apply bind_regs_code3; intro rbFin hrbFin
  apply reaches_uninit16_at (sp + 0x7d0#64)
  apply reaches_uninit16_at (sp + 0x890#64)
  apply reaches_uninit16_at (sp + 0x8a0#64)
  apply reaches_uninit16_at (sp + 0x8b0#64)
  apply reaches_uninit16_at (sp + 0x8c0#64)
  apply reaches_uninit16_at (sp + 0x8e0#64)
  apply reaches_rw_sp_lane (sp + 0x7e0#64) _ (hwRoundLane_2 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x810#64) _ (hwRoundLane_10 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x820#64) _ (hwRoundLane_1 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x870#64) _ (hwRoundLane_3 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x880#64) _ (hwRoundLane_5 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x910#64) _ (hwRoundLane_9 s0 s1 (keccakRoundConstants.getD r 0#64))
  apply reaches_rw_sp_lane (sp + 0x920#64) _ (hwRoundLane_4 s0 s1 (keccakRoundConstants.getD r 0#64))
  refine finish_round_regs ?_ (hcont rbFin ?_ ?_ ?_ ?_)
  · unfold kgK7ExitMem kgK7Mem; sep_perm
  · rw [hrbFin]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, (by symm; exact hrc_orig), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (by symm; exact hsp_orig), rfl⟩
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]; dsimp only; rw [bv64_ofNat_8r_add8]
  · rw [hrbFin]
    exact ⟨hwRoundLane_0 s0 s1 _, hwRoundLane_6 s0 s1 _, hwRoundLane_7 s0 s1 _,
      hwRoundLane_8 s0 s1 _, hwRoundLane_11 s0 s1 _, hwRoundLane_12 s0 s1 _,
      hwRoundLane_13 s0 s1 _, hwRoundLane_14 s0 s1 _, hwRoundLane_15 s0 s1 _,
      hwRoundLane_16 s0 s1 _, hwRoundLane_17 s0 s1 _, hwRoundLane_18 s0 s1 _,
      hwRoundLane_19 s0 s1 _, hwRoundLane_20 s0 s1 _, hwRoundLane_21 s0 s1 _,
      hwRoundLane_22 s0 s1 _, hwRoundLane_23 s0 s1 _, hwRoundLane_24 s0 s1 _⟩

private theorem kgK7_rounds_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x930 ≤ 2 ^ 64) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        rb.sp = sp → rb.x20 = pl.atomAddr keccakRcAtom.id →
        rb.x10 = BitVec.ofNat 64 (8 * (23 - rem)) → decK7VState rb s0 s1 →
        (∀ rb' : MachineRegs, decK7Keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          rb'.x10 = 0xc0#64 → decK7VState rb' s0F s1F →
          Reaches onExit (pl.atomAddr kgK7Atom.id + 0x33c#64)
            (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              kgK7ExitMem sp s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr kgK7Atom.id)
          (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            kgK7Mem sp s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hsp hrc hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact kgK7_round_ok hsp16 hspBnd (r := 23) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hv1' := hv1
        have hrb1 : rb1 = { rb1 with x10 := 0xc0#64, pstate := Carbon.subPState 0xc0#64 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        refine bind_regs_code3 fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcont rb'
            (decK7Keep_trans hk1 (by rw [hrb']; exact decK7Keep_refl _))
            (by rw [hrb'])
            (by
              have hsimd : rb'.simd = rb1.simd := by rw [hrb']
              unfold decK7VState at hv1' ⊢; rwa [hsimd]))
        sep_perm)
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hsp hrc hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl, keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact kgK7_round_ok hsp16 hspBnd (r := r) (by omega) s0 s1 hsp hrc hcnt hv
      (fun rb1 hk1 hcnt1 hpst1 hv1 => by
        have hk1_cp := hk1; have hv1' := hv1
        rcases hk1_cp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrc1, _, _, _, _, _, _, _, _, _, _, hsp1, _⟩
        have hrb1 : rb1 = { rb1 with
            x10 := BitVec.ofNat 64 (8 * (r + 1)),
            pstate := Carbon.subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 } := by
          cases rb1; dsimp only at *; subst hcnt1 hpst1; rfl
        rw [hrb1]; clear hrb1
        sym_branch hne
        · refine bind_regs_code3 fun rb2 hrb2 => ?_
          have hstep := ih (by omega)
            (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
            (rb := rb2) (R := R) (post := post)
            (by rw [hrb2]; exact hsp1.trans hsp) (by rw [hrb2]; exact hrc1.trans hrc)
            (by rw [hrb2]; dsimp only; rw [hr_succ])
            (by
              have hsimd : rb2.simd = rb1.simd := by rw [hrb2]
              unfold decK7VState at hv1' ⊢; rwa [hsimd])
            (fun rb' hk' hcnt' hv' => by
              rw [hr_succ] at hv' ⊢
              exact hcont rb'
                (decK7Keep_trans hk1 (decK7Keep_trans (by rw [hrb2]; exact decK7Keep_refl _) hk'))
                hcnt' hv')
          rw [BitVec.add_zero]; exact Carbon.Reaches.mono_pre (by sep_perm) hstep
        · exfalso; exact bne_8r_ne_0xc0 hr_lt hne)

private theorem kgK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x930 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' →
      rb'.x10 = 0xc0#64 →
      decK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK7Atom.id + 0x33c#64)
        (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK7Atom.id)
      (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        kgK7Mem sp s0 s1 ∗ R) post := by
  exact kgK7_rounds_from hsp16 hspBnd 23 (by omega) s0 s1 hsp hrc hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

/-! ## 3. Counter Clamping & Loop-Exit Stepper (`kgClamp2_ok`, `+0x30f4 → +0x31d0 | +0x240c`) -/

private theorem decide_lt256_true {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 256#64) = true) : clampSampled s < 256 :=
  (bv64_lt256_iff_clamp hs).mp (of_decide_eq_true h)

private theorem decide_lt256_false {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s < 256#64) = false) : clampSampled s = 256 :=
  (bv64_not_lt256_iff_clamp hs).mp (of_decide_eq_false h)

private theorem decide_le255_true {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s ≤ 0xff#64) = true) : clampSampled s < 256 :=
  (bv64_le255_iff_clamp hs).mp (of_decide_eq_true h)

private theorem decide_le255_false {s : Nat} (hs : s ≤ 271)
    (h : decide (BitVec.ofNat 64 s ≤ 0xff#64) = false) : clampSampled s = 256 :=
  (bv64_not_le255_iff_clamp hs).mp (of_decide_eq_false h)

private def clamp2ReadKg (sp : BitVec 64)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) :
    SepProp :=
  ptsTo (sp + 0x420#64) .full (leBytes128 w5) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 w1) ∗
  ptsTo (sp + 0x440#64) .full (leBytes128 w17) ∗
  ptsTo (sp + 0x460#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 w25) ∗
  ptsTo (sp + 0x480#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x4a0#64) .full (leBytes128 w29) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 w16) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 w26) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 w28) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 w8) ∗
  ptsTo (sp + 0x840#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 w14) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 w0) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 w7) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 w15) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 w3)

private def clamp2WriteUninitKg (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x450#64) 16 ∗
  ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗
  ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗
  ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16

private def clamp2WrittenKg (sp : BitVec 64) (sv : SimdRegs) : SepProp :=
  ptsTo (sp + 0x450#64) .full (leBytes128 sv.v21) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 sv.v17) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 sv.v1) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 sv.v26) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 sv.v4) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 sv.v27) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 sv.v10) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 sv.v31)

set_option maxHeartbeats 400000 in
private theorem kgClamp2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx28 : rb.x28 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id + 0xdc#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗
          R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd
        w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨
        clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 →
      RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 →
      RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id - 0xce8#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) (clampSampled s0) (clampSampled s1)
            (clampSampled s2) (clampSampled s3) ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗
          R) post) :
    Reaches onExit (pl.atomAddr kgClamp2Atom.id)
      (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb ∗
        cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
        clamp2WriteUninitKg sp ∗
        clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗
        R) post := by
  have hs0 := rejSlotRawInv_sampled_le_271 hi0
  have hs1 := rejSlotRawInv_sampled_le_271 hi1
  have hs2 := rejSlotRawInv_sampled_le_271 hi2
  have hs3 := rejSlotRawInv_sampled_le_271 hi3
  have hc0 := hi0.clamp; have hc1 := hi1.clamp; have hc2 := hi2.clamp; have hc3 := hi3.clamp
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  dsimp only at hrb_sp hx28; cases hrb_sp.symm; subst hx28
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  rw [← BitVec.add_zero (pl.atomAddr kgClamp2Atom.id), cnts4_sp_eq sp 0x61d0 s0 s1 s2 s3]
  unfold clamp2WriteUninitKg clamp2ReadKg
  simp only [Carbon.sepConj_assoc]
  sym_sample_seg kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align hsp16 to 0xc0
  simp only [bv64_csel_clamp_decide hs0, bv64_csel_clamp_decide hs1,
    bv64_csel_clamp_decide hs2, bv64_csel_clamp_decide hs3]
  sym_branch hlo3
  · have hlt3 : clampSampled s3 < 256 := decide_lt256_true hs3 hlo3
    refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
      (hcontMore rb'
        (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (by rw [hrb']; rfl) (Or.inr (Or.inr (Or.inr hlt3))) hc0 hc1 hc2 hc3)
    rw [cnts4_sp_eq sp 0x61d0]; unfold clamp2WrittenKg clamp2ReadKg; dsimp only; sep_perm
  · have heq3 : clampSampled s3 = 256 := decide_lt256_false hs3 hlo3
    sym_sample_seg kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align hsp16 to 0xc8
    sym_branch hlo2
    · have hlt2 : clampSampled s2 < 256 := decide_lt256_true hs2 hlo2
      refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
        (hcontMore rb'
          (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (by rw [hrb']; rfl) (Or.inr (Or.inr (Or.inl hlt2))) hc0 hc1 hc2 hc3)
      rw [cnts4_sp_eq sp 0x61d0]; unfold clamp2WrittenKg clamp2ReadKg; dsimp only; sep_perm
    · have heq2 : clampSampled s2 = 256 := decide_lt256_false hs2 hlo2
      sym_sample_seg kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align hsp16 to 0xd0
      sym_branch hlo1
      · have hlt1 : clampSampled s1 < 256 := decide_lt256_true hs1 hlo1
        refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
          (hcontMore rb'
            (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            (by rw [hrb']; rfl) (Or.inr (Or.inl hlt1)) hc0 hc1 hc2 hc3)
        rw [cnts4_sp_eq sp 0x61d0]; unfold clamp2WrittenKg clamp2ReadKg; dsimp only; sep_perm
      · have heq1 : clampSampled s1 = 256 := decide_lt256_false hs1 hlo1
        sym_sample_seg kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align hsp16 to 0xd8
        sym_branch hls0
        · have hlt0 : clampSampled s0 < 256 := decide_le255_true hs0 hls0
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcontMore rb'
              (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (by rw [hrb']; rfl) (Or.inl hlt0) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq sp 0x61d0]; unfold clamp2WrittenKg clamp2ReadKg; dsimp only; sep_perm
        · have heq0 : clampSampled s0 = 256 := decide_le255_false hs0 hls0
          rw [heq0] at hc0 ⊢; rw [heq1] at hc1 ⊢; rw [heq2] at hc2 ⊢; rw [heq3] at hc3 ⊢
          refine bind_regs_code fun rb' hrb' => Carbon.Reaches.mono_pre ?_
            (hcontDone rb'
              (by rw [hrb']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
              (by rw [hrb']; rfl) hc0 hc1 hc2 hc3)
          rw [cnts4_sp_eq sp 0x61d0]; unfold clamp2WrittenKg clamp2ReadKg; dsimp only; sep_perm

/-! ## 4. Framing Helpers & Part 1 (`kg_refill_preK6_ok`, `+0x240c → +0x2458`) -/

private theorem kgPostSqzRegs_of_wrapKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : RejWrapKeep rb rb') :
    KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩,
         e1.trans h1⟩

private theorem kgPostSqzRegs_of_clampKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : ClampKeepGpr rb rb') :
    KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩,
         e1.trans h1⟩

private theorem fold_sqz4_168_kg (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x5bd0#64) .full b0 ∗
      (ptsTo (sp + 0x5c78#64) .full b1 ∗
        (ptsTo (sp + 0x5d20#64) .full b2 ∗ ptsTo (sp + 0x5dc8#64) .full b3))) =
      sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]

private theorem bupd_sqz4_168_to_uninit_kg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    (hcont : Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x5bd0#64) 672 ∗ rAfter))) post) :
    Reaches onExit pc
      (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]
  simp only [Carbon.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_
  pull_sp sp [0x5c78]
  refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x5d20]
  refine bupd_uninit_at_tail hb2 rfl ?_
  pull_sp sp [0x5dc8]
  refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x5bd0, 0x5c78, 0x5d20, 0x5dc8]
  have hmerge :
      (ptsToUninit (sp + 0x5bd0#64) 168 ∗
        (ptsToUninit (sp + 0x5c78#64) 168 ∗
          (ptsToUninit (sp + 0x5d20#64) 168 ∗ ptsToUninit (sp + 0x5dc8#64) 168))) =
        ptsToUninit (sp + 0x5bd0#64) 672 := by
    symm
    rw [show (672 : Nat) = 168 + (168 + (168 + 168)) from rfl,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5bd0 168,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5c78 168,
        Carbon.ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add sp 0x5d20 168]
  rw [hmerge]
  exact hcont

private theorem cnts4_61d0_eq (sp : BitVec 64) (s0 s1 s2 s3 : Nat) :
    cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 =
      (ptsTo (sp + 0x61d0#64) .full (leBytes64 (BitVec.ofNat 64 s0)) ∗
       ptsTo (sp + 0x61d8#64) .full (leBytes64 (BitVec.ofNat 64 s1)) ∗
       ptsTo (sp + 0x61e0#64) .full (leBytes64 (BitVec.ofNat 64 s2)) ∗
       ptsTo (sp + 0x61e8#64) .full (leBytes64 (BitVec.ofNat 64 s3))) :=
  cnts4_sp_eq sp 0x61d0 s0 s1 s2 s3

private theorem slots4_0950_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x0950#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x0950#64) .full (packHalfwordsLE h0) ∗
       ptsTo (sp + 0x0b70#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x0d90#64) .full (packHalfwordsLE h2) ∗
       ptsTo (sp + 0x0fb0#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x0950#64) + 544#64 = sp + 0x0b70#64 by bv_omega,
      show (sp + 0x0950#64) + 1088#64 = sp + 0x0d90#64 by bv_omega,
      show (sp + 0x0950#64) + 1632#64 = sp + 0x0fb0#64 by bv_omega]

private def kgScratch132 (sp : BitVec 64) : SepProp :=
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗
  spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗
  spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗
  spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗
  spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗
  spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗
  spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗
  spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗
  spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗
  spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗
  spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗
  spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗
  spU16 sp 0x450 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗
  spU16 sp 0x490 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗
  spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗
  spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗
  spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗
  spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗
  spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗
  spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗
  spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗
  spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗
  spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗
  spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x730 ∗ spU16 sp 0x740 ∗
  spU16 sp 0x750 ∗ spU16 sp 0x760 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗
  spU16 sp 0x790 ∗ spU16 sp 0x7a0 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0 ∗
  spU16 sp 0x7d0 ∗ spU16 sp 0x7e0 ∗ spU16 sp 0x7f0 ∗ spU16 sp 0x800 ∗
  spU16 sp 0x810 ∗ spU16 sp 0x820 ∗ spU16 sp 0x830 ∗ spU16 sp 0x840 ∗
  spU16 sp 0x850 ∗ spU16 sp 0x860 ∗ spU16 sp 0x870 ∗ spU16 sp 0x880 ∗
  spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8c0 ∗
  spU16 sp 0x8d0 ∗ spU16 sp 0x8e0 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗
  spU16 sp 0x910 ∗ spU16 sp 0x920 ∗ spU16 sp 0x930 ∗ spU16 sp 0x940

private theorem kgScratch132_eq (sp : BitVec 64) :
    kgScratch132 sp = kgScratchUninit sp := by
  unfold kgScratchUninit kgScratch132 spU16
  rw [show (0x0840 : Nat) = 16 * 132 from rfl, ptsToUninit_eq_uninitSlots sp 0x110 16 132 (by decide)]
  simp only [uninitSlots, Nat.reduceAdd, Carbon.sepConj_emp]

/-- Mid-iteration register invariant at `+0x2458` (`kgRefillK6Off`): `x8 = 0` and all 24 `kgK6`
SIMD lanes live for `(p0, p1)`. -/
private def kgMidV (rb : MachineRegs) (p0 p1 _p2 _p3 : KeccakState) : Prop :=
  rb.x8 = 0#64 ∧ decK6VState rb p0 p1

/-- The `120` scratch slots outside `kgK6Mem` at `+0x2458`: all `25` dual lanes of `(p2, p3)` plus
`95` uninitialized `16`-byte slots. -/
private def kgMidRestSpills (sp : BitVec 64) (p2 p3 : KeccakState) : SepProp :=
  spDual sp 0x410 p2 p3 20 ∗ spDual sp 0x450 p2 p3 0 ∗ spDual sp 0x490 p2 p3 21 ∗
  spDual sp 0x680 p2 p3 22 ∗ spDual sp 0x6a0 p2 p3 17 ∗ spDual sp 0x6b0 p2 p3 12 ∗
  spDual sp 0x6c0 p2 p3 18 ∗ spDual sp 0x740 p2 p3 15 ∗ spDual sp 0x750 p2 p3 16 ∗
  spDual sp 0x760 p2 p3 7 ∗ spDual sp 0x770 p2 p3 8 ∗ spDual sp 0x790 p2 p3 11 ∗
  spDual sp 0x7a0 p2 p3 23 ∗ spDual sp 0x7e0 p2 p3 2 ∗ spDual sp 0x810 p2 p3 10 ∗
  spDual sp 0x820 p2 p3 1 ∗ spDual sp 0x870 p2 p3 3 ∗ spDual sp 0x880 p2 p3 5 ∗
  spDual sp 0x890 p2 p3 13 ∗ spDual sp 0x8a0 p2 p3 19 ∗ spDual sp 0x8b0 p2 p3 6 ∗
  spDual sp 0x8c0 p2 p3 14 ∗ spDual sp 0x8e0 p2 p3 24 ∗ spDual sp 0x910 p2 p3 9 ∗
  spDual sp 0x920 p2 p3 4 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗
  spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗
  spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗
  spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗
  spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗
  spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗
  spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗
  spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗
  spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗
  spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗
  spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗
  spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗
  spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x460 ∗
  spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗
  spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗
  spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗
  spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗
  spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗
  spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗
  spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗
  spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗
  spU16 sp 0x690 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗
  spU16 sp 0x700 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x730 ∗
  spU16 sp 0x780 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0

private def kgMidSpills (sp : BitVec 64) (p0 p1 p2 p3 : KeccakState) : SepProp :=
  kgK6Mem sp p0 p1 ∗ kgMidRestSpills sp p2 p3

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_preK6_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {c : Nat} {p0 p1 p2 p3 : KeccakState}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hps : KgPostSqzRegs pl sp c rb)
    (hv : kgExtraHdrVState rb p0 p1 p2 p3)
    (hcont : ∀ rbM : MachineRegs,
      KgPostSqzRegs pl sp c rbM →
      kgMidV rbM p0 p1 p2 p3 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
         kgMidSpills sp p0 p1 p2 p3 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
       kgExtraHdrSpills sp p0 p1 p2 p3 ∗ R) post := by
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hv with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w13, w14, w15, w16, w17,
    w18, w20, w21, w22, w23, w25, w26, w28, w29, w30, w31⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx1
  dsimp only at w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17
  dsimp only at w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  cases hsp.symm
  subst w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17
  subst w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  unfold kgExtraHdrSpills spDual spU16
  flat_sp
  refine enter_seg_block 0x240c (ctx_kyberKeyGenNeon pl) (kgExtraPreK6Atom_sub pl) ?_
  sym_sample_seg kgExtraPreK6Atom kgExtraPreK6Atom_len kgExtraPreK6Atom_norel kgExtraPreK6Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbM hrbM => ?_
  exit_seg 0x240c 0x4c
  flat_sp
  prep_sp16 sp
    [0x410, 0x450, 0x490, 0x680, 0x6a0, 0x6b0, 0x6c0, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0,
     0x7e0, 0x810, 0x820, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0, 0x910, 0x920]
    [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0,
     0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280,
     0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340,
     0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400,
     0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0,
     0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0,
     0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670,
     0x690, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x780, 0x7b0, 0x7c0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM ∗ (kgMidRestSpills sp p2 p3 ∗ _))) post
  prep_sp16 sp [0x7f0]
    [0x7d0, 0x800, 0x830, 0x840, 0x850, 0x860, 0x8d0, 0x8f0, 0x900, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM ∗ (kgK6Mem sp p0 p1 ∗ (kgMidRestSpills sp p2 p3 ∗ R)))) post
  refine Carbon.Reaches.mono_pre (by unfold kgMidSpills; sep_perm)
    (hcont rbM
      (by rw [hrbM]; exact ⟨⟨rfl, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩)
      (by rw [hrbM]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))

/-! ## 5. Part 2 (`kg_refill_postK6_ok`, `+0x2458 → +0x31d0 | +0x240c`) & Public Theorem -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_postK6_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : KyberKeyGenPlacement pl) (hrej2 : KgSampleRej2Spec)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c extra d0 d1 d2 d3 : Nat}
    {h0 h1 h2 h3 : List (BitVec 16)}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hc : c < 4) (_hrho : rho.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
    (hps : KgPostSqzRegs pl sp c rbM)
    (hvM : kgMidV rbM
      (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
      (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0))
    (hinv : RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3)
    (hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
      KgPostSqzRegs pl sp c rb' →
      RowClampedInv rho c (extra + 1) 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
         kgScratchUninit sp ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗
         ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat)
        (h0' h1' h2' h3' : List (BitVec 16)),
      let p0' := keccakPermuteN ((extra + 1) + 2) s0_0
      let p1' := keccakPermuteN ((extra + 1) + 2) s1_0
      let p2' := keccakPermuteN ((extra + 1) + 2) s2_0
      let p3' := keccakPermuteN ((extra + 1) + 2) s3_0
      KgPostSqzRegs pl sp c rb' →
      kgExtraHdrVState rb' p0' p1' p2' p3' →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      RowClampedInv rho c (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
         kgExtraHdrSpills sp p0' p1' p2' p3' ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗
         ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) d0' d1' d2' d3' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
       kgMidSpills sp
         (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
         (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
       slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
       ptsToUninit (sp + 0x5bd0#64) 672 ∗
       cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post := by
  have hsp950 : sp.toNat + 0x950 ≤ 2 ^ 64 := by omega
  have hsp930 : sp.toNat + 0x930 ≤ 2 ^ 64 := by omega
  set p01_0 := keccakPermuteN (extra + 2) s0_0
  set p01_1 := keccakPermuteN (extra + 2) s1_0
  set p23_0 := keccakPermuteN (extra + 2) s2_0
  set p23_1 := keccakPermuteN (extra + 2) s3_0
  have hb0_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p01_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)) by rw [← hs0])
  have hb1_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p01_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)) by rw [← hs1])
  have hb2_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p23_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)) by rw [← hs2])
  have hb3_succ := shake128BlockAt_of_permute_succ (n := extra + 2)
    (show p23_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)) by rw [← hs3])
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hvM with ⟨hx8_0, hvK6⟩
  -- 1. Step `kgK6_ok` (`+0x2458 → +0x2790`):
  unfold kgMidSpills
  simp only [Carbon.sepConj_assoc]
  refine step_keccak_block 0x2458 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK6Atom_sub pl)
    rfl (by decide) fun plSub6 hplSub6 hrcSub6 => ?_
  refine kgK6_ok hsp16 hsp950 p01_0 p01_1 hsp (by rw [hrcSub6]; exact hx20) hx8_0 hvK6
    fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x2458 0x338 hplSub6 ?_
  have hpsA6 : KgPostSqzRegs pl sp c rbA6 := by
    rcases hk6 with ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    exact ⟨⟨hsp'.trans hsp, h29.trans hx29, h19.trans hx19, h20.trans hx20, h21.trans hx21,
            h22.trans hx22, h23.trans hx23, h24.trans hx24, h25.trans hx25, h26.trans hx26,
            h27.trans hx27, h28.trans hx28⟩, h1.trans hx1⟩
  rcases hpsA6 with ⟨⟨hspA6, hx29A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx28A6⟩, hx1A6⟩
  rcases hvA6 with ⟨u6_0, u6_1, u6_2, u6_3, u6_4, u6_5, u6_6, u6_7, u6_8, u6_9, u6_10, u6_11,
    u6_12, u6_13, u6_14, u6_15, u6_16, u6_17, u6_18, u6_19, u6_20, u6_21, u6_22, u6_23⟩
  rcases rbA6 with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15,
    ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28, ax29, ax30, arsp, apst, afpsr, asv⟩
  rcases asv with ⟨av0, av1, av2, av3, av4, av5, av6, av7, av8, av9, av10, av11, av12, av13, av14, av15,
    av16, av17, av18, av19, av20, av21, av22, av23, av24, av25, av26, av27, av28, av29, av30, av31⟩
  dsimp only at hspA6 hx29A6 hx19A6 hx20A6 hx21A6 hx22A6 hx23A6 hx24A6 hx25A6 hx26A6 hx27A6 hx28A6 hx1A6
  dsimp only at u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11
  dsimp only at u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  cases hspA6.symm
  subst u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11
  subst u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  unfold kgK6ExitMem kgMidRestSpills spDual spU16
  flat_sp
  -- 2. Step `kgExtraK6ToK7Atom` (`+0x2790 → +0x28dc`) + `kgK7_ok` (`+0x28dc → +0x2c18`):
  refine enter_seg_block 0x2790 (ctx_kyberKeyGenNeon pl) (kgExtraK6ToK7Atom_sub pl) ?_
  sym_sample_seg kgExtraK6ToK7Atom kgExtraK6ToK7Atom_len kgExtraK6ToK7Atom_norel kgExtraK6ToK7Atom_align hsp16 to 0x14c
  refine bind_regs_code fun rbK7 hrbK7 => ?_
  exit_seg 0x2790 0x14c
  flat_sp
  prep_sp16 sp [0x7e0, 0x810, 0x820, 0x870, 0x880, 0x910, 0x920] [0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0]
  refine step_keccak_block 0x28dc (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK7Atom_sub pl)
    rfl (by decide) fun plSub7 hplSub7 hrcSub7 => ?_
  refine kgK7_ok hsp16 hsp930 p23_0 p23_1
    (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx20A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x28dc 0x33c hplSub7 ?_
  rcases hk7 with ⟨_, h1_7, _, _, _, _, _, _, h8_7, h9_7, _, _, _, _, _, _, _, h19_7, h20_7, h21_7, h22_7, h23_7, h24_7, h25_7, h26_7, h27_7, h28_7, h29_7, _, hsp_7, _⟩
  rw [hrbK7] at h1_7 h8_7 h9_7 h19_7 h20_7 h21_7 h22_7 h23_7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hsp_7
  have hpsA7 : KgPostSqzRegs pl sp c rbA7 :=
    ⟨⟨hsp_7, h29_7.trans hx29A6, h19_7.trans hx19A6, h20_7.trans hx20A6, h21_7.trans hx21A6,
      h22_7.trans hx22A6, h23_7.trans hx23A6, h24_7.trans hx24A6, h25_7.trans hx25A6,
      h26_7.trans hx26A6, h27_7.trans hx27A6, h28_7.trans hx28A6⟩, h1_7.trans hx1A6⟩
  rcases hpsA7 with ⟨⟨hspA7, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx28A7⟩, hx1A7⟩
  rcases hvA7 with ⟨u7_0, u7_1, u7_2, u7_3, u7_4, u7_5, u7_6, u7_7, u7_8, u7_9, u7_10, u7_11,
    u7_12, u7_13, u7_14, u7_15, u7_16, u7_17⟩
  rcases rbA7 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15,
    bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, bsv⟩
  rcases bsv with ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15,
    bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩
  dsimp only at hspA7 hx29A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx28A7 hx1A7 h8_7 h9_7
  dsimp only at u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  cases hspA7.symm
  subst h8_7 h9_7 hx25A7 hx27A7
  subst u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  -- 3. Step `kgExtraSqueeze1Atom` (`+0x2c18 → +0x2dc0` then `b +0x2dd4`):
  have hu84 : ptsToUninit (sp + 0x5bd0#64) 672 =
      KyberSampleStep0.uninit8Range sp 0x5bd0 84 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x5bd0 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84
  unfold kgK7ExitMem kgK7Mem
  flat_sp
  pull_sp sp [0x5bd0]
  rw [hu84]; clear hu84
  flat_sp
  refine enter_seg_block 0x2c18 (ctx_kyberKeyGenNeon pl) (kgExtraSqueeze1Atom_sub pl) ?_
  sym_sample_seg_safe kgExtraSqueeze1Atom kgExtraSqueeze1Atom_len kgExtraSqueeze1Atom_norel kgExtraSqueeze1Atom_align hsp16 to 0x1a8
  sym_step
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x2c18 0x1bc
  flat_sp
  simp only [
    lane64_simdZip1_2d, lane64_simdZip2_2d,
    lane64_dualLane, lane64_zext64_fin0,
    Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  pull_sp8_group sp 0x5bd0 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5bd0 (keccakF1600 p01_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb0_succ.2]
  pull_sp8_group sp 0x5c78 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5c78 (keccakF1600 p01_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb1_succ.2]
  pull_sp8_group sp 0x5d20 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5d20 (keccakF1600 p23_0) ∗ _))) post
  rw [fold_rate21LanesAt, hb2_succ.2]
  pull_sp8_group sp 0x5dc8 21
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x5dc8 (keccakF1600 p23_1) ∗ _))) post
  rw [fold_rate21LanesAt, hb3_succ.2]
  have hpsSqz : KgPostSqzRegs pl sp c rbSqz := by
    rw [hrbSqz]
    exact ⟨⟨rfl, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, rfl, hx26A7, rfl, hx28A7⟩, hx1A7⟩
  -- 4. Pull `slots4` + `sqz4` + `cnts4` and invoke `hrej2.run` (`+0x2dd4 → +0x30f4`):
  rw [cnts4_61d0_eq sp d0 d1 d2 d3, slots4_0950_eq sp h0 h1 h2 h3]
  flat_sp
  pull_sp_group sp [0x0950, 0x0b70, 0x0d90, 0x0fb0]
  rw [← slots4_0950_eq sp h0 h1 h2 h3]
  pull_sp_group sp [0x5bd0, 0x5c78, 0x5d20, 0x5dc8]
  rw [fold_sqz4_168_kg]
  pull_sp_group sp [0x61d0, 0x61d8, 0x61e0, 0x61e8]
  rw [← cnts4_61d0_eq sp d0 d1 d2 d3]
  refine hrej2.run hsp16 hsp_bnd
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.sampled_le_256 hinv.2.1.sampled_le_256
    hinv.2.2.1.sampled_le_256 hinv.2.2.2.sampled_le_256
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]) (by rw [hrbSqz]; exact hx26A7)
    (by rw [hrbSqz]; exact hx19A7) (by rw [hrbSqz]; exact hx23A7) (by rw [hrbSqz]; exact hx24A7)
    fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  rw [Carbon.sepConj_left_comm (cnts4 _ _ _ _ _)]
  refine bupd_sqz4_168_to_uninit_kg
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW : KgPostSqzRegs pl sp c rbW := kgPostSqzRegs_of_wrapKeep hpsSqz hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 5. Pull `clamp2WriteUninitKg` + `clamp2ReadKg` + `cnts4` and step `kgClamp2_ok` (`+0x30f4 → +0x31d0 | +0x240c`):
  rw [cnts4_61d0_eq sp]
  flat_sp
  prep_sp16_flat sp [] [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  pull_sp_group sp
    [0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x6d0, 0x6f0,
     0x700, 0x7c0, 0x800, 0x840, 0x850, 0x860, 0x8d0, 0x900, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2ReadKg sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  pull_sp_group sp [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2WriteUninitKg sp ∗ _))) post
  pull_sp_group sp [0x61d0, 0x61d8, 0x61e0, 0x61e8]
  rw [← cnts4_61d0_eq sp]
  refine enter_clamp2_block 0x30f4 (ctx_kyberKeyGenNeon pl) (kgClamp2Atom_sub pl) ?_
  refine kgClamp2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1.1 hpsW.1.2.2.2.2.2.2.2.2.2.2.2
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_)
    (fun rbM' hkM hsimdM hltM _ _ _ _ => ?_)
  · -- `hcontDone` (`+0x31d0`, all 4 lanes reached 256):
    refine exit_clamp2_done_block 0x30f4 0xdc ?_
    rw [show extra + 2 + 1 = extra + 3 from rfl,
        ← parseRej12Candidates_shake128FirstBlocks_succ,
        show extra + 3 + 1 = (extra + 1) + 3 by omega] at hc0 hc1 hc2 hc3
    unfold clamp2WrittenKg clamp2ReadKg
    flat_sp
    prep_sp16 sp []
      [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0,
       0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280,
       0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340,
       0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400,
       0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0,
       0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580,
       0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640,
       0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700,
       0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0,
       0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880,
       0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940]
    change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbD ∗ (kgScratch132 sp ∗ _))) post
    rw [kgScratch132_eq sp]
    refine Carbon.Reaches.mono_pre ?_
      (hcontDone rbD _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkD) ⟨hc0, hc1, hc2, hc3⟩)
    sep_perm
  · -- `hcontMore` (`+0x240c`, loop back for next extra block):
    refine exit_clamp2_more_block 0x30f4 0xce8 (by decide) ?_
    have hp0_eq : keccakF1600 p01_0 = keccakPermuteN ((extra + 1) + 2) s0_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs0]; exact hb0_succ.1
    have hp1_eq : keccakF1600 p01_1 = keccakPermuteN ((extra + 1) + 2) s1_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs1]; exact hb1_succ.1
    have hp2_eq : keccakF1600 p23_0 = keccakPermuteN ((extra + 1) + 2) s2_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs2]; exact hb2_succ.1
    have hp3_eq : keccakF1600 p23_1 = keccakPermuteN ((extra + 1) + 2) s3_0 := by
      rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs3]; exact hb3_succ.1
    have hvM' : kgExtraHdrVState rbM'
        (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) := by
      rw [← hp0_eq, ← hp1_eq, ← hp2_eq, ← hp3_eq]
      unfold kgExtraHdrVState
      rw [hsimdM, hsimdW, hrbSqz]
      dsimp +zetaDelta only [clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenKg clamp2ReadKg
    rw [hsimdW, hrbSqz]
    dsimp only
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]
    rw [show extra + 2 + 1 = extra + 3 by omega] at hltM ⊢
    flat_sp
    prep_sp16 sp
      [0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x690, 0x6a0, 0x6c0, 0x6d0,
       0x6e0, 0x6f0, 0x700, 0x710, 0x740, 0x750, 0x760, 0x770, 0x790, 0x7a0, 0x7c0, 0x7e0, 0x7f0,
       0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x8d0, 0x8e0, 0x8f0, 0x900,
       0x910, 0x920, 0x930, 0x940]
      [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0,
       0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0,
       0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370,
       0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x490, 0x4b0, 0x4c0,
       0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590,
       0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660,
       0x670, 0x6b0, 0x720, 0x730, 0x780, 0x7b0, 0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0]
    change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbM' ∗
      (kgExtraHdrSpills sp
        (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) ∗ _))) post
    refine Carbon.Reaches.mono_pre ?_
      (hcontMore rbM' _ _ _ _ _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkM) hvM' hltM
        ⟨rej_extra1_clamped c 0 extra hinv.1 rfl,
         rej_extra1_clamped c 1 extra hinv.2.1 rfl,
         rej_extra1_clamped c 2 extra hinv.2.2.1 rfl,
         rej_extra1_clamped c 3 extra hinv.2.2.2 rfl⟩)
    sep_perm

/-- Discharges `KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`). -/
theorem kg_sample_keccak3_ok : KgSampleKeccak3Spec :=
  ⟨kgMidV, kgMidSpills, kg_refill_preK6_ok, kg_refill_postK6_ok⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3
