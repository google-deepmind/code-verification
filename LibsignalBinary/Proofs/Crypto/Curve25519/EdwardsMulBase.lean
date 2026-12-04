/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Verification of `EdwardsBasepointTable::mul_base` (`EdwardsMulBase`)

Proves `0-sorry` `AbiCallOk` contract (`LibsignalBinary`)
for
`EdwardsBasepointTable::mul_base` (`edwards_basepoint_table_mul_base_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  EdPoint edBasepoint edAdd edSmul edOnCurve leBytesToNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51Zero fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point fe51EdZero fe51EdZero_valid AffineNiels51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec
  edSignedSmul affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsTable8 BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul oddRadix16Sum completed51_as_ed51_valid
  ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsToU128_eq ed51Bytes_ptsToSimd_eq
  ptsTo_flatMap_split_at ptsTo_bytes_split_at
  with_roData_ptsTo lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (
  mulByPow2CallOffsets edwards_mul_by_pow_2_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseLoop (
  mulBaseCallOffsets SimdCalleeSaved csp_simd_iff reaches_bind_regs
  ptsTo_pair128_eq ptsToUninit_160_split40 sp768_x29_sub120 sp_sub96_sub672
  with_ctx_entails drop_discarded_slice
  reaches_forget3_after3 digit_step_eq length_affineNielsTableBytes_of_table8
  mulBaseInv mulBasePost mul_base_from_13c_reaches
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edSmul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)

/-! ## 1. `EdwardsBasepointTable::mul_base` (`edwards_basepoint_table_mul_base_atom_ok`) -/

private theorem pow256_lt_256 (i : Nat) (hi : i < 32) : 256 ^ i < 2 ^ 256 := by
  have hle : 256 ^ i ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (256 : Nat) ^ 31 < 2 ^ 256 := by decide
  omega

private theorem ptsToUninit_768_prologue_split (b : BitVec 64) :
    ptsToUninit b 768 =
      (ptsToUninit b 64 ∗ ptsToUninit (b + 64#64) 32 ∗ ptsToUninit (b + 96#64) 8 ∗
       ptsToUninit (b + 104#64) 16 ∗ ptsToUninit (b + 120#64) 16 ∗ ptsToUninit (b + 136#64) 8 ∗
       ptsToUninit (b + 144#64) 32 ∗ ptsToUninit (b + 176#64) 8 ∗ ptsToUninit (b + 184#64) 16 ∗
       ptsToUninit (b + 200#64) 16 ∗ ptsToUninit (b + 216#64) 8 ∗ ptsToUninit (b + 224#64) 8 ∗
       ptsToUninit (b + 232#64) 160 ∗ ptsToUninit (b + 392#64) 160 ∗ ptsToUninit (b + 552#64) 120 ∗
       ptsToUninit (b + 672#64) 16 ∗ ptsToUninit (b + 688#64) 8 ∗ ptsToUninit (b + 696#64) 8 ∗
       ptsToUninit (b + 704#64) 16 ∗ ptsToUninit (b + 720#64) 16 ∗ ptsToUninit (b + 736#64) 16 ∗
       ptsToUninit (b + 752#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := b) (m := 752) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 736) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 720) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 704) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 696) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 688) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 672) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 552) (n := 120) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 392) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 232) (n := 160) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 224) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 216) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 200) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 184) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 176) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 144) (n := 32) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 136) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 120) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 104) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 96) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 64) (n := 32) (by decide)]
  simp only [Carbon.sepConj_assoc]

set_option maxHeartbeats 400000 in
private theorem mul_base_odd_step_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (idx : Nat) (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hsel : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hidx : idx < 32)
    (htabs : BasepointRadix16Table32 tabs)
    (htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs))
    (htab_bnd : (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id).toNat + 30720 ≤ 2 ^ 48)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hhPt : Ed51Valid hPt (edZSmul (oddRadix16Sum ds idx) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    (hx21 : rb.x21 = rbOrig.sp - 768#64 + 232#64)
    (hx22 : rb.x22 = rbOrig.sp - 768#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 * idx))
    (hx24 : rb.x24 = rbOrig.sp - 768#64 + 392#64)
    (hx25 : rb.x25 = 960#64)
    (hx29 : rb.x29 = rbOrig.sp - 96#64)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb)
    (hdone : idx = 31 → ∀ nextPt rbNext,
      Ed51Valid nextPt (edZSmul (oddRadix16Sum ds 32) edBasepoint) →
      rbNext.x19 = outPtr →
      rbNext.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id →
      rbNext.x21 = rbOrig.sp - 768#64 + 232#64 →
      rbNext.x29 = rbOrig.sp - 96#64 →
      rbNext.sp = rbOrig.sp - 768#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x13c#64)
        (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext)
        (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig))
    (hcont : idx < 31 → ∀ nextPt rbNext,
      Ed51Valid nextPt (edZSmul (oddRadix16Sum ds (idx + 1)) edBasepoint) →
      rbNext.x19 = outPtr →
      rbNext.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id →
      rbNext.x21 = rbOrig.sp - 768#64 + 232#64 →
      rbNext.x22 = rbOrig.sp - 768#64 →
      rbNext.x23 = BitVec.ofNat 64 (2 * (idx + 1)) →
      rbNext.x24 = rbOrig.sp - 768#64 + 392#64 →
      rbNext.x25 = 960#64 →
      rbNext.x29 = rbOrig.sp - 96#64 →
      rbNext.sp = rbOrig.sp - 768#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x098#64)
        (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext)
        (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig)) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x098#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  unfold mulBaseInv
  let tableAddr := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id
  have hrb : rb = { rb with
      x19 := outPtr, x20 := tableAddr, x21 := rbOrig.sp - 768#64 + 232#64, x22 := rbOrig.sp - 768#64,
      x23 := BitVec.ofNat 64 (2 * idx), x24 := rbOrig.sp - 768#64 + 392#64, x25 := 960#64,
      x29 := rbOrig.sp - 96#64, sp := rbOrig.sp - 768#64 } := by
    cases rb; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have hsel_eq : (rbOrig.sp - 96#64) - 120#64 = (rbOrig.sp - 768#64) + 552#64 := sp768_x29_sub120 rbOrig.sp
  have htab_i : AffineNielsTable8 (tabs.getD idx []) (edSmul (256 ^ idx) edBasepoint) :=
    htabs.2 idx hidx
  have hon_sub : edOnCurve (edSmul (256 ^ idx) edBasepoint) = true :=
    edOnCurve_edSmul (pow256_lt_256 idx hidx) edOnCurve_edBasepoint
  have hsz_tabs : ∀ t ∈ tabs, (affineNielsTableBytes t).length = 960 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hgd : tabs.getD j [] = tabs[j]'hj := by simp [List.getD, List.getElem?_eq_getElem hj]
    rw [← hgd]
    exact length_affineNielsTableBytes_of_table8 (htabs.2 j (by rw [htabs.1] at hj; exact hj))
  have hsplit_tab := ptsTo_flatMap_split_at tableAddr .discarded tabs affineNielsTableBytes [] 960 idx
    hsz_tabs (by rw [htabs.1]; omega) (by dsimp only [tableAddr]; rw [htabs.1]; omega)
  have hsp0_bnd : (rbOrig.sp - 768#64).toNat + ds.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 768 ≤ rbOrig.sp.toNat; omega),
        hds_len, BitVec.toNat_ofNat]
    have := rbOrig.sp.isLt; omega
  have hsplit_ds := ptsTo_bytes_split_at (rbOrig.sp - 768#64) .full ds (2 * idx + 1) (by rw [hds_len]; omega) hsp0_bnd
  have hx23_odd : BitVec.ofNat 64 (2 * idx) + 1#64 = BitVec.ofNat 64 (2 * idx + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hsplit_ds]
  sym_branch hbr_even
  · sym_block
    sym_branch hbr_eq64
    · exfalso
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq64)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
    · sym_branch hbr_even2
      · exfalso
        have h := EdwardsMulBaseLoop.odd_w32_lsb0_eq ⟨idx, hidx⟩
        dsimp only at h
        rw [h] at hbr_even2
        cases hbr_even2
      · sym_block
        sym_branch hbr_hs
        · exfalso
          have hlt64 : ¬ (64#64 ≤ BitVec.ofNat 64 (2 * idx) + 1#64) := by
            rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
            change ¬ (64 ≤ ((2 * idx) % 2 ^ 64 + 1) % 2 ^ 64); omega
          exact hlt64 (of_decide_eq_true hbr_hs)
        · rw [hx23_odd]
          sym_block; rw [hsel_eq]
          have hmadd : tableAddr + (BitVec.ofNat 64 (2 * idx + 1) >>> 1) * 960#64 =
              tableAddr + BitVec.ofNat 64 (idx * 960) :=
            congrArg (tableAddr + ·) (by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ushiftRight,
                BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              have hdiv : ((2 * idx + 1) % 2 ^ 64) / 2 = idx := by omega
              rw [hdiv])
          rw [hmadd]
          have hd_bnd := hds_bnds (2 * idx + 1) (by omega)
          have hsub_bnd : (tableAddr + BitVec.ofNat 64 (idx * 960)).toNat + 960 ≤ 2 ^ 64 := by
            dsimp only [tableAddr] at htab_bnd ⊢
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hm1 : (idx * 960) % 2 ^ 64 = idx * 960 := Nat.mod_eq_of_lt (by omega)
            rw [hm1, Nat.mod_eq_of_lt (by omega)]
            omega
          have hslice_ctx : ctx ⊢ ptsTo (tableAddr + BitVec.ofNat 64 (idx * 960)) .discarded
              (affineNielsTableBytes (tabs.getD idx [])) :=
            Carbon.Entails.trans htab_ctx (by unfold basepointRadix16TableBytes; rw [hsplit_tab]; sep_cancel)
          refine with_ctx_entails hslice_ctx ?_
          have hctx_elim :
              (ctx ∗ ptsTo (tableAddr + BitVec.ofNat 64 (idx * 960)) .discarded
                (affineNielsTableBytes (tabs.getD idx []))) ⊢ ctx :=
            Carbon.sepConj_elim_left _ _
          have hcode_slice := Carbon.Entails.trans hctx_elim hcode
          sym_call (AbiCallOk.mono_ctx hctx_elim
            (hsel 0x0b4 (by decide) (rbOrig.sp - 768#64 + 552#64) (tableAddr + BitVec.ofNat 64 (idx * 960))
              .discarded (tabs.getD idx []) (edSmul (256 ^ idx) edBasepoint) (ds.getD (2 * idx + 1) 0#8)))
          clear hcode_slice hctx_elim
          sym_open_inv as ⟨selPt, hsel_val⟩
          try simp only [Carbon.sepConj_assoc]
          refine drop_discarded_slice (tableAddr + BitVec.ofNat 64 (idx * 960))
            (affineNielsTableBytes (tabs.getD idx [])) ?_
          sep_rw [← hsplit_ds]
          sym_block; rw [hsel_eq]
          sym_call (hadd_aff 0x0c4 (by decide) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 64#64)
            (rbOrig.sp - 768#64 + 552#64) .full .full hPt selPt
            (edZSmul (oddRadix16Sum ds idx) edBasepoint)
            (edSignedSmul (ds.getD (2 * idx + 1) 0#8).toInt (edSmul (256 ^ idx) edBasepoint)))
          sym_open_inv as ⟨comp, hcomp_val⟩
          rw [ptsTo_completed51_fields (rbOrig.sp - 768#64 + 392#64) .full comp,
              ptsToUninit_160_split40 (rbOrig.sp - 768#64 + 232#64)]
          simp only [BitVec.add_assoc]
          have ⟨⟨hwX, hwY, hwZ, hwT⟩, _⟩ := hcomp_val
          sym_block
          sym_call (hmul 0x0d4 (by decide) (rbOrig.sp - 768#64 + 232#64) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 512#64) .full .full comp.X comp.T)
          sym_open_inv as ⟨X', hX't, hX'fp⟩
          sym_block
          sym_call (hmul 0x0e4 (by decide) (rbOrig.sp - 768#64 + 272#64) (rbOrig.sp - 768#64 + 432#64) (rbOrig.sp - 768#64 + 472#64) .full .full comp.Y comp.Z)
          sym_open_inv as ⟨Y', hY't, hY'fp⟩
          sym_block
          sym_call (hmul 0x0f4 (by decide) (rbOrig.sp - 768#64 + 312#64) (rbOrig.sp - 768#64 + 472#64) (rbOrig.sp - 768#64 + 512#64) .full .full comp.Z comp.T)
          sym_open_inv as ⟨Z', hZ't, hZ'fp⟩
          sym_block
          sym_call (hmul 0x104 (by decide) (rbOrig.sp - 768#64 + 352#64) (rbOrig.sp - 768#64 + 392#64) (rbOrig.sp - 768#64 + 432#64) .full .full comp.X comp.Y)
          sym_open_inv as ⟨T', hT't, hT'fp⟩
          let nextPt : Ed51Point := ⟨X', Y', Z', T'⟩
          have hnext_val : Ed51Valid nextPt (edZSmul (oddRadix16Sum ds (idx + 1)) edBasepoint) := by
            have h0 := completed51_as_ed51_valid hcomp_val hX't hX'fp hY't hY'fp hZ't hZ'fp hT't hT'fp
            have halg : edAdd (edZSmul (oddRadix16Sum ds idx) edBasepoint)
                (edSignedSmul (ds.getD (2 * idx + 1) 0#8).toInt (edSmul (256 ^ idx) edBasepoint)) =
                edZSmul (oddRadix16Sum ds (idx + 1)) edBasepoint := by
              rw [digit_step_eq (ds.getD (2 * idx + 1) 0#8) idx _ hd_bnd hidx]; rfl
            rwa [halg] at h0
          have hjoin_next := (ptsTo_ed51_fields (rbOrig.sp - 768#64 + 232#64) .full nextPt).symm
          simp only [BitVec.add_assoc] at hjoin_next
          sep_rw [hjoin_next]
          rw [ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 232#64) .full nextPt,
              ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full hPt]
          simp only [BitVec.add_assoc]
          sym_block
          have hjoin_comp := (ptsTo_completed51_fields (rbOrig.sp - 768#64 + 392#64) .full comp).symm
          have hjoin_232 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 232#64) .full nextPt).symm
          have hjoin_64 := (ed51Bytes_ptsToSimd_eq (rbOrig.sp - 768#64 + 64#64) .full nextPt).symm
          simp only [BitVec.add_assoc] at hjoin_comp hjoin_232 hjoin_64
          sep_rw [hjoin_comp, hjoin_232, hjoin_64]
          sym_branch hbr_ne64
          · have hidx_lt31 : idx < 31 := by
              have hne31 : idx ≠ 31 := fun h31 => by
                subst h31; exact absurd hbr_ne64 (by decide)
              omega
            apply reaches_bind_regs; intro rbNext hnext
            have hx23_next : BitVec.ofNat 64 (2 * idx + 1) + 1#64 = BitVec.ofNat 64 (2 * (idx + 1)) := by
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
              rw [hnext]; clear hnext
              simp only [csp_simd_iff, SimdCalleeSaved] at *
              simp only [*, and_self]
            have hr := hcont hidx_lt31 nextPt rbNext hnext_val
              (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
              (by rw [hnext]; exact hx23_next)
              (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
              hsimd_next
            unfold mulBaseInv at hr
            have hr' := reaches_forget3_after3
              (EdwardsDefs.length_ed51Bytes nextPt)
              (EdwardsDefs.length_completed51Bytes comp)
              (EdwardsDefs.length_affineNiels51Bytes selPt) hr
            exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'
          · have hidx31 : idx = 31 := by
              have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbr_ne64)
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
            subst hidx31
            apply reaches_bind_regs; intro rbNext hnext
            have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
              rw [hnext]; clear hnext
              simp only [csp_simd_iff, SimdCalleeSaved] at *
              simp only [*, and_self]
            have hr := hdone rfl nextPt rbNext hnext_val
              (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext])
              hsimd_next
            unfold mulBaseInv at hr
            have hr' := reaches_forget3_after3
              (EdwardsDefs.length_ed51Bytes nextPt)
              (EdwardsDefs.length_completed51Bytes comp)
              (EdwardsDefs.length_affineNiels51Bytes selPt) hr
            exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'
  · exfalso
    have h := EdwardsMulBaseLoop.even_w32_lsb0_eq ⟨idx, hidx⟩
    dsimp only at h
    rw [h] at hbr_even
    cases hbr_even

private theorem mul_base_odd_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rem : Nat) (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac)
    (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (hPt : Ed51Point) (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hpow2 : ∀ dst src dIn p P k,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          0x14c (.sym "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2" false))
        ctx (edwardsMulByPow2Spec dst src dIn p P k))
    (hsel : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hrem : rem < 32)
    (htabs : BasepointRadix16Table32 tabs)
    (htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs))
    (htab_bnd : (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id).toNat + 30720 ≤ 2 ^ 48)
    (hds_len : ds.length = 64)
    (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
    (hds_eval : radix16Eval ds = (leBytesToNat sBytes : Int))
    (hs_lt : leBytesToNat sBytes < 2 ^ 255)
    (hhPt : Ed51Valid hPt (edZSmul (oddRadix16Sum ds (31 - rem)) edBasepoint))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 768 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20 = pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    (hx21 : rb.x21 = rbOrig.sp - 768#64 + 232#64)
    (hx22 : rb.x22 = rbOrig.sp - 768#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 (2 * (31 - rem)))
    (hx24 : rb.x24 = rbOrig.sp - 768#64 + 392#64)
    (hx25 : rb.x25 = 960#64)
    (hx29 : rb.x29 = rbOrig.sp - 96#64)
    (hsp : rb.sp = rbOrig.sp - 768#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id + 0x098#64)
      (mulBaseInv pl ctx outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb)
      (mulBasePost outPtr scalarPtr dqScalar sBytes rbOrig) := by
  induction rem generalizing hPt rb with
  | zero =>
    refine mul_base_odd_step_reaches 31 outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb
      hcode hsel hadd_aff hmul (by decide) htabs htab_ctx htab_bnd hds_len hds_bnds hhPt hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp hsimd ?_ (fun h => absurd h (by decide))
    intro _ nextPt rbNext hval hx19' hx20' hx21' hx29' hsp' hsimd'
    exact mul_base_from_13c_reaches outPtr scalarPtr dqScalar sBytes ds tabs nextPt rbOrig rbNext
      hcode hpow2 hsel hadd_aff hmul htabs htab_ctx htab_bnd hds_len hds_bnds hds_eval hs_lt hval hout_bnd hsp_al hsp_bnd
      hx19' hx20' hx21' hx29' hsp' hsimd'
  | succ rem' ih =>
    refine mul_base_odd_step_reaches (31 - (rem' + 1)) outPtr scalarPtr dqScalar sBytes ds tabs hPt rbOrig rb
      hcode hsel hadd_aff hmul (by omega) htabs htab_ctx htab_bnd hds_len hds_bnds hhPt hout_bnd hsp_al hsp_bnd
      hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hsp hsimd (fun h => by omega) ?_
    intro _ nextPt rbNext hval hx19' hx20' hx21' hx22' hx23' hx24' hx25' hx29' hsp' hsimd'
    have heq_idx : 31 - (rem' + 1) + 1 = 31 - rem' := by omega
    rw [heq_idx] at hval hx23'
    exact ih nextPt rbNext (by omega) hval hx19' hx20' hx21' hx22' hx23' hx24' hx25' hx29' hsp' hsimd'

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` contract for `EdwardsBasepointTable::mul_base`. -/
theorem edwards_basepoint_table_mul_base_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id)
      ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  have hradix_site : ∀ dst src dIn bs,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          0x38 (.atom rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId 0))
        ctx (scalarAsRadix16Spec dst src dIn bs) := by
    intro dst src dIn bs
    have hv := hven 0x38 (by decide)
    have hid : rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id =
        rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16AtomId := rfl
    have h0 := AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dIn bs)
    rw [hid] at h0
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase] using h0
  have hpow2_site : ∀ dst src dIn p P k,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          0x14c (.sym "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2" false))
        ctx (edwardsMulByPow2Spec dst src dIn p P k) := by
    intro dst src dIn p P k
    have hv := hven 0x14c (by decide)
    have hs : pl.symAddr "_RNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2" =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      simpa [edwardsMulByPow2Sym] using hsym_pow2
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, hs] using
      edwards_mul_by_pow_2_atom_ok dst src dIn p P k hcode_pow2 hven_pow2 hdouble hmul
  have hsel_site : ∀ off ∈ mulBaseCallOffsets, ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.atom rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId 0))
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d) := by
    intro off hm dst tPtr dTab ns P d
    have hid :
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id =
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7AtomId := rfl
    have h0 := haff_sel dst tPtr dTab ns P d
    rw [hid] at h0
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase] using h0
  have hadd_site : ∀ off ∈ mulBaseCallOffsets, ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3add" false))
        ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q) := by
    intro off hm dst sPtr oPtr dS dO p n P Q
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, edAddAffineNielsSym] using
      hadd_aff dst sPtr oPtr dS dO p n P Q
  have hmul_site : ∀ off ∈ mulBaseCallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    intro off hm dst pA pB dA dB a b
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, fe51MulSym] using
      hmul dst pA pB dA dB a b
  obtain ⟨tabs, htabs_bytes, htabs_ok⟩ := hBpTab
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [edwardsBasepointTableMulBaseSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hs_len, hs_lt, hout_bnd, _hscalar_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp_al
  subst x8 x0 x1
  have hbp_bytes_len :
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes.length =
      rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.size := by
    rw [← htabs_bytes]
    unfold basepointRadix16TableBytes
    have hsz : ∀ t ∈ tabs, (affineNielsTableBytes t).length = 960 := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      have hgd : tabs.getD j [] = tabs[j]'hj := by simp [List.getD, List.getElem?_eq_getElem hj]
      rw [← hgd]
      exact length_affineNielsTableBytes_of_table8 (htabs_ok.2 j (by rw [htabs_ok.1] at hj; exact hj))
    rw [EdwardsMulMath.length_flatMap_const _ _ 960 hsz, htabs_ok.1]
    rfl
  have htab_ctx : ctx ⊢ ptsTo
      (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
      .discarded (basepointRadix16TableBytes tabs) := by
    rw [htabs_bytes]
    exact Carbon.Entails.trans hro_bp (Carbon.ObjLink.roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := hbp_bytes_len))
  refine with_roData_ptsTo
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
    hro_bp rfl hbp_bytes_len fun _hal_bp htab_bnd => ?_
  refine drop_discarded_slice
    (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
    rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ?_
  sym_stack_alloc 768
  dsimp only at hsp_bound ⊢
  rw [ptsToUninit_768_prologue_split (sp - 768#64)]
  sym_block
  rw [sp_sub96_sub672 sp]
  sym_call (hradix_site (sp - 768#64) scalarPtr dqScalar sBytes)
  sym_open_inv
  have hb31 := byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt
  obtain ⟨hds_len, hds_bnds, hds_eval⟩ := scalarAsRadix16_props hs_len hb31
  refine with_roData_ptsTo lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom hro_one rfl (by decide) fun _hal_one _hone_bnd => ?_
  conv =>
    arg 3
    rw [lanon_0Atom_bytes_eq,
        fe51Bytes_ptsToU128_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One]
  sym_block to 0x098
  rw [ptsTo_pair128_eq (sp - 768#64 + 64#64) .full,
      ptsTo_pair128_eq (sp - 768#64 + 144#64) .full]
  simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hmid
  have hz_val : Ed51Valid fe51EdZero (edZSmul (oddRadix16Sum (scalarAsRadix16 sBytes) 0) edBasepoint) := by
    simpa [oddRadix16Sum] using fe51EdZero_valid
  have hsimd0 : SimdCalleeSaved
      { x0 := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id,
        x1 := scalarPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
        x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
        x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
        x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
      rbMid := by
    rw [hmid]; clear hmid
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  have hloop := mul_base_odd_loop_reaches 31 outPtr scalarPtr dqScalar sBytes (scalarAsRadix16 sBytes) tabs
    fe51EdZero
    { x0 := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id,
      x1 := scalarPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
      x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
      x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
    rbMid hcode hpow2_site hsel_site hadd_site hmul_site (by decide) htabs_ok htab_ctx htab_bnd
    hds_len hds_bnds hds_eval hs_lt hz_val hout_bnd hsp_al hsp_bound
    (by rw [hmid]) (by rw [hmid])
    (by rw [hmid])
    (by rw [hmid])
    (by rw [hmid])
    (by rw [hmid])
    (by rw [hmid]; rfl)
    (by rw [hmid])
    (by rw [hmid])
    hsimd0
  unfold mulBaseInv mulBasePost at hloop
  dsimp only at hloop
  refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hloop
  conv =>
    rhs
    rw [ptsTo_ed51_fields (sp - 768#64 + 64#64) .full fe51EdZero]
    dsimp only [fe51EdZero]
    rw [fe51Bytes_ptsToU128_eq (sp - 768#64 + 64#64) .full fe51Zero,
        fe51Bytes_ptsToU128_eq (sp - 768#64 + 64#64 + 40#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 768#64 + 64#64 + 80#64) .full fe51One,
        fe51Bytes_ptsToU128_eq (sp - 768#64 + 64#64 + 120#64) .full fe51Zero]
  dsimp only [ptsToU128, ptsToU64, fe51Zero, fe51One]
  simp only [BitVec.add_assoc]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase
