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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ParseFmtPath

/-!
# `libsignal_cli::stores::address_text` (`Cli.ParseFmtAddrText`)

Proves `0-sorry` layout-independent contracts for `stores::address_text` (`85i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmtAddrText

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches regsOwn
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add
  sepExists_intro sepConj_mono_right pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rawVecMinNonZeroCap rawVecGrowCapGen
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step reallocPhysCost_le_io_step
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step reaches_inspect_regs
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  decimalBytes decimalBytes_length_pos decimalBytes_u8_length_le_three
  addressTextBytes CliAddressRef CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_finish_tail_dealloc reaches_forget_vecHdr24 reaches_forget_vec_data
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  decimalSpec_frameX16 decimalSpec_frameX30 addressTextSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom cliDoReserveAtom cliFinishGrowAtom
  bit63_false_of_lt_pow63 ofNat64_ne_zero
  reaches_pull_pure_4 ptsToU64_pair_eq
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64
  cli_do_reserve_fresh_code_ok cli_do_reserve_grow_code_ok stores_decimal_code_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  exists_eq_of_ne SavedHigh Saved25 saved25_of_cs grow_u8_bounds sp112_bounds
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  decimalSpec_frameX16 decimalSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

abbrev addressTextAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom

set_option maxHeartbeats 400000 in
private theorem stores_address_text_join90_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rb : MachineRegs) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hnm8180 : nameBytes.length ≤ 8180)
    (hphys : ADDR_TEXT_PHYS ≤ physAvail) (hslots : ADDR_TEXT_SLOTS ≤ slotsAvail)
    (haddr32 : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) :
    ∀ (rb1 : MachineRegs) (cap1 : Nat) (ptr1 : BitVec 64),
      rb1.sp = rb.sp - 112#64 → rb1.x19 = rb.x0 → rb1.x20 = rb.x1 →
      rb1.x29 = (rb.sp - 112#64) + 48#64 → Saved25 rb rb1 →
      nameBytes.length + 1 ≤ cap1 → 8 ≤ cap1 → cap1 ≤ 16384 →
      ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr addressTextAtom.id + 0x90#64)
        (ctx ∗ regsOwn rb1 ∗
          StackBelow (rb.sp - 112#64)
            (1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 112) ∗
          ptsToU64 (rb.sp - 112#64) .full (BitVec.ofNat 64 cap1) ∗
          ptsToU64 ((rb.sp - 112#64) + 8#64) .full ptr1 ∗
          ptsToU64 ((rb.sp - 112#64) + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
          ptsToUninit ((rb.sp - 112#64) + 24#64) 24 ∗
          ptsTo ((rb.sp - 112#64) + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
          ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsTo ptr1 .full nameBytes ∗
          ptsToUninit (ptr1 + BitVec.ofNat 64 nameBytes.length) (cap1 - nameBytes.length) ∗
          m.Block ptr1 cap1 ∗
          ptsToUninit rb.x0 24 ∗ CliAddressRef m.Block rb.x1 dqAddr nameBytes devId ∗
          m.Heap (physAvail - 2 * IO_STEP_PHYS) (slotsAvail - 2 * IO_STEP_SLOTS))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))) ∗
          (RustVecU8Own m.Block rb.x0 .full (addressTextBytes nameBytes devId) ∗
            CliAddressRef m.Block rb.x1 dqAddr nameBytes devId ∗
            m.Heap (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS))) := by
  have vac := hno_ven addressTextAtom.id 0xac; have vdc := hno_ven addressTextAtom.id 0xdc
  have v118 := hno_ven addressTextAtom.id 0x118; have v148 := hno_ven addressTextAtom.id 0x148
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hap : ADDR_TEXT_PHYS = 4 * IO_STEP_PHYS := rfl
  have has : ADDR_TEXT_SLOTS = 5 * IO_STEP_SLOTS := rfl
  have hdp : DECIMAL_PHYS = IO_STEP_PHYS := rfl
  have hds : DECIMAL_SLOTS = 2 * IO_STEP_SLOTS := rfl
  let decBs := decimalBytes devId.toNat
  have hdec_pos : 1 ≤ decBs.length := decimalBytes_length_pos devId.toNat
  have hdec_le3 : decBs.length ≤ 3 := decimalBytes_u8_length_le_three devId.isLt
  have halen : (addressTextBytes nameBytes devId).length = nameBytes.length + 1 + decBs.length := by
    dsimp [addressTextBytes, decBs]; simp [Nat.add_assoc]; omega
  obtain ⟨_, hs0_16, _, _, hs24_24⟩ := sp112_bounds hsp_bound
  let stackRem := 1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 112
  have _ : True := trivial
  · intro rb1 cap1 ptr1 hsp1 hx19_1 hx20_1 hx29_1 hsav1 hc1_ge hc1_8 hc1_le hp1_ne hp1_bnd
    have hr1 : rb1 = { rb1 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := rb.x1,
        x29 := (rb.sp - 112#64) + 48#64 } := by
      cases rb1; subst hsp1 hx19_1 hx20_1 hx29_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
    sym_open_inv [CliAddressRef] as ⟨_⟩
    have hp_pair8 := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 nameBytes.length)
    simp only [BitVec.add_assoc] at hp_pair8; sep_rw [Entails.of_eq hp_pair8]
    rw [show cap1 - nameBytes.length = 1 + (cap1 - (nameBytes.length + 1)) by omega,
        ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 nameBytes.length) (m := 1) (by omega)]
    sym_steps
    have h46b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 0x2e#8 := rfl
    rw [h46b]
    have hdot_join :
        (ptsTo ptr1 .full nameBytes ∗ ptsTo (ptr1 + BitVec.ofNat 64 nameBytes.length) .full [0x2e#8]) =
          ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) := by rw [ptsTo_append (by simp; omega)]
    sep_rw [Entails.of_eq hdot_join]
    have hlen1_bv : BitVec.ofNat 64 nameBytes.length + 1#64 = BitVec.ofNat 64 (nameBytes.length + 1) := by
      bv_omega
    have hp1_add_one : (ptr1 + BitVec.ofNat 64 nameBytes.length) + 1#64 =
        ptr1 + BitVec.ofNat 64 (nameBytes.length + 1) := by rw [BitVec.add_assoc, hlen1_bv]
    rw [hp1_add_one, hlen1_bv]
    have href_pack :
        (RustVecU8Own m.Block rb.x1 dqAddr nameBytes ∗ ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
          CliAddressRef m.Block rb.x1 dqAddr nameBytes devId :=
      pure_sepConj_intro_left haddr32 Entails.rfl
    sep_rw [href_pack]
    have hdec_call := stores_decimal_code_ok m ((rb.sp - 112#64) + 24#64) (BitVec.zeroExtend 32 devId)
      (physAvail - 2 * IO_STEP_PHYS) (slotsAvail - 2 * IO_STEP_SLOTS)
      hpl_rt hno_ven hdec hdr hfg hrt hm
    have hdev_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId := by
      clear decBs hdec_pos hdec_le3 halen href_pack hdec_call; revert devId; decide
    have hdev_nat : (BitVec.zeroExtend 32 devId).toNat = devId.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := devId.isLt; omega)]
    have hpure_dec :
        (rb.sp - 112#64) + 24#64 = (rb.sp - 112#64) + 24#64 ∧
        BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId ∧
        ((rb.sp - 112#64) + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
        DECIMAL_PHYS ≤ physAvail - 2 * IO_STEP_PHYS ∧ DECIMAL_SLOTS ≤ slotsAvail - 2 * IO_STEP_SLOTS :=
      ⟨rfl, hdev_trunc, hs24_24, by omega, by omega⟩
    sym_call hdec_call
    have hsav2 := saved25_of_cs hsav1 ‹CalleeSavedPreserved _ _›
    have hdecBs_eq : decimalBytes devId.toNat = decBs := rfl
    rw [hdev_nat, hdecBs_eq]
    sym_open_inv [RustVecU8Own] as ⟨decCap, decPtr, _, hdec_le_dcap, hdcap63, hdp_ne, hdp_bnd⟩
    have hdcap_ne : decCap ≠ 0 := by omega
    simp only [hdcap_ne, ↓reduceIte]
    have hp_dec32 := ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)
    simp only [BitVec.add_assoc] at hp_dec32 ⊢; sep_rw [Entails.of_eq hp_dec32]
    sym_steps
    have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (nameBytes.length + 1) =
        BitVec.ofNat 64 (cap1 - (nameBytes.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hrem_bv]
    have htot_bv : BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length =
        BitVec.ofNat 64 (addressTextBytes nameBytes devId).length := by
      rw [halen]; bv_omega
    have h_copy_cc : ∀ (rb3 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
        rb3.sp = rb.sp - 112#64 → rb3.x19 = rb.x0 → rb3.x20 = decPtr →
        rb3.x21 = BitVec.ofNat 64 decBs.length → rb3.x22 = BitVec.ofNat 64 (nameBytes.length + 1) →
        rb3.x29 = (rb.sp - 112#64) + 48#64 → Saved25 rb rb3 →
        nameBytes.length + 1 + decBs.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
        ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
        Reaches onExit (pl.atomAddr addressTextAtom.id + 0xcc#64)
          (ctx ∗ regsOwn rb3 ∗ StackBelow (rb.sp - 112#64) stackRem ∗
            ptsToU64 (rb.sp - 112#64) .full (BitVec.ofNat 64 cap2) ∗
            ptsToU64 ((rb.sp - 112#64) + 8#64) .full ptr2 ∗
            ptsToU64 ((rb.sp - 112#64) + 16#64) .full (BitVec.ofNat 64 (nameBytes.length + 1)) ∗
            ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 decCap) ∗
            ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 decPtr ++ leBytes64 (BitVec.ofNat 64 decBs.length)) ∗
            ptsTo ((rb.sp - 112#64) + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
            ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
            ptsTo ptr2 .full (nameBytes ++ [0x2e#8]) ∗
            ptsToUninit (ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)) (cap2 - (nameBytes.length + 1)) ∗
            m.Block ptr2 cap2 ∗
            ptsTo decPtr .full decBs ∗
            ptsToUninit (decPtr + BitVec.ofNat 64 decBs.length) (decCap - decBs.length) ∗
            m.Block decPtr decCap ∗
            ptsToUninit rb.x0 24 ∗ CliAddressRef m.Block rb.x1 dqAddr nameBytes devId ∗
            m.Heap (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS))
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))) ∗
            (RustVecU8Own m.Block rb.x0 .full (addressTextBytes nameBytes devId) ∗
              CliAddressRef m.Block rb.x1 dqAddr nameBytes devId ∗
              m.Heap (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS))) := by
      intro rb3 cap2 ptr2 hsp3 hx19_3 hx20_3 hx21_3 hx22_3 hx29_3 hsav3 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
      have hr3 : rb3 = { rb3 with
          sp := rb.sp - 112#64, x19 := rb.x0, x20 := decPtr,
          x21 := BitVec.ofNat 64 decBs.length, x22 := BitVec.ofNat 64 (nameBytes.length + 1),
          x29 := (rb.sp - 112#64) + 48#64 } := by
        cases rb3; subst hsp3 hx19_3 hx20_3 hx21_3 hx22_3 hx29_3; rfl
      rw [show regsOwn rb3 = regsOwn _ from congrArg regsOwn hr3]
      have hdec_nat : (BitVec.ofNat 64 decBs.length).toNat = decBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [show cap2 - (nameBytes.length + 1) = decBs.length + (cap2 - (addressTextBytes nameBytes devId).length) by omega,
          ptsToUninit_add (addr := ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)) (m := decBs.length) (by omega)]
      dsimp only [stackRem]
      sym_steps
      have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full decBs) :=
        AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full decBs hsym_mc)
      have hmc_pure :
          decBs.length = (BitVec.ofNat 64 decBs.length).toNat ∧
          (ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 ∧
          decPtr.toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 := by
        rw [hdec_nat]; exact ⟨rfl, by bv_omega, by omega⟩
      rw [show ptsToUninit (ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)) decBs.length =
          ptsToUninit (ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)) (BitVec.ofNat 64 decBs.length).toNat by rw [hdec_nat]]
      sym_call hmc
      have hsav4 := saved25_of_cs hsav3 ‹CalleeSavedPreserved _ _›
      have hp_q0 := ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap2) ptr2
      sep_rw [Entails.of_eq hp_q0]
      rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
      sym_steps
      have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
      sym_branch hcbz_dcap
      · exfalso; simp [hdcap_bv_ne] at hcbz_dcap
      · sym_steps
        rw [← ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap2) ptr2]
        rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)]
        simp only [BitVec.add_assoc]
        refine reaches_forget_vecHdr24 (rb.sp - 112#64) _ _ _ (by sep_cancel; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 24#64) _ _ _ (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
        stack_frame join (rb.sp - 112#64); sym_stack_free
        refine reaches_forget_vec_data decPtr decCap decBs hdec_le_dcap (by omega) (by sep_cancel; exact Entails.rfl) ?_
        simp only [le128_append64]
        rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap2) ptr2, htot_bv]
        have hjoin_at :
            (ptsTo ptr2 .full (nameBytes ++ [0x2e#8]) ∗
              ptsTo (ptr2 + BitVec.ofNat 64 (nameBytes.length + 1)) .full decBs) =
              ptsTo ptr2 .full (addressTextBytes nameBytes devId) := by
          have hdl3 : (decimalBytes devId.toNat).length ≤ 3 := hdec_le3
          dsimp only [addressTextBytes, decBs]
          conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
        sep_rw [Entails.of_eq hjoin_at]
        have hvec_out :
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (rb.x0 + 8#64) .full ptr2 ∗
              ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)) ∗
              ptsTo ptr2 .full (addressTextBytes nameBytes devId) ∗
              ptsToUninit (ptr2 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)
                (cap2 - (addressTextBytes nameBytes devId).length) ∗
              m.Block ptr2 cap2) ⊢
            RustVecU8Own m.Block rb.x0 .full (addressTextBytes nameBytes devId) := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ cap2)
          refine Entails.trans ?_ (sepExists_intro _ ptr2)
          simp only [show cap2 ≠ 0 by omega, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp2_ne, hp2_bnd⟩ (by sep_cancel)
        sep_rw [hvec_out]
        sym_step
        refine reaches_inspect_regs fun rbTail hrbTail => ?_
        have hsav_tail : Saved25 rb rbTail := by rw [hrbTail]; exact hsav4.step
        have hcs_tail : CalleeSavedPreserved rb rbTail := by
          rcases hsav_tail with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
          have hsp_t : rbTail.sp = rb.sp := by rw [hrbTail]
          have hx19_t : rbTail.x19 = rb.x19 := by rw [hrbTail]
          have hx20_t : rbTail.x20 = rb.x20 := by rw [hrbTail]
          have hx21_t : rbTail.x21 = rb.x21 := by rw [hrbTail]
          have hx22_t : rbTail.x22 = rb.x22 := by rw [hrbTail]
          have hx23_t : rbTail.x23 = rb.x23 := by rw [hrbTail]
          have hx24_t : rbTail.x24 = rb.x24 := by rw [hrbTail]
          have hx29_t : rbTail.x29 = rb.x29 := by rw [hrbTail]
          refine {
            sp_eq := hsp_t, x19_eq := hx19_t, x20_eq := hx20_t, x21_eq := hx21_t,
            x22_eq := hx22_t, x23_eq := hx23_t, x24_eq := hx24_t, x29_eq := hx29_t,
            x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
            d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> assumption
        have hstack_free : m.freeStackNeed ≤
            1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
          change m.freeStackNeed ≤ 1088 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
          have := Nat.le_max_right m.reallocStackNeed m.freeStackNeed
          have := Nat.le_max_right m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
          have := Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
          omega
        refine Reaches.mono_post ?_
          (reaches_finish_tail_dealloc
            (R := RustVecU8Own m.Block rb.x0 .full (addressTextBytes nameBytes devId) ∗
              CliAddressRef m.Block rb.x1 dqAddr nameBytes devId)
            m rb rbTail decPtr decCap
            (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS)
            (1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)))
            { runtime := hpl_rt, no_veneers := hno_ven } hrt hm hsp hstack_free
            (by rw [hrbTail]) hcs_tail ⟨hdp_ne, by rw [hrbTail]⟩ (by sep_perm))
        intro _
        refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
        exact Carbon.pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (by sep_perm)
    sym_branch hbhi
    · sym_steps
      have hdr_g := cli_do_reserve_grow_code_ok m (rb.sp - 112#64) ptr1 1 1 cap1
        (nameBytes ++ [0x2e#8]) (physAvail - 2 * IO_STEP_PHYS - DECIMAL_PHYS)
        (slotsAvail - 2 * IO_STEP_SLOTS - DECIMAL_SLOTS) hpl_rt hno_ven hdr hfg hrt hm
      have ⟨hc2_8, hc2_req, hc2_32, hc2_fc, hc2_max⟩ :=
        grow_u8_bounds hc1_le (reqCap := (BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat)
          (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      have hrc_p := reallocPhysCost_le_io_step (by rw [Nat.one_mul]; exact hc2_fc : 1 * rawVecGrowCapGen 1 cap1 _ ≤ FILE_CAP)
      have hrc_s := reallocSlotsCost_le_io_step (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat))
      have hpure_dr :
          rb.sp - 112#64 = rb.sp - 112#64 ∧ (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ cap1 ∧
          ptr1 ≠ 0#64 ∧ (nameBytes ++ [0x2e#8]).length ≤ 1 * cap1 ∧
          1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat) ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat)) ≤ physAvail - 2 * IO_STEP_PHYS - DECIMAL_PHYS ∧
          reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat)) ≤ slotsAvail - 2 * IO_STEP_SLOTS - DECIMAL_SLOTS :=
        ⟨rfl, hs0_16, rfl, rfl, by decide, by decide, by decide, by omega, hp1_ne, by simp; omega, hc2_max, by omega, by omega⟩
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 (nameBytes.length + 1)),
          show m.Block ptr1 cap1 = m.Block ptr1 (1 * cap1) by rw [Nat.one_mul],
          show ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (cap1 - (nameBytes.length + 1)) =
            ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (1 * cap1 - (nameBytes.length + 1)) by rw [Nat.one_mul]]
      simp only [BitVec.add_assoc]
      sym_call hdr_g
      have hsav_g := saved25_of_cs hsav2 ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr2, hp2_ne, _, _, hp2_bnd⟩
      have hhm := m.Heap_mono (phys' := physAvail - ADDR_TEXT_PHYS) (slots' := slotsAvail - ADDR_TEXT_SLOTS)
        (phys := physAvail - 2 * IO_STEP_PHYS - DECIMAL_PHYS - reallocPhysCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat)) + freePhysRefund (1 * cap1))
        (slots := slotsAvail - 2 * IO_STEP_SLOTS - DECIMAL_SLOTS - reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat))) (by omega) (by omega)
      sep_rw [hhm]
      simp only [Nat.one_mul] at hp2_bnd hc2_req ⊢
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hp2_bnd hc2_req hc2_8 hc2_32 ⊢
      sym_step; sym_step
      refine reaches_inspect_regs fun rb3 hrb3 => ?_
      refine Reaches.mono_pre ?_
        (h_copy_cc rb3 _ ptr2 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
          (by rw [hrb3]) (by rw [hrb3]; exact hsav_g.step) hc2_req hc2_8 hc2_32 hp2_ne hp2_bnd)
      dsimp only [ptsToU64]
      rw [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
      sep_perm
    · have hle_dec : decBs.length ≤ cap1 - (nameBytes.length + 1) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : decBs.length < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : cap1 - (nameBytes.length + 1) < 18446744073709551616),
          decide_eq_false_iff_not] at hbhi; omega
      have hdec_ne : BitVec.ofNat 64 decBs.length ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
      sym_branch hcbz_dec
      · exfalso; simp [hdec_ne] at hcbz_dec
      · rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 (nameBytes.length + 1))]
        simp only [BitVec.add_assoc]
        have hhm := m.Heap_mono (phys' := physAvail - ADDR_TEXT_PHYS) (slots' := slotsAvail - ADDR_TEXT_SLOTS)
          (phys := physAvail - 2 * IO_STEP_PHYS - DECIMAL_PHYS)
          (slots := slotsAvail - 2 * IO_STEP_SLOTS - DECIMAL_SLOTS) (by omega) (by omega)
        refine reaches_inspect_regs fun rb3 hrb3 => ?_
        refine Reaches.mono_pre ?_
          (h_copy_cc rb3 cap1 ptr1 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
            (by rw [hrb3]) (by rw [hrb3]; exact hsav2.step) (by omega) hc1_8 (by omega) hp1_ne hp1_bnd)
        dsimp only [ptsToU64]
        rw [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
        sep_rw [hhm]; sep_perm

set_option maxHeartbeats 400000 in
theorem stores_address_text_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  have v48 := hno_ven addressTextAtom.id 0x48; have v58 := hno_ven addressTextAtom.id 0x58
  have v6c := hno_ven addressTextAtom.id 0x6c; have v8c := hno_ven addressTextAtom.id 0x8c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl_rt hrt hm
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [addressTextSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hnm8180, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hap : ADDR_TEXT_PHYS = 4 * IO_STEP_PHYS := rfl
  have has : ADDR_TEXT_SLOTS = 5 * IO_STEP_SLOTS := rfl
  sym_open_inv [CliAddressRef] as ⟨haddr32⟩
  sym_open_inv [RustVecU8Own] as ⟨addrCap, addrBufPtr, haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩
  sym_stack_alloc 112
  obtain ⟨_, hs0_16, _, _, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [24, 24, 16, 16, 16, 16]
  have h_join90 := stores_address_text_join90_ok (onExit := onExit) m rb dqAddr nameBytes devId
    physAvail slotsAvail hpl_rt hno_ven hsym_mc hcode hdec hdr hfg hmc_ctx hrt hm
    hsret24 hnm8180 hphys hslots haddr32 hsp hsp_bound
  -- Entry `+0x000..+0x08c` of `addressTextAtom`:
  rw [ptsToUninit_add (addr := rb.sp - 112#64) (m := 16) (n := 8) (by decide)]
  sym_steps; sym_branch htbz
  · sym_steps; sym_branch hcbnz
    · have hnm_nz : nameBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hacap_ne : addrCap ≠ 0 := by omega
      simp only [hacap_ne, ↓reduceIte]
      have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps; sym_call hshim
      have hsav_sh := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hmp0 := mallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega : nameBytes.length ≤ FILE_CAP)
      have hms0 := mallocSlotsCost_le_io_step nameBytes.length
      have hpure_a :
          1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧ (BitVec.ofNat 64 nameBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ physAvail ∧
          mallocSlotsCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ slotsAvail := by
        rw [hnm_nat]; exact ⟨by omega, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      sym_call halloc
      have hsav0 := saved25_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp0_ne, _, _, hp0_bnd⟩
      obtain ⟨ptr0, hp0_eq⟩ := exists_eq_of_ne hp0_ne
      rw [hp0_eq] at hp0_ne hp0_bnd ⊢; rw [hnm_nat] at hp0_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hp0_ne] at hoom
      · sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqAddr nameBytes) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqAddr nameBytes hsym_mc)
        have hmc_pure :
            nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat ∧
            ptr0.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 ∧
            addrBufPtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
          rw [hnm_nat]; exact ⟨rfl, hp0_bnd, by omega⟩
        rw [show ptsToUninit ptr0 nameBytes.length = ptsToUninit ptr0 (BitVec.ofNat 64 nameBytes.length).toNat by rw [hnm_nat]]
        sym_call hmc
        have hsav0' := saved25_of_cs hsav0 ‹CalleeSavedPreserved _ _›
        sym_steps
        have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        simp only [h1_64]
        rw [← ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 nameBytes.length) ptr0]
        have hdr_g := cli_do_reserve_grow_code_ok m (rb.sp - 112#64) ptr0 1 1 nameBytes.length nameBytes
          (physAvail - mallocPhysCost nameBytes.length) (slotsAvail - mallocSlotsCost nameBytes.length)
          hpl_rt hno_ven hdr hfg hrt hm
        have ⟨hc1_8, hc1_req, _, hc1_fc, hc1_max⟩ :=
          grow_u8_bounds (oldCap := nameBytes.length) (by omega)
            (reqCap := (BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)
            (by rw [hnm_nat]; change nameBytes.length + 1 ≤ 16384; omega)
        have hrc_p := reallocPhysCost_le_io_step (by rw [Nat.one_mul]; exact hc1_fc : 1 * rawVecGrowCapGen 1 nameBytes.length _ ≤ FILE_CAP)
        have hrc_s := reallocSlotsCost_le_io_step (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat))
        have hc1_le16 : rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ 16384 := by
          rw [hnm_nat]; change rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) ≤ 16384
          unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [Nat.max_def, ↓reduceIte]
          split_ifs <;> omega
        have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hpure_dr1 : 1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) ≤ MAX_MALLOC_REQ := by
          simpa only [hnm_nat, h1_nat] using hc1_max
        have hpure_dr1' : 1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1) ≤ MAX_MALLOC_REQ := by
          simpa only [h1_nat] using hc1_max
        have hpure_dr2 : reallocPhysCost (1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1)) ≤ physAvail - mallocPhysCost nameBytes.length := by
          have : reallocPhysCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail - mallocPhysCost nameBytes.length := by omega
          simpa only [hnm_nat, h1_nat] using this
        have hpure_dr2' : reallocPhysCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1)) ≤ physAvail - mallocPhysCost nameBytes.length := by
          simpa only [hnm_nat] using hpure_dr2
        have hpure_dr3 : reallocSlotsCost (1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1)) ≤ slotsAvail - mallocSlotsCost nameBytes.length := by
          have : reallocSlotsCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail - mallocSlotsCost nameBytes.length := by omega
          simpa only [hnm_nat, h1_nat] using this
        have hpure_dr3' : reallocSlotsCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1)) ≤ slotsAvail - mallocSlotsCost nameBytes.length := by
          simpa only [hnm_nat] using hpure_dr3
        have hpure_dr :
            rb.sp - 112#64 = rb.sp - 112#64 ∧ (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ nameBytes.length ∧
            ptr0 ≠ 0#64 ∧ nameBytes.length ≤ 1 * nameBytes.length ∧
            1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail - mallocPhysCost nameBytes.length ∧
            reallocSlotsCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail - mallocSlotsCost nameBytes.length :=
          ⟨rfl, hs0_16, rfl, rfl, by decide, by decide, by decide, by omega, hp0_ne, by omega, hc1_max, by omega, by omega⟩
        rw [show m.Block ptr0 nameBytes.length = m.Block ptr0 (1 * nameBytes.length) by rw [Nat.one_mul]]
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full nameBytes =
          (ptsTo ptr0 .full nameBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 nameBytes.length) (1 * nameBytes.length - nameBytes.length)) by
          rw [Nat.one_mul, Nat.sub_self, ptsToUninit_zero, Carbon.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := saved25_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        have hhm := m.Heap_mono (phys' := physAvail - 2 * IO_STEP_PHYS) (slots' := slotsAvail - 2 * IO_STEP_SLOTS)
          (phys := physAvail - mallocPhysCost nameBytes.length - reallocPhysCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) + freePhysRefund (1 * nameBytes.length))
          (slots := slotsAvail - mallocSlotsCost nameBytes.length - reallocSlotsCost (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat))) (by omega) (by omega)
        simp only [Nat.one_mul] at hhm hp1_bnd hc1_req ⊢
        simp only [hnm_nat, h1_nat] at hhm hp1_bnd hc1_req hc1_8 hc1_le16 ⊢
        have href_repack :
            (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
              ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
              ptsToU64 (rb.x1 + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo addrBufPtr dqAddr nameBytes ∗
              (if dqAddr = .full then
                 ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
                 m.Block addrBufPtr addrCap
               else emp) ∗
              ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
            CliAddressRef m.Block rb.x1 dqAddr nameBytes devId := by
          dsimp only [CliAddressRef, RustVecU8Own]
          refine pure_sepConj_intro_left haddr32 ?_
          sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ addrCap)
          refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
          simp only [hacap_ne, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
        refine reaches_inspect_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?_
          (h_join90 rb1 _ ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]; exact hsav1.step) hc1_req hc1_8 hc1_le16 hp1_ne hp1_bnd)
        sep_rw [hhm]; sep_rw [href_repack]
        dsimp only [ptsToU64]
        sep_perm
    · have hnm0 : nameBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0; subst hnm_nil
      simp only [List.length_nil] at h_join90 ⊢
      sym_steps
      have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
      simp only [h1_64]
      rw [← ptsToU64_pair_eq (rb.sp - 112#64) 0#64 1#64]
      have hdr_f := cli_do_reserve_fresh_code_ok m (rb.sp - 112#64) 1#64 1 1 physAvail slotsAvail
        hpl_rt hno_ven hdr hfg hrt hm
      have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
      have hmp8 := mallocPhysCost_le_io_step (req := 8) (by dsimp [FILE_CAP]; decide)
      have hms8 := mallocSlotsCost_le_io_step 8
      have hpure_dr1 : 1 * rawVecGrowCapGen 1 0 1 ≤ MAX_MALLOC_REQ := by rw [hcap8]; decide
      have hpure_dr2 : mallocPhysCost (1 * rawVecGrowCapGen 1 0 1) ≤ physAvail := by rw [hcap8, Nat.one_mul]; omega
      have hpure_dr3 : mallocSlotsCost (1 * rawVecGrowCapGen 1 0 1) ≤ slotsAvail := by rw [hcap8, Nat.one_mul]; omega
      have hpure_dr :
          rb.sp - 112#64 = rb.sp - 112#64 ∧ (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail ∧
          mallocSlotsCost (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail :=
        ⟨rfl, hs0_16, rfl, rfl, by decide, by decide, by decide, hpure_dr1, hpure_dr2, hpure_dr3⟩
      sym_call hdr_f
      have hsav1 := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      simp only [hcap8, Nat.one_mul] at hp1_bnd ⊢
      have hhm := m.Heap_mono (phys' := physAvail - 2 * IO_STEP_PHYS) (slots' := slotsAvail - 2 * IO_STEP_SLOTS)
        (phys := physAvail - mallocPhysCost 8) (slots := slotsAvail - mallocSlotsCost 8) (by omega) (by omega)
      have href_repack0 :
          (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
            ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
            ptsToU64 (rb.x1 + 16#64) dqAddr 0#64 ∗
            (if addrCap = 0 then emp
             else ptsTo addrBufPtr dqAddr [] ∗
               (if dqAddr = .full then ptsToUninit (addrBufPtr + 0#64) (addrCap - 0) ∗ m.Block addrBufPtr addrCap else emp)) ∗
            ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
          CliAddressRef m.Block rb.x1 dqAddr [] devId := by
        dsimp only [CliAddressRef, RustVecU8Own]
        refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ addrCap)
        refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
        exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (h_join90 rb1 8 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) (by decide) (by decide) (by decide) hp1_ne hp1_bnd)
      sep_rw [hhm]; sep_rw [href_repack0]
      dsimp only [ptsToU64]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
      sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz

theorem stores_address_text_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) :=
  stores_address_text_code_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem stores_address_text_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  have hc1 : ctx ⊢ CliStoresCodeCtxPart1 pl := Entails.trans hctx (by unfold CliStoresLoadedCtx; sep_cancel)
  exact stores_address_text_code_ok m sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel))
    (Entails.trans hc1 (by unfold CliStoresCodeCtxPart1; sep_cancel)) hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmtAddrText
