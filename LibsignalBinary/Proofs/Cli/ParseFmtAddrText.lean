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
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseFmtPath

/-!
# `libsignal_cli::stores::address_text` (`Cli.ParseFmtAddrText`)

Proves `0-sorry` layout-independent contracts for `stores::address_text` (`85i`) in
[LibsignalBinary](../../../README.md), unified over any `CliAllocIface` (`MallocngIface` or
pooled `DeserHeap0`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmtAddrText

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches regsOwn
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add
  sepExists_intro sepExists_mono sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustDeallocSym
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecMinNonZeroCap rawVecGrowCapGen
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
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
  reaches_forget_vecHdr24 reaches_forget_vec_data pure_eq_true
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  ADDR_TEXT_PHYS ADDR_TEXT_SLOTS addressTextSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  unifiedDoReserveFreshSpec_frameX16 unifiedDoReserveFreshSpec_frameX30
  unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom cliDoReserveAtom cliFinishGrowAtom
  bit63_false_of_lt_pow63 ofNat64_ne_zero
  reaches_pull_pure_4 ptsToU64_pair_eq
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64
  decPhysGen decSlotsGen unifiedDecimalSpec unifiedDecimalSpec_frameX16 unifiedDecimalSpec_frameX30
  stores_decimal_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  exists_eq_of_ne SavedHigh Saved25 saved25_of_cs grow_u8_bounds sp112_bounds
)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  unifiedDoReserveFreshSpec_frameX16 unifiedDoReserveFreshSpec_frameX30
  unifiedDoReserveGrowSpec_frameX16 unifiedDoReserveGrowSpec_frameX30
  unifiedDecimalSpec_frameX16 unifiedDecimalSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

abbrev addressTextAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hplR : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hplR hrt hm)
    (fun ptr bs oreq pa sa => rust_realloc_in_runtime_ctx m ptr bs oreq pa sa hplR hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hplR hrt hm)

private theorem rawVecGrowCapGen_u8_pos {n : Nat} (hn : 1 ≤ n) :
    rawVecGrowCapGen 1 n (n + 1) = Nat.max 8 (2 * n) := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

@[expose] def addrTextStep12Phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  if nameLen = 0 then A.allocPhys 8
  else A.allocPhys nameLen + A.reallocPhys (Nat.max 8 (2 * nameLen))

@[expose] def addrTextStep12Slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  if nameLen = 0 then A.allocSlots 8
  else A.allocSlots nameLen + A.reallocSlots (Nat.max 8 (2 * nameLen))

@[expose] def addrTextTotalPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  addrTextStep12Phys A nameLen + A.allocPhys 8

@[expose] def addrTextTotalSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (nameLen : Nat) : Nat :=
  addrTextStep12Slots A nameLen + A.allocSlots 8

@[expose] def unifiedAddressTextSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = addrPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      addrTextTotalPhys A nameBytes.length ≤ physAvail ∧ addrTextTotalSlots A nameBytes.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
    A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full (addressTextBytes nameBytes devId) ∗
    CliAddressRef A.Block addrPtr dqAddr nameBytes devId ∗
    A.Heap (physAvail - addrTextTotalPhys A nameBytes.length) (slotsAvail - addrTextTotalSlots A nameBytes.length)

#derive_abi_frames unifiedAddressTextSpec

private theorem reaches_finish_tail_dealloc_local {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] (A : CliAllocIface onExit pl ctx)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req pa sa stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : A.freeStackNeed ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1) (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ A.Block ptr req ∗ A.Heap pa sa) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗ (R ∗ A.Heap pa sa)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := ((A.dealloc_ok ptr req pa sa).frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AtomSep.AbiSpec.frame, unifiedRdlDeallocNoRefundSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem stores_address_text_join90_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h16384 : 16384 ≤ A.maxReq)
    (rb : MachineRegs) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hnm8180 : nameBytes.length ≤ 8180)
    (hphys : addrTextTotalPhys A nameBytes.length ≤ physAvail)
    (hslots : addrTextTotalSlots A nameBytes.length ≤ slotsAvail)
    (haddr32 : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) :
    ∀ (rb1 : MachineRegs) (cap1 : Nat) (ptr1 : BitVec 64),
      rb1.sp = rb.sp - 112#64 → rb1.x19 = rb.x0 → rb1.x20 = rb.x1 →
      rb1.x29 = (rb.sp - 112#64) + 48#64 → Saved25 rb rb1 →
      cap1 = Nat.max 8 (2 * nameBytes.length) →
      nameBytes.length + 1 ≤ cap1 → 8 ≤ cap1 → cap1 ≤ 16384 →
      ptr1 ≠ 0#64 → ptr1.toNat + cap1 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr addressTextAtom.id + 0x90#64)
        (ctx ∗ regsOwn rb1 ∗
          StackBelow (rb.sp - 112#64)
            (1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112) ∗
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
          A.Block ptr1 cap1 ∗
          ptsToUninit rb.x0 24 ∗ CliAddressRef A.Block rb.x1 dqAddr nameBytes devId ∗
          A.Heap (physAvail - addrTextStep12Phys A nameBytes.length)
            (slotsAvail - addrTextStep12Slots A nameBytes.length))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed))) ∗
          (RustVecU8Own A.Block rb.x0 .full (addressTextBytes nameBytes devId) ∗
            CliAddressRef A.Block rb.x1 dqAddr nameBytes devId ∗
            A.Heap (physAvail - addrTextTotalPhys A nameBytes.length)
              (slotsAvail - addrTextTotalSlots A nameBytes.length))) := by
  have vac := hno_ven addressTextAtom.id 0xac; have vdc := hno_ven addressTextAtom.id 0xdc
  have v118 := hno_ven addressTextAtom.id 0x118; have v148 := hno_ven addressTextAtom.id 0x148
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  let decBs := decimalBytes devId.toNat
  have hdec_pos : 1 ≤ decBs.length := decimalBytes_length_pos devId.toNat
  have hdec_le3 : decBs.length ≤ 3 := decimalBytes_u8_length_le_three devId.isLt
  have halen : (addressTextBytes nameBytes devId).length = nameBytes.length + 1 + decBs.length := by
    dsimp [addressTextBytes, decBs]; simp [Nat.add_assoc]; omega
  obtain ⟨_, hs0_16, _, _, hs24_24⟩ := sp112_bounds hsp_bound
  let stackRem := 1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112
  have _ : True := trivial
  · intro rb1 cap1 ptr1 hsp1 hx19_1 hx20_1 hx29_1 hsav1 hc1_eq hc1_ge hc1_8 hc1_le hp1_ne hp1_bnd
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
        (RustVecU8Own A.Block rb.x1 dqAddr nameBytes ∗ ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
          CliAddressRef A.Block rb.x1 dqAddr nameBytes devId :=
      pure_sepConj_intro_left haddr32 Entails.rfl
    sep_rw [href_pack]
    have hdec_call := stores_decimal_code_gen_ok A (by omega) ((rb.sp - 112#64) + 24#64)
      (BitVec.zeroExtend 32 devId)
      (physAvail - addrTextStep12Phys A nameBytes.length)
      (slotsAvail - addrTextStep12Slots A nameBytes.length)
      hpl_rt hno_ven hdec hdr hfg hrt
    have hdev_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId := by
      clear decBs hdec_pos hdec_le3 halen href_pack hdec_call; revert devId; decide
    have hdev_nat : (BitVec.zeroExtend 32 devId).toNat = devId.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := devId.isLt; omega)]
    have hdec_lt : (BitVec.zeroExtend 32 devId).toNat < 10 ^ 8 := by rw [hdev_nat]; have := devId.isLt; omega
    have hdec_p_eq : decPhysGen A (BitVec.zeroExtend 32 devId).toNat = A.allocPhys 8 := by
      dsimp only [decPhysGen]; simp only [hdec_lt, ↓reduceIte]
    have hdec_s_eq : decSlotsGen A (BitVec.zeroExtend 32 devId).toNat = A.allocSlots 8 := by
      dsimp only [decSlotsGen]; simp only [hdec_lt, ↓reduceIte]
    have htot_p : addrTextTotalPhys A nameBytes.length = addrTextStep12Phys A nameBytes.length + A.allocPhys 8 := rfl
    have htot_s : addrTextTotalSlots A nameBytes.length = addrTextStep12Slots A nameBytes.length + A.allocSlots 8 := rfl
    have hstack_dec :
        912 + Nat.max 64 (Nat.max A.allocStackNeed A.reallocStackNeed) ≤
          1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112 := by
      change 912 + max 64 (max A.allocStackNeed A.reallocStackNeed) ≤
        1088 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) - 112
      omega
    have hpure_dec :
        (rb.sp - 112#64) + 24#64 = (rb.sp - 112#64) + 24#64 ∧
        BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId ∧
        ((rb.sp - 112#64) + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
        decPhysGen A (BitVec.zeroExtend 32 devId).toNat ≤ physAvail - addrTextStep12Phys A nameBytes.length ∧
        decSlotsGen A (BitVec.zeroExtend 32 devId).toNat ≤ slotsAvail - addrTextStep12Slots A nameBytes.length :=
      ⟨rfl, hdev_trunc, hs24_24, by rw [hdec_p_eq]; omega, by rw [hdec_s_eq]; omega⟩
    sym_call hdec_call
    have hsav2 := saved25_of_cs hsav1 ‹CalleeSavedPreserved _ _›
    have hdecBs_eq : decimalBytes devId.toNat = decBs := rfl
    rw [hdec_p_eq, hdec_s_eq, hdev_nat, hdecBs_eq]
    sym_open_inv [RustVecU8Own] as ⟨decCap, decPtr, _, hdec_le_dcap, hdcap63, hdp_ne, hdp_bnd⟩
    have hdcap_ne : decCap ≠ 0 := by omega
    simp only [hdcap_ne, ↓reduceIte]
    have hp_dec32 := ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)
    simp only [BitVec.add_assoc] at hp_dec32 ⊢; sep_rw [Entails.of_eq hp_dec32]
    sym_steps
    have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (nameBytes.length + 1) =
        BitVec.ofNat 64 (cap1 - (nameBytes.length + 1)) := by
      bv_omega
    rw [hrem_bv]
    have htot_bv : BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length =
        BitVec.ofNat 64 (addressTextBytes nameBytes devId).length := by
      rw [halen]; bv_omega
    have hcap1_fits : nameBytes.length + 1 + decBs.length ≤ cap1 := by
      rw [hc1_eq]; change _ ≤ max 8 (2 * nameBytes.length); omega
    sym_branch hbhi
    · exfalso
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : decBs.length < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : cap1 - (nameBytes.length + 1) < 18446744073709551616),
        decide_eq_true_eq] at hbhi
      omega
    · have hdec_ne : BitVec.ofNat 64 decBs.length ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
      sym_branch hcbz_dec
      · exfalso; simp [hdec_ne] at hcbz_dec
      · rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 (nameBytes.length + 1))]
        simp only [BitVec.add_assoc]
        have hdec_nat : (BitVec.ofNat 64 decBs.length).toNat = decBs.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [show cap1 - (nameBytes.length + 1) = decBs.length + (cap1 - (addressTextBytes nameBytes devId).length) by omega,
            ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (m := decBs.length) (by omega)]
        sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full decBs) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full decBs hsym_mc)
        have hmc_pure :
            decBs.length = (BitVec.ofNat 64 decBs.length).toNat ∧
            (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 ∧
            decPtr.toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 := by
          rw [hdec_nat]; exact ⟨rfl, by bv_omega, by omega⟩
        rw [show ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) decBs.length =
            ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (BitVec.ofNat 64 decBs.length).toNat by rw [hdec_nat]]
        sym_call hmc
        have hsav4 := saved25_of_cs hsav2 ‹CalleeSavedPreserved _ _›
        have hp_q0 := ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap1) ptr1
        sep_rw [Entails.of_eq hp_q0]
        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
        sym_steps
        have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
        sym_branch hcbz_dcap
        · exfalso; simp [hdcap_bv_ne] at hcbz_dcap
        · sym_steps
          rw [← ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap1) ptr1]
          rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)]
          simp only [BitVec.add_assoc]
          refine reaches_forget_vecHdr24 (rb.sp - 112#64) _ _ _ (by sep_cancel; exact Entails.rfl) ?_
          refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 24#64) _ _ _ (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
          stack_frame join (rb.sp - 112#64); sym_stack_free
          refine reaches_forget_vec_data decPtr decCap decBs hdec_le_dcap (by omega) (by sep_cancel; exact Entails.rfl) ?_
          simp only [le128_append64]
          rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1, htot_bv]
          have hjoin_at :
              (ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
                ptsTo (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) .full decBs) =
                ptsTo ptr1 .full (addressTextBytes nameBytes devId) := by
            have hdl3 : (decimalBytes devId.toNat).length ≤ 3 := hdec_le3
            dsimp only [addressTextBytes, decBs]
            conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
          sep_rw [Entails.of_eq hjoin_at]
          have hvec_out :
              (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (rb.x0 + 8#64) .full ptr1 ∗
                ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)) ∗
                ptsTo ptr1 .full (addressTextBytes nameBytes devId) ∗
                ptsToUninit (ptr1 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)
                  (cap1 - (addressTextBytes nameBytes devId).length) ∗
                A.Block ptr1 cap1) ⊢
              RustVecU8Own A.Block rb.x0 .full (addressTextBytes nameBytes devId) := by
            dsimp only [RustVecU8Own]
            refine Entails.trans ?_ (sepExists_intro _ cap1)
            refine Entails.trans ?_ (sepExists_intro _ ptr1)
            simp only [show cap1 ≠ 0 by omega, ↓reduceIte]
            exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp1_ne, hp1_bnd⟩ (by sep_cancel)
          sep_rw [hvec_out]
          have hhm_end := A.Heap_mono
            (pa' := physAvail - addrTextTotalPhys A nameBytes.length)
            (sa' := slotsAvail - addrTextTotalSlots A nameBytes.length)
            (pa := physAvail - addrTextStep12Phys A nameBytes.length - A.allocPhys 8)
            (sa := slotsAvail - addrTextStep12Slots A nameBytes.length - A.allocSlots 8)
            (by omega) (by omega)
          sep_rw [hhm_end]
          sym_step
          refine reaches_inspect_regs fun rbTail hrbTail => ?_
          have hsav_tail : Saved25 rb rbTail := by rw [hrbTail]; exact hsav4.step
          have hcs_tail : CalleeSavedPreserved rb rbTail := by
            rcases hsav_tail with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
            refine {
              sp_eq := by rw [hrbTail], x19_eq := by rw [hrbTail], x20_eq := by rw [hrbTail],
              x21_eq := by rw [hrbTail], x22_eq := by rw [hrbTail], x23_eq := by rw [hrbTail],
              x24_eq := by rw [hrbTail], x29_eq := by rw [hrbTail],
              x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
              d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
              d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> assumption
          have hstack_free : A.freeStackNeed ≤
              1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) := by
            change A.freeStackNeed ≤ 1088 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed))
            omega
          refine Reaches.mono_post ?_
            (reaches_finish_tail_dealloc_local
              (R := RustVecU8Own A.Block rb.x0 .full (addressTextBytes nameBytes devId) ∗
                CliAddressRef A.Block rb.x1 dqAddr nameBytes devId)
              A rb rbTail decPtr decCap
              (physAvail - addrTextTotalPhys A nameBytes.length)
              (slotsAvail - addrTextTotalSlots A nameBytes.length)
              (1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)))
              hsp hstack_free (by rw [hrbTail]) hcs_tail ⟨hdp_ne, by rw [hrbTail]⟩ (by sep_perm))
          intro _
          refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
          exact pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (by sep_perm)

set_option maxHeartbeats 400000 in
theorem stores_address_text_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h16384 : 16384 ≤ A.maxReq)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded addressTextAtom pl)
    (hdec : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr addressTextAtom.id) ctx
      (unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail) := by
  have v48 := hno_ven addressTextAtom.id 0x48; have v58 := hno_ven addressTextAtom.id 0x58
  have v6c := hno_ven addressTextAtom.id 0x6c; have v8c := hno_ven addressTextAtom.id 0x8c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [unifiedAddressTextSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hnm8180, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  sym_open_inv [CliAddressRef] as ⟨haddr32⟩
  sym_open_inv [RustVecU8Own] as ⟨addrCap, addrBufPtr, haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩
  sym_stack_alloc 112
  obtain ⟨_, hs0_16, _, _, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [24, 24, 16, 16, 16, 16]
  have h_join90 := stores_address_text_join90_ok (onExit := onExit) A h16384 rb dqAddr nameBytes devId
    physAvail slotsAvail hpl_rt hno_ven hsym_mc hcode hdec hdr hfg hmc_ctx hrt
    hsret24 hnm8180 hphys hslots haddr32 hsp hsp_bound
  rw [ptsToUninit_add (addr := rb.sp - 112#64) (m := 16) (n := 8) (by decide)]
  sym_steps; sym_branch htbz
  · sym_steps; sym_branch hcbnz
    · have hnm_nz : nameBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hacap_ne : addrCap ≠ 0 := by omega
      simp only [hacap_ne, ↓reduceIte]
      have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hst12_p : addrTextStep12Phys A nameBytes.length =
          A.allocPhys nameBytes.length + A.reallocPhys (Nat.max 8 (2 * nameBytes.length)) := by
        dsimp only [addrTextStep12Phys]; rw [ite_eq_right (fun h => absurd h hnm_nz)]
      have hst12_s : addrTextStep12Slots A nameBytes.length =
          A.allocSlots nameBytes.length + A.reallocSlots (Nat.max 8 (2 * nameBytes.length)) := by
        dsimp only [addrTextStep12Slots]; rw [ite_eq_right (fun h => absurd h hnm_nz)]
      have hst12_le_p : addrTextStep12Phys A nameBytes.length ≤ physAvail := by
        dsimp only [addrTextTotalPhys] at hphys; omega
      have hst12_le_s : addrTextStep12Slots A nameBytes.length ≤ slotsAvail := by
        dsimp only [addrTextTotalSlots] at hslots; omega
      sym_steps; sym_call hshim
      have hsav_sh := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hstack_al : A.allocStackNeed ≤
          1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112 := by
        change A.allocStackNeed ≤ 1088 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) - 112
        omega
      have hpure_a :
          1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧ (BitVec.ofNat 64 nameBytes.length).toNat ≤ A.maxReq ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
          A.allocPhys (BitVec.ofNat 64 nameBytes.length).toNat ≤ physAvail ∧
          A.allocSlots (BitVec.ofNat 64 nameBytes.length).toNat ≤ slotsAvail := by
        rw [hnm_nat]; exact ⟨by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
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
        have hdr_g := cli_do_reserve_grow_code_gen_ok A (rb.sp - 112#64) ptr0 1 1 nameBytes.length nameBytes
          (physAvail - A.allocPhys nameBytes.length) (slotsAvail - A.allocSlots nameBytes.length)
          hno_ven hdr hfg
        have h1_nat : (1#64 : BitVec 64).toNat = 1 := rfl
        have hc1_eq : rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) = Nat.max 8 (2 * nameBytes.length) :=
          rawVecGrowCapGen_u8_pos (by omega)
        have hc1_eq_bv : 1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) =
            Nat.max 8 (2 * nameBytes.length) := by
          rw [Nat.one_mul, hnm_nat, h1_nat, hc1_eq]
        have ⟨hc1_8, hc1_req, _, _, _⟩ :=
          grow_u8_bounds (oldCap := nameBytes.length) (by omega)
            (reqCap := (BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)
            (by rw [hnm_nat]; change nameBytes.length + 1 ≤ 16384; omega)
        have hc1_le16 : rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ 16384 := by
          rw [hnm_nat, h1_nat, hc1_eq]; change max _ _ ≤ _; omega
        have hpure_dr1 : 1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1) ≤ A.maxReq := by
          rw [Nat.one_mul, hc1_eq]; change max _ _ ≤ _; omega
        have hpure_dr1' : 1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1) ≤ A.maxReq := by
          rw [hnm_nat]; exact hpure_dr1
        have hpure_dr2 : A.reallocPhys (1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1)) ≤ physAvail - A.allocPhys nameBytes.length := by
          rw [Nat.one_mul, hc1_eq]; omega
        have hpure_dr2' : A.reallocPhys (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1)) ≤ physAvail - A.allocPhys nameBytes.length := by
          rw [hnm_nat]; exact hpure_dr2
        have hpure_dr3 : A.reallocSlots (1 * rawVecGrowCapGen 1 nameBytes.length (nameBytes.length + 1)) ≤ slotsAvail - A.allocSlots nameBytes.length := by
          rw [Nat.one_mul, hc1_eq]; omega
        have hpure_dr3' : A.reallocSlots (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + 1)) ≤ slotsAvail - A.allocSlots nameBytes.length := by
          rw [hnm_nat]; exact hpure_dr3
        have hstack_drg : 96 + Nat.max 64 A.reallocStackNeed ≤
            1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112 := by
          change 96 + max 64 A.reallocStackNeed ≤ 1088 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) - 112
          omega
        have hpure_dr :
            rb.sp - 112#64 = rb.sp - 112#64 ∧ (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ nameBytes.length ∧
            ptr0 ≠ 0#64 ∧ nameBytes.length ≤ 1 * nameBytes.length ∧
            1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat) ≤ A.maxReq ∧
            A.reallocPhys (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail - A.allocPhys nameBytes.length ∧
            A.reallocSlots (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail - A.allocSlots nameBytes.length :=
          ⟨rfl, hs0_16, rfl, rfl, by decide, by decide, by decide, by omega, hp0_ne, by omega,
            by rw [hc1_eq_bv]; change max _ _ ≤ _; omega, by rw [hc1_eq_bv]; omega, by rw [hc1_eq_bv]; omega⟩
        rw [show A.Block ptr0 nameBytes.length = A.Block ptr0 (1 * nameBytes.length) by rw [Nat.one_mul]]
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full nameBytes =
          (ptsTo ptr0 .full nameBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 nameBytes.length) (1 * nameBytes.length - nameBytes.length)) by
          rw [Nat.one_mul, Nat.sub_self, ptsToUninit_zero, AtomSep.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := saved25_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        have hhm := A.Heap_mono
          (pa' := physAvail - addrTextStep12Phys A nameBytes.length)
          (sa' := slotsAvail - addrTextStep12Slots A nameBytes.length)
          (pa := physAvail - A.allocPhys nameBytes.length - A.reallocPhys (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)) + A.freeRefund (1 * nameBytes.length))
          (sa := slotsAvail - A.allocSlots nameBytes.length - A.reallocSlots (1 * rawVecGrowCapGen 1 nameBytes.length ((BitVec.ofNat 64 nameBytes.length).toNat + (1#64 : BitVec 64).toNat)))
          (by rw [hc1_eq_bv]; omega) (by rw [hc1_eq_bv]; omega)
        simp only [Nat.one_mul] at hhm hp1_bnd hc1_req ⊢
        simp only [hnm_nat, h1_nat] at hhm hp1_bnd hc1_req hc1_8 hc1_le16 ⊢
        have href_repack :
            (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
              ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
              ptsToU64 (rb.x1 + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo addrBufPtr dqAddr nameBytes ∗
              (if dqAddr = .full then
                 ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
                 A.Block addrBufPtr addrCap
               else emp) ∗
              ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
            CliAddressRef A.Block rb.x1 dqAddr nameBytes devId := by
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
            (by rw [hrb1]; exact hsav1.step) hc1_eq hc1_req hc1_8 hc1_le16 hp1_ne hp1_bnd)
        sep_rw [hhm]; sep_rw [href_repack]
        dsimp only [ptsToU64]
        sep_perm
    · have hnm0 : nameBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0; subst hnm_nil
      simp only [List.length_nil] at hphys hslots h_join90 ⊢
      sym_steps
      have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
      simp only [h1_64]
      rw [← ptsToU64_pair_eq (rb.sp - 112#64) 0#64 1#64]
      have hdr_f := cli_do_reserve_fresh_code_gen_ok A (rb.sp - 112#64) 1#64 1 1 physAvail slotsAvail
        hpl_rt hno_ven hdr hfg hrt
      have hcap8 : rawVecGrowCapGen 1 0 1 = 8 := by decide
      have hst12_0p : addrTextStep12Phys A 0 = A.allocPhys 8 := rfl
      have hst12_0s : addrTextStep12Slots A 0 = A.allocSlots 8 := rfl
      have hst12_0_le_p : A.allocPhys 8 ≤ physAvail := by dsimp only [addrTextTotalPhys] at hphys; omega
      have hst12_0_le_s : A.allocSlots 8 ≤ slotsAvail := by dsimp only [addrTextTotalSlots] at hslots; omega
      have hpure_dr1 : 1 * rawVecGrowCapGen 1 0 1 ≤ A.maxReq := by rw [hcap8]; omega
      have hpure_dr2 : A.allocPhys (1 * rawVecGrowCapGen 1 0 1) ≤ physAvail := by rw [hcap8, Nat.one_mul]; omega
      have hpure_dr3 : A.allocSlots (1 * rawVecGrowCapGen 1 0 1) ≤ slotsAvail := by rw [hcap8, Nat.one_mul]; omega
      have hstack_drf : 96 + Nat.max 64 A.allocStackNeed ≤
          1088 + Nat.max 64 (Nat.max A.allocStackNeed (Nat.max A.reallocStackNeed A.freeStackNeed)) - 112 := by
        change 96 + max 64 A.allocStackNeed ≤ 1088 + max 64 (max A.allocStackNeed (max A.reallocStackNeed A.freeStackNeed)) - 112
        omega
      have hpure_dr :
          rb.sp - 112#64 = rb.sp - 112#64 ∧ (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
          1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat) ≤ A.maxReq ∧
          A.allocPhys (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ physAvail ∧
          A.allocSlots (1 * rawVecGrowCapGen 1 0 ((0#64 : BitVec 64).toNat + (1#64 : BitVec 64).toNat)) ≤ slotsAvail :=
        ⟨rfl, hs0_16, rfl, rfl, by decide, by decide, by decide, hpure_dr1, hpure_dr2, hpure_dr3⟩
      sym_call hdr_f
      have hsav1 := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      simp only [hcap8, Nat.one_mul] at hp1_bnd ⊢
      have hhm := A.Heap_mono
        (pa' := physAvail - addrTextStep12Phys A 0) (sa' := slotsAvail - addrTextStep12Slots A 0)
        (pa := physAvail - A.allocPhys 8) (sa := slotsAvail - A.allocSlots 8) (by omega) (by omega)
      have href_repack0 :
          (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
            ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
            ptsToU64 (rb.x1 + 16#64) dqAddr 0#64 ∗
            (if addrCap = 0 then emp
             else ptsTo addrBufPtr dqAddr [] ∗
               (if dqAddr = .full then ptsToUninit (addrBufPtr + 0#64) (addrCap - 0) ∗ A.Block addrBufPtr addrCap else emp)) ∗
            ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
          CliAddressRef A.Block rb.x1 dqAddr [] devId := by
        dsimp only [CliAddressRef, RustVecU8Own]
        refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ addrCap)
        refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
        exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (h_join90 rb1 8 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) rfl (by decide) (by decide) (by decide) hp1_ne hp1_bnd)
      sep_rw [hhm]; sep_rw [href_repack0]
      dsimp only [ptsToU64]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
      sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz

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
  let A := mkMallocngCliAlloc m hpl_rt hrt hm
  by_cases h8180 : nameBytes.length ≤ 8180
  · have hp_le : addrTextTotalPhys A nameBytes.length ≤ ADDR_TEXT_PHYS := by
      have hap : ADDR_TEXT_PHYS = 4 * IO_STEP_PHYS := rfl
      have hfc : 65536 ≤ FILE_CAP := by dsimp [FILE_CAP]; decide
      have hm1 : Nat.max 8 (2 * nameBytes.length) ≤ 16384 := by change max _ _ ≤ _; omega
      dsimp only [addrTextTotalPhys, addrTextStep12Phys, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocPhysCost_le_io_step (req := 8) (by omega)
      have hn := mallocPhysCost_le_io_step (req := nameBytes.length) (by omega)
      have hc1 := reallocPhysCost_le_io_step (req := Nat.max 8 (2 * nameBytes.length)) (by omega)
      split_ifs <;> omega
    have hs_le : addrTextTotalSlots A nameBytes.length ≤ ADDR_TEXT_SLOTS := by
      have has : ADDR_TEXT_SLOTS = 5 * IO_STEP_SLOTS := rfl
      dsimp only [addrTextTotalSlots, addrTextStep12Slots, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
      have h8 := mallocSlotsCost_le_io_step 8
      have hn := mallocSlotsCost_le_io_step nameBytes.length
      have hc1 := reallocSlotsCost_le_io_step (Nat.max 8 (2 * nameBytes.length))
      split_ifs <;> omega
    refine AbiCallOk.conseq
      (spec := unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail)
      (by dsimp only [unifiedAddressTextSpec, addressTextSpec, A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]
          change 1088 + max 64 (max m.mallocStackNeed (max (max 64 m.reallocStackNeed) m.freeStackNeed)) ≤
            1088 + max 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))
          omega)
      (fun _ => by
        dsimp only [addressTextSpec, unifiedAddressTextSpec]
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [addressTextSpec, unifiedAddressTextSpec]
        exact sepConj_mono_right _ (sepConj_mono_right _ (A.Heap_mono (by omega) (by omega))))
      (stores_address_text_code_gen_ok A (by dsimp [A, mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
        sretPtr addrPtr dqAddr nameBytes devId physAvail slotsAvail
        hpl_rt hno_ven hsym_mc hcode hdec hdr hfg hmc_ctx hrt)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [addressTextSpec]
    exact reaches_pull_pure_4 fun h => (h8180 h.2.2.2.1).elim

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
