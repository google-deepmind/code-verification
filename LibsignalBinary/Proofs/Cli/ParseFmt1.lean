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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# `libsignal_protocol::kem::Key<Public>` Serde, `stores::decimal`, & `stores::path` (`Cli.ParseFmt1`)

Proves `0-sorry` layout-independent contracts for `LibsignalBinary`:
1. `kem_public_key_deserialize_code_ok` & `kem_public_key_deserialize_atom_ok` (`63i`),
2. `kem_public_key_serialize_code_ok`, `kem_public_key_serialize_cli_atom_ok`, &
   `kem_public_key_serialize_handshake_atom_ok` (`36i` each),
3. `stores_decimal_*` (`48i`) and `stores_path_*` (`73i`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Dfrac Entails
  Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero
  ptsToUninit_add bupd_intro sepExists_intro sepConj_mono_right pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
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
  doReserveFreshSpec doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeCopyTag SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn ResultNeg2Own RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS file_cap_le_max_malloc_req
  mallocPhysCost_le_io_step reallocPhysCost_le_io_step
  mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step reaches_inspect_regs
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym kemPublicKeyLengthSpec kemPublicKeyLengthSpec_frameX16
  kemPublicKeyLengthSpec_frameX30 kemPublicKeyDecode normKyberKey pathBytes
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  PATH_PHYS PATH_SLOTS BoxSliceRegsOwn decimalSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx CliStoresCodeCtxPart1
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom cliDoReserveAtom cliFinishGrowAtom
  max_malloc_req_lt_pow63 bit63_false_of_lt_pow63 ofNat64_ne_zero
  reaches_mat_uninit reaches_pull_pure_4 ptsToU64_pair_eq
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64
  cli_do_reserve_fresh_code_ok cli_do_reserve_grow_code_ok
)
open LibsignalBinary.Generated.Cli (
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  kemPublicKeyLengthSpec_frameX16 kemPublicKeyLengthSpec_frameX30
  doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

abbrev cliKemPubDeserializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliKemPubSerializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
abbrev handshakeKemPubSerializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
abbrev pathAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom

theorem exists_eq_of_ne {p : BitVec 64} (_ : p ≠ 0#64) : ∃ q, p = q := ⟨p, rfl⟩

/-! ## 1. `<kem::Key<Public>>::deserialize` (`cliKemPubDeserializeAtom`, `63i`) -/

@[simp] theorem normKyberKey_eq_spec : normKyberKey = Cli.Spec.normKyberKey := rfl

theorem kemPublicKeyDecode_spec_normKyberKey (bs : List (BitVec 8)) :
    (match kemPublicKeyDecode bs with
     | .ok raw => some (8#8 :: raw)
     | .error _ => none) = Cli.Spec.normKyberKey bs :=
  ParseDefs.kemPublicKeyDecode_normKyberKey bs

@[expose] def kemPublicKeyDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 1568 ≤ physAvail ∧ mallocSlotsCost 1568 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2Own m.Block 16 (RustBoxSliceOwn m.Block) sretPtr .full (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568)

#derive_abi_frames kemPublicKeyDeserializeSpec

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl_rt : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl_rt hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl_rt hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl_rt hrt hm)

@[expose] def unifiedKemPublicKeyDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      A.allocPhys 1568 ≤ physAvail ∧ A.allocSlots 1568 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2Own A.Block 16 (RustBoxSliceOwn A.Block) sretPtr .full (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    A.Heap (physAvail - A.allocPhys 1568) (slotsAvail - A.allocSlots 1568)

private theorem pack_spe_copy_err (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tag : Nat) (err : SignalProtocolError) (payload40 : List (BitVec 8))
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hmatch : SpeMatchesModel (.copy tag payload40) err) (hlen : payload40.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full payload40) ⊢
    SignalProtocolErrorOwn block p .full err := by
  dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left hmatch (pure_sepConj_intro_left ⟨hp48, hcopy, hlen⟩ Entails.rfl)

private theorem spe_match_noKeyType (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 7 pl40) .noKeyTypeIdentifier := fun _ h => by cases h

private theorem spe_match_badKeyLen (n : Nat) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 33 pl40) (.badKeyLength n) := fun _ h => by cases h

private theorem spe_match_badKeyType (b : BitVec 8) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 31 pl40) (.badKeyType b) := fun _ h => by cases h

private theorem zext64_trunc8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide

private theorem byte_eq_of_zext32_eq8 {b : BitVec 8}
    (h : BitVec.zeroExtend 32 b = BitVec.truncate 32 8#64) : b = 8#8 := by
  revert b h; decide

attribute [local irreducible] ResultNeg2Own SignalProtocolErrorOwn RustBoxSliceOwn

set_option maxHeartbeats 400000 in
theorem kem_public_key_deserialize_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h1568 : 1568 ≤ A.maxReq)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cliKemPubDeserializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (unifiedKemPublicKeyDeserializeSpec A sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have v2c := hno_ven cliKemPubDeserializeAtom.id 0x2c
  have v4c := hno_ven cliKemPubDeserializeAtom.id 0x4c
  have v58 := hno_ven cliKemPubDeserializeAtom.id 0x58
  have v6c := hno_ven cliKemPubDeserializeAtom.id 0x6c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  have hheap_drop := A.Heap_mono (pa' := physAvail - A.allocPhys 1568)
    (sa' := slotsAvail - A.allocSlots 1568) (Nat.sub_le _ _) (Nat.sub_le _ _)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [unifiedKemPublicKeyDeserializeSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hlen63, hsret48, hslice_bnd, hphys, hslots⟩ => ?_
  subst hx0 hx1; sym_stack_alloc 48
  cases bs with
  | nil =>
    dsimp only [kemPublicKeyDecode, List.length_nil] at hx2 ⊢
    rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide)]
    refine reaches_mat_uninit (rb.x0 + 8#64) 40 (by sep_cancel; exact Entails.rfl)
      fun tail40 htail40 => ?_
    sym_steps; sym_branch hcbz
    · sym_steps; sym_stack_free; sep_rw [hheap_drop]; sym_ret
      have htag7 : (0x8000000000000007#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
      have hspe := pack_spe_copy_err A.Block rb.x0 7 .noKeyTypeIdentifier tail40 hsret48
        (by decide) (spe_match_noKeyType tail40) htail40
      refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
      dsimp only [ptsToU64] at hspe; rw [← htag7] at hspe
      sep_rw [hspe]; dsimp only; sep_cancel
    · exfalso; simp [hx2] at hcbz
  | cons b0 rest =>
    have hlen64 : (b0 :: rest).length < 2 ^ 64 := by omega
    have hx2_ne0 : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero (by simp) hlen64
    have hcons : ptsTo rb.x1 dqSlice (b0 :: rest) =
        (ptsTo rb.x1 dqSlice [b0] ∗ ptsTo (rb.x1 + 1#64) dqSlice rest) := by
      change ptsTo rb.x1 dqSlice ([b0] ++ rest) = _
      rw [ptsTo_append (by simp at hslice_bnd ⊢; omega)]; rfl
    rw [hcons]
    by_cases hb0 : b0 = 8#8
    · subst hb0
      by_cases h1569 : (8#8 :: rest).length = 1569
      · have hrest_len : rest.length = 1568 := by simp at h1569; omega
        have hdec : kemPublicKeyDecode (8#8 :: rest) = .ok rest := by
          simp [kemPublicKeyDecode, hrest_len]
        rw [hdec]
        rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := rb.x0 + 8#64) (m := 16) (n := 24) (by decide)]
        simp only [BitVec.add_assoc]
        refine reaches_mat_uninit (rb.x0 + 24#64) 24 (by sep_cancel; exact Entails.rfl)
          fun pad24 hpad24 => ?_
        sym_steps; sym_branch hcbz
        · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
        · sym_steps; sym_call hklen
          sym_open_inv as ⟨hkret⟩
          rw [hkret, hx2, h1569]; sym_steps; sym_call hshim; sym_steps
          have hpure_a :
              1 ≤ (1568#64 : BitVec 64).toNat ∧
              (1568#64 : BitVec 64).toNat ≤ A.maxReq ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧
              (1#64 : BitVec 64).toNat ≤ (1568#64 : BitVec 64).toNat ∧
              A.allocPhys (1568#64 : BitVec 64).toNat ≤ physAvail ∧
              A.allocSlots (1568#64 : BitVec 64).toNat ≤ slotsAvail :=
            ⟨by decide, h1568, by decide, by decide, hphys, hslots⟩
          sym_call halloc
          sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
          obtain ⟨outPtr, hout_eq⟩ := exists_eq_of_ne hout_ne
          rw [hout_eq] at hout_ne hout_bnd ⊢
          have h1568n : (1568#64 : BitVec 64).toNat = 1568 := rfl
          sym_branch hoom
          · exfalso; simp [hout_ne] at hoom
          · sym_steps
            have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
                (memcpyUninitSpec dqSlice rest) :=
              AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSlice rest hsym_mc)
            have hmc_pure :
                rest.length = (1568#64 : BitVec 64).toNat ∧
                outPtr.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
                (rb.x1 + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
              rw [h1568n]; refine ⟨hrest_len, by omega, ?_⟩
              simp [hrest_len] at hslice_bnd; bv_omega
            rw [show ptsToUninit outPtr 1568 = ptsToUninit outPtr (1568#64 : BitVec 64).toNat from rfl]
            sym_call hmc; sym_steps; sym_stack_free
            have hstp8 :
                ptsTo (rb.x0 + 8#64) .full (leBytes64 outPtr ++ leBytes64 1568#64) =
                  (ptsToU64 (rb.x0 + 8#64) .full outPtr ∗
                    ptsToU64 (rb.x0 + 16#64) .full 1568#64) := by
              rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; simp only [BitVec.add_assoc]; rfl
            sep_rw [Entails.of_eq hstp8]; sep_rw [Entails.of_eq hcons.symm]; sym_ret
            refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own; sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ pad24)
            unfold RustBoxSliceOwn; dsimp only [ptsToU64]
            simp only [hrest_len, show ¬(1568 = 0) by decide, ↓reduceIte, BitVec.add_assoc]
            refine pure_sepConj_intro_left ⟨hsret48, by decide, hpad24⟩ ?_
            sep_cancel; refine Entails.trans ?_ (sepExists_intro _ outPtr)
            refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hout_ne, by omega⟩ ?_
            sep_cancel
      · have hrest_ne : rest.length ≠ 1568 := by simp at h1569; omega
        have hdec : kemPublicKeyDecode (8#8 :: rest) =
            .error (.badKeyLength (8#8 :: rest).length) := by
          simp [kemPublicKeyDecode, hrest_ne]
        rw [hdec]
        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide)]
        refine reaches_mat_uninit (rb.x0 + 16#64) 32 (by sep_cancel; exact Entails.rfl)
          fun tail32 htail32 => ?_
        sym_steps; sym_branch hcbz
        · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
        · sym_steps; sym_call hklen
          sym_open_inv as ⟨hkret⟩
          rw [hkret]; sym_steps; sym_branch hne_len
          · sym_steps; sym_stack_free
            have hstp0 :
                ptsTo rb.x0 .full (leBytes64 0x8000000000000021#64 ++ leBytes64 rb.x2) =
                  (ptsToU64 rb.x0 .full (speTagBaseWord + 33#64) ∗
                    ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2)) := by
              rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
            sep_rw [Entails.of_eq hstp0]
            have hjoin40 :
                (ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2) ∗
                  ptsTo (rb.x0 + 16#64) .full tail32) =
                  ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2 ++ tail32) := by
              rw [ptsTo_append (by simp [leBytes64, htail32])]
              simp only [show (leBytes64 rb.x2).length = 8 from rfl, BitVec.add_assoc]; rfl
            sep_rw [Entails.of_eq hjoin40]; sep_rw [Entails.of_eq hcons.symm]; sep_rw [hheap_drop]; sym_ret
            have hspe := pack_spe_copy_err A.Block rb.x0 33
              (.badKeyLength (8#8 :: rest).length) (leBytes64 rb.x2 ++ tail32) hsret48
              (by decide) (spe_match_badKeyLen (8#8 :: rest).length _)
              (by simp [leBytes64, htail32])
            refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
            sep_rw [hspe]; dsimp only; sep_cancel
          · exfalso
            rw [hx2] at hne_len; simp only [bne_eq_false_iff_eq] at hne_len
            have ht := congrArg BitVec.toNat hne_len
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht; exact h1569 ht
    · have hdec : kemPublicKeyDecode (b0 :: rest) = .error (.badKeyType b0) := by
        simp [kemPublicKeyDecode, hb0]
      rw [hdec]
      rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := rb.x0 + 8#64) (m := 1) (n := 39) (by decide)]
      simp only [BitVec.add_assoc]
      refine reaches_mat_uninit (rb.x0 + 9#64) 39 (by sep_cancel; exact Entails.rfl)
        fun tail39 htail39 => ?_
      sym_steps; sym_branch hcbz
      · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
      · sym_steps; sym_branch hneb8
        · sym_steps; sym_stack_free
          rw [zext64_trunc8 b0]
          have hjoin40 :
              (ptsTo (rb.x0 + 8#64) .full [b0] ∗ ptsTo (rb.x0 + 9#64) .full tail39) =
                ptsTo (rb.x0 + 8#64) .full (b0 :: tail39) := by
            change _ = ptsTo (rb.x0 + 8#64) .full ([b0] ++ tail39)
            rw [ptsTo_append (by simp [htail39])]
            simp only [List.length_singleton, BitVec.add_assoc]; rfl
          sep_rw [Entails.of_eq hjoin40]; sep_rw [Entails.of_eq hcons.symm]; sep_rw [hheap_drop]; sym_ret
          have htag31 : (0x800000000000001f#64 : BitVec 64) = speTagBaseWord + 31#64 := by decide
          have hspe := pack_spe_copy_err A.Block rb.x0 31 (.badKeyType b0) (b0 :: tail39)
            hsret48 (by decide) (spe_match_badKeyType b0 _) (by simp [htail39])
          refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
          dsimp only [ptsToU64] at hspe; rw [← htag31] at hspe
          sep_rw [hspe]; dsimp only; sep_cancel
        · exfalso
          simp only [bne_eq_false_iff_eq] at hneb8
          exact hb0 (byte_eq_of_zext32_eq8 hneb8)


theorem kem_public_key_deserialize_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cliKemPubDeserializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_code_gen_ok (mkMallocngCliAlloc m hpl_rt hrt hm)
    (by dsimp [mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt hklen
theorem kem_public_key_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_code_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    hext.runtimeCtx hext.mallocCtx hext.kem_pub_key_len_ok

/-! ## 2. `<kem::Key<Public>>::serialize` (`cli` & `handshake`, `36i` each) -/

@[expose] def kemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost outLen ≤ physAvail ∧ mallocSlotsCost outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    m.Heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

#derive_abi_frames kemPublicKeySerializeSpec

@[expose] def unifiedKemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (rawPtr : BitVec 64) (dq : Dfrac)
    (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ A.maxReq ∧
      A.allocPhys outLen ≤ physAvail ∧ A.allocSlots outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ A.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn A.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    A.Heap (physAvail - A.allocPhys outLen) (slotsAvail - A.allocSlots outLen)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem kem_public_key_serialize_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (A : CliAllocIface onExit pl ctx)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hatom : atom = cliKemPubSerializeAtom ∨ atom = handshakeKemPubSerializeAtom)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  have v34 := hno_ven atom.id 0x34
  have v44 := hno_ven atom.id 0x44
  have v68 := hno_ven atom.id 0x68
  rcases hatom with rfl | rfl <;>
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [unifiedKemPublicKeySerializeSpec]
    refine reaches_pull_pure_4 fun ⟨hx0, hx1, hraw_bnd, hout_max, hphys, hslots⟩ => ?_
    subst hx0
    have hout63 : 1 + rawBs.length < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_trans hout_max A.maxReq_le) max_malloc_req_lt_pow63
    have hraw64 : rawBs.length < 2 ^ 64 := by omega
    have hout64 : 1 + rawBs.length < 2 ^ 64 := by omega
    have hx19_eq : rb.x1 + 1#64 = BitVec.ofNat 64 (1 + rawBs.length) := by
      rw [hx1]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]
      change (rawBs.length + 1) % 2 ^ 64 = (1 + rawBs.length) % 2 ^ 64; rw [Nat.add_comm]
    have hout_nat : (BitVec.ofNat 64 (1 + rawBs.length)).toNat = 1 + rawBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64]
    sym_stack_alloc 48; sym_steps; sym_branch hovf
    · exfalso
      rw [hx1] at hovf
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64, decide_eq_true_eq] at hovf
      have : (2 ^ 64 : Nat) = 18446744073709551616 := rfl; omega
    · rw [hx19_eq]; sym_branch htbz
      · sym_steps; sym_call hshim; sym_steps
        have hpure_a :
            1 ≤ (BitVec.ofNat 64 (1 + rawBs.length)).toNat ∧
            (BitVec.ofNat 64 (1 + rawBs.length)).toNat ≤ A.maxReq ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧
            (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (1 + rawBs.length)).toNat ∧
            A.allocPhys (BitVec.ofNat 64 (1 + rawBs.length)).toNat ≤ physAvail ∧
            A.allocSlots (BitVec.ofNat 64 (1 + rawBs.length)).toNat ≤ slotsAvail := by
          rw [hout_nat]; exact ⟨by omega, hout_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        sym_call halloc
        sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
        obtain ⟨outPtr, hout_eq⟩ := exists_eq_of_ne hout_ne
        rw [hout_eq] at hout_ne hout_bnd ⊢
        rw [hout_nat] at hout_bnd ⊢
        sym_branch hoom
        · exfalso; simp [hout_ne] at hoom
        · rw [ptsToUninit_add (addr := outPtr) (m := 1) (n := rawBs.length) (by omega)]
          sym_steps
          have h8b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl
          rw [h8b]
          by_cases hz : rawBs.length = 0
          · have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz; subst hnil
            simp only [List.length_nil, ptsToUninit_zero, Nat.add_zero] at hx1 hout_bnd ⊢
            sym_branch hcbz
            · sym_steps; sym_stack_free; sym_ret
              refine Entails.trans ?_ (bupd_intro _); sep_cancel
              dsimp only [BoxSliceRegsOwn]
              simp only [List.length_singleton, show ¬(1 = 0) by decide, ↓reduceIte]
              exact pure_sepConj_intro_left ⟨by decide, hout_ne, hout_bnd, trivial⟩ (by sep_cancel)
            · exfalso; simp [hx1] at hcbz
          · have hne0 : BitVec.ofNat 64 rawBs.length ≠ 0#64 := ofNat64_ne_zero hz hraw64
            have hraw_nat : (BitVec.ofNat 64 rawBs.length).toNat = rawBs.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]
            sym_branch hcbz
            · exfalso; rw [hx1] at hcbz; simp [hne0] at hcbz
            · sym_steps; rw [hx1]
              have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq rawBs) :=
                AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq rawBs hsym_mc)
              have hmc_pure :
                  rawBs.length = (BitVec.ofNat 64 rawBs.length).toNat ∧
                  (outPtr + 1#64).toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 ∧
                  rb.x0.toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
                rw [hraw_nat]; refine ⟨rfl, by bv_omega, hraw_bnd⟩
              rw [show ptsToUninit (outPtr + 1#64) rawBs.length =
                ptsToUninit (outPtr + 1#64) (BitVec.ofNat 64 rawBs.length).toNat by rw [hraw_nat]]
              sym_call hmc; sym_steps; sym_stack_free
              have hjoin :
                  (ptsTo outPtr .full [8#8] ∗ ptsTo (outPtr + 1#64) .full rawBs) =
                    ptsTo outPtr .full (8#8 :: rawBs) := by
                change _ = ptsTo outPtr .full ([8#8] ++ rawBs)
                rw [ptsTo_append (by simp; omega)]; rfl
              sep_rw [Entails.of_eq hjoin]; sym_ret
              refine Entails.trans ?_ (bupd_intro _); sep_cancel
              dsimp only [BoxSliceRegsOwn]
              have hlen_eq : (8#8 :: rawBs).length = 1 + rawBs.length := by simp [Nat.add_comm]
              rw [hlen_eq]
              split
              · omega
              · exact pure_sepConj_intro_left ⟨hout63, hout_ne, hout_bnd, rfl⟩ (by sep_cancel)
      · exfalso; rw [bit63_false_of_lt_pow63 hout63] at htbz; simp at htbz


theorem kem_public_key_serialize_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : MallocngIface onExit pl)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hatom : atom = cliKemPubSerializeAtom ∨ atom = handshakeKemPubSerializeAtom)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_gen_ok atom (mkMallocngCliAlloc m hpl_rt hrt hm)
    rawPtr dq rawBs physAvail slotsAvail hatom hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt
theorem kem_public_key_serialize_cli_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok cliKemPubSerializeAtom m rawPtr dq rawBs physAvail slotsAvail
    (.inl rfl) hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem kem_public_key_serialize_handshake_code_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok handshakeKemPubSerializeAtom m rawPtr dq rawBs
    physAvail slotsAvail (.inr rfl) hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt hm

theorem kem_public_key_serialize_handshake_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok handshakeKemPubSerializeAtom m rawPtr dq rawBs physAvail slotsAvail
    (.inr rfl) hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

/-! ## 3. Re-exported `stores::decimal` Contracts (`Cli.ParseFmt2`) -/

theorem stores_decimal_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_code_ok m sretPtr id physAvail slotsAvail
    hpl_rt hno_ven hcode hdr hfg hrt hm

theorem stores_decimal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem stores_decimal_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_stores_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm


end LibsignalBinary.Proofs.Cli.ParseFmt1
