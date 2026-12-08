/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.ParseFmt1
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtPath
import LibsignalBinary.Proofs.Cli.ParseFmtAddrText
import LibsignalBinary.Proofs.Cli.IoDefs

/-!
# Pooled `DeserHeap0` Formatting, Concat, `do_reserve`, & KEM Key Leaf Contracts (`Cli.KeygenPoolIo`)

Lifts `stores::{decimal,path,address_text}`, 2-slice `slice::concat`,
`RawVecInner::do_reserve_and_handle` (`cliDoReserveAtom`), and `kem::Key<Public>::{deserialize,serialize}`
onto full-range `.gib2` `DeserHeap0` (`C02`), and provides the `0-sorry` assembly helper
`keygen_pool_contracts_of_parts`. All non-concat leaf contracts instantiate the unified
`CliAllocIface` theorems in `ParseAlloc`, `ParseFmt1`, `ParseFmt2`, `ParseFmtPath`, and
`ParseFmtAddrText` at `cliAllocOfDeserHeap0`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPoolIo

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName AbiCallOk CodeAtomLoaded
  ptsTo ptsToU64 ptsToUninit ptsToUninit_zero ptsToUninit_add
  bupd_intro sepExists_intro sepExists_elim sepExists_mono sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecMinNonZeroCap rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Cli.IoBase (writeFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileOkSpec)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx
  kemPublicKeyLengthSym kemPublicKeyLengthSpec
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliFinishGrowAtom cliDoReserveAtom growOneDirEntryAtom strToOwnedAtom
  unifiedDoReserveFreshSpec unifiedDoReserveGrowSpec
  cli_do_reserve_fresh_code_gen_ok cli_do_reserve_grow_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliExactByteVecOwn_to_vec
  ofNat64_ne_zero ofNat64_add ofNat64_sub
  ldp_pair_fst ldp_pair_snd reaches_pull_pure_4
  name_alloc_ptr pack_exact_sret ptsTo_opt_merge bit63_false_of_lt_pow63
)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (
  unifiedKemPublicKeyDeserializeSpec unifiedKemPublicKeySerializeSpec
  kem_public_key_deserialize_code_gen_ok kem_public_key_serialize_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decPhysGen decSlotsGen unifiedDecimalSpec stores_decimal_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  pathStep12Phys pathStep12Slots pathStep3Phys pathStep3Slots pathTotalPhys pathTotalSlots
  unifiedStoresPathSpec stores_path_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.ParseFmtAddrText (
  addrTextStep12Phys addrTextStep12Slots addrTextTotalPhys addrTextTotalSlots
  unifiedAddressTextSpec stores_address_text_code_gen_ok
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400 addressTextPoolPhys addressTextPoolSlots6400
  cliDirPutStringAtom cliDirPutStrAtom cliDecimalAtom cliPathAtom cliAddressTextAtom
  cliKemPubDeserializeAtom cliKemPubSerializeAtom
  growOneDirEntryFreshDeserSpec growOneDirEntryGrowDeserSpec strToOwnedDeserSpec
  dirPutStringDeserSpec dirPutStrDeserSpec decimalDeserSpec pathDeserSpec
  addressTextDeserSpec sliceConcat2DeserSpec
  cliDoReserveFreshU8DeserSpec cliDoReserveGrowU8DeserSpec
  kemPublicKeyDeserializeDeserSpec kemPublicKeySerializeDeserSpec
  KeygenPoolContracts rust_dealloc_deserHeap0_sym_ok cliAllocOfDeserHeap0
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem decimalBytes_parse_eq_ext (n : Nat) :
    LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes n =
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    unfold LibsignalBinary.Proofs.Cli.ParseDefs.decimalBytes
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes
    split_ifs with h
    · rfl
    · rw [ih (m / 10) (by omega)]

private theorem rawVecGrowCapGen_u8_fresh (req : Nat) :
    rawVecGrowCapGen 1 0 req = Nat.max 8 req := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

private theorem rawVecGrowCapGen_u8_grow (oldCap req : Nat) :
    rawVecGrowCapGen 1 oldCap req = Nat.max 8 (Nat.max (2 * oldCap) req) := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap; simp only [Nat.max_def, ↓reduceIte]
  split_ifs <;> omega

/-- Pooled `stores::decimal` contract on `DeserHeap0`. -/
theorem decimal_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
      (decimalDeserSpec γ pl sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplS; have _ := hctxS
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  have hp_le : decPhysGen A id.toNat ≤ DECIMAL_POOL_PHYS := by
    dsimp only [decPhysGen, DECIMAL_POOL_PHYS, A, cliAllocOfDeserHeap0]
    split_ifs <;> decide
  have hs_le : decSlotsGen A id.toNat ≤ DECIMAL_POOL_SLOTS6400 := by
    dsimp only [decSlotsGen, DECIMAL_POOL_SLOTS6400, A, cliAllocOfDeserHeap0]
    split_ifs <;> decide
  refine AbiCallOk.conseq
    (spec := unifiedDecimalSpec A sretPtr id remPhys remSlots6400)
    (by dsimp only [unifiedDecimalSpec, decimalDeserSpec, A, cliAllocOfDeserHeap0]; decide)
    (fun _ => by
      dsimp only [decimalDeserSpec, unifiedDecimalSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [decimalDeserSpec, unifiedDecimalSpec]
      rw [decimalBytes_parse_eq_ext]
      exact sepConj_mono_right _ (A.Heap_mono (Nat.sub_le_sub_left hp_le remPhys) (Nat.sub_le_sub_left hs_le remSlots6400)))
    (stores_decimal_code_gen_ok A (by dsimp [A, cliAllocOfDeserHeap0]; decide)
      sretPtr id remPhys remSlots6400 hplP.runtime hplP.no_veneers
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt)

/-- Pooled `stores::path` contract on `DeserHeap0`. -/
theorem path_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPathAtom.id) ctx
      (pathDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplS; have _ := hctxS
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  have hp_le : pathTotalPhys A dirBytes.length nameBytes.length ≤
      pathPoolPhys dirBytes.length nameBytes.length := by
    dsimp only [pathTotalPhys, pathStep12Phys, pathStep3Phys, pathPoolPhys, A, cliAllocOfDeserHeap0]
    split_ifs with hz _ _
    · rw [hz]; change poolAllocPhys 8 + 0 ≤ poolAllocPhys 0 + poolAllocPhys 8 + 0; omega
    · rw [hz]; change poolAllocPhys 8 + _ ≤ poolAllocPhys 0 + poolAllocPhys 8 + _; omega
    · omega
    · omega
  have hs_le : pathTotalSlots A dirBytes.length nameBytes.length ≤
      pathPoolSlots6400 dirBytes.length nameBytes.length := by
    dsimp only [pathTotalSlots, pathStep12Slots, pathStep3Slots, pathPoolSlots6400, A, cliAllocOfDeserHeap0]
    split_ifs with hz _ _
    · rw [hz]; change poolAllocSlots6400 8 + 0 ≤ poolAllocSlots6400 0 + poolAllocSlots6400 8 + 0; omega
    · rw [hz]; change poolAllocSlots6400 8 + _ ≤ poolAllocSlots6400 0 + poolAllocSlots6400 8 + _; omega
    · omega
    · omega
  refine AbiCallOk.conseq
    (spec := unifiedStoresPathSpec A sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
      remPhys remSlots6400)
    (by dsimp only [unifiedStoresPathSpec, pathDeserSpec, A, cliAllocOfDeserHeap0]; decide)
    (fun _ => by
      dsimp only [pathDeserSpec, unifiedStoresPathSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [pathDeserSpec, unifiedStoresPathSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (A.Heap_mono (Nat.sub_le_sub_left hp_le remPhys) (Nat.sub_le_sub_left hs_le remSlots6400)))))
    (stores_path_code_gen_ok A (by dsimp [A, cliAllocOfDeserHeap0]; decide)
      sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes remPhys remSlots6400
      hplP.runtime hplP.no_veneers hplP.sym_memcpy
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt)

/-- Pooled `stores::address_text` contract on `DeserHeap0`. -/
theorem address_text_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliAddressTextAtom.id) ctx
      (addressTextDeserSpec γ pl sretPtr addrPtr dqAddr nameBytes devId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplS; have _ := hctxS
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  have hp8_le : poolAllocPhys 8 ≤ DECIMAL_POOL_PHYS := by decide
  have hs8_le : poolAllocSlots6400 8 ≤ DECIMAL_POOL_SLOTS6400 := by decide
  have hp_le : addrTextTotalPhys A nameBytes.length ≤ addressTextPoolPhys nameBytes.length := by
    dsimp only [addrTextTotalPhys, addrTextStep12Phys, addressTextPoolPhys, A, cliAllocOfDeserHeap0]
    split_ifs with hz
    · rw [hz]; change poolAllocPhys 8 + poolAllocPhys 8 ≤ DECIMAL_POOL_PHYS + poolAllocPhys 0 + poolAllocPhys 8; omega
    · omega
  have hs_le : addrTextTotalSlots A nameBytes.length ≤ addressTextPoolSlots6400 nameBytes.length := by
    dsimp only [addrTextTotalSlots, addrTextStep12Slots, addressTextPoolSlots6400, A, cliAllocOfDeserHeap0]
    split_ifs with hz
    · rw [hz]; change poolAllocSlots6400 8 + poolAllocSlots6400 8 ≤ DECIMAL_POOL_SLOTS6400 + poolAllocSlots6400 0 + poolAllocSlots6400 8; omega
    · omega
  refine AbiCallOk.conseq
    (spec := unifiedAddressTextSpec A sretPtr addrPtr dqAddr nameBytes devId remPhys remSlots6400)
    (by dsimp only [unifiedAddressTextSpec, addressTextDeserSpec, A, cliAllocOfDeserHeap0]; decide)
    (fun _ => by
      dsimp only [addressTextDeserSpec, unifiedAddressTextSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [addressTextDeserSpec, unifiedAddressTextSpec,
        LibsignalBinary.Proofs.Cli.ParseDefs.addressTextBytes,
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes]
      rw [decimalBytes_parse_eq_ext]
      exact sepConj_mono_right _ (sepConj_mono_right _
        (A.Heap_mono (Nat.sub_le_sub_left hp_le remPhys) (Nat.sub_le_sub_left hs_le remSlots6400))))
    (stores_address_text_code_gen_ok A (by dsimp [A, cliAllocOfDeserHeap0]; decide)
      sretPtr addrPtr dqAddr nameBytes devId remPhys remSlots6400
      hplP.runtime hplP.no_veneers hplP.sym_memcpy
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
      (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt)

set_option maxHeartbeats 400000 in
private theorem slice_concat2_deser_nil_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 [] b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hplP.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hplP.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc1 := hplP.no_veneers cliSliceConcatAtom.id 0xe0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor b1.length remPhys remSlots6400
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplP.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [sliceConcat2DeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, _hp0_bnd, hp1_bnd, htot_1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at htot_1g hphys hslots ⊢
  have htot63 : b1.length < 2 ^ 63 := by omega
  have htot64 : b1.length < 2 ^ 64 := by omega
  have hmov1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  sym_stack_alloc 96
  by_cases hz1 : b1.length = 0
  · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1; subst hb1
    sym_steps; rw [hx2]; sym_steps; sym_stack_free
    simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; rw [hmov1]
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0) (bufPtr := 1#64) (bs := [])
        hsret24 (by decide) (by decide) (by decide))
      cliExactByteVecOwn_to_vec
    simp only [List.length_nil, ↓reduceIte] at hpack
    refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
  · sym_steps; sym_branch hbr_ovf
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64, decide_eq_true_eq] at hbr_ovf; omega
    · sym_steps; rw [hx2]; sym_steps
      sym_branch hbr_tbz
      · sym_steps; have hne1 : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 htot64
        sym_branch hbr_z
        · exfalso; simp at hbr_z; exact hne1 hbr_z
        · sym_call hshim; sym_steps
          have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc :
              (BitVec.ofNat 64 b1.length).toNat = b1.length ∧
              1 ≤ b1.length ∧ b1.length ≤ 2 ^ 30 ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ b1.length ∧
              poolAllocPhys b1.length ≤ remPhys ∧ poolAllocSlots6400 b1.length ≤ remSlots6400 :=
            ⟨hb1_nat, by omega, htot_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢
          sym_steps; sym_branch hbr_oom
          · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.zero_mod, decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps; sym_branch hbr_z1
              · exfalso; simp at hbr_z1
              · sym_steps
                have hmc1_pure : b1.length = (BitVec.ofNat 64 b1.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 ∧
                    p1.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 :=
                  ⟨hb1_nat.symm, by rw [hb1_nat]; exact hnew_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
                rw [show ptsToUninit buf b1.length =
                  ptsToUninit buf (BitVec.ofNat 64 b1.length).toNat by rw [hb1_nat]]
                have hmc1 := hmemcpy dq1 b1
                sym_call hmc1; sym_steps; sym_stack_free
                simp only [ldp_pair_fst, ldp_pair_snd]
                sym_ret
                have hpack := Entails.trans
                  (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                    (bufPtr := buf) (bs := b1) hsret24 htot63 hnew_ne hnew_bnd)
                  cliExactByteVecOwn_to_vec
                simp only [hz1, ↓reduceIte] at hpack
                refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat2_deser_ne_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (hz0 : b0.length ≠ 0) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hplP.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hplP.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc0 := hplP.no_veneers cliSliceConcatAtom.id 0xa8
  have hven_mc1 := hplP.no_veneers cliSliceConcatAtom.id 0xe0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
    remPhys remSlots6400
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplP.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [sliceConcat2DeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, hp0_bnd, hp1_bnd, htot_1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have htot0 : b0.length + b1.length ≠ 0 := by omega
  have htot63 : b0.length + b1.length < 2 ^ 63 := by omega
  have htot64 : b0.length + b1.length < 2 ^ 64 := by omega
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 b1.length + BitVec.ofNat 64 b0.length =
        BitVec.ofNat 64 (b0.length + b1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_tbz
    · sym_steps; have htot_ne : BitVec.ofNat 64 (b0.length + b1.length) ≠ 0#64 :=
        ofNat64_ne_zero htot0 htot64
      sym_branch hbr_z
      · exfalso; simp at hbr_z; exact htot_ne hbr_z
      · sym_call hshim; sym_steps
        have htot_toNat : (BitVec.ofNat 64 (b0.length + b1.length)).toNat = b0.length + b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
        have hpure_alloc :
            (BitVec.ofNat 64 (b0.length + b1.length)).toNat = b0.length + b1.length ∧
            1 ≤ b0.length + b1.length ∧ b0.length + b1.length ≤ 2 ^ 30 ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ b0.length + b1.length ∧
            poolAllocPhys (b0.length + b1.length) ≤ remPhys ∧
            poolAllocSlots6400 (b0.length + b1.length) ≤ remSlots6400 :=
          ⟨htot_toNat, by omega, htot_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
        rw [hbuf] at hnew_ne hnew_bnd ⊢
        sym_steps; sym_branch hbr_oom
        · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
        · sym_steps; sym_branch hbr_hi0
          · exfalso
            simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
              Nat.mod_eq_of_lt (by omega : b0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
          · sym_steps
            rw [ptsToUninit_add (addr := buf) (m := b0.length) (n := b1.length) (by omega)]
            have hne0 : BitVec.ofNat 64 b0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
            sym_branch hbr_z0
            · exfalso; simp at hbr_z0; exact hne0 hbr_z0
            · sym_steps
              have hb0_nat : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmc0_pure : b0.length = (BitVec.ofNat 64 b0.length).toNat ∧
                  buf.toNat + (BitVec.ofNat 64 b0.length).toNat ≤ 2 ^ 64 ∧
                  p0.toNat + (BitVec.ofNat 64 b0.length).toNat ≤ 2 ^ 64 :=
                ⟨hb0_nat.symm, by rw [hb0_nat]; omega, by rw [hb0_nat]; exact hp0_bnd⟩
              rw [show ptsToUninit buf b0.length =
                ptsToUninit buf (BitVec.ofNat 64 b0.length).toNat by rw [hb0_nat]]
              have hmc0 := hmemcpy dq0 b0
              sym_call hmc0; sym_steps
              have hsub1 : BitVec.ofNat 64 (b0.length + b1.length) - BitVec.ofNat 64 b0.length =
                  BitVec.ofNat 64 b1.length := by
                rw [ofNat64_sub (by omega) htot64, Nat.add_sub_cancel_left]
              rw [hsub1]; sym_branch hbr_hi1
              · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi1; omega
              · by_cases hz1 : b1.length = 0
                · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1; subst hb1
                  simp only [List.length_nil, Nat.add_zero, ptsToUninit_zero,
                    List.append_nil] at htot63 hnew_bnd ⊢
                  sym_steps; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]
                  sym_ret
                  have hpack := Entails.trans
                    (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                      (bufPtr := buf) (bs := b0) hsret24 htot63 hnew_ne hnew_bnd)
                    cliExactByteVecOwn_to_vec
                  simp only [hz0, ↓reduceIte] at hpack
                  refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
                · have hne1 : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                  sym_branch hbr_z1
                  · exfalso; simp at hbr_z1; exact hne1 hbr_z1
                  · sym_steps
                    have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hdst1_bnd : (buf + BitVec.ofNat 64 b0.length).toNat + b1.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, hb0_nat, Nat.mod_eq_of_lt (by omega)]; omega
                    have hmc1_pure : b1.length = (BitVec.ofNat 64 b1.length).toNat ∧
                        (buf + BitVec.ofNat 64 b0.length).toNat +
                          (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 ∧
                        p1.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 :=
                      ⟨hb1_nat.symm, by rw [hb1_nat]; exact hdst1_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
                    rw [show ptsToUninit (buf + BitVec.ofNat 64 b0.length) b1.length =
                      ptsToUninit (buf + BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length).toNat
                      by rw [hb1_nat]]
                    have hmc1 := hmemcpy dq1 b1
                    sym_call hmc1; sym_steps; rw [ofNat64_add htot64]
                    sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                    have hmerge := ptsTo_opt_merge (a := b0) (b := b1) (buf := buf) (by omega)
                    have hlen_app : (b0 ++ b1).length = b0.length + b1.length := List.length_append
                    have hpack := Entails.trans
                      (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                        (bufPtr := buf) (bs := b0 ++ b1) hsret24
                        (by rw [hlen_app]; exact htot63) hnew_ne (by rw [hlen_app]; exact hnew_bnd))
                      cliExactByteVecOwn_to_vec
                    simp only [hlen_app, htot0, ↓reduceIte] at hpack
                    refine Entails.trans ?_ (bupd_intro _)
                    sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
    · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

/-- Pooled 2-slice `slice::concat` contract on `DeserHeap0`. -/
theorem slice_concat2_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  by_cases hz0 : b0.length = 0
  · rw [List.eq_nil_of_length_eq_zero hz0]
    exact slice_concat2_deser_nil_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm sretPtr slicesPtr p0 p1 dqS dq0 dq1 b1
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  · exact slice_concat2_deser_ne_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hz0

/-- Pooled `cliDoReserveAtom` fresh (`cap = 0`, `u8`) contract on `DeserHeap0`. -/
theorem cli_do_reserve_fresh_u8_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveFreshU8DeserSpec γ pl selfPtr oldPtr
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [cliDoReserveFreshU8DeserSpec]
  refine reaches_pull_pure_4 fun ⟨h0, h1, h2, h3, h4, hself16, hpos, hmax, hp, hs⟩ => ?_
  have hlen_lt : len < 2 ^ 64 := by change max 8 (len + add) ≤ 2 ^ 30 at hmax; omega
  have hadd_lt : add < 2 ^ 64 := by change max 8 (len + add) ≤ 2 ^ 30 at hmax; omega
  have hrb1 : rb.x1.toNat = len := by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  have hrb2 : rb.x2.toNat = add := by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd_lt]
  have hcap_eq : rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) = Nat.max 8 (len + add) := by
    rw [hrb1, hrb2, rawVecGrowCapGen_u8_fresh]
  have hcall := cli_do_reserve_fresh_code_gen_ok A selfPtr oldPtr 1 1 remPhys remSlots6400
    hplP.runtime hplP.no_veneers
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt
  have hspec := hcall rb (128 + 4880) hsp (by dsimp [unifiedDoReserveFreshSpec, A, cliAllocOfDeserHeap0]; decide)
  dsimp only [unifiedDoReserveFreshSpec, A, cliAllocOfDeserHeap0] at hspec
  simp only [hcap_eq, Nat.one_mul] at hspec
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ hspec)
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨h0, hself16, h3, h4, by decide, by decide, by decide, hmax, hp, hs⟩ Entails.rfl
  · intro _; exact AtomSep.sepConj_mono_right _ (sepExists_mono fun _ => Entails.rfl)

/-- Pooled `cliDoReserveAtom` grow (`oldCap ≥ 1`, `u8`) contract on `DeserHeap0`. -/
theorem cli_do_reserve_grow_u8_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [cliDoReserveGrowU8DeserSpec]
  refine reaches_pull_pure_4 fun ⟨h0, h1, h2, h3, h4, hself16, hold1, holdNe, hbsOld, hlt, hmax, hp, hs⟩ => ?_
  have hlen_lt : len < 2 ^ 64 := by change max 8 (max (2 * oldCap) (len + add)) ≤ 2 ^ 30 at hmax; omega
  have hadd_lt : add < 2 ^ 64 := by change max 8 (max (2 * oldCap) (len + add)) ≤ 2 ^ 30 at hmax; omega
  have hrb1 : rb.x1.toNat = len := by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  have hrb2 : rb.x2.toNat = add := by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd_lt]
  have hcap_eq : rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = Nat.max 8 (Nat.max (2 * oldCap) (len + add)) := by
    rw [hrb1, hrb2, rawVecGrowCapGen_u8_grow]
  have hcall := cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr 1 1 oldCap bs remPhys remSlots6400
    hplP.no_veneers
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
  have hspec := hcall rb (128 + 4960) hsp (by dsimp [unifiedDoReserveGrowSpec, A, cliAllocOfDeserHeap0]; decide)
  dsimp only [unifiedDoReserveGrowSpec, A, cliAllocOfDeserHeap0] at hspec
  simp only [hcap_eq, Nat.one_mul, Nat.add_zero] at hspec
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ hspec)
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨h0, hself16, h3, h4, by decide, by decide, by decide, hold1, holdNe, hbsOld, hmax, hp, hs⟩ Entails.rfl
  · intro _; exact AtomSep.sepConj_mono_right _ (sepExists_mono fun _ => Entails.rfl)

/-- Pooled `<kem::Key<Public>>::deserialize` contract on `DeserHeap0`. -/
theorem kem_pub_deserialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeDeserSpec γ pl sretPtr slicePtr dqSlice bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  exact kem_public_key_deserialize_code_gen_ok A (by dsimp [A, cliAllocOfDeserHeap0]; decide)
    sretPtr slicePtr dqSlice bs remPhys remSlots6400 hplP.runtime hplP.no_veneers hplP.sym_memcpy
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt hklen

/-- Pooled `<kem::Key<Public>>::serialize` contract on `DeserHeap0`. -/
theorem kem_pub_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeDeserSpec γ pl rawPtr dq rawBs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let A := cliAllocOfDeserHeap0 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor
  exact kem_public_key_serialize_code_gen_ok cliKemPubSerializeAtom A
    rawPtr dq rawBs remPhys remSlots6400 (.inl rfl) hplP.runtime hplP.no_veneers hplP.sym_memcpy
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)) hrt

/-- `0-sorry` assembly of `KeygenPoolContracts` from `PoolAlloc5c1a`, `C01`, `C02`, and `write_file`. -/
theorem keygen_pool_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hgrowF : ∀ selfPtr oldPtr gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paF saF rp rs))
    (hgrowG : ∀ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs))
    (htoOwn : ∀ sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
        (strToOwnedDeserSpec γ pl sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs))
    (hputS : ∀ dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStringAtom.id) ctx
        (dirPutStringDeserSpec γ pl dirPtr pathPtr keyStringPtr valVecPtr pathLen
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs))
    (hputStr : ∀ dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStrAtom.id) ctx
        (dirPutStrDeserSpec γ pl dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs))
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (hwrite : ∀ pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes,
      AbiCallOk onExit (pl.symAddr writeFileSym) ctx
        (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes)) :
    KeygenPoolContracts onExit pl ctx γ where
  rust_alloc_ok := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  rust_realloc_ok := rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  rust_dealloc_ok := rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  grow_one_dir_entry_fresh_ok := hgrowF
  grow_one_dir_entry_grow_ok := hgrowG
  str_to_owned_ok := htoOwn
  dir_put_string_ok := hputS
  dir_put_str_ok := hputStr
  decimal_ok := decimal_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hplS hctxP hctxS hrt hm
  path_ok := path_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hplS hctxP hctxS hrt hm
  address_text_ok := address_text_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hplS hctxP hctxS hrt hm
  slice_concat2_ok := slice_concat2_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm
  do_reserve_fresh_u8_ok := cli_do_reserve_fresh_u8_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  do_reserve_grow_u8_ok := cli_do_reserve_grow_u8_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  kem_pub_key_len_ok := hklen
  kem_pub_deserialize_ok := kem_pub_deserialize_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm hklen
  kem_pub_serialize_ok := kem_pub_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  write_file_ok := hwrite

end LibsignalBinary.Proofs.Cli.KeygenPoolIo
