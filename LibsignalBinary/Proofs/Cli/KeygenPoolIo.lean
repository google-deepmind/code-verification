/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SliceConcatDecomp
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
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
  emp ptsTo ptsToU64 ptsToUninit ptsToUninit_zero ptsToUninit_add
  bupd_intro sepExists_intro sepExists_elim sepExists_mono sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rawVecMinNonZeroCap rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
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
  reaches_pull_pure_4 pack_exact_sret ptsTo_opt_merge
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
open ProofLib.V4 (Val SymId)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch)
open ProofLib.Core.V5 (MidProg wpProgCall)
open ProofLib.Arm64.V5 (
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr matchGprList
)
open GeneratedLean.VDec.CliV5SliceConcatDecomp (
  cliSliceConcat_ccTable cliSliceConcat_hints cliSliceConcat_l2 cliSliceConcat_lowerSoundWith
)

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

private theorem ptsToU64_pair_to_u128 (p lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      AtomSep.ptsToU128 p .full (hi ++ lo) := by
  change (ptsTo p .full (Arm64.leBytes64 lo) ∗ ptsTo (p + 8#64) .full (Arm64.leBytes64 hi)) =
    ptsTo p .full (Arm64.leBytes128 (hi ++ lo))
  rw [ProofLib.Core.V5.leBytes128_append64, AtomSep.ptsTo_append (by simp)]
  rfl

private theorem ptsToU128_split_u64 (p lo hi : BitVec 64) :
    AtomSep.ptsToU128 p .full (hi ++ lo) =
      (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) :=
  (ptsToU64_pair_to_u128 p lo hi).symm

private def sliceConcat2SymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 7 then pl.atomAddr cliSliceConcatAtom.id
  else match cliSliceConcat_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match cliSliceConcat_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private def sliceConcat2StackOf : SymId → Nat
  | 2 => 4880
  | 7 => cliSliceConcat_hints.frameSize + 4880
  | _ => 0

private def memcpyUninitPre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, srcPtr, n] =>
      ⌜srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧
        srcPtr.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo srcPtr dq srcBs
  | _ => ⌜False⌝

private def memcpyUninitPost (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, srcPtr, _], [r0] =>
      ptsTo dst .full srcBs ∗ ptsTo srcPtr dq srcBs ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private def rdlAllocDeserPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : List (BitVec 64) → SepProp
  | [sz, align] =>
      ⌜sz.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧ align.toNat ≤ 16 ∧ align.toNat ≤ req ∧
        poolAllocPhys req ≤ remPhys ∧ poolAllocSlots6400 req ≤ remSlots6400⌝ ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def rdlAllocDeserPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [ptr] =>
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req)
  | _, _ => ⌜False⌝

private def sliceConcat2AbPred : (ProofLib.V4.AllocaId → BitVec 64) → Prop :=
  ProofLib.Arm64.V4.FrameChunksAbLayout cliSliceConcat_hints.frameSize cliSliceConcat_hints.chunks

private def sliceConcat2Prog : MidProg :=
  MidProg.add MidProg.empty 7 { fn := cliSliceConcat_l2, cc := 0, abPred := sliceConcat2AbPred }

private def sliceConcat2Ext (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (sliceConcat2SymAddr pl) cliSliceConcat_ccTable).withCallFam
      (α := Dfrac × List (BitVec 8)) 3 4
      (fun p => ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2))).withCall
    1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))).withCall
    2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
      (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
      (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400))

private theorem sliceConcat2_block19_ok
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (x0Unused x0 cap bufPtr len : BitVec 64) (F : SepProp)
    (postFn : List (BitVec 64) → SepProp)
    (hPost : (ptsTo x0 .full (Arm64.leBytes128 (bufPtr ++ cap)) ∗
      ptsTo (x0 + 16#64) .full (Arm64.leBytes64 len) ∗ F) ⊢ postFn [x0Unused]) :
    (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cap) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 bufPtr) ∗
      ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (Val.int .w64 len)) ∗
      ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit x0 16 ∗ ptsToUninit (x0 + 16#64) 8 ∗ F) ⊢
      ProofLib.V4.wpBlockTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased sliceConcat2Prog ext { tlsBase := 0#64 }
          (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } cliSliceConcat_l2 ab
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliSliceConcat_l2.allocas ab ∗ matchGprList 1 rets postFn))
        (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
          cliSliceConcat_l2.allocas ab ∗ matchGprList 1 rets postFn))
        (fun o _ => onExit o) 19 [Val.int .w64 x0Unused, Val.int .w64 x0] := by
  sep_rw [Entails.of_eq (show (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 cap) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 bufPtr)) =
    AtomSep.ptsToU128 (ab 0 + 8#64) .full (bufPtr ++ cap) by
    have h := ptsToU64_pair_to_u128 (ab 0 + 8#64) cap bufPtr
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at h; exact h)]
  prog_steps_block
  prog_reclaim
  dsimp only [matchGprList]
  exact Entails.trans (by sep_perm) hPost

private theorem sliceConcat2_sign_zero {tot : Nat} (htot63 : tot < 2 ^ 63) :
    (BitVec.ofNat 64 tot &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tot < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and]
  rw [show (9223372036854775808 % 2 ^ 64 : Nat) = 2 ^ 63 by decide +kernel,
      show (0 % 2 ^ 64 : Nat) = 0 by decide +kernel, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hk : k = 63
  · subst hk
    rw [show tot.testBit 63 = false by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt htot63]; decide +kernel]
    rfl
  · simp [Ne.symm hk]

private theorem sliceConcat2_wp_nil_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName} {ext : Arm64EnvCtx}
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hShim : ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)))
    (hAlloc : ext.calls 2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
      (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor b1.length remPhys remSlots6400)
      (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor b1.length remPhys remSlots6400)))
    (hMemcpy : ∀ p : Dfrac × List (BitVec 8),
      ext.calls 3 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)))
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + b1.length ≤ 2 ^ 64)
    (htot_1g : b1.length ≤ 2 ^ 30)
    (hphys : poolAllocPhys b1.length ≤ remPhys)
    (hslots : poolAllocSlots6400 b1.length ≤ remSlots6400) :
    (ptsToUninit sretPtr 24 ∗
      ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS 0#64 ∗
      ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
      ptsTo p0 dq0 [] ∗ ptsTo p1 dq1 b1 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpProgCall arm64V4Arch .erased sliceConcat2Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 7 0
        [Val.int .w64 sretPtr, Val.int .w64 slicesPtr, Val.int .w64 2#64]
        (fun rets => matchGprList 1 rets fun _ =>
          RustVecU8Own (MallocngBlock γ) sretPtr .full b1 ∗
          ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS 0#64 ∗
          ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
          ptsTo p0 dq0 [] ∗ ptsTo p1 dq1 b1 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys b1.length) (remSlots6400 - poolAllocSlots6400 b1.length)) := by
  have hb1_63 : b1.length < 2 ^ 63 := by omega
  have hb1_64 : b1.length < 2 ^ 64 := by omega
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide +kernel)]
  prog_inline; intro ab _
  by_cases hz1 : b1.length = 0
  · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1
    subst hb1
    prog_alloca_split (ab 0) into [8, 8, 16]
    prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block; prog_steps_block
    sep_rw [Entails.of_eq (show ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.v128 1#128)) =
      (ptsToU64 (ab 0 + 16#64) .full 1#64 ∗ ptsToU64 (ab 0 + 24#64) .full 0#64) by
      have h := ptsToU128_split_u64 (ab 0 + 16#64) 1#64 0#64
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl] at h; exact h)]
    prog_steps_block; prog_steps_block
    rw [show Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 0 (AsmCore.leBytes64 0#64))) =
        Val.int .w64 0#64 by decide +kernel]
    simp only [↓reduceDIte, BitVec.sub_zero, List.length_nil,
      show (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false by decide +kernel,
      Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; prog_steps_block
    refine Entails.trans (by sep_perm) (sliceConcat2_block19_ok ab sretPtr sretPtr 0#64 1#64 0#64 _ _ ?_)
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := sretPtr) (bufPtr := 1#64) (bs := [])
        hsret24 (by decide +kernel) (by decide +kernel) (by decide +kernel))
      cliExactByteVecOwn_to_vec
    simp only [List.length_nil, ↓reduceIte] at hpack
    rw [show poolAllocPhys 0 = 0 by decide +kernel,
        show poolAllocSlots6400 0 = 0 by decide +kernel, Nat.sub_zero, Nat.sub_zero]
    sep_rw [hpack]; sep_cancel
  · prog_alloca_split (ab 0) into [8, 8, 8, 8]
    have hovf_false : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 b1.length) 0#64 = false := by
      simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hb1_64, decide_eq_false_iff_not]; omega
    prog_steps_block
    rw [hovf_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    prog_steps_block
    rw [sliceConcat2_sign_zero hb1_63]; simp only [beq_self_eq_true, ↓reduceIte]
    prog_steps_block
    have hb1_ne : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 hb1_64
    simp only [beq_iff_eq, hb1_ne, ↓reduceIte]
    prog_steps_block
    prog_ext_call! hShim => _
    prog_steps_block
    have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1_64]
    prog_ext_call! hAlloc => buf
    · refine ⟨hb1_nat, by omega, htot_1g, by decide +kernel, by change 1 ≤ _; omega, hphys, hslots⟩
    simp only [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hbuf_ne, _, _, hbuf_bnd⟩ => ?_
    prog_steps_block
    simp only [beq_iff_eq, hbuf_ne, ↓reduceIte]
    prog_steps_block
    have hlt0 : (BitVec.ofNat 64 b1.length).ult 0#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_zero, decide_eq_false_iff_not]; omega
    rw [hlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block; prog_steps_block
    have hlt1 : (BitVec.ofNat 64 b1.length).ult (BitVec.ofNat 64 b1.length) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [hlt1]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [beq_iff_eq, hb1_ne, ↓reduceIte]
    prog_steps_block
    rw [show ptsToUninit buf b1.length = ptsToUninit buf (BitVec.ofNat 64 b1.length).toNat by rw [hb1_nat]]
    prog_ext_call! (hMemcpy (dq1, b1)) => _r
    · exact ⟨hb1_nat.symm, by rw [hb1_nat]; exact hbuf_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
    prog_steps_block; prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm)
      (sliceConcat2_block19_ok ab _r sretPtr (BitVec.ofNat 64 b1.length) buf (BitVec.ofNat 64 b1.length) _ _ ?_)
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := sretPtr)
        (bufPtr := buf) (bs := b1) hsret24 hb1_63 hbuf_ne hbuf_bnd)
      cliExactByteVecOwn_to_vec
    simp only [hz1, ↓reduceIte] at hpack
    sep_rw [hpack]; sep_cancel

private theorem sliceConcat2_wp_ne_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {γ : GName} {ext : Arm64EnvCtx}
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hShim : ext.calls 1 2 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)))
    (hAlloc : ext.calls 2 3 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
      (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)))
    (hMemcpy : ∀ p : Dfrac × List (BitVec 8),
      ext.calls 3 4 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1
        (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)))
    (hz0 : b0.length ≠ 0)
    (hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hp0_bnd : p0.toNat + b0.length ≤ 2 ^ 64)
    (hp1_bnd : p1.toNat + b1.length ≤ 2 ^ 64)
    (htot_1g : b0.length + b1.length ≤ 2 ^ 30)
    (hphys : poolAllocPhys (b0.length + b1.length) ≤ remPhys)
    (hslots : poolAllocSlots6400 (b0.length + b1.length) ≤ remSlots6400) :
    (ptsToUninit sretPtr 24 ∗
      ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
      ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
      wpProgCall arm64V4Arch .erased sliceConcat2Prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 7 0
        [Val.int .w64 sretPtr, Val.int .w64 slicesPtr, Val.int .w64 2#64]
        (fun rets => matchGprList 1 rets fun _ =>
          RustVecU8Own (MallocngBlock γ) sretPtr .full (b0 ++ b1) ∗
          ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
          ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
          ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys (b0.length + b1.length))
            (remSlots6400 - poolAllocSlots6400 (b0.length + b1.length))) := by
  let tot := b0.length + b1.length
  have htot0 : tot ≠ 0 := by dsimp [tot]; omega
  have htot63 : tot < 2 ^ 63 := by dsimp [tot]; omega
  have htot64 : tot < 2 ^ 64 := by dsimp [tot]; omega
  have hb0_64 : b0.length < 2 ^ 64 := by omega
  have hb1_64 : b1.length < 2 ^ 64 := by omega
  have hadd_eq : BitVec.ofNat 64 b1.length + BitVec.ofNat 64 b0.length =
      BitVec.ofNat 64 tot := by rw [ofNat64_add (by omega)]; dsimp [tot]; rw [Nat.add_comm]
  have hovf_false : ProofLib.V4.evalOvfPred .addU .w64
      (BitVec.ofNat 64 b1.length) (BitVec.ofNat 64 b0.length) = false := by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb0_64, Nat.mod_eq_of_lt hb1_64, decide_eq_false_iff_not]; omega
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 8) (by decide +kernel)]
  prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  prog_steps_block
  rw [hovf_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hadd_eq]
  prog_steps_block
  rw [sliceConcat2_sign_zero htot63]; simp only [beq_self_eq_true, ↓reduceIte]
  prog_steps_block
  have htot_ne : BitVec.ofNat 64 tot ≠ 0#64 := ofNat64_ne_zero htot0 htot64
  simp only [beq_iff_eq, htot_ne, ↓reduceIte]
  prog_steps_block
  prog_ext_call! hShim => _
  prog_steps_block
  have htot_nat : (BitVec.ofNat 64 tot).toNat = tot := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
  prog_ext_call! hAlloc => buf
  · refine ⟨htot_nat, by omega, htot_1g, by decide +kernel, by change 1 ≤ _; omega, hphys, hslots⟩
  simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbuf_ne, _, _, hbuf_bnd⟩ => ?_
  prog_steps_block
  simp only [beq_iff_eq, hbuf_ne, ↓reduceIte]
  prog_steps_block
  have hlt0 : (BitVec.ofNat 64 tot).ult (BitVec.ofNat 64 b0.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
      Nat.mod_eq_of_lt hb0_64, decide_eq_false_iff_not]; dsimp [tot]; omega
  rw [hlt0]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ptsToUninit_add (addr := buf) (m := b0.length) (n := b1.length) (by omega)]
  prog_steps_block
  have hb0_ne : BitVec.ofNat 64 b0.length ≠ 0#64 := ofNat64_ne_zero hz0 hb0_64
  simp only [beq_iff_eq, hb0_ne, ↓reduceIte]
  prog_steps_block
  have hb0_nat : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb0_64]
  rw [show ptsToUninit buf b0.length =
    ptsToUninit buf (BitVec.ofNat 64 b0.length).toNat by rw [hb0_nat]]
  prog_ext_call! (hMemcpy (dq0, b0)) => _r
  · exact ⟨hb0_nat.symm, by rw [hb0_nat]; omega, by rw [hb0_nat]; exact hp0_bnd⟩
  prog_steps_block; prog_enter; prog_steps_block
  have hsub1 : BitVec.ofNat 64 tot - BitVec.ofNat 64 b0.length = BitVec.ofNat 64 b1.length := by
    rw [ofNat64_sub (by dsimp [tot]; omega) htot64]; dsimp [tot]; rw [Nat.add_sub_cancel_left]
  rw [hsub1]
  have hlt1 : (BitVec.ofNat 64 b1.length).ult (BitVec.ofNat 64 b1.length) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]; omega
  rw [hlt1]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  by_cases hz1 : b1.length = 0
  · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1
    subst hb1
    have htot_eq : tot = b0.length := rfl
    simp only [List.length_nil, Nat.add_zero, List.append_nil,
      beq_self_eq_true, ↓reduceIte, ptsToUninit_zero] at htot63 hbuf_bnd ⊢
    prog_steps_block
    rw [htot_eq]
    refine Entails.trans (by sep_perm)
      (sliceConcat2_block19_ok ab _r sretPtr (BitVec.ofNat 64 b0.length) buf (BitVec.ofNat 64 b0.length) _ _ ?_)
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := sretPtr)
        (bufPtr := buf) (bs := b0) hsret24 (by omega) hbuf_ne hbuf_bnd)
      cliExactByteVecOwn_to_vec
    simp only [hz0, ↓reduceIte] at hpack
    sep_rw [hpack]; sep_cancel
  · have hb1_ne : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 hb1_64
    simp only [beq_iff_eq, hb1_ne, ↓reduceIte]
    prog_steps_block
    have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1_64]
    have hdst1_bnd : (buf + BitVec.ofNat 64 b0.length).toNat + b1.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, hb0_nat]
      change (buf.toNat + b0.length) % 2 ^ 64 + b1.length ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show ptsToUninit (buf + BitVec.ofNat 64 b0.length) b1.length =
      ptsToUninit (buf + BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length).toNat
      by rw [hb1_nat]]
    prog_ext_call! (hMemcpy (dq1, b1)) => _r
    · exact ⟨hb1_nat.symm, by rw [hb1_nat]; exact hdst1_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
    prog_steps_block; prog_enter; prog_steps_block
    rw [ofNat64_add htot64]
    refine Entails.trans (by sep_perm)
      (sliceConcat2_block19_ok ab _r sretPtr (BitVec.ofNat 64 tot) buf (BitVec.ofNat 64 tot) _ _ ?_)
    have hmerge := ptsTo_opt_merge (a := b0) (b := b1) (buf := buf) (by omega)
    have hlen_app : (b0 ++ b1).length = tot := List.length_append
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := sretPtr)
        (bufPtr := buf) (bs := b0 ++ b1) hsret24
        (by rw [hlen_app]; exact htot63) hbuf_ne (by rw [hlen_app]; exact hbuf_bnd))
      cliExactByteVecOwn_to_vec
    simp only [hlen_app, htot0, ↓reduceIte] at hpack
    sep_rw [hmerge]; sep_rw [hpack]; sep_cancel

/-- Pooled 2-slice `slice::concat` contract on `DeserHeap0` (ProofLib V5). -/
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
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliSliceConcatAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (hplP.no_veneers cliSliceConcatAtom.id))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
    remPhys remSlots6400
  have hmemcpy : ∀ (p : Dfrac × List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec p.1 p.2) :=
    fun p => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok p.1 p.2 hplP.sym_memcpy)
  have hExt0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
    (sliceConcat2SymAddr pl) cliSliceConcat_ccTable sliceConcat2StackOf
  have hExt1 := arm64ExtSound_withCallFam_abiCallOk_gpr (α := Dfrac × List (BitVec 8))
    (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p => memcpyUninitSpec p.1 p.2)
    (preFn := fun p => memcpyUninitPre p.1 p.2) (postFn := fun p => memcpyUninitPost p.1 p.2)
    hExt0 (by rfl) (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by simpa [Arm64EnvCtx.empty, sliceConcat2SymAddr, cliSliceConcat_hints] using hmemcpy p)
  have hExt2 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp) hExt1 (by rfl) (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCallFam_symAddr, sliceConcat2SymAddr,
          cliSliceConcat_hints, rustNoAllocShimSym] using hshim)
  have hExt : ProofLib.Arm64.V5.Arm64ExtSound onExit ctx
      (sliceConcat2Ext γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      sliceConcat2StackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
      (abiSpec := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      (preFn := rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      (postFn := rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      hExt2 (by rfl) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (by simpa [Arm64EnvCtx.empty, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
            sliceConcat2SymAddr, cliSliceConcat_hints, rustAllocSym] using halloc)
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx sliceConcat2Prog
      (sliceConcat2Ext γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
      sliceConcat2StackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (P := MidProg.empty) (sym := 7)
      (mf := { fn := cliSliceConcat_l2, cc := 0, abPred := sliceConcat2AbPred })
      (by rfl) fun envCtx hSym _ _ hCalls => by
        refine cliSliceConcat_lowerSoundWith onExit pl ctx envCtx 4880
          (fun d => sliceConcat2StackOf d.sym) hcode hven
          (fun d hd => by
            simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
          (fun desc calleeCc sig spec hMem hLk hSig hCall => ?_)
          (fun desc hMem => by
            rw [hSym]; simp only [sliceConcat2Ext, Arm64EnvCtx.withCallFam_symAddr,
              Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.empty]
            simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl; rfl)
        simp only [cliSliceConcat_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by
            have hRes := hCalls _ _ calleeCc sig spec hLk hSig hCall
            simpa [sliceConcat2Ext, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
              Arm64EnvCtx.empty, sliceConcat2SymAddr, cliSliceConcat_hints] using hRes⟩
  have hShimExt : (sliceConcat2Ext γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
      remPhys remSlots6400).calls 1 2
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hAllocExt : (sliceConcat2Ext γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
      remPhys remSlots6400).calls 2 3
      (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 3 2 1
        (rdlAllocDeserPre γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)
        (rdlAllocDeserPost γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length) remPhys remSlots6400)) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  have hMcExt : ∀ p : Dfrac × List (BitVec 8),
      (sliceConcat2Ext γ pl gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
        remPhys remSlots6400).calls 3 4
        (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 4 3 1 (memcpyUninitPre p.1 p.2) (memcpyUninitPost p.1 p.2)) :=
    fun p => Or.inr (Or.inr (Arm64EnvCtx.withCallFam_self _ _ _ _ p))
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 7) (ccId := 0) (nArgs := 3) (nRets := 1)
    (abiSpec := sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    hLinked (by rfl) (by change 96 + 4880 ≤ 128 + 4880; omega)
    (fun xs => match xs with
      | [x0, x1, x2] =>
          let tot := b0.length + b1.length
          ⌜x0 = sretPtr ∧ x1 = slicesPtr ∧ x2 = 2#64 ∧
            sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 32 ≤ 2 ^ 64 ∧
            p0.toNat + b0.length ≤ 2 ^ 64 ∧ p1.toNat + b1.length ≤ 2 ^ 64 ∧
            tot ≤ 2 ^ 30 ∧
            poolAllocPhys tot ≤ remPhys ∧ poolAllocSlots6400 tot ≤ remSlots6400⌝ ∗
          ptsToUninit sretPtr 24 ∗
          ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
          ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
          ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      | _ => ⌜False⌝)
    (fun _ _ =>
      let tot := b0.length + b1.length
      RustVecU8Own (MallocngBlock γ) sretPtr .full (b0 ++ b1) ∗
      ptsToU64 slicesPtr dqS p0 ∗ ptsToU64 (slicesPtr + 8#64) dqS (BitVec.ofNat 64 b0.length) ∗
      ptsToU64 (slicesPtr + 16#64) dqS p1 ∗ ptsToU64 (slicesPtr + 24#64) dqS (BitVec.ofNat 64 b1.length) ∗
      ptsTo p0 dq0 b0 ∗ ptsTo p1 dq1 b1 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys tot) (remSlots6400 - poolAllocSlots6400 tot))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
          refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
          refine pure_sepConj_elim_left
            fun ⟨hx0, hx1, hx2, hsret24, _hsl32, hp0_bnd, hp1_bnd, htot_1g, hphys, hslots⟩ => ?_
          subst hx0 hx1 hx2
          by_cases hz0 : b0.length = 0
          · have hb0 : b0 = [] := List.eq_nil_of_length_eq_zero hz0
            subst hb0
            simp only [List.length_nil, Nat.zero_add, List.nil_append] at htot_1g hphys hslots hShimExt hAllocExt hMcExt ⊢
            exact sliceConcat2_wp_nil_ok x0 x1 p0 p1 dqS dq0 dq1 b1
              gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              hShimExt hAllocExt hMcExt hsret24 hp1_bnd htot_1g hphys hslots
          · exact sliceConcat2_wp_ne_ok x0 x1 p0 p1 dqS dq0 dq1 b0 b1
              gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
              hShimExt hAllocExt hMcExt hz0 hsret24 hp0_bnd hp1_bnd htot_1g hphys hslots)
  simpa [sliceConcat2Ext, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.withCall_symAddr,
    Arm64EnvCtx.empty, sliceConcat2SymAddr] using hRes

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
    (hwrite : ∀ pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs,
      AbiCallOk onExit (pl.symAddr writeFileSym) ctx
        (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs)) :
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
