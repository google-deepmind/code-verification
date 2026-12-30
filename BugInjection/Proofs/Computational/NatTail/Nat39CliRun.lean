/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.MainRunDefs
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.Utf8Time
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.StoresDir1
import LibsignalBinary.Proofs.Cli.StoresDir2
import LibsignalBinary.Proofs.Cli.StoresDir3
import LibsignalBinary.Proofs.Cli.StoresDirPath
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunEpilogue1
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRun1a
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta

/-!
# Image-Free `libsignal_cli::run` Early-Error Contract for `Natural/Bug39` (`NatTail.Nat39CliRun`)

Proves layout-generic `0-sorry` contracts (`nat39_dir_get_existing_ok` and `nat39_cli_run_ok`)
driving `libsignal_cli::run` on `Call::Recv` whisper inputs (`2#8 :: body`, `9 ≤ body.length`,
`(body.headD 0#8 &&& 0x0f#8) < 3#8`) through the mutant `SignalMessage::try_from` early-error
path to `HrmEval.err` (exit code `1`), requiring only `CliAllPlacement`, `CliAllLoadedCtx`,
`RuntimeLoadedCtx`, `m.Ctx`, `read_file_existing_ok`, `cli_address_ok`, and a single
`nat39SmTryFromErrSpec` contract for `SignalMessage::try_from`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Nat39CliRun

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent CalleeSavedPreserved Dfrac Entails Reaches ReachesAt
  MachineRegs regsOwn StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add fdCredit fsTreeOwn cStringOfBytes
  fsResolveTargetIno? fsTreePathHasMode
  ValidRelFilePath emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Utf8Time (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustVecU8Own ResultNeg2AnyErrOwn SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf
  readFileExistingSpec readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  file_cap_le_max_malloc_req mallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.ParseFmt (addressAtom)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DirValidRead dirEffectivePath PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresCodeCtxPart1 CliStoresLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDirPath (DIR_PATH_PHYS mallocPhysCost_small)
open LibsignalBinary.Proofs.Cli.StoresDir1 (
  dropPl_of_stores reaches_forget_vec_tail
)
open LibsignalBinary.Proofs.Cli.StoresDir2 (
  readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64
  reaches_mat_uninit dirGetAtom CsAboveX24
)
open LibsignalBinary.Proofs.Cli.StoresDir3 (pack_ok_vec_sret)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn DirEntrySliceOwn DirOwn
  StoresState StoresOwn CliCallVal CliCallOwn CliHwStorageInv CliRunResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (signalMessageTryFromSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop
  cliRunSpec cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes optAllocSlotsCost_le_32 optAllocPhysCost_le_bound
  cliAddressAllocLen cliAddressSpec cliAddressSpec_frameX16 cliAddressSpec_frameX30
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSpecPost RunPassthroughFrame pack_runSpecPost_err RawHeapBuf rawHeapBuf_zero
  rawHeapBuf_ne_zero bupd_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit runSymAddr runWpBlock runWpOps RunAbOk abiCallOk_of_run_wpBlock
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_sret
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_elim_l bupd_forget_bytes bupd_forget_u64 bupd_forget_u32
  elimBupd_runWpBlock_of_head_ok cliAddressOwn_split_w128
)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliAddressAllocLen_le_40 extract_ro_pts_bnd hrm_ro_54 run_b22_dispatch_recv_ok
)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (run_b115_ok)
open GeneratedLean.VDec.CliV5MainRunDecomp (cliRun_cc)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_54Atom)
open ProofLib.V4 (Val AllocaId V4CallSpec wpOps wpTerm)

attribute [local irreducible] CliHwStorageInv DIR_GET_PHYS DIR_GET_SLOTS

/-! ## 1. Mutant `SignalMessage::try_from` Early-Error & `Dir::get` Existing-File Specs -/

/-- Early-error `AbiSpec` for `Natural/Bug39`'s mutated `SignalMessage::try_from`:
on any slice of length `9 ≤ bs.length ≤ 2097152` whose first byte has low nibble `< 3`,
it immediately writes `Err(LegacyCiphertextVersion(b0 &&& 0xf))` (`vecNoneNicheWord` +
`SignalProtocolErrorAnyOwn` + 64-byte tail) into the 120-byte `sretPtr` with 0 heap allocations. -/
@[expose] def nat39SmTryFromErrSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 432
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      9 ≤ bs.length ∧ bs.length ≤ 2097152 ∧
      (bs.headD 0#8 &&& 0x0f#8) < 3#8 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs
  post := fun _ _ =>
    (∃ₛ tail64 : List (BitVec 8),
      ⌜tail64.length = 64⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ∗
    ptsTo slicePtr dqSlice bs

#derive_abi_frames nat39SmTryFromErrSpec

/-- Specialized `Dir::get` `AbiSpec` for an empty root directory (`dirBytes = []`, `changed = []`)
and a non-empty existing disk file `nameBytes` of length `≤ FILE_CAP`. -/
@[expose] def nat39DirGetExistingSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr pathPtr namePtr : BitVec 64)
    (dqDir dqPath dqName dqFs : Dfrac) (tree : FsTree)
    (nameBytes content : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧
      rb.x3 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat ≤ 2 ^ 64 ∧
      namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      nameBytes ≠ [] ∧
      DirValidRead tree [] [] nameBytes ∧
      tree.entries (normalizePath (cStringOfBytes nameBytes)) = some (.file content) ∧
      content.length ≤ FILE_CAP ∧
      DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block dirPtr pathPtr 0 dqDir [] ∗
    ptsTo pathPtr dqPath [] ∗
    ptsTo namePtr dqName nameBytes ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some content) ∗
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block dirPtr pathPtr 0 dqDir [] ∗
    ptsTo pathPtr dqPath [] ∗
    ptsTo namePtr dqName nameBytes ∗
    openatCap ∗
    fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)

#derive_abi_frames nat39DirGetExistingSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  cliAddressSpec_frameX16 cliAddressSpec_frameX30
  nat39SmTryFromErrSpec_frameX16 nat39SmTryFromErrSpec_frameX30
  nat39DirGetExistingSpec_frameX16 nat39DirGetExistingSpec_frameX30
  readSlice_leBytes64_pair leBytes128_word128_pair

/-! ## 2. Self-Contained `Dir::get` Existing-File Proof (Zero `CliStoresExtDeps`) -/

private theorem csAboveX24_call {rb0 rG rS r2 r3 : MachineRegs}
    (hg : CsAboveX24 rb0 rG) (hs : CsAboveX24 rb0 rS) (hc : CalleeSavedPreserved r2 r3)
    (hx25 : r2.x25 = rG.x25 := by rfl) (hx26 : r2.x26 = rG.x26 := by rfl)
    (hx27 : r2.x27 = rG.x27 := by rfl) (hx28 : r2.x28 = rG.x28 := by rfl)
    (hd8 : BitVec.truncate 64 r2.simd.v8 = BitVec.truncate 64 rS.simd.v8 := by rfl)
    (hd9 : BitVec.truncate 64 r2.simd.v9 = BitVec.truncate 64 rS.simd.v9 := by rfl)
    (hd10 : BitVec.truncate 64 r2.simd.v10 = BitVec.truncate 64 rS.simd.v10 := by rfl)
    (hd11 : BitVec.truncate 64 r2.simd.v11 = BitVec.truncate 64 rS.simd.v11 := by rfl)
    (hd12 : BitVec.truncate 64 r2.simd.v12 = BitVec.truncate 64 rS.simd.v12 := by rfl)
    (hd13 : BitVec.truncate 64 r2.simd.v13 = BitVec.truncate 64 rS.simd.v13 := by rfl)
    (hd14 : BitVec.truncate 64 r2.simd.v14 = BitVec.truncate 64 rS.simd.v14 := by rfl)
    (hd15 : BitVec.truncate 64 r2.simd.v15 = BitVec.truncate 64 rS.simd.v15 := by rfl) :
    CsAboveX24 rb0 r3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc.7.trans (hx25.trans hg.7), hc.8.trans (hx26.trans hg.8),
   hc.9.trans (hx27.trans hg.9), hc.10.trans (hx28.trans hg.10), rfl, rfl,
   hc.13.trans (hd8.trans hs.13), hc.14.trans (hd9.trans hs.14),
   hc.15.trans (hd10.trans hs.15), hc.16.trans (hd11.trans hs.16),
   hc.17.trans (hd12.trans hs.17), hc.18.trans (hd13.trans hs.18),
   hc.19.trans (hd14.trans hs.19), hc.20.trans (hd15.trans hs.20)⟩

private theorem rustVecU8Buf_to_tail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗ LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail block cap ptr .full bs := by
  unfold RustVecU8Buf LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    apply AtomSep.pure_elim; rintro ⟨hbs, hne⟩; subst hbs
    simp only [ptsTo_nil, emp_sepConj]
    exact pure_sepConj_intro_left
      ⟨by decide, by decide, hne, by simp [Nat.le_of_lt ptr.isLt]⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left
    intro ⟨hle, hc63, hne, _, _, hbnd⟩
    exact pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ (by sep_cancel)

private theorem dir_get_pa2_le {physAvail pa2 : Nat}
    (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    physAvail - DIR_GET_PHYS ≤ pa2 := by
  unfold DIR_GET_PHYS DIR_PATH_PHYS at *
  generalize IO_CALL_PHYS = icp at *
  omega

private theorem dir_get_sa2_le {slotsAvail sa2 : Nat}
    (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    slotsAvail - DIR_GET_SLOTS ≤ sa2 := by
  unfold DIR_GET_SLOTS PATH_SLOTS at *; omega

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

/-- Self-contained `Dir::get` contract for `dirBytes = []`, `changed = []`, and an existing
bounded disk file (`0-sorry`, requires only `read_file_existing_ok`). -/
private theorem nat39_dir_get_existing_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName dqFs : Dfrac)
    (tree : FsTree) (nameBytes content : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hread_existing : ∀ sretP pathP dqF dqP ent pBs cBs pa sa,
      AbiCallOk onExit (pl.symAddr readFileSym) ctx
        (readFileExistingSpec m sretP pathP dqF dqP ent pBs cBs pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (nat39DirGetExistingSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs
        tree nameBytes content physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl :=
    Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_e0 := hpl.no_veneers dirGetAtom.id 0xe0
  have hven_f0 := hpl.no_veneers dirGetAtom.id 0xf0
  have hven_104 := hpl.no_veneers dirGetAtom.id 0x104
  have hven_14c := hpl.no_veneers dirGetAtom.id 0x14c
  have hven_1dc := hpl.no_veneers dirGetAtom.id 0x1dc
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let remStack := 8496 + maxSt
  have hm_le : m.mallocStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
    have := Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)))
    omega
  have hf_le : m.freeStackNeed ≤ remStack := by
    dsimp +zetaDelta only [remStack, maxSt]; unfold Nat.max
    have := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))))
    omega
  have hrf_st : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ remStack := by
    have : max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ maxSt :=
      Nat.le_max_right 64 _
    dsimp +zetaDelta only [remStack]; omega
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [nat39DirGetExistingSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hx1, hx2, hx3, hsret48, _hpBnd, hnBnd, hne_nm, hvalid, hent, hcap_ok,
         hpAvail, hsAvail⟩ => ?_
  subst hx0 hx1 hx2
  unfold DirValidRead at hvalid
  simp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup, dirEffectivePath,
    List.isEmpty_nil, ↓reduceIte, hent] at hvalid
  rcases hvalid with ⟨_h8192, hn4096, hnNul, hnRel, hnResolve, hnMode⟩
  have hn0 : nameBytes.length ≠ 0 := fun h => hne_nm (List.eq_nil_of_length_eq_zero h)
  have hn_fc : nameBytes.length ≤ FILE_CAP := by unfold FILE_CAP; omega
  have hn_max := Nat.le_trans hn_fc file_cap_le_max_malloc_req
  have hn_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro hz; exact hn0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
  have hbit63 : (BitVec.ofNat 64 nameBytes.length).getLsbD 63 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp [Nat.testBit_lt_two_pow (show nameBytes.length < 2 ^ 63 by omega)]
  apply Reaches.assert_pure (φ := 8608 ≤ rb0.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp8608
  rw [show 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) =
      112 + remStack by dsimp +zetaDelta only [remStack, maxSt]; omega]
  sym_stack_alloc 112
  let spFrame := rb0.sp - 112#64
  have hsp_sub : spFrame.toNat = rb0.sp.toNat - 112 := by
    dsimp +zetaDelta only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb0.sp.toNat; omega)]; rfl
  have hsp_al : spFrame.toNat % 16 = 0 := by rw [hsp_sub]; omega
  have hsp_al8 : spFrame.toNat % 8 = 0 := by omega
  have hsp_ne0 : spFrame ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hsp_sub] at ht
    change rb0.sp.toNat - 112 = 0 at ht; omega
  have hsp48 : spFrame.toNat + 48 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  sep_rw [Entails.of_eq (by unfold LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn; rfl :
    LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block rb0.x1 pathPtr 0 dqDir [] = _)]
  sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  have hfold_d :
      (ptsToU64 rb0.x1 dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (rb0.x1 + 8#64) dqDir bufPtr ∗
       ptsToU64 (rb0.x1 + 16#64) dqDir (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length) ∗
       ptsToU64 (rb0.x1 + 24#64) dqDir pathPtr ∗ ptsToU64 (rb0.x1 + 32#64) dqDir (BitVec.ofNat 64 0) ∗
       (if cap = 0 then emp else LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn m.Block bufPtr dqDir [] ∗
         if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * 0)) (48 * (cap - 0)) ∗
           m.Block bufPtr (48 * cap) else emp)) ⊢
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block rb0.x1 pathPtr 0 dqDir [] := by
    unfold LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
      (by sep_cancel)
  have hsplit48 : ptsToUninit (rb0.sp - 112#64) 48 =
      (ptsToUninit (rb0.sp - 112#64) 24 ∗ ptsToUninit ((rb0.sp - 112#64) + 24#64) 16 ∗
       ptsToUninit ((rb0.sp - 112#64) + 40#64) 8) := by
    rw [ptsToUninit_add (addr := rb0.sp - 112#64) (m := 24) (n := 24) (by decide),
        ptsToUninit_add (addr := (rb0.sp - 112#64) + 24#64) (m := 16) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0xa4
  rw [hx3, hsplit48]
  sym_steps to 0xe0
  have hcs0 : CsAboveX24 rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt)
  have hcs1 := csAboveX24_call hcs0 hcs0 ‹_›
  sym_steps to 0xf0
  have hpa0 : DIR_PATH_PHYS ≤ physAvail := by
    unfold DIR_GET_PHYS DIR_PATH_PHYS at *; omega
  have hsa0 : PATH_SLOTS ≤ slotsAvail := by
    unfold DIR_GET_SLOTS PATH_SLOTS at *; omega
  have hp_sm := mallocPhysCost_small (by omega : nameBytes.length ≤ 8192)
  have hs_step := mallocSlotsCost_le_io_step nameBytes.length
  have hp_al : 1 ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
      (BitVec.ofNat 64 nameBytes.length).toNat ≤ MAX_MALLOC_REQ ∧
      (1#64 : BitVec 64).toNat ≤ 16 ∧
      (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 nameBytes.length).toNat ∧
      mallocPhysCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ physAvail ∧
      mallocSlotsCost (BitVec.ofNat 64 nameBytes.length).toNat ≤ slotsAvail := by
    rw [hn_tn]
    change 1 ≤ nameBytes.length ∧ nameBytes.length ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧
      1 ≤ nameBytes.length ∧ _ ∧ _
    unfold DIR_PATH_PHYS PATH_SLOTS at *
    omega
  sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  have hcs2 := csAboveX24_call hcs0 hcs1 ‹_›
  sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
  obtain ⟨effPtr, hep⟩ : ∃ ep, rb_ret.x0 = ep := ⟨_, rfl⟩
  rw [hep] at hout_ne hout_bnd ⊢; rw [hn_tn] at hout_bnd ⊢
  sym_branch hoom
  · exfalso; simp at hoom; exact hout_ne hoom
  · sym_steps to 0x104
    have hmc0 : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat := hn_tn.symm
    have hmc1 : effPtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
      rwa [hn_tn]
    have hmc2 : rb0.x2.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
      rwa [hn_tn]
    rw [show ptsToUninit effPtr nameBytes.length =
      ptsToUninit effPtr (BitVec.ofNat 64 nameBytes.length).toNat by rw [hn_tn]]
    sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hpl.sym_memcpy))
    have hcs3 := csAboveX24_call hcs0 hcs2 ‹_›
    sym_steps to 0x140
    sep_rw [hfold_d]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.sp - 112#64 + 24#64)
      (BitVec.ofNat 64 nameBytes.length) effPtr).symm]
    rw [show (rb0.sp - 112#64 + 24#64) + 8#64 = rb0.sp - 112#64 + 32#64 by bv_omega]
    have hp_m : physAvail - DIR_PATH_PHYS ≤ physAvail - mallocPhysCost nameBytes.length := by
      unfold DIR_PATH_PHYS at *; omega
    have hs_m : slotsAvail - PATH_SLOTS ≤ slotsAvail - mallocSlotsCost nameBytes.length := by
      unfold PATH_SLOTS at *; omega
    sep_rw [m.Heap_mono hp_m hs_m]
    sym_steps to 0x14c
    let pa1 := physAvail - DIR_PATH_PHYS
    let sa1 := slotsAvail - PATH_SLOTS
    have hp_call : IO_CALL_PHYS ≤ pa1 := by
      dsimp +zetaDelta only [pa1]
      unfold DIR_GET_PHYS DIR_PATH_PHYS at *
      generalize IO_CALL_PHYS = icp at *
      omega
    have hs_call : IO_CALL_SLOTS ≤ sa1 := by
      dsimp +zetaDelta only [sa1]
      unfold DIR_GET_SLOTS PATH_SLOTS at *
      generalize IO_CALL_SLOTS = ics at *
      omega
    have hrf_pre : spFrame ≠ 0#64 ∧ spFrame.toNat % 8 = 0 ∧ spFrame.toNat + 24 ≤ 2 ^ 64 ∧
        nameBytes.length < 4096 ∧ 0#8 ∉ nameBytes ∧ effPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
        ValidRelFilePath (cStringOfBytes nameBytes) ∧
        tree.entries (normalizePath (cStringOfBytes nameBytes)) = some (.file content) ∧
        fsResolveTargetIno? (resolveAtPath (FsState.ofTree tree) AT_FDCWD_W32
          (cStringOfBytes nameBytes) (followLast := true)) =
          some (tree.lookupName (normalizePath (cStringOfBytes nameBytes))) ∧
        fsTreePathHasMode tree (normalizePath (cStringOfBytes nameBytes)) S_IRUSR = true ∧
        IO_CALL_PHYS ≤ pa1 ∧ IO_CALL_SLOTS ≤ sa1 :=
      ⟨hsp_ne0, hsp_al8, by omega, hn4096, hnNul, hout_bnd, hnRel, hent, hnResolve, hnMode, hp_call, hs_call⟩
    sym_call (hread_existing spFrame effPtr dqFs .full tree nameBytes content pa1 sa1)
    have hcs4 := csAboveX24_call hcs0 hcs3 ‹_›
    simp only [hcap_ok, ↓reduceIte]
    sym_open_inv as ⟨rCap, rPtr, pa2, sa2, hrCap, hpa2, hsa2⟩
    sep_rw [m.Heap_mono (dir_get_pa2_le hpa2) (dir_get_sa2_le hsa2)]
    have hrCap_lt : rCap < 2 ^ 63 := by unfold FILE_CAP at hrCap; omega
    have hcmn_ne : (BitVec.ofNat 64 rCap + 1#64 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hz)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      change (rCap % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    sep_rw [rustVecU8Buf_to_tail m.Block rCap rPtr content]
    sym_open_inv as ⟨hresLe, _, hresNe, hresBnd⟩
    have hsret_split : ptsToUninit rb0.x0 48 =
        (ptsToUninit rb0.x0 8 ∗ ptsToUninit (rb0.x0 + 8#64) 16 ∗
         ptsToUninit (rb0.x0 + 24#64) 8 ∗ ptsToUninit (rb0.x0 + 32#64) 16) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        uninit_seg rb0.x0 [8, 16, 8, 16] (N := 48)
    rw [hsret_split]
    sym_steps to 0x158
    sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr)]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64)
      (BitVec.ofNat 64 content.length) (BitVec.ofNat 64 nameBytes.length))]
    sym_steps to 0x174
    rw [leBytes128_append64]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq spFrame (BitVec.ofNat 64 rCap) rPtr).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spFrame + 16#64)
      (BitVec.ofNat 64 content.length) (BitVec.ofNat 64 nameBytes.length)).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) (BitVec.ofNat 64 rCap) rPtr).symm]
    rw [show (spFrame + 16#64) + 8#64 = spFrame + 24#64 by bv_omega,
        show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
    refine reaches_mat_uninit (rb0.x0 + 32#64) 16 (by sep_frame; exact Entails.rfl)
      fun pad16 hpad16 => ?_
    sep_rw [pack_ok_vec_sret m.Block hsret48 hpad16 hresLe hrCap_lt hresNe hresBnd]
    refine reaches_forget_vecHdr24 spFrame _ _ _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_vecHdr24 (spFrame + 24#64) _ _ _ (by
      rw [show (spFrame + 24#64) + 8#64 = spFrame + 32#64 by bv_omega,
          show (spFrame + 24#64) + 16#64 = spFrame + 40#64 by bv_omega]
      sep_frame; exact Entails.rfl) ?_
    have hm48 : (ptsToUninit spFrame 24 ∗ ptsToUninit (spFrame + 24#64) 24) =
        ptsToUninit spFrame 48 := by
      simpa [show BitVec.ofNat 64 24 = 24#64 from rfl] using
        (ptsToUninit_add (addr := spFrame) (m := 24) (n := 24) (by decide)).symm
    sep_rw [Entails.of_eq hm48]
    have htail : m.Block effPtr nameBytes.length =
        LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail m.Block nameBytes.length effPtr .full
          nameBytes := by
      unfold LibsignalBinary.Proofs.Cli.StoresDir1.VecU8Tail
      simp [hn0, ptsToUninit_zero, emp_sepConj]
    sep_rw [Entails.of_eq htail]
    refine reaches_forget_vec_tail hn0 (Nat.le_refl _) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    have hc_bne : (BitVec.ofNat 64 nameBytes.length != 0#64) = true := by
      simpa [bne] using hn_ne0
    sym_steps to 0x1dc
    sym_call (dealloc_no_refund_in_runtime_ctx m effPtr nameBytes.length
      (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) (dropPl_of_stores hpl) hrt hm)
    have hcs5 := csAboveX24_call hcs0 hcs4 ‹_›
    sym_steps to 0x1f4
    have hsp_bound : 112 ≤ rb0.sp.toNat := by omega
    sym_stack_free
    dsimp only [CsAboveX24] at hcs5
    rcases hcs5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    sym_ret

/-! ## 3. Domain, Budgets, & Top-Level `nat39_cli_run_ok` -/

/-- Domain for `Natural/Bug39`'s `libsignal_cli::run` early-error path. -/
@[expose] def nat39RunDom (tree : FsTree) (call : CliCallVal)
    (st : StoresState) (input _tape : List (BitVec 8)) : Prop :=
  input.length ≤ 2097152 ∧
  st.identityOwn = [] ∧
  DirValidRead tree [] [] addressFileBytes ∧
  (∃ addrBs,
    tree.entries (normalizePath (cStringOfBytes addressFileBytes)) = some (.file addrBs) ∧
    addrBs.length ≤ FILE_CAP ∧
    utf8Validate addrBs = none ∧
    (parseCliAddress uuidTryParse addrBs).isSome) ∧
  (∃ rName rDev body,
    call = .recv rName rDev ∧
    input = 2#8 :: body ∧
    9 ≤ body.length ∧
    (body.headD 0#8 &&& 0x0f#8) < 3#8)

/-- Evaluator for `Natural/Bug39`'s `libsignal_cli::run` early-error path: always `.err`. -/
@[expose] def nat39RunEval (_entries : FsPath → Option FsEntry) (_call : CliCallVal)
    (_st : StoresState) (_input _tape : List (BitVec 8)) :
    HrmEval (StoresState × List (BitVec 8)) := .err

/-- Physical heap budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunPhys (_n : Nat) : Nat := DIR_GET_PHYS + 1200040

/-- VA-slot budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunSlots (_n : Nat) : Nat := DIR_GET_SLOTS + 32

/-- Hardware stack budget for `nat39_cli_run_ok`. -/
@[expose] def nat39RunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  28000 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0 <;> simp [hc, dirEntrySliceOwn_to_drop]

private theorem ptsTo16_eq_u128 (p : BitVec 64) {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full bs = ptsToU128 p .full (word128OfBytesLE bs 0) := by
  dsimp only [ptsToU128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, h16]),
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq h16)]

private theorem ab_off_bnd (a : BitVec 64) (off len : Nat)
    (hBnd : a.toNat + 10736 ≤ 2 ^ 64) (hSum : off + len ≤ 10736) (hPos : 0 < len := by decide) :
    (a + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hlt : a.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem ab_off_al8 (a : BitVec 64) (off : Nat)
    (hAl : a.toNat % 16 = 0) (hBnd : a.toNat + 10736 ≤ 2 ^ 64)
    (hLe : off < 10736) (hMod : off % 8 = 0) :
    (a + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt : a.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt]
  omega

private theorem run_condBr_false {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {bid : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {c : ProofLib.V4.VarId}
    {tBlk eBlk : ProofLib.V4.BlockId} {tArgs eArgs : List ProofLib.V4.VarId}
    {env : List Val} {P : SepProp}
    (hFalse : (ProofLib.V4.envGet env c).asBool = false)
    (h : P ⊢ jump eBlk (ProofLib.V4.envGetList env eArgs)) :
    P ⊢ wpTerm (LibsignalBinary.Proofs.Cli.MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (LibsignalBinary.Proofs.Cli.MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab)
      bid jump retPost tailPost (.condBr c tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]; rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
  change P ⊢ emp ∗ _; rw [emp_sepConj]; exact h

private theorem run_condBr_true {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {bid : ProofLib.V4.BlockId} {jump : ProofLib.V4.BlockId → List Val → SepProp}
    {retPost tailPost : List Val → SepProp} {c : ProofLib.V4.VarId}
    {tBlk eBlk : ProofLib.V4.BlockId} {tArgs eArgs : List ProofLib.V4.VarId}
    {env : List Val} {P : SepProp}
    (hTrue : (ProofLib.V4.envGet env c).asBool = true)
    (h : P ⊢ jump tBlk (ProofLib.V4.envGetList env tArgs)) :
    P ⊢ wpTerm (LibsignalBinary.Proofs.Cli.MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (LibsignalBinary.Proofs.Cli.MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab)
      bid jump retPost tailPost (.condBr c tBlk tArgs eBlk eArgs) env := by
  dsimp only [wpTerm]; rw [hTrue]; simp only [↓reduceIte]
  change P ⊢ emp ∗ _; rw [emp_sepConj]; exact h

private theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with pre := fun rb => ctx ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hcap hsp
  refine Reaches.mono_pre ?_ (h rb cap hcap hsp)
  have hd : ctx = ctx ∗ ctx := pers_dup ctx
  conv_lhs => rw [hd]
  dsimp only; sep_perm

private theorem bupd_apply {P A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (hperm : P ⊢ A ∗ R) (h : A ⊢ |==> B) (hk : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R h) (bupd_elim_l hk))

private theorem split_wand_pure {H Pre Post F K : SepProp} {φ : Prop}
    (hφ : φ) (hPre : H ⊢ Pre ∗ F) (hPost : (Post ∗ F) ⊢ K) :
    H ⊢ ((⌜φ⌝ ∗ Pre) ∗ (Post -∗ K)) :=
  Entails.trans hPre (Entails.trans
    (sepConj_mono_left F (pure_sepConj_intro_left hφ Entails.rfl))
    (sepConj_mono_right (⌜φ⌝ ∗ Pre)
      (AtomSep.sepImp_intro (Entails.trans (by sep_perm) hPost))))

private theorem drop_pure (φ : Prop) : ⌜φ⌝ ⊢ emp := by
  rw [← AtomSep.sepConj_emp ⌜φ⌝]
  exact pure_sepConj_elim_left fun _ => Entails.rfl

private theorem ptsToU64_pair_u128 (p : BitVec 64) (w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
      ptsToU128 p .full (w1 ++ w0) := by
  dsimp only [ptsToU64, ptsToU128]
  rw [leBytes128_append64 w1 w0]
  exact (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
    (by simp)).symm

private theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  have hle : leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
    have h0 : ∀ k < 4, ((w.truncate 32) >>> (8 * k)).truncate 8 = (w >>> (8 * k)).truncate 8 := by
      intro k hk; ext i hi; simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 32 by omega, show 8 * k + i < 64 by omega]
    have h1 : ∀ k < 4, (((w >>> 32).truncate 32) >>> (8 * k)).truncate 8 = (w >>> (32 + 8 * k)).truncate 8 := by
      intro k hk; ext i hi; simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 32 by omega, show 32 + (8 * k + i) < 64 by omega, show 32 + 8 * k + i = 32 + (8 * k + i) by omega]
    unfold leBytes64 leBytes32
    have a0 := h0 0 (by decide); have a1 := h0 1 (by decide)
    have a2 := h0 2 (by decide); have a3 := h0 3 (by decide)
    have b0 := h1 0 (by decide); have b1 := h1 1 (by decide)
    have b2 := h1 2 (by decide); have b3 := h1 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at a0 a1 a2 a3 b0 b1 b2 b3
    exact congrArg₂ List.cons a0.symm (congrArg₂ List.cons a1.symm (congrArg₂ List.cons a2.symm
      (congrArg₂ List.cons a3.symm (congrArg₂ List.cons b0.symm (congrArg₂ List.cons b1.symm
        (congrArg₂ List.cons b2.symm (congrArg₂ List.cons b3.symm rfl)))))))
  dsimp only [ptsToU64, ptsToU32]
  rw [hle, ptsTo_append (addr := p) (dq := dq) (by simp)]
  rfl

/-- `B62 → B63 → B64 → B65 → B66 → B115`: early-error `Call::Recv` arm on `2#8 :: body` when
`SignalMessage::try_from` immediately fails with `nat39SmTryFromErrSpec`. -/
private theorem nat39_b62_recv_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (smTryFrom_err_ok : ∀ sretP sliceP dq bs,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (nat39SmTryFromErrSpec m.Block sretP sliceP dq bs))
    (storesPtr sretPtr callPtr inPtr lPtr : BitVec 64)
    (lCap paCur saCur : Nat) (padMe7 : List (BitVec 8)) (tail16 : List (BitVec 8))
    (dqIn : Dfrac) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (_hcall56 : callPtr.toNat + 56 ≤ 2 ^ 64) (htail16 : tail16.length = 16)
    (hin_bnd : inPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (2#8 :: body).length < 2 ^ 30)
    (hbody_ge9 : 9 ≤ body.length) (hbody_cap : body.length ≤ 2097152)
    (hbody_nib : (body.headD 0#8 &&& 0x0f#8) < 3#8)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hlNe : lPtr ≠ 0#64) (_hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7)
    (hStack : 432 + 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
      ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inPtr dqIn (2#8 :: body) ∗ m.Heap paCur saCur ∗ F) ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗
      CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsToU64 callPtr .full (speTagBaseWord + 3#64) ∗
      ptsTo (callPtr + 40#64) .full tail16 ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      ptsTo inPtr dqIn (2#8 :: body) ∗
      m.Heap paCur saCur ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 62
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 (2#8 :: body).length),
         Val.int .w64 lPtr] := by
  have hAbMin : maxCallee ≤ (ab 0).toNat := hAb.2.1
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have h1232Al : (ab 0 + 1232#64).toNat % 8 = 0 := ab_off_al8 (ab 0) 1232 hAbAl hAbBnd (by decide) (by decide)
  have h1232Bnd : (ab 0 + 1232#64).toNat + 120 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 1232 120 hAbBnd (by decide)
  have h9136Bnd : (ab 0 + 9136#64).toNat + 48 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 9136 48 hAbBnd (by decide)
  have hbodyBnd : (inPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by
    simp only [List.length_cons] at hin_bnd; bv_omega
  have hlCapNe : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
  have hinLenNe : BitVec.ofNat 64 (2#8 :: body).length ≠ 0#64 := by
    simp only [List.length_cons] at hin_lt ⊢; bv_omega
  have hsub1 : BitVec.ofNat 64 (2#8 :: body).length - 1#64 = BitVec.ofNat 64 body.length := by
    simp only [List.length_cons] at hin_lt ⊢; bv_omega
  have hinSplit : ptsTo inPtr dqIn (2#8 :: body) =
      (ptsToU8 inPtr dqIn 2#8 ∗ ptsTo (inPtr + 1#64) dqIn body) := by
    dsimp only [ptsToU8]
    simpa using ptsTo_append (addr := inPtr) (dq := dqIn) (bs1 := [2#8]) (bs2 := body)
      (by simp at hin_lt ⊢; omega)
  have hTailSplit : ptsToUninit (ab 0 + 480#64) 10256 =
      (ptsToUninit (ab 0 + 480#64) 64 ∗
       ptsToUninit (ab 0 + 544#64) 16 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
       ptsToUninit (ab 0 + 576#64) 32 ∗
       ptsToUninit (ab 0 + 608#64) 8 ∗ ptsToUninit (ab 0 + 616#64) 8 ∗
       ptsToUninit (ab 0 + 624#64) 16 ∗
       ptsToUninit (ab 0 + 640#64) 592 ∗
       ptsToUninit (ab 0 + 1232#64) 120 ∗
       ptsToUninit (ab 0 + 1352#64) 7784 ∗
       ptsToUninit (ab 0 + 9136#64) 16 ∗ ptsToUninit (ab 0 + 9152#64) 16 ∗
       ptsToUninit (ab 0 + 9168#64) 16 ∗
       ptsToUninit (ab 0 + 9184#64) 1552) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (ab 0 + 480#64) [64, 16, 16, 32, 8, 8, 16, 592, 120, 7784, 16, 16, 16, 1552]
        (N := 10256)
  have hL16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
    simp [hpadMe7]
  refine Entails.trans (by sep_rw [cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev]; exact Entails.rfl) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun padR7 => ?_
  refine pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, hpadR7⟩ => ?_
  have hR16 : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ padR7).length = 16 := by
    simp [hpadR7]
  rw [hTailSplit, hinSplit, ptsTo16_eq_u128 (ab 0 + 464#64) hL16,
      show (callPtr + 8#64) + 16#64 = callPtr + 24#64 by bv_omega,
      ptsTo16_eq_u128 (callPtr + 24#64) hR16]
  -- B62
  dsimp only [runWpBlock]; prog_enter
  repeat (first | prog_pure | prog_load | prog_store)
  dsimp only [wpOps]
  have hBr62 : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hlCapNe (beq_iff_eq.mp h)
  apply run_condBr_false
  · exact hBr62
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B63
  prog_enter
  repeat (first | prog_pure | prog_load | prog_store)
  dsimp only [wpOps]
  have hBr63 : (BitVec.ofNat 64 (2#8 :: body).length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hinLenNe (beq_iff_eq.mp h)
  apply run_condBr_false
  · exact hBr63
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B64
  prog_enter
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  apply run_condBr_false
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B65
  prog_enter
  repeat prog_pure
  dsimp only [wpOps]
  apply run_condBr_false
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B66: call `SignalMessage::try_from` (`sym = 29, cc = 2, nA = 2`, sret)
  prog_enter
  repeat prog_pure
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sretPtr := ab 0 + 1232#64)
    (xs := [inPtr + 1#64, BitVec.ofNat 64 body.length]) 29 2 2
    (abi := nat39SmTryFromErrSpec m.Block (ab 0 + 1232#64) (inPtr + 1#64) dqIn body)
    (by dsimp only [nat39SmTryFromErrSpec]; omega)
    (smTryFrom_err_ok (ab 0 + 1232#64) (inPtr + 1#64) dqIn body)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_sym, signalMessageTryFromSym]) (by decide)
    (by simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
        List.cons_append, List.nil_append, hsub1]) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [nat39SmTryFromErrSpec, runRegsOfSret]
  refine split_wand_pure
    ⟨rfl, rfl, rfl, hbody_ge9, hbody_cap, hbody_nib, h1232Al, h1232Bnd, hbodyBnd⟩
    (by sep_frame; exact Entails.rfl) ?_
  rw [sepConj_assoc]
  refine sepExists_l fun tail64 => pure_l fun htail64 => ?_
  refine Entails.trans (by sep_rw [speAnyOwn_detach6 m.Block (ab 0 + 1232#64 + 8#64)]; exact Entails.rfl) ?_
  refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
    sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 => ?_
  refine pure_l fun ⟨_, _, _⟩ => ?_
  have hq01 := ptsToU64_pair_u128 (ab 0 + 1240#64) w0 w1
  have hq23 := ptsToU64_pair_u128 (ab 0 + 1256#64) w2 w3
  have hq45 := ptsToU64_pair_u128 (ab 0 + 1272#64) w4 w5
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hq01 hq23 hq45 ⊢
  refine Entails.trans (by sep_rw [Entails.of_eq hq01, Entails.of_eq hq23, Entails.of_eq hq45]; exact Entails.rfl) ?_
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load | prog_store)
  dsimp only [wpOps]
  apply run_condBr_true
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hd01 := (ptsToU64_pair_u128 (ab 0 + 9136#64) w0 w1).symm
  have hd23 := (ptsToU64_pair_u128 (ab 0 + 9152#64) w2 w3).symm
  have hd45 := (ptsToU64_pair_u128 (ab 0 + 9168#64) w4 w5).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd01 hd23 hd45
  have hre := speAnyOwn_reattach6 m.Block (dst := ab 0 + 9136#64)
    (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h9136Bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
  have h544split := (ptsToU64_pair_u128 (ab 0 + 544#64) (BitVec.ofNat 64 rCap) rPtr).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h544split
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 115 args) :=
    elimBupd_runWpBlock_of_head_ok 115 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 callPtr (speTagBaseWord + 3#64)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (callPtr + 8#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (callPtr + 24#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_bytes (callPtr + 40#64) tail16 htail16) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 464#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 560#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 608#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 616#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 624#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1232#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 1240#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 1256#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl)
    (bupd_forget_bytes (ab 0 + 1272#64) _ (AtomSep.length_leBytes128 _)) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_bytes (ab 0 + 1288#64) tail64 htail64) ?_
  have hcallMerge : (ptsToUninit callPtr 8 ∗ ptsToUninit (callPtr + 8#64) 16 ∗
      ptsToUninit (callPtr + 24#64) 16 ∗ ptsToUninit (callPtr + 40#64) 16) =
      ptsToUninit callPtr 56 := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      (uninit_seg callPtr [8, 16, 16, 16] (N := 56)).symm
  have hFrameMerge : (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 480#64) 64 ∗
      ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8 ∗
      ptsToUninit (ab 0 + 560#64) 16 ∗ ptsToUninit (ab 0 + 576#64) 32 ∗
      ptsToUninit (ab 0 + 608#64) 8 ∗ ptsToUninit (ab 0 + 616#64) 8 ∗
      ptsToUninit (ab 0 + 624#64) 16 ∗ ptsToUninit (ab 0 + 640#64) 592 ∗
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 16 ∗
      ptsToUninit (ab 0 + 1256#64) 16 ∗ ptsToUninit (ab 0 + 1272#64) 16 ∗
      ptsToUninit (ab 0 + 1288#64) 64 ∗ ptsToUninit (ab 0 + 1352#64) 7784 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ ptsToUninit (ab 0 + 9184#64) 1552) =
      ptsToUninit (ab 0) 10736 := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      (uninit_seg (ab 0) [464, 16, 64, 8, 8, 16, 32, 8, 8, 16, 592, 8, 16, 16, 16, 64, 7784, 48, 1552]
        (N := 10736)).symm
  refine Entails.trans ?_
    (run_b115_ok m storesPtr sretPtr lPtr rPtr lCap rCap paCur saCur st
      (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 480#64) 64 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
        ptsToUninit (ab 0 + 576#64) 32 ∗ ptsToUninit (ab 0 + 608#64) 8 ∗
        ptsToUninit (ab 0 + 616#64) 8 ∗ ptsToUninit (ab 0 + 624#64) 16 ∗
        ptsToUninit (ab 0 + 640#64) 592 ∗ ptsToUninit (ab 0 + 1232#64) 8 ∗
        ptsToUninit (ab 0 + 1240#64) 16 ∗ ptsToUninit (ab 0 + 1256#64) 16 ∗
        ptsToUninit (ab 0 + 1272#64) 16 ∗ ptsToUninit (ab 0 + 1288#64) 64 ∗
        ptsToUninit (ab 0 + 1352#64) 7784 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
        ptsToUninit callPtr 56 ∗ ptsTo inPtr dqIn (2#8 :: body) ∗ F)
      hpl.storesDrop (cliAllLoadedCtx_to_storesDrop hctx) hrt hm (by omega) hsret hl63 hr63 ?_)
  · sep_rw [Entails.of_eq hd01, Entails.of_eq hd23, Entails.of_eq hd45, hre,
      Entails.of_eq h544split, Entails.of_eq hcallMerge, Entails.of_eq hinSplit.symm]
    sep_cancel
  · refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 544#64) _) ?_
    refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 552#64) _) ?_
    refine Entails.trans ?_ hRet
    sep_rw [Entails.of_eq hFrameMerge]; sep_perm

private theorem ctx_extract_pers {ctx P R : SepProp} [SepPersistent ctx]
    (h : ctx ⊢ P) : (ctx ∗ R) ⊢ (ctx ∗ P ∗ R) :=
  Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx h)))
    (by sep_perm)

private theorem ctx_extract_pers_pure {ctx Q R G : SepProp} {φ : Prop} [SepPersistent ctx]
    (h : ctx ⊢ ⌜φ⌝ ∗ Q) (hk : φ → (ctx ∗ Q ∗ R) ⊢ G) : (ctx ∗ R) ⊢ G :=
  Entails.trans (ctx_extract_pers h)
    (Entails.trans (by sep_perm : (ctx ∗ (⌜φ⌝ ∗ Q) ∗ R) ⊢ ⌜φ⌝ ∗ (ctx ∗ Q ∗ R))
      (pure_sepConj_elim_left hk))

private theorem runSymAddr_0 (pl : LinkPlacement) :
    runSymAddr pl 0 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id := by
  dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
  simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]; rfl

private theorem nat39_b0_entry_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hread_existing : ∀ sretP pathP dqF dqP ent pBs cBs pa sa,
      AbiCallOk onExit (pl.symAddr readFileSym) ctx
        (readFileExistingSpec m sretP pathP dqF dqP ent pBs cBs pa sa))
    (haddr_ok : ∀ sretP strP dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
        (cliAddressSpec m sretP strP dq bs pa sa))
    (smTryFrom_err_ok : ∀ sretP sliceP dq bs,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (nat39SmTryFromErrSpec m.Block sretP sliceP dq bs))
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inputPtr.toNat + (2#8 :: body).length ≤ 2 ^ 64)
    (hin_lt : (2#8 :: body).length < 2 ^ 30)
    (hin_cap : (2#8 :: body).length ≤ 2097152)
    (hid_nil : st.identityOwn = [])
    (hvr_id : DirValidRead tree [] [] addressFileBytes)
    (addrBs : List (BitVec 8))
    (hent_addr : tree.entries (normalizePath (cStringOfBytes addressFileBytes)) = some (.file addrBs))
    (hcap_addr : addrBs.length ≤ FILE_CAP)
    (hutf_addr : utf8Validate addrBs = none)
    (hparse_some : (parseCliAddress uuidTryParse addrBs).isSome)
    (hbody_ge9 : 9 ≤ body.length)
    (hbody_nib : (body.headD 0#8 &&& 0x0f#8) < 3#8)
    (hphys_req : nat39RunPhys (2#8 :: body).length ≤ physAvail)
    (hslots_req : nat39RunSlots (2#8 :: body).length ≤ slotsAvail)
    (hStack : 8672 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hRet : ∀ pa sa,
      physAvail - nat39RunPhys (2#8 :: body).length ≤ pa →
      slotsAvail - nat39RunSlots (2#8 :: body).length ≤ sa →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗ CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa) ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      ptsTo inputPtr dqIn (2#8 :: body) ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 0
        [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
         Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (2#8 :: body).length)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 1232 48 hAbBnd (by decide)
  have h1232Bnd24 : (ab 0 + 1232#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have h5968Bnd32 : (ab 0 + 5968#64).toNat + 32 ≤ 2 ^ 64 := ab_off_bnd (ab 0) 5968 32 hAbBnd (by decide)
  refine ctx_extract_pers_pure (extract_ro_pts_bnd (hrm_ro_54 hctx)) fun h54_bnd => ?_
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  have hSplit0 : ptsToUninit (ab 0) 10736 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
       ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 1264 ∗
       ptsToUninit (ab 0 + 2544#64) 8 ∗ ptsToUninit (ab 0 + 2552#64) 4088 ∗
       ptsToUninit (ab 0 + 6640#64) 8 ∗ ptsToUninit (ab 0 + 6648#64) 4088) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (ab 0) [8, 1224, 48, 1264, 8, 4088, 8, 4088] (N := 10736)
  rw [hSplit0]
  -- B0: stack probes + call `Dir::get` (`sym = 1, cc = 1, nA = 4, nR = 0`)
  dsimp only [runWpBlock]; prog_enter
  repeat (first | prog_pure | prog_store)
  dsimp only [StoresOwn]
  refine Entails.trans (by sep_rw [drop_pure (storesPtr.toNat + 320 ≤ 2 ^ 64)]; exact Entails.rfl) ?_
  rw [dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn, hid_nil,
      ← emp_sepConj (LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn m.Block storesPtr 1#64 0 .full []),
      ← ptsTo_nil 1#64 .discarded]
  have hdg_p : DIR_GET_PHYS ≤ physAvail := by
    dsimp only [nat39RunPhys] at hphys_req; generalize DIR_GET_PHYS = dgp at *; omega
  have hdg_s : DIR_GET_SLOTS ≤ slotsAvail := by
    dsimp only [nat39RunSlots] at hslots_req; generalize DIR_GET_SLOTS = dgs at *; omega
  have hdg_stk : (nat39DirGetExistingSpec m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs tree addressFileBytes addrBs physAvail slotsAvail).stackNeed ≤
      maxCallee := by
    dsimp only [nat39DirGetExistingSpec]; clear * - hStack
    simp only [Nat.max_def]; split_ifs <;> omega
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (xs := [ab 0 + 1232#64, storesPtr, pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id, 7#64])
    1 1 4
    (abi := nat39DirGetExistingSpec m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs tree addressFileBytes addrBs physAvail slotsAvail)
    hdg_stk
    (nat39_dir_get_existing_ok m (ab 0 + 1232#64) storesPtr 1#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded .discarded dqFs tree addressFileBytes addrBs physAvail slotsAvail
      hpl.stores (LibsignalBinary.Proofs.Cli.HrmSpecs.cliAllLoadedCtx_to_stores hctx)
      hrt hm hread_existing)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero, dirGetAtom]; rfl) (by decide)
    (by simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact congrArg (fun a => [Val.int .w64 (ab 0 + 1232#64), Val.int .w64 storesPtr,
          Val.int .w64 a, Val.int .w64 7#64]) (runSymAddr_0 pl)) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [nat39DirGetExistingSpec, runRegsOfGprs]
  have haddr_ne : addressFileBytes ≠ [] := by decide
  have h1_le : (1#64 : BitVec 64).toNat ≤ 2 ^ 64 := by decide
  refine split_wand_pure
    ⟨rfl, rfl, rfl, rfl, h1232Bnd48, h1_le, h54_bnd, haddr_ne,
      hvr_id, hent_addr, hcap_addr, hdg_p, hdg_s⟩
    (by sep_frame; exact Entails.rfl) ?_
  set pa1 := physAvail - DIR_GET_PHYS; set sa1 := slotsAvail - DIR_GET_SLOTS
  dsimp only [ResultNeg2AnyErrOwn]
  rw [sepConj_assoc]
  refine sepExists_l fun tail16 => pure_l fun ⟨_, _, htail16⟩ => ?_
  rw [ptsTo_nil 1#64 .discarded, ← hid_nil,
      ← dirOwn_to_drop m.Block storesPtr 1#64 0 .full st.identityOwn]
  have hfold_st : (DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      DirOwn m.Block (storesPtr + 40#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      DirOwn m.Block (storesPtr + 80#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
      DirOwn m.Block (storesPtr + 120#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
      DirOwn m.Block (storesPtr + 160#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
      DirOwn m.Block (storesPtr + 200#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
      DirOwn m.Block (storesPtr + 240#64) (pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id) 8 .full st.sessions ∗
      DirOwn m.Block (storesPtr + 280#64) (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
      StoresOwn pl m.Block storesPtr .full st := pure_sepConj_intro_left hstores (by sep_cancel)
  refine Entails.trans (by sep_rw [hfold_st]; exact Entails.rfl) ?_
  refine Entails.trans (by sep_rw [rustVecU8Own_open_slice m.Block ((ab 0 + 1232#64) + 8#64) .full addrBs]; exact Entails.rfl) ?_
  refine sepExists_l fun aCap => sepExists_l fun aPtr => pure_l fun ⟨_, ha_le, ha63, ha_ne, ha_bnd, ha_sl_bnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  apply run_condBr_false
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B1: forget `ab 0 + 1232..1280`, call `from_utf8` (`sym = 2, cc = 2, nA = 2`, sret)
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 1 args) :=
    elimBupd_runWpBlock_of_head_ok 1 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1232#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1240#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1248#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1256#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_bytes (ab 0 + 1264#64) tail16 htail16) ?_
  have hM1232 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 16) =
      (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24) := by
    have h1 : (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8) = ptsToUninit (ab 0 + 1232#64) 24 := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (uninit_seg (ab 0 + 1232#64) [8, 8, 8] (N := 24)).symm
    have h2 : (ptsToUninit (ab 0 + 1256#64) 8 ∗ ptsToUninit (ab 0 + 1264#64) 16) =
        ptsToUninit (ab 0 + 1256#64) 24 := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
        (uninit_seg (ab 0 + 1256#64) [8, 16] (N := 24)).symm
    rw [← h1, ← h2]; sep_perm
  refine Entails.trans (by sep_rw [Entails.of_eq hM1232]; exact Entails.rfl) ?_
  prog_enter
  repeat prog_pure
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sretPtr := ab 0 + 1232#64)
    (xs := [aPtr, BitVec.ofNat 64 addrBs.length]) 2 2 2
    (abi := LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec aPtr (ab 0 + 1232#64) .full addrBs)
    (by dsimp only [LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec]; omega)
    (from_utf8_sym_ok aPtr (ab 0 + 1232#64) .full addrBs hpl.hrm.runtime hrt)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_sym, LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Sym]) (by decide)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [LibsignalBinary.Proofs.Runtime.Defs.fromUtf8Spec, runRegsOfSret]
  refine split_wand_pure
    ⟨rfl, rfl, rfl, ha_ne, ha_sl_bnd,
      LibsignalBinary.Proofs.Cli.MainRun1a.run_ab0_add_ne_zero hAb (by omega) 1232#64 (by decide),
      ab_off_al8 (ab 0) 1232 hAb.2.2.1 hAbBnd (by decide) (by decide),
      h1232Bnd24, by omega⟩
    (by sep_frame; exact Entails.rfl) ?_
  rw [hutf_addr]; dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (ab 0 + 1232#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  dsimp only [runWpOps]
  repeat (first | prog_pure | prog_load)
  dsimp only [wpOps]
  apply run_condBr_true
  · rfl
  simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  -- B19: reclaim whole 10736 frame, resplit for `ab 0 + 464` (16 B) & `ab 0 + 5968` (32 B)
  have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 19 args) :=
    elimBupd_runWpBlock_of_head_ok 19 (by decide)
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 2544#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 6640#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u32 (ab 0 + 1232#64) 0#32) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u32 (ab 0 + 1236#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1240#64) _) ?_
  refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 1248#64) _) ?_
  have hResplit19 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1224 ∗
      ptsToUninit (ab 0 + 1232#64) 4 ∗ ptsToUninit (ab 0 + 1236#64) 4 ∗
      ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
      ptsToUninit (ab 0 + 1256#64) 24 ∗ ptsToUninit (ab 0 + 1280#64) 1264 ∗
      ptsToUninit (ab 0 + 2544#64) 8 ∗ ptsToUninit (ab 0 + 2552#64) 4088 ∗
      ptsToUninit (ab 0 + 6640#64) 8 ∗ ptsToUninit (ab 0 + 6648#64) 4088) =
      (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
       ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 32 ∗
       ptsToUninit (ab 0 + 6000#64) 4736) := by
    have hL := uninit_seg (ab 0) [8, 1224, 4, 4, 8, 8, 24, 1264, 8, 4088, 8, 4088] (N := 10736)
    have hR := uninit_seg (ab 0) [464, 16, 5488, 32, 4736] (N := 10736)
    simp only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hL hR
    exact hL.symm.trans hR
  refine Entails.trans (by sep_rw [Entails.of_eq hResplit19]; exact Entails.rfl) ?_
  prog_enter
  repeat prog_pure
  have hal_p := optAllocPhysCost_le_bound (cliAddressAllocLen_le_40 addrBs)
  have hal_s := optAllocSlotsCost_le_32 (cliAddressAllocLen addrBs)
  have hca_p : optAllocPhysCost (cliAddressAllocLen addrBs) ≤ pa1 ∧
      physAvail - nat39RunPhys (2#8 :: body).length ≤
        pa1 - optAllocPhysCost (cliAddressAllocLen addrBs) := by
    dsimp only [pa1, nat39RunPhys] at hphys_req ⊢
    generalize DIR_GET_PHYS = dgp at *; omega
  have hca_s : optAllocSlotsCost (cliAddressAllocLen addrBs) ≤ sa1 ∧
      slotsAvail - nat39RunSlots (2#8 :: body).length ≤
        sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs) := by
    dsimp only [sa1, nat39RunSlots] at hslots_req ⊢
    generalize DIR_GET_SLOTS = dgs at *; omega
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (xs := [ab 0 + 5968#64, aPtr, BitVec.ofNat 64 addrBs.length]) 9 5 3
    (abi := cliAddressSpec m (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1)
    (by dsimp only [cliAddressSpec]; omega)
    (haddr_ok (ab 0 + 5968#64) aPtr .full addrBs pa1 sa1)
    (by dsimp only [runSymAddr, cliRunHintsSplit, GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints]
        simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero, addressAtom]; rfl) (by decide)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (fun rb => by rfl) (fun _ _ => by rfl))
  dsimp only [cliAddressSpec, runRegsOfGprs]
  refine split_wand_pure
    ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt ha_le ha63, h5968Bnd32,
      ha_sl_bnd, hca_p.1, hca_s.1⟩
    (by sep_frame; exact Entails.rfl) ?_
  set pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen addrBs)
  set sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen addrBs)
  cases haddr : parseCliAddress uuidTryParse addrBs with
  | none => rw [haddr] at hparse_some; simp at hparse_some
  | some mePair =>
    rcases mePair with ⟨lName, lDev⟩
    dsimp only [CliOptAddressOwn, CliAddressOwn]
    rw [sepConj_assoc]
    refine sepExists_l fun padMe7 => pure_l fun ⟨_, hpadMe7⟩ => ?_
    refine Entails.trans (by sep_rw [rustVecU8Own_open_slice m.Block (ab 0 + 5968#64) .full lName]; exact Entails.rfl) ?_
    refine sepExists_l fun lCap => sepExists_l fun lPtr => pure_l fun ⟨_, hl_le, hl63, hl_ne, hl_bnd, _⟩ => ?_
    have hL16 : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
      simp [hpadMe7]
    have h5984_eq : (ptsToU64 ((ab 0 + 5968#64) + 16#64) .full (BitVec.ofNat 64 lName.length) ∗
        ptsToU8 ((ab 0 + 5968#64) + 24#64) .full lDev ∗
        ptsTo ((ab 0 + 5968#64) + 25#64) .full padMe7) =
        ptsToU128 (ab 0 + 5984#64) .full
          (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0) := by
      rw [← ptsTo16_eq_u128 (ab 0 + 5984#64) hL16]
      dsimp only [ptsToU64, ptsToU8]
      symm
      rw [List.append_assoc,
          ptsTo_append (addr := ab 0 + 5984#64) (by simp [hpadMe7]),
          ptsTo_append (addr := (ab 0 + 5984#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 lName.length)).length) (by simp [hpadMe7])]
      simp only [AtomSep.length_leBytes64, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_rw [Entails.of_eq h5984_eq]; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    dsimp only [runWpOps]
    repeat (first | prog_pure | prog_load)
    dsimp only [wpOps]
    have hlCapNe : BitVec.ofNat 64 lCap + 1#64 ≠ 0#64 := by bv_omega
    have hBr19 : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hlCapNe (beq_iff_eq.mp h)
    apply run_condBr_false
    · exact hBr19
    simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    -- B20: load `w128` at `5984`, `w64` at `5976`, store `w128` at `464`, branch on `aCap == 0`
    have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 20 args) :=
      elimBupd_runWpBlock_of_head_ok 20 (by decide)
    refine bupd_apply (by sep_frame; exact Entails.rfl)
      (bupd_vecTail_to_raw m.Block aCap aPtr addrBs ha_le ha_ne) ?_
    prog_enter
    repeat (first | prog_pure | prog_load | prog_store)
    dsimp only [wpOps]
    have hB22 : (ctx ∗
        ptsToUninit (ab 0) 464 ∗
        ptsTo (ab 0 + 464#64) .full (Val.encodeLE .w128 (Val.v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0))) ∗
        ptsToUninit (ab 0 + 480#64) 5488 ∗
        ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 5976#64) .full lPtr ∗
        ptsToU128 (ab 0 + 5984#64) .full (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0) ∗
        ptsToUninit (ab 0 + 6000#64) 4736 ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗
        StoresOwn pl m.Block storesPtr .full st ∗
        ptsTo inputPtr dqIn (2#8 :: body) ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
           Val.int .w64 callPtr, Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 (2#8 :: body).length),
           Val.int .w64 (ab 0 + 10736#64), Val.int .w64 lPtr] := by
      have : ∀ args, AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 22 args) :=
        elimBupd_runWpBlock_of_head_ok 22 (by decide)
      refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 5968#64) _) ?_
      refine bupd_apply (by sep_frame; exact Entails.rfl) (bupd_forget_u64 (ab 0 + 5976#64) _) ?_
      refine bupd_apply (by sep_frame; exact Entails.rfl)
        (bupd_forget_bytes (ab 0 + 5984#64) _ (AtomSep.length_leBytes128 _)) ?_
      have hM480 : (ptsToUninit (ab 0 + 480#64) 5488 ∗ ptsToUninit (ab 0 + 5968#64) 8 ∗
          ptsToUninit (ab 0 + 5976#64) 8 ∗ ptsToUninit (ab 0 + 5984#64) 16 ∗
          ptsToUninit (ab 0 + 6000#64) 4736) = ptsToUninit (ab 0 + 480#64) 10256 := by
        simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
          (uninit_seg (ab 0 + 480#64) [5488, 8, 8, 16, 4736] (N := 10256)).symm
      have hEnc464 : Val.encodeLE .w128 (Val.v128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0)) =
          leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 := by
        dsimp only [Val.encodeLE]
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [Nat.zero_add, hL16]),
            List.drop_zero, List.take_of_length_le (Nat.le_of_eq hL16)]
      rw [hEnc464]
      refine Entails.trans (by sep_rw [Entails.of_eq hM480]; sep_frame; exact Entails.rfl :
          _ ⊢ CliCallOwn m.Block callPtr .full (.recv rName rDev) ∗ _) ?_
      refine run_b22_dispatch_recv_ok m.Block storesPtr sretPtr (BitVec.ofNat 64 lCap)
        callPtr inputPtr (BitVec.ofNat 64 (2#8 :: body).length) lPtr rName rDev _ ?_
      intro tail16c hcall56 htail16c
      refine Entails.trans (by sep_cancel)
        (nat39_b62_recv_err_ok m smTryFrom_err_ok storesPtr sretPtr callPtr inputPtr lPtr
          lCap pa2 sa2 padMe7 tail16c dqIn rName rDev lName lDev st body
          (CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
          hpl hctx hrt hm hAb hsret hcall56 htail16c hin_bnd hin_lt hbody_ge9
          (by simp at hin_cap; omega) hbody_nib hl_le hl63 hl_ne hl_bnd hpadMe7 (by omega) ?_)
      refine Entails.trans (by sep_perm) (hRet pa2 sa2 hca_p.2 hca_s.2)
    by_cases ha0 : aCap = 0
    · subst ha0
      apply run_condBr_true
      · rfl
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [rawHeapBuf_zero]
      exact Entails.trans (by sep_cancel) hB22
    · have ha64 : aCap < 2 ^ 64 := Nat.lt_trans ha63 (by decide)
      have hBr20 : (BitVec.ofNat 64 aCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h; exact ha0 ((ofNat64_eq_zero_iff ha64).mp (beq_iff_eq.mp h))
      apply run_condBr_false
      · exact hBr20
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [rawHeapBuf_ne_zero m.Block aPtr ha0]
      refine Entails.trans (by sep_rw [drop_pure (aPtr ≠ 0#64)]; exact Entails.rfl) ?_
      prog_enter
      repeat prog_pure
      refine Entails.trans (by sep_frame; exact Entails.rfl)
        (run_call_dealloc m aPtr aCap pa2 sa2 _ hpl.storesDrop hrt hm (by omega) ha_ne
          (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) ?_)
      dsimp only [runWpOps, wpOps]; prog_term
      exact Entails.trans (by sep_cancel) hB22

/-- Top-level `libsignal_cli::run` contract specialized to `Natural/Bug39`'s early-error path
(`0-sorry`, layout-independent over `CliAllPlacement`). -/
theorem nat39_cli_run_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hread_existing : ∀ sretP pathP dqF dqP ent pBs cBs pa sa,
      AbiCallOk onExit (pl.symAddr readFileSym) ctx
        (readFileExistingSpec m sretP pathP dqF dqP ent pBs cBs pa sa))
    (haddr_ok : ∀ sretP strP dq bs pa sa,
      AbiCallOk onExit (pl.atomAddr addressAtom.id) ctx
        (cliAddressSpec m sretP strP dq bs pa sa))
    (smTryFrom_err_ok : ∀ sretP sliceP dq bs,
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (nat39SmTryFromErrSpec m.Block sretP sliceP dq bs))
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (call : CliCallVal) (st : StoresState) (input tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunSpec m nat39RunDom nat39RunEval nat39RunPhys nat39RunSlots
        (nat39RunStack m) abortEnv sretPtr callPtr storesPtr inputPtr nextPtr
        dqIn dqFs dqTape tree call st input tape physAvail slotsAvail) := by
  let maxCallee := 17168 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed
  let postErr : SepProp :=
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - nat39RunPhys input.length ≤ pa ∧ slotsAvail - nat39RunSlots input.length ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        ⌜args = [Val.int .w64 sretPtr, Val.int .w64 callPtr, Val.int .w64 storesPtr,
          Val.int .w64 inputPtr, Val.int .w64 (BitVec.ofNat 64 input.length)] ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
          callPtr ≠ 0#64 ∧ callPtr.toNat % 8 = 0 ∧ callPtr.toNat + 56 ≤ 2 ^ 64 ∧
          storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
          inputPtr.toNat + input.length ≤ 2 ^ 64 ∧ input.length < 2 ^ 30 ∧
          nat39RunDom tree call st input tape ∧
          nat39RunPhys input.length ≤ physAvail ∧ nat39RunSlots input.length ≤ slotsAvail⌝ ∗
        ctx ∗ ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full call ∗
        StoresOwn pl m.Block storesPtr .full st ∗ ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
      post := fun _ _ => postErr }
  have hCode : ctx ⊢ CodeAtomLoaded cliRunAtom pl :=
    Entails.trans (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_mainCore hctx)
      (by unfold LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCoreLoadedCtx
                 LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliMainCodeCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliRunAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (fun off => hpl.hrm.no_veneers cliRunAtom.id off))
  have hRun := abiCallOk_of_run_wpBlock (onExit := onExit) (pl := pl) (ctx := ctx)
    maxCallee v4Spec hCode hVen (fun args ab hAb => by
      dsimp only [v4Spec]
      refine pure_l fun ⟨hargs, _, _, hsret, _, _, _, _, _, hstores, hin_bnd, hin_lt, hdom,
        hphys_req, hslots_req⟩ => ?_
      subst hargs
      rcases hdom with ⟨hin_cap, hid_nil, hvr_id, ⟨addrBs, hent_addr, hcap_addr, hutf_addr, hparse_some⟩,
        ⟨rName, rDev, body, hcall_eq, hin_eq, hbody_ge9, hbody_nib⟩⟩
      subst hcall_eq hin_eq
      refine Entails.trans (by sep_perm)
        (nat39_b0_entry_ok m hpl hctx hrt hm hread_existing haddr_ok smTryFrom_err_ok
          sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape tree
          rName rDev st body tape physAvail slotsAvail hAb hsret hstores hin_bnd hin_lt
          hin_cap hid_nil hvr_id addrBs hent_addr hcap_addr hutf_addr hparse_some
          hbody_ge9 hbody_nib hphys_req hslots_req (by dsimp only [maxCallee]; omega) ?_)
      intro pa sa hpa hsa
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine sepConj_mono_right (ptsToUninit (ab 0) 10736) ?_
      dsimp only [postErr]
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine Entails.trans ?_ (sepExists_intro _ nextPtr)
      refine Entails.trans ?_ (sepExists_intro _ tape)
      exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_perm))
  refine abiCallOk_absorb_ctx (hRun.conseq
    (by dsimp only [cliRunSpec, nat39RunStack, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, cliRunHintsSplit,
          GeneratedLean.VDec.CliV5MainRunDecomp.cliRun_hints, maxCallee]; omega)
    (fun rb => by
      dsimp only [cliRunSpec, nat39RunEval, HrmEval.isPanic,
        ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, ProofLib.Arm64.V4.readCallConvArgs, cliRun_cc]
      simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
      rw [← sepConj_assoc, AtomSep.sepConj_comm ctx, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4,
        hs1, hs2, hs3, hc1, hc2, hc3, hst1, hst2, hst3, hin1, hin2, _, hdom, hp, hs⟩ => ?_
      refine pure_sepConj_intro_left ⟨?_, hs1, hs2, hs3, hc1, hc2, hc3, hst1, hst2, hst3,
        hin1, hin2, hdom, hp, hs⟩ (by sep_perm)
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
        Val.int .w64 rb.x3, Val.int .w64 rb.x4] = _
      rw [hx0, hx1, hx2, hx3, hx4])
    (fun _ _ => by
      dsimp only [cliRunSpec, nat39RunEval, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, postErr]
      exact Entails.rfl))

end BugInjection.Proofs.Computational.NatTail.Nat39CliRun
