/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain3 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse3
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Common.V5Kit
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseAlloc4Decomp
import GeneratedLean.VDec.CliV5MainDecomp

/-!
# `libsignal-cli` Whole-Function V5 `main` Proof (`init`/`send`/`recv`) (`Cli.MainExecMain4`)

Verifies `mainAtom` (`libsignal-cli` `main`, 1,026 instructions) on all well-shaped
`init`/`send`/`recv` command lines (`v : ValidCliArgv`) using ProofLib V5 (`BufReaches` / `wpFnTerm`
on `GeneratedLean.VDec.CliV5MainDecomp.cliMain_l2`), aligned to `v0.92.0` `FsTree`, establishing
`cli_exec_main_atom_ok` and `cli_exec_main_ok` and re-exporting `cliMainSpec` and
`cli_exec_main_malformed_ok` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain4

export LibsignalBinary.Proofs.Cli.MainExecMain3 (
  cliMainSym BoundedRunDom mainCalleeDeps_mono_ctx cliMainPost cliMainSpec
)
export LibsignalBinary.Proofs.Cli.MainExecMain3 (
  cliMainSpec_frameX16 cliMainSpec_frameX30
)
export LibsignalBinary.Proofs.Cli.MainExecParse (
  cliMainMalformedSpec cliMainMalformedSpec_frameX16 cliMainMalformedSpec_frameX30
  cli_exec_main_malformed_ok
)

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk CodeAtomLoaded MachineRegs emp ptsTo ptsToU64 ptsToUninit ptsTo_append fdCredit fdCredit_add fsTreeOwn stdinStream stdoutStream stderrStream cStringOfBytes pers_dup pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_elim sepExists_intro bupd_mono)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId V4Fn V4CallSpec wpBlockTerm)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall leBytes64_len)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64Loc arm64V4Arch FrameChunksAbLayout aapcs64CallConv aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ProgLinked_empty arm64ProgLinked_add mkV4SretSpec aapcs64GprVals abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret wpBlockTerm_frame wpBlockTerm_frame_r wpBlockTerm_mono_sep)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym doReserveGrowSpec rawVecGrowCapGen)
open LibsignalBinary.Proofs.Runtime.Defs (stdioOpenTok stdioOpenTok_intro openatCap openatCap_intro cstrPaddedPtsTo strlenPaddedSpec utf8Validate FromUtf8ResultOwn fromUtf8Spec)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState nextGlobalAtom leftGlobalAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (parseCliAddress CliAddressOwn CliOptAddressOwn CliCallVal CliCallOwn DirEntrySliceOwn DirOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval DirChanges cliRunSpec cliRunAtom cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx readStdinSym readFileSym writeFileSym writeStdoutSym writeStdoutSpec write_stdout_sym_ok)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf writeFileTree writeFileOkSpec readStdinSpec mallocPhysCost_le_io_step mallocSlotsCost_le_io_step reallocPhysCost_le_io_step reallocSlotsCost_le_io_step file_cap_le_max_malloc_req bv_add_nat64)
open LibsignalBinary.Proofs.Cli.Io (read_stdin_sym_ok write_file_ok_sym_ok)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliDoReserveAtom cliTryAllocateInAtom cliTryAllocateInFreshSpec cli_do_reserve_grow_atom_ok cli_try_allocate_in_fresh_atom_ok ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath identitiesDirBytes signedPreKeysDirBytes oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.MainExecDefs (addressAtom cliAddressAllocLen cliAddressSpec coinsPathBytes pubDirBytes CommitEntryValid CommitDirValid commitDirTree totalStoresEntries commitStoresTree CommitStoresValid COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS COMMIT_PHYS COMMIT_SLOTS mainValidPhys mainValidSlots mainStackNeed MainCalleeDeps DirHeapOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (printableAsciiArg_bytesOfString utf8Validate_eq_none_of_ascii argvFitsInitialStack_count_and_len CliArgvCstrsOwn cliArgvCstrsOwn_getElem cliArgvCstrsOwn_slice_ptsTo sliceDescsBytes sliceDescsBytes_length sliceDescsBytes_cons MainCstrBufOwn MainStrVecOwn mainCstrBufOwn_dealloc mainStrVecOwn_dealloc)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (sliceDescsBytes_head_drop1 sliceDescsBytes_take1 sliceDescsBytes_two)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (split_frame_argv_collect)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn vecHeapOwn_dealloc rustVecU8Own_to_vecHeapOwn cliAddressOwn_to_words)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv pairs_eq_of_len2 pairs_eq_of_len3 cliAddressAllocLen_le optAllocPhysCost_le_io_step optAllocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (rawVecGrowCapGen_le_bound DirEntryRest dirEntry_borrow dirEntry_restore dirHeapOwn_nil)
open LibsignalBinary.Proofs.Cli.MainExecCommit (dirOwn_open_hdr5 dirHdr5_to_uninit dirEntrySliceOwn_append commitDirTree_nil commitDirTree_cons)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (ctx_dup ctx_pure_and rodata_extract Cst16Pure Cst16Ro rodata_cst16_all pack_empty_stores_at_310 storesSimdBytes storesSimdBytes_length StoresRelocInv storesOwn_to_simdBytes storesOwn_of_simdBytes)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (MAX_SEND_PLAINTEXT orr_hi32_lo32 ofNat64_eq_zero msb_ofNat_false_of_lt ofNat_add_one_ne_zero rustVecU8Buf_len_le_cap rustVecU8Buf_leak_persist RustVecU8BufTail rustVecU8Buf_open_ptsTo rustVecU8Buf_close_ptsTo CallHeapAt678 pack_callOwn_at_78)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsTreeValid CoinsSretPost readFileCoinsSpec read_file_coins_sym_ok)
open LibsignalBinary.Proofs.Cli.MainExecMain3 (validEffInput validWithinStdinCap validIsSend effInput_cost_le cliMainWillPanic)
open LibsignalBinary.Proofs.Common.V5Kit (regsOfGpr gprPre gprPost0 gprPost1 sretPre sretPost symAddrOfHints symAddrOfHints_callee symAddrOfHints_sym symAddrOfHints_dataRef resolveTarget_sym_zero resolveTarget_atom_zero noAllocShimV4Spec fnSpecAt_noAllocShimV4 allocV4Spec fnSpecAt_allocV4 deallocV4Spec fnSpecAt_deallocV4 dealloc_no_refund_ok memcpyV4Spec fnSpecAt_memcpyV4 ptr_add_bnd ptr_add_al ptr_add_ne_zero ptsToUninit_eq_segs uninitSegs segsSum bupd_forget_u64 bupd_forget_bytes bupd_uninit_merge entails_bupd_sep_pair bupd_elim_l)
open LibsignalBinary.Generated.Cli (mainAtom cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst16_off80Atom cst16_off90Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom lanon_003f00a79e91920624d59726495b7b90_97Atom)
open GeneratedLean.VDec.CliV5ParseAlloc4Decomp (cliParseAlloc4_l2 cliParseAlloc4_hints cliParseAlloc4_cc cliParseAlloc4_ccTable cliParseAlloc4_lowerSoundWith)
open GeneratedLean.VDec.CliV5MainDecomp (cliMain_l2 cliMain_hints cliMain_cc cliMain_ccTable cliMain_lowerSoundWith)

/-! ## 0. Shared Abbreviations & Small Helpers -/

private theorem bv64_canon_bnd {a r : BitVec 64} {n off m : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : off + m ≤ n) : a.toNat + m ≤ 2 ^ 64 := by
  subst ha; have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_canon_al {a r : BitVec 64} {n off d d' : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hal : r.toNat % d' = 0)
    (hr : r.toNat + n ≤ 2 ^ 64)
    (hd : 0 < d ∧ d' % d = 0 ∧ off % d = 0 ∧ off ≤ n) : a.toNat % d = 0 := by
  subst ha; have := r.isLt; rcases hd with ⟨hd0, hdd, hoff, hle⟩
  have h1 : r.toNat % d = 0 := by
    have hq : r.toNat = d' * (r.toNat / d') := by have := Nat.div_add_mod r.toNat d'; omega
    have hq2 : d' = d * (d' / d) := by have := Nat.div_add_mod d' d; omega
    rw [hq, hq2, Nat.mul_assoc]; exact Nat.mul_mod_right d _
  by_cases hoff_lt : off < 2 ^ 64
  · by_cases hsum : r.toNat + off < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum,
          Nat.add_mod, h1, hoff]; simp
    · have heq : r.toNat + off = 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, heq, Nat.mod_self, Nat.zero_mod]
  · have hEq : off = 2 ^ 64 := by omega
    have hr0 : r.toNat = 0 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEq, hr0]; simp

private theorem bv64_canon_nz {a r : BitVec 64} {n off : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : 0 < off ∧ off < n) : a ≠ 0#64 := by
  subst ha; intro h
  have ht : (r + BitVec.ofNat 64 off).toNat = 0 := by rw [h]; rfl
  have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

private theorem bv64_canon_nz_of_ne {a r : BitVec 64}
    (ha : a = r + BitVec.ofNat 64 0) (hr : r ≠ 0#64) : a ≠ 0#64 := by
  rw [ha, BitVec.add_zero]; exact hr

private theorem sep_pull_here_r {x a : SepProp} : x ∗ a = a ∗ x :=
  AtomSep.sepConj_comm x a

private theorem sep_pull_right {x Q a R : SepProp} (h : Q = a ∗ R) : x ∗ Q = a ∗ (x ∗ R) := by
  rw [h, ← AtomSep.sepConj_assoc, AtomSep.sepConj_comm x a, AtomSep.sepConj_assoc]

private theorem sep_pull_left {Q y a R : SepProp} (h : Q = a ∗ R) : Q ∗ y = a ∗ (R ∗ y) := by
  rw [h, AtomSep.sepConj_assoc]

private theorem sep_congr_r {a P Q : SepProp} (h : P = Q) : a ∗ P = a ∗ Q :=
  congrArg (AtomSep.sepConj a) h

private inductive FastSepTree where
  | emp
  | leaf (p : SepProp)
  | node (l r : FastSepTree)

private def FastSepTree.eval : FastSepTree → SepProp
  | .emp => AtomSep.emp
  | .leaf p => p
  | .node l r => l.eval ∗ r.eval

private def FastSepTree.flatAcc : FastSepTree → List SepProp → List SepProp
  | .emp, acc => acc
  | .leaf p, acc => p :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

private def fastSepListEval : List SepProp → SepProp
  | [] => AtomSep.emp
  | [p] => p
  | p :: ps => p ∗ fastSepListEval ps

private theorem fastSepListEval_cons (p : SepProp) (ps : List SepProp) :
    fastSepListEval (p :: ps) = p ∗ fastSepListEval ps := by
  cases ps with
  | nil => exact (AtomSep.sepConj_emp p).symm
  | cons _ _ => rfl

private theorem fastSepTree_eval_flatAcc (t : FastSepTree) (acc : List SepProp) :
    fastSepListEval (t.flatAcc acc) = t.eval ∗ fastSepListEval acc := by
  induction t generalizing acc with
  | emp => exact (AtomSep.emp_sepConj _).symm
  | leaf p => exact fastSepListEval_cons p acc
  | node l r ihl ihr =>
    dsimp only [FastSepTree.flatAcc, FastSepTree.eval]
    rw [ihl, ihr, AtomSep.sepConj_assoc]

private theorem fastSepTree_reassoc {t1 t2 : FastSepTree}
    (h : t1.flatAcc [] = t2.flatAcc []) : t1.eval = t2.eval := by
  have h1 := fastSepTree_eval_flatAcc t1 []
  have h2 := fastSepTree_eval_flatAcc t2 []
  rw [h] at h1
  have h3 : t1.eval ∗ emp = t2.eval ∗ emp := h1.symm.trans h2
  rwa [AtomSep.sepConj_emp, AtomSep.sepConj_emp] at h3

private theorem fast_cancel_frame {P Q R : SepProp} (hPerm : P = Q ∗ R) : P ⊢ Q :=
  Entails.trans (Entails.of_eq hPerm) (AtomSep.sepConj_elim_left Q R)

private theorem nat_le_of_two_mul_sub {k a a1 : Nat} (h : 2 * k ≤ a) (h1 : a - k ≤ a1) : k ≤ a1 := by omega
private theorem nat_add3_of_two_mul_sub {k r c a a1 : Nat} (h : 2 * k + r + c ≤ a) (h1 : a - k ≤ a1) : k + r + c ≤ a1 := by omega
private theorem nat_sub_two_mul {k a a1 a' : Nat} (h1 : a - k ≤ a1) (h2 : a1 - k ≤ a') : a - 2 * k ≤ a' := by omega
private theorem nat_sub_two_mul_sub {k r a a1 a' : Nat} (h1 : a - k ≤ a1) (h2 : a1 - k - r ≤ a') : a - 2 * k - r ≤ a' := by omega
private theorem nat_sub_two_mul_sub2 {k r c a a1 a' : Nat} (h1 : a - k ≤ a1) (h2 : a1 - k - r - c ≤ a') : a - 2 * k - r - c ≤ a' := by omega
private theorem nat_sub3_mono {k r c1 c a a1 a' : Nat} (h1 : a - k ≤ a1) (h2 : a1 - r - c1 ≤ a') (hc : c1 ≤ c) : a - k - r - c ≤ a' := by omega
private theorem nat_sub3_mono_add {k r c1 c a a1 a' : Nat} (h1 : a - k ≤ a1) (h2 : a1 - (r + c1) ≤ a') (hc : c1 ≤ c) : a - k - r - c ≤ a' := by omega
private theorem nat_le_of_two_mul {k a : Nat} (h : 2 * k ≤ a) : k ≤ a := by omega
private theorem nat_add3_of_two_mul {k r c a : Nat} (h : 2 * k + r + c ≤ a) : k + r + c ≤ a := by omega
private theorem nat_sub_le_sub_two_mul {k a a' : Nat} (h : a - k ≤ a') : a - 2 * k ≤ a' := by omega
private theorem nat_sub_le_sub_two_mul_sub {k r a a' : Nat} (h : a - k - r ≤ a') : a - 2 * k - r ≤ a' := by omega
private theorem nat_sub_le_sub_two_mul_sub2 {k r c a a' : Nat} (h : a - k - r - c ≤ a') : a - 2 * k - r - c ≤ a' := by omega
private theorem nat_valid_2io {s io r c tot pa2 : Nat} (ht : 4 * s + 2 * io + r + c ≤ tot) (h2 : tot - 4 * s ≤ pa2) : 2 * io ≤ pa2 := by omega
private theorem nat_valid_run {s io r r' c tot pa2 : Nat} (ht : 4 * s + 2 * io + r + c ≤ tot) (hr : r' ≤ r) (h2 : tot - 4 * s ≤ pa2) : 2 * io + r' + c ≤ pa2 := by omega
private theorem nat_valid_over {s io r c tot pa2 pa' : Nat} (h2 : tot - 4 * s ≤ pa2) (h' : pa2 - 2 * io ≤ pa') : tot - (4 * s + 2 * io + r + c) ≤ pa' := by omega
private theorem nat_valid_err {s io r r' c tot pa2 pa' : Nat} (hr : r' ≤ r) (h2 : tot - 4 * s ≤ pa2) (h' : pa2 - 2 * io - r' ≤ pa') : tot - (4 * s + 2 * io + r + c) ≤ pa' := by omega
private theorem nat_valid_ok {s io r r' c tot pa2 pa' : Nat} (hr : r' ≤ r) (h2 : tot - 4 * s ≤ pa2) (h' : pa2 - 2 * io - r' - c ≤ pa') : tot - (4 * s + 2 * io + r + c) ≤ pa' := by omega
private theorem nat_valid_exit {s io r c tot pa1 : Nat} (h1 : tot - 3 * s ≤ pa1) : tot - (4 * s + 2 * io + r + c) ≤ pa1 := by omega
private theorem nat_valid_step1 {s io r c tot pa1 cost : Nat} (ht : 4 * s + 2 * io + r + c ≤ tot) (h1 : tot - s ≤ pa1) (hc : cost ≤ s) : cost ≤ pa1 := by omega
private theorem nat_valid_step2 {s io r c tot pa cost : Nat} (ht : 4 * s + 2 * io + r + c ≤ tot) (h2 : tot - 2 * s ≤ pa) (hc : cost ≤ s) : cost ≤ pa := by omega
private theorem nat_valid_step3 {s io r c tot pa1 cost : Nat} (ht : 4 * s + 2 * io + r + c ≤ tot) (h3 : tot - 3 * s ≤ pa1) (hc : cost ≤ s) : cost ≤ pa1 := by omega
private theorem nat_sub_step1 {s tot pa1 cost : Nat} (h1 : tot - s ≤ pa1) (hc : cost ≤ s) : tot - 2 * s ≤ pa1 - cost := by omega
private theorem nat_sub_step {s tot pa cost k : Nat} (hcur : tot - k * s ≤ pa) (hc : cost ≤ s) : tot - (k + 1) * s ≤ pa - cost := by
  rw [Nat.add_mul, Nat.one_mul]; omega

section FastLocalTactics
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkBv64OfNat (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    else if e.isAppOfArity ``Nat.succ 1 then return (← getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else if e.isAppOfArity ``HAdd.hAdd 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.add 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``HSub.hSub 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.sub 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``HMul.hMul 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a * b)
      | _, _ => return none
    else if e.isAppOfArity ``HPow.hPow 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => if b ≤ 64 then return some (a ^ b) else return none
      | _, _ => return none
    else return none

private meta def getBv64Lit? (e : Expr) : MetaM (Option UInt64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    return (← getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then return (← getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then return (← getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else return none
  else return none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k ← getBv64Lit? rhs then
      let (root, k0, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 then return (root, k0, hVal)
  return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def matchToNatBound? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``LE.le 4 then return none
  let lhs := (ty.getArg! 2).cleanupAnnotations
  let rhs := (ty.getArg! 3).cleanupAnnotations
  let some rVal ← getNatLit? rhs | return none
  if rVal != (2 ^ 64 : Nat) then return none
  if !lhs.isAppOfArity ``HAdd.hAdd 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let mE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some m ← getNatLit? mE | return none
  return some (a.getArg! 1, m)

private meta def matchToNatMod0? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``Eq 3 then return none
  let lhs := (ty.getArg! 1).cleanupAnnotations
  let rhs := (ty.getArg! 2).cleanupAnnotations
  let some 0 ← getNatLit? rhs | return none
  if !lhs.isAppOfArity ``HMod.hMod 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let dE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some d ← getNatLit? dE | return none
  return some (a.getArg! 1, d)

private meta def matchBv64Ne0? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.cleanupAnnotations
  if ty.isAppOfArity ``Ne 3 then
    let a := ty.getArg! 1; let b := ty.getArg! 2
    if let some 0 ← getBv64Lit? b then return some a
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      let a := inner.getArg! 1; let b := inner.getArg! 2
      if let some 0 ← getBv64Lit? b then return some a
  return none

private meta def fastBvCore : TacticM Bool := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.hasFVar then
    if let some prf ← try some <$> mkDecideProof ty catch _ => pure none then
      mvarId.assign prf; setGoals []; return true
  if ty.isAppOfArity ``Eq 3 then
    let eqTy := (ty.getArg! 0).cleanupAnnotations
    let lhs := (ty.getArg! 1).cleanupAnnotations; let rhs := (ty.getArg! 2).cleanupAnnotations
    if ← withReducible (isDefEq eqTy bv64Ty) then
      if lhs == rhs then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
      if lhs.isAppOfArity ``HAdd.hAdd 6 && rhs.isAppOfArity ``HAdd.hAdd 6 then
        let l1 := (lhs.getArg! 4).cleanupAnnotations; let l2 := (lhs.getArg! 5).cleanupAnnotations
        let r1 := (rhs.getArg! 4).cleanupAnnotations; let r2 := (rhs.getArg! 5).cleanupAnnotations
        if l1.isAppOfArity ``HAdd.hAdd 6 && r2.isAppOfArity ``HAdd.hAdd 6 then
          if (← withReducible (isDefEq (l1.getArg! 4) r1)) &&
             (← withReducible (isDefEq (l1.getArg! 5) (r2.getArg! 4))) &&
             (← withReducible (isDefEq l2 (r2.getArg! 5))) then
            mvarId.assign (mkApp4 (mkConst ``BitVec.add_assoc) (mkNatLit 64) r1 (r2.getArg! 4) (r2.getArg! 5))
            setGoals []; return true
        if l2.isAppOfArity ``HAdd.hAdd 6 && r1.isAppOfArity ``HAdd.hAdd 6 then
          if (← withReducible (isDefEq l1 (r1.getArg! 4))) &&
             (← withReducible (isDefEq (l2.getArg! 4) (r1.getArg! 5))) &&
             (← withReducible (isDefEq (l2.getArg! 5) r2)) then
            let hAssoc := mkApp4 (mkConst ``BitVec.add_assoc) (mkNatLit 64) l1 (l2.getArg! 4) (l2.getArg! 5)
            mvarId.assign (mkApp4 (mkConst ``Eq.symm [Level.one]) bv64Ty rhs lhs hAssoc)
            setGoals []; return true
      let (rL, oL, hL) ← canonBv64 lhs
      let (rR, oR, hR) ← canonBv64 rhs
      if oL == oR then
        if ← withReducible (isDefEq rL rR) then
          mvarId.assign (mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
            lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL))
          setGoals []; return true
      if ← withReducible (isDefEq lhs rhs) then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
  if let some (addr, m) ← matchToNatBound? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
        if off + m ≤ n then
          if ← withReducible (isDefEq rHyp root) then
            let hk ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit off, mkNatLit m], mkNatLit n])
            mvarId.assign (mkAppN (mkConst ``bv64_canon_bnd)
              #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit m, hCanon, ldecl.toExpr, hk])
            setGoals []; return true
  if let some (addr, d) ← matchToNatMod0? ty then
    if d > 0 then
      let (root, offBv, hCanon) ← canonBv64 addr
      let off := offBv.toNat
      if off % d == 0 then
        let mut hal? : Option (Expr × Nat × Expr) := none
        let mut hbnd? : Option (Expr × Nat × Expr) := none
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let lty ← instantiateMVars ldecl.type
          if hal?.isNone then
            if let some (rHyp, d') ← matchToNatMod0? lty then
              if d' % d == 0 then
                if ← withReducible (isDefEq rHyp root) then
                  hal? := some (rHyp, d', ldecl.toExpr)
          if hbnd?.isNone then
            if let some (rHyp, n) ← matchToNatBound? lty then
              if off ≤ n then
                if ← withReducible (isDefEq rHyp root) then
                  hbnd? := some (rHyp, n, ldecl.toExpr)
        if let (some (rHyp, d', halE), some (_, n, hbndE)) := (hal?, hbnd?) then
          let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d]
          let p2 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit d', mkNatLit d]) (mkNatLit 0)
          let p3 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit off, mkNatLit d]) (mkNatLit 0)
          let p4 ← mkAppM ``LE.le #[mkNatLit off, mkNatLit n]
          let hdProp ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, ← mkAppM ``And #[p3, p4]]]
          let hdPrf ← mkDecideProof hdProp
          mvarId.assign (mkAppN (mkConst ``bv64_canon_al)
            #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit d, mkNatLit d', hCanon, halE, hbndE, hdPrf])
          setGoals []; return true
  if let some addr ← matchBv64Ne0? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    if off > 0 then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
          if off < n then
            if ← withReducible (isDefEq rHyp root) then
              let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit off]
              let p2 ← mkAppM ``LT.lt #[mkNatLit off, mkNatLit n]
              let hkPrf ← mkDecideProof (← mkAppM ``And #[p1, p2])
              mvarId.assign (mkAppN (mkConst ``bv64_canon_nz)
                #[addr, rHyp, mkNatLit n, mkNatLit off, hCanon, ldecl.toExpr, hkPrf])
              setGoals []; return true
    else
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some rHyp ← matchBv64Ne0? (← instantiateMVars ldecl.type) then
          if ← withReducible (isDefEq rHyp root) then
            mvarId.assign (mkAppN (mkConst ``bv64_canon_nz_of_ne) #[addr, rHyp, hCanon, ldecl.toExpr])
            setGoals []; return true
  return false

private meta def fastBvTac : TacticM Unit := do
  if ← fastBvCore then return
  evalTactic (← `(tactic| bv_omega))

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then acc
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def sepDepth (e : Expr) : Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    1 + Nat.max (sepDepth (e.getArg! 0)) (sepDepth (e.getArg! 1))
  else 0

private meta partial def hasEmpAtom (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then true
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    hasEmpAtom (e.getArg! 0) || hasEmpAtom (e.getArg! 1)
  else false

private meta partial def rawFastSepTree (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``FastSepTree.node) (rawFastSepTree (e.getArg! 0)) (rawFastSepTree (e.getArg! 1))
  else mkApp (mkConst ``FastSepTree.leaf) e

private meta partial def balFastSepTree (atoms : Array Expr) (lo hi : Nat) : Expr × Expr :=
  if lo + 1 ≥ hi then
    let a := atoms[lo]!
    (mkApp (mkConst ``FastSepTree.leaf) a, a)
  else
    let mid := (lo + hi) / 2
    let (tl, el) := balFastSepTree atoms lo mid
    let (tr, er) := balFastSepTree atoms mid hi
    (mkApp2 (mkConst ``FastSepTree.node) tl tr, mkSepConj el er)

private meta def mkSepListExpr (atoms : Array Expr) : Expr :=
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) sepPropTy a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy)

private meta def balanceSepTree (P : Expr) : Expr × Expr :=
  let atoms := collectSepAtoms P
  if atoms.size == 0 then
    if P.isConstOf ``AtomSep.emp then (P, mkEqRefl sepPropTy P)
    else
      let t1 := rawFastSepTree P
      let t2 := mkConst ``FastSepTree.emp
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr #[]))
      (mkConst ``AtomSep.emp, hEq)
  else if atoms.size == 1 && !hasEmpAtom P then (P, mkEqRefl sepPropTy P)
  else
    let t1 := rawFastSepTree P
    let (t2, Pbal) := balFastSepTree atoms 0 atoms.size
    let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
    let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr atoms))
    (Pbal, hEq)

private meta partial def pullSingleAtomEqAux (useDefEq : Bool) (P target : Expr) :
    MetaM (Option (Option Expr × Expr)) := do
  let P := P.cleanupAnnotations
  if P == target then
    return some (none, mkEqRefl sepPropTy P)
  if P.isAppOfArity ``AtomSep.sepConj 2 then
    let l := P.getArg! 0; let r := P.getArg! 1
    match ← pullSingleAtomEqAux useDefEq l target with
    | some (none, _) => return some (some r, mkEqRefl sepPropTy P)
    | some (some lRem, hL) =>
      return some (some (mkSepConj lRem r),
        mkApp5 (mkConst ``sep_pull_left) l r target lRem hL)
    | none =>
      match ← pullSingleAtomEqAux useDefEq r target with
      | some (none, _) => return some (some l, mkApp2 (mkConst ``sep_pull_here_r) l r)
      | some (some rRem, hR) =>
        return some (some (mkSepConj l rRem),
          mkApp5 (mkConst ``sep_pull_right) l r target rRem hR)
      | none => return none
  else if useDefEq then
    if ← withReducible (isDefEq P target) then
      return some (none, mkEqRefl sepPropTy P)
    else return none
  else return none

private meta def pullSingleAtomEq (P target : Expr) : MetaM (Option (Option Expr × Expr)) := do
  if let some res ← pullSingleAtomEqAux false P target then return some res
  pullSingleAtomEqAux true P target

private meta def eqTransOpt (a b c : Expr) (hab? : Option Expr) (hbc : Expr) : Expr :=
  match hab? with
  | none => hbc
  | some hab =>
    if hbc.isAppOfArity ``Eq.refl 2 then hab
    else mkEqTrans sepPropTy a b c hab hbc

private meta partial def collectQTargets (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr × Option Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then return some (acc, none)
  if e.isMVar then return some (acc, some e)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let l := e.getArg! 0; let r := e.getArg! 1
    let some (acc1, mvL) ← collectQTargets l acc | return none
    if mvL.isSome then return none
    collectQTargets r acc1
  else return some (acc.push e, none)

private meta partial def rawFastSepTreeWithStop (e : Expr) (stopLeaf? : Option Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else match stopLeaf? with
  | some s =>
    if e == s then mkApp (mkConst ``FastSepTree.leaf) e
    else if e.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``FastSepTree.node)
        (rawFastSepTreeWithStop (e.getArg! 0) stopLeaf?)
        (rawFastSepTreeWithStop (e.getArg! 1) stopLeaf?)
    else mkApp (mkConst ``FastSepTree.leaf) e
  | none => rawFastSepTree e

private meta partial def pullSeqEq (cur : Expr) (targets : List Expr) (tailMv? : Option Expr) :
    MetaM (Option (Expr × Expr × Option Expr)) := do
  match targets with
  | [] =>
    match tailMv? with
    | some mv =>
      if ← isDefEq mv cur then return some (cur, mkEqRefl sepPropTy cur, some cur)
      else return none
    | none =>
      if cur.isConstOf ``AtomSep.emp then return some (cur, mkEqRefl sepPropTy cur, none)
      else return none
  | [t] =>
    match tailMv? with
    | none =>
      let some (none, hEq) ← pullSingleAtomEq cur t | return none
      return some (t, hEq, none)
    | some mv =>
      let some (rem?, hEq) ← pullSingleAtomEq cur t | return none
      match rem? with
      | some rem =>
        if ← isDefEq mv rem then return some (mkSepConj t rem, hEq, some rem)
        else return none
      | none =>
        let empE := mkConst ``AtomSep.emp
        if ← isDefEq mv empE then
          let hEmp := mkApp (mkConst ``AtomSep.sepConj_emp) t
          let hSym := mkApp4 (mkConst ``Eq.symm [Level.one]) sepPropTy (mkSepConj t empE) t hEmp
          let hFull := if hEq.isAppOfArity ``Eq.refl 2 then hSym
            else mkEqTrans sepPropTy cur t (mkSepConj t empE) hEq hSym
          return some (mkSepConj t empE, hFull, none)
        else return none
  | t :: rest =>
    let some (some rem, h1) ← pullSingleAtomEq cur t | return none
    let some (rhsRest, h2, remLeaf?) ← pullSeqEq rem rest tailMv? | return none
    let rhs := mkSepConj t rhsRest
    let hFull := if h2.isAppOfArity ``Eq.refl 2 then h1
      else mkEqTrans sepPropTy cur (mkSepConj t rem) rhs h1
        (mkApp4 (mkConst ``sep_congr_r) t rem rhsRest h2)
    return some (rhs, hFull, remLeaf?)

private meta def proveFastSepPermEq? (P Q : Expr) : MetaM (Option Expr) := do
  let P := (← instantiateMVars P).cleanupAnnotations
  let Q := (← instantiateMVars Q).cleanupAnnotations
  if P == Q then return some (mkEqRefl sepPropTy P)
  let some (qTargets, tailMv?) ← collectQTargets Q | return none
  if tailMv?.isNone then
    let pAtoms := collectSepAtoms P
    if pAtoms == qTargets then
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      return some (mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (rawFastSepTree Q)
        (mkEqRefl listSepTy (mkSepListExpr pAtoms)))
  let needBal := hasEmpAtom P || (sepDepth P > 10 && qTargets.size ≥ 2)
  let (P0, hBal?) := if needBal then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  let some (rhsRA, hSeq, remLeaf?) ← pullSeqEq P0 qTargets.toList tailMv? | return none
  let h1 := eqTransOpt P P0 rhsRA hBal? hSeq
  let Q' := (← instantiateMVars Q).cleanupAnnotations
  if rhsRA == Q' then return some h1
  let flatArr := match remLeaf? with | some r => qTargets.push r | none => qTargets
  let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
  let t1 := rawFastSepTreeWithStop rhsRA remLeaf?
  let t2 := rawFastSepTreeWithStop Q' remLeaf?
  let hRe := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr flatArr))
  return some (mkEqTrans sepPropTy P rhsRA Q' h1 hRe)

private meta def fastSepPermTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  else if ty.isAppOfArity ``Eq 3 then
    let P := ty.getArg! 1; let Q := ty.getArg! 2
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign hEq
      setGoals []
      return
  evalTactic (← `(tactic| first | (sep_frame; exact Entails.rfl) | sep_perm))

private meta def fastSepCancelTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q hEq)
      setGoals []
      return
    let mvR ← mkFreshExprMVar (some sepPropTy)
    if let some hEq ← proveFastSepPermEq? P (mkSepConj Q mvR) then
      let R ← instantiateMVars mvR
      mvarId.assign (mkApp4 (mkConst ``fast_cancel_frame) P Q R hEq)
      setGoals []
      return
  evalTactic (← `(tactic| sep_cancel))

end FastLocalTactics

local elab "fast_bv" : tactic => fastBvTac
local elab "v5_fast_perm" : tactic => fastSepPermTac
local elab "v5_fast_cancel" : tactic => fastSepCancelTac

private abbrev coinsRoData (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes

private abbrev dirRoData (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) .discarded identitiesDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) .discarded signedPreKeysDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) .discarded oneTimePreKeysDirBytes ∗
  ptsTo (pl.atomAddr cst8Atom.id) .discarded sessionsDirBytes ∗
  ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) .discarded pubDirBytes

private abbrev dirRoBnd (pl : LinkPlacement) : Prop :=
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id).toNat + 10 ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id).toNat + 15 ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat + 23 ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id).toNat + 26 ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id).toNat + 17 ≤ 2 ^ 64 ∧
  (pl.atomAddr cst8Atom.id).toNat + 8 ≤ 2 ^ 64 ∧
  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id).toNat + 6 ≤ 2 ^ 64

private abbrev mainRoBundle (pl : LinkPlacement) : SepProp :=
  Cst16Ro pl ∗ coinsRoData pl ∗ dirRoData pl

private abbrev commitIoRes (outBs errBs : List (BitVec 8)) : SepProp :=
  stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ stdoutStream outBs ∗ stderrStream errBs

private abbrev postParseStackTail (ab : AllocaId → BitVec 64)
    (w40 w48 w58 : BitVec 64) (slot80 slot96 slot440 : SepProp) : SepProp :=
  ptsToUninit (ab 0) 64 ∗
  ptsToU64 (ab 0 + 64#64) .full w40 ∗ ptsToU64 (ab 0 + 72#64) .full w48 ∗
  slot80 ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗
  slot96 ∗ ptsToUninit (ab 0 + 120#64) 320 ∗
  slot440 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
  ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48

private theorem postParseStackTail_to_uninit (ab : AllocaId → BitVec 64)
    (w40 w48 w58 : BitVec 64) (slot80 slot96 slot440 : SepProp)
    (h80 : slot80 ⊢ |==> ptsToUninit (ab 0 + 80#64) 8)
    (h96 : slot96 ⊢ |==> ptsToUninit (ab 0 + 96#64) 24)
    (h440 : slot440 ⊢ |==> ptsToUninit (ab 0 + 440#64) 24) :
    postParseStackTail ab w40 w48 w58 slot80 slot96 slot440 ⊢ |==> ptsToUninit (ab 0) 1152 := by
  dsimp only [postParseStackTail]
  have h1 : (slot80 ∗ slot96 ∗ slot440) ⊢
      |==> (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 440#64) 24) :=
    entails_bupd_sep_pair h80 (entails_bupd_sep_pair h96 h440)
  refine Entails.trans (by v5_fast_perm : _ ⊢ (slot80 ∗ slot96 ∗ slot440) ∗ _) ?_
  refine Entails.trans (sepConj_mono h1 Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
  v5_forget_uninit

private theorem ab_bnd {ab : AllocaId → BitVec 64} (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (off sz : Nat) (hle : off + sz ≤ 1152) : (ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  ptr_add_bnd (by omega)

private theorem ab_al8 {ab : AllocaId → BitVec 64} (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hab8 : (ab 0).toNat % 8 = 0) (off : Nat) (hlt : off < 1152) (hm : off % 8 = 0) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 :=
  ptr_add_al hab8 hm (by omega)

private theorem ab_nz {ab : AllocaId → BitVec 64} (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (off : Nat) (h1 : 1 ≤ off) (hlt : off < 1152) : ab 0 + BitVec.ofNat 64 off ≠ 0#64 :=
  ptr_add_ne_zero (by omega) (by omega)

private theorem ofNat_beq_zero_false {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false :=
  beq_eq_false_iff_ne.mpr fun h => by have := ofNat64_eq_zero hlt h; omega

private theorem ofNat_bne_zero_true {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n != 0#64) = true :=
  bne_iff_ne.mpr fun h => by have := ofNat64_eq_zero hlt h; omega

private theorem ptsToU64_3_to_uninit (base w0 w1 w2 : BitVec 64) :
    ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗ ptsToU64 (base + 16#64) .full w2 ⊢
      |==> ptsToUninit base 24 :=
  bupd_uninit_merge (bupd_forget_u64 base w0)
    (bupd_uninit_merge (bupd_forget_u64 (base + 8#64) w1) (bupd_forget_u64 (base + 16#64) w2)
      (by fast_bv) rfl (by decide))
    (by fast_bv) rfl (by decide)

private theorem fdCredit_split3 :
    fdCredit (FsState.maxOpenFds - 3) = (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
  rw [← fdCredit_add]; rfl

/-! ## 1. Zero-Capacity `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, V5) -/

private def cliTryAllocateInZeroSpec (sretPtr : BitVec 64)
    (elemAlign elemSize : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = 0#64 ∧
      rb.x2 = BitVec.ofNat 64 elemAlign ∧ rb.x3 = BitVec.ofNat 64 elemSize ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ elemSize < 2 ^ 63 ∧
      (elemAlign = 1 ∨ elemAlign = 2 ∨ elemAlign = 4 ∨ elemAlign = 8 ∨ elemAlign = 16)⌝ ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 elemAlign)

private def taZeroSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr cliTryAllocateInAtom.id

private theorem cli_try_allocate_in_zero_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (elemAlign elemSize : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInZeroSpec sretPtr elemAlign elemSize) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliTryAllocateInAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; v5_fast_cancel)
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (taZeroSymAddr pl) cliParseAlloc4_ccTable
  let stackOf : SymId → Nat := fun s => if s = 2 then 48 else 0
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := cliParseAlloc4_l2, cc := 0,
          abPred := FrameChunksAbLayout cliParseAlloc4_hints.frameSize cliParseAlloc4_hints.chunks })
      ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty (arm64ExtSound_empty _ _ _)) rfl ?_
    intro envCtx _ _ _ hEnvCalls
    have hven : ctx ⊢ AtomVeneersLoaded cliTryAllocateInAtom pl :=
      Entails.trans (by v5_fast_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
    exact cliParseAlloc4_lowerSoundWith onExit pl ctx envCtx 0 (fun d => stackOf d.sym) hcode hven
      (fun d hmem => by
        simp only [cliParseAlloc4_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> exact Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [cliParseAlloc4_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨rfl, by
            simpa [ext, Arm64EnvCtx.empty, taZeroSymAddr, rustNoAllocShimSym] using
              hEnvCalls _ _ _ _ _ hcc hsig hcall⟩
        · exact ⟨rfl, by
            simpa [ext, Arm64EnvCtx.empty, taZeroSymAddr, rustAllocSym] using
              hEnvCalls _ _ _ _ _ hcc hsig hcall⟩)
  let abi := cliTryAllocateInZeroSpec sretPtr elemAlign elemSize
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, cliTryAllocateInZeroSpec, regsOfGpr]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  v5_unpack
  rename_i hp; rcases hp with ⟨hx0, hx1, hx2, hx3, _, _, halignOk⟩
  subst hx0 hx1 hx2 hx3
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul0 : BitVec.ofNat 64 elemSize * 0#64 = 0#64 := by simp
  prog_inline; intro ab _
  dsimp only [List.map]
  wp_erased_enter_l2; prog_steps
  prog_branch_false by simp [ProofLib.V4.evalBinOp]
  wp_erased_enter_l2; prog_steps
  prog_branch_false by
    rw [hmul0, BitVec.ult, decide_eq_false_iff_not]
    have hsub : (0x8000000000000000#64 - BitVec.ofNat 64 elemAlign).toNat = 2 ^ 63 - elemAlign := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal_tn]; change elemAlign ≤ 2 ^ 63; omega), hal_tn]; rfl
    rw [hsub]; change ¬(2 ^ 63 - elemAlign < 0); omega
  wp_erased_enter_l2; prog_steps
  prog_branch_true by simp [hmul0]
  v5_split_uninit x0 into [8, 8, 8]
  rw [show x0 + 16#64 = (x0 + 8#64) + 8#64 by fast_bv]
  wp_erased_enter_l2; prog_steps
  rw [show (x0 + 8#64) + 8#64 = x0 + 16#64 by fast_bv]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, cliTryAllocateInZeroSpec, regsOfGpr]
  sep_frame

/-! ## 2. `CliV5MainDecomp` Symbol Table, External Environment, & Linking -/

private def MAIN_ENTRY_SYM : SymId := 99

private def mainSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s = MAIN_ENTRY_SYM then pl.atomAddr mainAtom.id else symAddrOfHints cliMain_hints pl s

private theorem mainSymAddr_dataRef {pl : LinkPlacement} {k : SymId} {id}
    (h : mainSymAddr pl k = pl.resolveTarget (.atom id 0) 0 - 0#64) :
    mainSymAddr pl k = pl.atomAddr id := by
  rw [h, resolveTarget_atom_zero]; fast_bv

private theorem main_hints_check :
    ((cliMain_hints.callees.map ProofLib.Arm64.V4.Arm64AtomCalleeDesc.sym).Nodup ∧
     (cliMain_hints.syms.map ProofLib.Arm64.V4.Arm64AtomSymDesc.sym).Nodup ∧
     (cliMain_hints.dataRefs.map ProofLib.Arm64.V4.Arm64DataRefDesc.sym).Nodup) ∧
    (cliMain_hints.syms.all (fun s => (cliMain_hints.callees.find? (fun c => c.sym == s.sym)).isNone) = true) ∧
    (cliMain_hints.dataRefs.all (fun r => (cliMain_hints.callees.find? (fun c => c.sym == r.sym)).isNone) = true) ∧
    (cliMain_hints.dataRefs.all (fun r => (cliMain_hints.syms.find? (fun s => s.sym == r.sym)).isNone) = true) ∧
    (cliMain_hints.callees.all (fun d =>
      decide (d.sym ≠ MAIN_ENTRY_SYM) && decide (d.flavor = .sysv) &&
      match d.target with | .sym _ true => false | _ => true) = true) ∧
    (cliMain_hints.syms.all (fun d => decide (d.sym ≠ MAIN_ENTRY_SYM)) = true) ∧
    (cliMain_hints.dataRefs.all (fun d => decide (d.sym ≠ MAIN_ENTRY_SYM)) = true) := by
  decide +kernel

private def mainStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rstk : Nat) : SymId → Nat
  | 99 => mainStackNeed m rstk
  | _ => mainStackRem m rstk

private abbrev gpr0Spec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec cc nArgs 0 (gprPre abi) (gprPost0 abi)

private abbrev gpr1Spec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec cc nArgs 1 (gprPre abi) (gprPost1 abi)

private abbrev sretSpec (cc nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec cc nArgs (sretPre abi) (sretPost abi)

private def mainCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (rstk : Nat) (abortRunEnv : SepProp) :
    SymId → CallConvId → V4CallSpec SepProp → Prop
  | 1, 2, sp => sp = noAllocShimV4Spec 2
  | 2, 3, sp => ∃ pa sa, sp = allocV4Spec 3 m.Heap m.Block pa sa
  | 3, 4, sp => ∃ p bs pad, sp = gpr1Spec 4 1 (strlenPaddedSpec p .discarded bs pad)
  | 4, 5, sp => ∃ p s bs, sp = sretSpec 5 2 (fromUtf8Spec p s .discarded bs)
  | 5, 6, sp => ∃ sp' op oc bs pa sa,
      sp = gpr0Spec 6 5 (doReserveGrowSpec m.Heap m.Block sp' op 1 1 oc bs pa sa (Nat.max 64 m.reallocStackNeed))
  | 6, 7, sp => ∃ s p dq bs pa sa, sp = gpr0Spec 7 3 (cliAddressSpec m s p dq bs pa sa)
  | 7, 8, sp =>
      (∃ s c ea es pa sa, sp = gpr0Spec 8 4 (cliTryAllocateInFreshSpec m.Heap m.Block s c ea es pa sa m.mallocStackNeed)) ∨
      (∃ s ea es, sp = gpr0Spec 8 4 (cliTryAllocateInZeroSpec s ea es))
  | 8, 9, sp => ∃ dq bs n, sp = memcpyV4Spec 9 dq bs n
  | 9, 7, sp => ∃ p req pa sa, sp = deallocV4Spec 7 m.Heap m.Block p req pa sa
  | 10, 10, sp => ∃ s st pa sa, sp = sretSpec 10 0 (readStdinSpec m s st pa sa)
  | 12, 5, sp => ∃ s p dq tr rc pa sa, sp = sretSpec 5 2 (readFileCoinsSpec m s p dq tr rc pa sa)
  | 28, 6, sp => ∃ sr cp sp' ip np di df dt tr c st inp tp pa sa,
      sp = gpr0Spec 6 5 (cliRunSpec m rd re rp rs rstk abortRunEnv sr cp sp' ip np di df dt tr c st inp tp pa sa)
  | 29, 11, sp => ∃ pp bp dp db tr pb bs ob eb, sp = gpr1Spec 11 4 (writeFileOkSpec pp bp dp db tr pb bs ob eb)
  | 30, 3, sp => ∃ bp dq bs ob, sp = gpr1Spec 3 2 (writeStdoutSpec bp dq bs ob)
  | _, _, _ => False

private def mainExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
      List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (rp rs : Nat → Nat) (rstk : Nat) (abortRunEnv : SepProp) : Arm64EnvCtx :=
  { symAddr := mainSymAddr pl
    callConvs := cliMain_ccTable
    calls := mainCalls m rd re rp rs rstk abortRunEnv
    callsInd := fun _ _ _ => False }

private def mainProg : MidProg :=
  MidProg.add MidProg.empty MAIN_ENTRY_SYM
    { fn := cliMain_l2, cc := 0,
      abPred := FrameChunksAbLayout cliMain_hints.frameSize cliMain_hints.chunks }

private theorem mainExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortRunEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortRunEnv) :
    Arm64ExtSound onExit ctx (mainExt m rd re rp rs rstk abortRunEnv) (mainStackOf m rstk) .sysv := by
  have hmc := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hp_ctx : ctx ⊢ CliParseLoadedCtx pl := cliAllLoadedCtx_to_parse deps.loadedCtx
  have hio_ctx : ctx ⊢ IoLoadedCtx pl := Entails.trans hmc (by unfold CliMainCoreLoadedCtx; v5_fast_cancel)
  have hmem_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hp_ctx (by unfold CliParseLoadedCtx; v5_fast_cancel)
  intro sym ccId cc sig spec hCall hLk hSig
  dsimp only [mainExt] at hLk hCall ⊢; unfold mainCalls at hCall; split at hCall
  · rcases hCall with rfl; cases hLk; cases hSig
    rw [show mainSymAddr pl 1 = pl.symAddr rustNoAllocShimSym from resolveTarget_sym_zero pl _]
    exact fnSpecAt_noAllocShimV4 (ccId := 2) (stackNeed := mainStackRem m rstk) (rust_no_alloc_shim_in_runtime_ctx deps.placement.hrm.runtime deps.runtimeCtx)
  · rcases hCall with ⟨pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 2 = pl.symAddr rustAllocSym from resolveTarget_sym_zero pl _]
    exact fnSpecAt_allocV4 (ccId := 3) (stackNeed := mainStackRem m rstk) (by dsimp [mainStackRem]; omega)
      (rust_alloc_in_runtime_ctx m pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
  · rcases hCall with ⟨p, bs, pad, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 3 = pl.symAddr "strlen" from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 4) (nArgs := 1) (nRets := 1) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost1 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.runtime.strlen_ok p .discarded bs pad deps.runtimeCtx)
    dsimp [strlenPaddedSpec, mainStackRem]; omega
  · rcases hCall with ⟨p, s, bs, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 4 = pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8" from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_sret (ccId := 5) (nArgs := 2) (stackNeed := mainStackRem m rstk) (preFn := sretPre _) (postFn := sretPost _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.runtime.from_utf8_ok p s .discarded bs deps.runtimeCtx)
    dsimp [fromUtf8Spec, mainStackRem]; omega
  · rcases hCall with ⟨sp', op, oc, bs, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 5 = pl.atomAddr cliDoReserveAtom.id from resolveTarget_atom_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 6) (nArgs := 5) (nRets := 0) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost0 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cli_do_reserve_grow_atom_ok m sp' op 1 1 oc bs pa sa deps.placement.parse hp_ctx deps.runtimeCtx deps.mallocCtx)
    dsimp [doReserveGrowSpec, mainStackRem]; simp only [Nat.max_def]; split <;> omega
  · rcases hCall with ⟨s, p, dq, bs, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 6 = pl.atomAddr addressAtom.id from resolveTarget_atom_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 7) (nArgs := 3) (nRets := 0) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost0 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.address_ok s p dq bs pa sa)
    dsimp [cliAddressSpec, mainStackRem]; omega
  · rcases hCall with ⟨s, c, ea, es, pa, sa, rfl⟩ | ⟨s, ea, es, rfl⟩ <;> (cases hLk; cases hSig; rw [show mainSymAddr pl 7 = pl.atomAddr cliTryAllocateInAtom.id from resolveTarget_atom_zero pl _])
    · refine fnSpecAt_of_abiCallOk_gpr (ccId := 8) (nArgs := 4) (nRets := 0) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost0 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cli_try_allocate_in_fresh_atom_ok m s c ea es pa sa deps.placement.parse hp_ctx deps.runtimeCtx deps.mallocCtx)
      dsimp [cliTryAllocateInFreshSpec, mainStackRem]; omega
    · refine fnSpecAt_of_abiCallOk_gpr (ccId := 8) (nArgs := 4) (nRets := 0) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost0 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cli_try_allocate_in_zero_ok (onExit := onExit) s ea es deps.placement.parse hp_ctx)
      dsimp [cliTryAllocateInZeroSpec, mainStackRem]; omega
  · rcases hCall with ⟨dq, bs, n, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 8 = pl.symAddr "memcpy" from resolveTarget_sym_zero pl _]
    exact fnSpecAt_memcpyV4 (ccId := 9) (n := n) (stackNeed := mainStackRem m rstk) (AbiCallOk.mono_ctx hmem_ctx (memcpy_uninit_sym_ok dq bs deps.placement.parse.sym_memcpy))
  · rcases hCall with ⟨p, req, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 9 = pl.symAddr rustDeallocSym from resolveTarget_sym_zero pl _]
    exact fnSpecAt_deallocV4 (ccId := 7) (stackNeed := mainStackRem m rstk) (by dsimp [mainStackRem]; omega)
      (dealloc_no_refund_ok m p req pa sa m.freeStackNeed fun p' r' pa' sa' =>
        rust_dealloc_block_in_runtime_ctx m p' r' pa' sa' deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
  · rcases hCall with ⟨s, st, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 10 = pl.symAddr readStdinSym from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_sret (ccId := 10) (nArgs := 0) (stackNeed := mainStackRem m rstk) (preFn := sretPre _) (postFn := sretPost _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (read_stdin_sym_ok m s st pa sa deps.placement.io hio_ctx deps.mallocCtx)
    dsimp [LibsignalBinary.Proofs.Cli.Io.readStdinSpec, readStdinSpec, mainStackRem]; omega
  · rcases hCall with ⟨s, p, dq, tr, rc, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 12 = pl.symAddr readFileSym from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_sret (ccId := 5) (nArgs := 2) (stackNeed := mainStackRem m rstk) (preFn := sretPre _) (postFn := sretPost _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (read_file_coins_sym_ok m s p dq tr rc pa sa deps.placement.io hio_ctx deps.mallocCtx)
    dsimp [readFileCoinsSpec, mainStackRem]; omega
  · rcases hCall with ⟨sr, cp, sp', ip, np, di, df, dt, tr, c, st, inp, tp, pa, sa, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 28 = pl.atomAddr cliRunAtom.id from resolveTarget_atom_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 6) (nArgs := 5) (nRets := 0) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost0 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.run_ok sr cp sp' ip np di df dt tr c st inp tp pa sa)
    dsimp [cliRunSpec, mainStackRem]; omega
  · rcases hCall with ⟨pp, bp, dp, db, tr, pb, bs, ob, eb, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 29 = pl.symAddr writeFileSym from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 11) (nArgs := 4) (nRets := 1) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost1 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (write_file_ok_sym_ok pp bp dp db tr pb bs ob eb deps.placement.io hio_ctx)
    dsimp [LibsignalBinary.Proofs.Cli.Io.writeFileOkSpec, writeFileOkSpec, mainStackRem]; omega
  · rcases hCall with ⟨bp, dq, bs, ob, rfl⟩; cases hLk; cases hSig
    rw [show mainSymAddr pl 30 = pl.symAddr writeStdoutSym from resolveTarget_sym_zero pl _]
    refine fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 2) (nRets := 1) (stackNeed := mainStackRem m rstk) (preFn := gprPre _) (postFn := gprPost1 _) ?_ (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (write_stdout_sym_ok bp dq bs ob deps.placement.io hio_ctx)
    dsimp [writeStdoutSpec, mainStackRem]; omega
  · exact False.elim hCall

private theorem mainLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortRunEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortRunEnv) :
    Arm64ProgLinked onExit ctx mainProg
      (mainExt m rd re rp rs rstk abortRunEnv) (mainStackOf m rstk) .sysv := by
  refine (arm64ProgLinked_empty (mainExtSound deps)).add rfl ?_
  intro envCtx hAddr _ _ hCalls
  have hven : ctx ⊢ AtomVeneersLoaded mainAtom pl :=
    Entails.trans (by v5_fast_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_noVeneers (deps.placement.hrm.no_veneers mainAtom.id))
  obtain ⟨⟨hNdC, hNdS, hNdD⟩, hDisjS, hDisjDC, hDisjDS, hCalOk, hSymOk, hDatOk⟩ := main_hints_check
  have hLower := cliMain_lowerSoundWith onExit pl ctx envCtx (mainStackRem m rstk)
    (fun _ => mainStackRem m rstk) deps.mainCode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hLk hSig hCall => by
      have hall := List.all_eq_true.mp hCalOk desc hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      rcases hall with ⟨⟨hne99, hflav⟩, hnoweak⟩
      have hStackEq : mainStackOf m rstk desc.sym = mainStackRem m rstk := by
        dsimp [mainStackOf]; split
        · exact absurd ‹_› hne99
        · rfl
      have hAddrEq : (mainExt m rd re rp rs rstk abortRunEnv).symAddr desc.sym =
          pl.resolveTarget desc.target desc.addend := by
        change (if desc.sym = MAIN_ENTRY_SYM then _ else symAddrOfHints cliMain_hints pl desc.sym) = _
        rw [ite_eq_right hne99, symAddrOfHints_callee cliMain_hints pl hNdC hmem]
      have hWeak : pl.isUndefWeakTarget desc.target = false := by
        cases ht : desc.target with
        | atom _ _ => rfl
        | sym _ w =>
          rw [ht] at hnoweak
          cases w with
          | false => rfl
          | true => cases hnoweak
      rw [hflav, ← hStackEq] at hSig
      rw [← hAddrEq]
      exact ⟨hWeak, hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall⟩)
    (fun desc hmem => by
      have hne99 : desc.sym ≠ MAIN_ENTRY_SYM := decide_eq_true_eq.mp (List.all_eq_true.mp hSymOk desc hmem)
      rw [hAddr]; change (if desc.sym = MAIN_ENTRY_SYM then _ else symAddrOfHints cliMain_hints pl desc.sym) = _
      rw [ite_eq_right hne99, symAddrOfHints_sym cliMain_hints pl hDisjS hNdS hmem])
    (fun desc hmem => by
      have hne99 : desc.sym ≠ MAIN_ENTRY_SYM := decide_eq_true_eq.mp (List.all_eq_true.mp hDatOk desc hmem)
      rw [hAddr]; change (if desc.sym = MAIN_ENTRY_SYM then _ else symAddrOfHints cliMain_hints pl desc.sym) + _ = _
      rw [ite_eq_right hne99, symAddrOfHints_dataRef cliMain_hints pl hDisjDC hDisjDS hNdD hmem])
  have hsn : cliMain_hints.frameSize + mainStackRem m rstk = mainStackOf m rstk MAIN_ENTRY_SYM := by
    change 1248 + mainStackRem m rstk = mainStackNeed m rstk
    dsimp [mainStackNeed, mainStackRem]; omega
  rw [hsn] at hLower
  exact hLower

/-! ## 3. `mainExt` Call Lookup Lemmas & Exit / Cleanup Helpers -/

private abbrev mainBlk (onExit : ProcessOutcome → Prop)
    (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg ext { tlsBase := tp }
      (fun o _ => onExit o))
    .erased ext { tlsBase := tp } cliMain_l2 ab
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ post rs))
    (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ post rs))
    (fun o _ => onExit o) blkId args

private theorem mainOps_call_bupd {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {avs : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {A R : SepProp}
    (hk : A ∗ R ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o) (.call sym cc avs :: rest) env k) :
    (|==> A) ∗ R ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } ab (fun o _ => onExit o) (.call sym cc avs :: rest) env k :=
  @bupd_elim_l A R _
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall mainProg ext { tlsBase := tp } ab
      (fun o _ => onExit o) sym cc avs rest env k) hk

section MainCalls
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl}
  {rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop}
  {re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
    List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
  {rp rs : Nat → Nat} {rstk : Nat} {abortRunEnv : SepProp}

private theorem mainCall_noAllocShim :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 1 2 (noAllocShimV4Spec 2) := rfl
private theorem mainCall_alloc (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 2 3 (allocV4Spec 3 m.Heap m.Block pa sa) := ⟨pa, sa, rfl⟩
private theorem mainCall_strlen (sPtr : BitVec 64) (bs pad : List (BitVec 8)) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 3 4 (gpr1Spec 4 1 (strlenPaddedSpec sPtr .discarded bs pad)) :=
  ⟨sPtr, bs, pad, rfl⟩
private theorem mainCall_fromUtf8 (slicePtr sretPtr : BitVec 64) (bs : List (BitVec 8)) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 4 5 (sretSpec 5 2 (fromUtf8Spec slicePtr sretPtr .discarded bs)) :=
  ⟨slicePtr, sretPtr, bs, rfl⟩
private theorem mainCall_doReserve (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 5 6
      (gpr0Spec 6 5 (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr 1 1 oldCap bs pa sa (Nat.max 64 m.reallocStackNeed))) :=
  ⟨selfPtr, oldPtr, oldCap, bs, pa, sa, rfl⟩
private theorem mainCall_address (sretPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 6 7 (gpr0Spec 7 3 (cliAddressSpec m sretPtr strPtr dq bs pa sa)) :=
  ⟨sretPtr, strPtr, dq, bs, pa, sa, rfl⟩
private theorem mainCall_tryAllocFresh (sretPtr : BitVec 64) (cap elemAlign elemSize pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 7 8
      (gpr0Spec 8 4 (cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize pa sa m.mallocStackNeed)) :=
  Or.inl ⟨sretPtr, cap, elemAlign, elemSize, pa, sa, rfl⟩
private theorem mainCall_tryAllocZero (sretPtr : BitVec 64) (elemAlign elemSize : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 7 8 (gpr0Spec 8 4 (cliTryAllocateInZeroSpec sretPtr elemAlign elemSize)) :=
  Or.inr ⟨sretPtr, elemAlign, elemSize, rfl⟩
private theorem mainCall_memcpy (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat := bs.length) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 8 9 (memcpyV4Spec 9 dq bs n) :=
  ⟨dq, bs, n, rfl⟩
private theorem mainCall_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 9 7 (deallocV4Spec 7 m.Heap m.Block ptr req pa sa) :=
  ⟨ptr, req, pa, sa, rfl⟩
private theorem mainCall_readStdin (sretPtr : BitVec 64) (origStdin : List (BitVec 8)) (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 10 10 (sretSpec 10 0 (readStdinSpec m sretPtr origStdin pa sa)) :=
  ⟨sretPtr, origStdin, pa, sa, rfl⟩
private theorem mainCall_readFileCoins (sretPtr pathPtr : BitVec 64) (dqFs : Dfrac)
    (tree : FsTree) (rawCoins? : Option (List (BitVec 8))) (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 12 5
      (sretSpec 5 2 (readFileCoinsSpec m sretPtr pathPtr dqFs tree rawCoins? pa sa)) :=
  ⟨sretPtr, pathPtr, dqFs, tree, rawCoins?, pa, sa, rfl⟩
private theorem mainCall_cliRun (sr cp sp ip np : BitVec 64) (di df dt : Dfrac) (tr : FsTree)
    (c : CliCallVal) (st : StoresState) (inp tp : List (BitVec 8)) (pa sa : Nat) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 28 6
      (gpr0Spec 6 5 (cliRunSpec m rd re rp rs rstk abortRunEnv sr cp sp ip np di df dt tr c st inp tp pa sa)) :=
  ⟨sr, cp, sp, ip, np, di, df, dt, tr, c, st, inp, tp, pa, sa, rfl⟩
private theorem mainCall_writeFile (pp bp : BitVec 64) (dp db : Dfrac) (tr : FsTree)
    (pb bs outBs errBs : List (BitVec 8)) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 29 11
      (gpr1Spec 11 4 (writeFileOkSpec pp bp dp db tr pb bs outBs errBs)) :=
  ⟨pp, bp, dp, db, tr, pb, bs, outBs, errBs, rfl⟩
private theorem mainCall_writeStdout (bp : BitVec 64) (dq : Dfrac) (bs outBs : List (BitVec 8)) :
    (mainExt m rd re rp rs rstk abortRunEnv).calls 30 3 (gpr1Spec 3 2 (writeStdoutSpec bp dq bs outBs)) :=
  ⟨bp, dq, bs, outBs, rfl⟩

end MainCalls

private theorem rustVecU8Buf_to_uninit (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (hcap : cap ≠ 0) :
    RustVecU8Buf block cap ptr bs ⊢
      |==> (⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr cap ∗ block ptr cap) := by
  unfold RustVecU8Buf; simp only [hcap, ↓reduceIte]
  v5_unpack; rename_i hp
  have hsum : bs.length + (cap - bs.length) = cap := by omega
  refine Entails.trans (sepConj_mono (bupd_forget_bytes ptr bs rfl) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (pure_sepConj_intro_left hp ?_))
  refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ block ptr cap) ?_
  rw [← AtomSep.ptsToUninit_add (by omega), hsum]; exact Entails.rfl

private theorem rustVecU8Buf_zero_emp (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block 0 ptr bs ⊢ emp := by
  unfold RustVecU8Buf; simp only [↓reduceIte]; exact AtomSep.pure_elim fun _ => Entails.rfl

section MainWaves
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {m : MallocngIface onExit pl}
  {rd : FsTree → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop}
  {re : (FsPath → Option FsEntry) → CliCallVal → StoresState →
    List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
  {rp rs : Nat → Nat} {rstk : Nat} {abortRunEnv : SepProp}
  {ab : AllocaId → BitVec 64} {tp : BitVec 64} {Q : List Val → SepProp}

/-- `b150 -> b151`: free `cstrBuf` (`n ≥ 1`) and return `codeW`. -/
private theorem main_exit_b150
    (cstrPtr : BitVec 64) (n pa sa : Nat) (codeW : BitVec 64)
    (hptr : cstrPtr ≠ 0#64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackP remP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 codeW))]) :
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackP ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 150
      [Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 cstrPtr, Val.int .w64 codeW] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) cstrPtr (16 * n) pa sa) => _
  prog_steps_block
  refine Entails.trans (by v5_fast_perm : _ ⊢ stackP ∗ (m.Heap pa sa ∗ remP)) ?_
  refine Entails.trans (entails_bupd_sep_pair hstack hQ) (Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _)))
  prog_reclaim

/-- `b149 -> b150 -> b151`: free `cstrBuf` (non-empty) and return `codeW`. -/
private theorem main_exit_b149
    (cstrPtr : BitVec 64) (n pa sa : Nat) (codeW : BitVec 64)
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackP remP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 codeW))]) :
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackP ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 149
      [Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 cstrPtr, Val.int .w64 codeW] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  rw [ofNat_beq_zero_false hn hn_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact main_exit_b150 cstrPtr n pa sa codeW hptr hab stackP remP hstack hQ

/-- `b145 -> b146 -> b147 -> b148 -> b149`: free `strVec` (cap > 0) and `cstrBuf`, return `2#64`. -/
private theorem main_exit_b145
    (strPtr cstrPtr : BitVec 64) (n strCap pa sa : Nat)
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64)
    (hcap : 1 ≤ strCap) (hcap_lt : strCap < 2 ^ 64) (hsptr : strPtr ≠ 0#64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackP remP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 2#64]) :
    ptsToUninit strPtr (16 * strCap) ∗ m.Block strPtr (16 * strCap) ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackP ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 145
      [Val.int .w64 strPtr, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 cstrPtr, Val.int .w64 (BitVec.ofNat 64 strCap)] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  rw [ofNat_beq_zero_false hcap hcap_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
  iterate 2 (prog_enter; prog_steps_block)
  prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) strPtr (16 * strCap) pa sa) => _
  prog_steps_block
  exact Entails.trans (by v5_fast_perm) (main_exit_b149 cstrPtr n pa sa 2#64 hn hn_lt hptr hab stackP remP hstack hQ)

/-- `b140 -> b141/b156 -> b150 -> b151`: `cli::run` returned `.err`; free optional `inBuf` and `cstrBuf`, return `1#64`. -/
private theorem main_cleanup_b140
    (cstrPtr inPtr : BitVec 64) (n inCap pa sa : Nat) (inBs : List (BitVec 8))
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64) (hIn_lt : inCap < 2 ^ 64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackRest remP : SepProp)
    (hstack : ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 1#64]) :
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗
    RustVecU8Buf m.Block inCap inPtr inBs ∗ ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackRest ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 140 [Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 cstrPtr] := by
  have hFreeCstr := main_exit_b150 (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
    cstrPtr n pa sa 1#64 hptr hab _ remP hstack hQ
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  by_cases hcap0 : inCap = 0
  · subst hcap0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    prog_enter; prog_steps_block; rw [ofNat_bne_zero_true hn hn_lt]; simp only [↓reduceIte]
    refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block 0 inPtr inBs ∗ _) (Entails.trans (sepConj_mono (rustVecU8Buf_zero_emp m.Block inPtr inBs) Entails.rfl) ?_)
    exact Entails.trans (by rw [AtomSep.emp_sepConj]; v5_fast_perm) hFreeCstr
  · rw [ofNat_beq_zero_false (by omega) hIn_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block inCap inPtr inBs ∗ _) (Entails.trans (sepConj_mono (rustVecU8Buf_to_uninit m.Block inCap inPtr inBs hcap0) Entails.rfl) (mainOps_call_bupd ?_))
    v5_unpack; rename_i hp; rcases hp with ⟨_, _, hinNz, _, _, _⟩
    prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) inPtr inCap pa sa) => _
    prog_steps_block; rw [ofNat_bne_zero_true hn hn_lt]; simp only [↓reduceIte]
    exact Entails.trans (by v5_fast_perm) hFreeCstr

/-- `b171 -> b242 -> b243 -> b244..b247 -> b149 -> b151`: write `out` to stdout, free `outBuf`/`inBuf`/`cstrBuf`, return `0#64`. -/
private theorem main_post_commit_b171
    (cstrPtr outPtr inPtr storesBase : BitVec 64) (n outCap inCap pa sa : Nat)
    (outBs inBs prevOut : List (BitVec 8))
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64)
    (hOut_lt : outCap < 2 ^ 64) (hIn_lt : inCap < 2 ^ 64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackRest remP : SepProp)
    (hstack : ptsToU64 (ab 0) .full (BitVec.ofNat 64 outBs.length) ∗
        ptsToU64 (ab 0 + 8#64) .full outPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
        ptsToU64 (ab 0 + 80#64) .full inPtr ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ stdoutStream (prevOut ++ outBs) ∗ remP ⊢ |==> Q [Val.int .w64 0#64]) :
    ptsToU64 (ab 0) .full (BitVec.ofNat 64 outBs.length) ∗
    ptsToU64 (ab 0 + 8#64) .full outPtr ∗
    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
    ptsToU64 (ab 0 + 80#64) .full inPtr ∗
    VecHeapOwn m.Block outCap outPtr outBs ∗
    RustVecU8Buf m.Block inCap inPtr inBs ∗
    stdoutStream prevOut ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackRest ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 171
      [Val.int .w64 0#64, Val.int .w64 (BitVec.ofNat 64 n),
       Val.int .w64 cstrPtr, Val.int .w64 8#64, Val.int .w64 storesBase] := by
  dsimp only [mainBlk]
  iterate 3 (prog_enter; prog_steps_block)
  have hPull : VecHeapOwn m.Block outCap outPtr outBs ⊢
      ⌜outBs.length ≤ outCap ∧ outCap < 2 ^ 63 ∧ outPtr ≠ 0#64 ∧ outPtr.toNat + outCap ≤ 2 ^ 64⌝ ∗
      ptsTo outPtr .full outBs ∗
      (if outCap = 0 then emp else ptsToUninit (outPtr + BitVec.ofNat 64 outBs.length) (outCap - outBs.length) ∗ m.Block outPtr outCap) := by
    unfold VecHeapOwn; v5_unpack; rename_i hp; rcases hp with ⟨hle, hc63, hnz, hbnd⟩
    refine pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ ?_
    by_cases hc : outCap = 0
    · subst hc; have hnil : outBs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
    · simp only [hc, ↓reduceIte]; v5_fast_perm
  refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block outCap outPtr outBs ∗ _) ?_
  refine Entails.trans (sepConj_mono hPull Entails.rfl) ?_
  v5_unpack; rename_i hOutP; rcases hOutP with ⟨hOutLenLe, _, hOutNz, hOutCapBnd⟩
  prog_ext_call! (mainCall_writeStdout (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) outPtr .full outBs prevOut) => r0
  · dsimp only [regsOfGpr]
    exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by omega⟩
  v5_unpack; rename_i hr0; dsimp only [List.getD] at hr0; subst hr0
  prog_steps_block
  prog_enter; prog_steps_block
  have hAfterOut :
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 outBs.length) ∗
      ptsToU64 (ab 0 + 8#64) .full outPtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
      ptsToU64 (ab 0 + 80#64) .full inPtr ∗
      RustVecU8Buf m.Block inCap inPtr inBs ∗
      stdoutStream (prevOut ++ outBs) ∗
      ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackRest ∗ remP ⊢
      if (BitVec.ofNat 64 inCap == 0#64) = true then
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 149
          [Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 cstrPtr, Val.int .w64 0#64]
      else
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 247
          [Val.int .w64 (BitVec.ofNat 64 inCap), Val.int .w64 (BitVec.ofNat 64 n),
           Val.int .w64 cstrPtr, Val.int .w64 0#64] := by
    have hGo149 := main_exit_b149 (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
      cstrPtr n pa sa 0#64 hn hn_lt hptr hab _ (stdoutStream (prevOut ++ outBs) ∗ remP) hstack (Entails.trans (by v5_fast_perm) hQ)
    by_cases hIn0 : inCap = 0
    · subst hIn0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block 0 inPtr inBs ∗ _) ?_
      refine Entails.trans (sepConj_mono (rustVecU8Buf_zero_emp m.Block inPtr inBs) Entails.rfl) ?_
      exact Entails.trans (by rw [AtomSep.emp_sepConj]; v5_fast_perm) hGo149
    · rw [ofNat_beq_zero_false (by omega) hIn_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [mainBlk]; prog_enter; prog_steps_block
      refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block inCap inPtr inBs ∗ _) ?_
      refine Entails.trans (sepConj_mono (rustVecU8Buf_to_uninit m.Block inCap inPtr inBs hIn0) Entails.rfl) ?_
      refine mainOps_call_bupd ?_
      v5_unpack; rename_i hp; rcases hp with ⟨_, _, hinNz, _, _, _⟩
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) inPtr inCap pa sa) => _
      prog_steps_block
      rw [ofNat_beq_zero_false hn hn_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by v5_fast_perm)
        (main_exit_b150 cstrPtr n pa sa 0#64 hptr hab _ (stdoutStream (prevOut ++ outBs) ∗ remP) hstack (Entails.trans (by v5_fast_perm) hQ))
  by_cases hOut0 : outCap = 0
  · subst hOut0
    conv_rhs => simp only [beq_self_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hNil : outBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    exact Entails.trans (by v5_fast_perm) hAfterOut
  · rw [ofNat_beq_zero_false (by omega) hOut_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    simp only [hOut0, ↓reduceIte]
    have hOutUn : ptsTo outPtr .full outBs ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 outBs.length) (outCap - outBs.length) ⊢
        |==> ptsToUninit outPtr outCap :=
      bupd_uninit_merge (bupd_forget_bytes outPtr outBs rfl) (AtomSep.bupd_intro _) rfl (by omega) (by omega)
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsTo outPtr .full outBs ∗ ptsToUninit (outPtr + BitVec.ofNat 64 outBs.length) (outCap - outBs.length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hOutUn Entails.rfl) ?_
    refine mainOps_call_bupd ?_
    prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) outPtr outCap pa sa) => _
    prog_steps_block
    exact Entails.trans (by v5_fast_perm) hAfterOut

/-! ## 4. `Stores::commit` (`b99..b131`) -/

private theorem vecHeapOwn_to_uninit (block : BitVec 64 → Nat → SepProp) (cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (hcap : cap ≠ 0) :
    VecHeapOwn block cap ptr bs ⊢ |==> (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) := by
  unfold VecHeapOwn; v5_unpack; rename_i hp; rcases hp with ⟨hle, _, hnz, hbnd⟩
  simp only [hcap, ↓reduceIte]
  refine Entails.trans (sepConj_mono (bupd_forget_bytes ptr bs rfl) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (pure_sepConj_intro_left hnz ?_))
  refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ block ptr cap) ?_
  rw [← AtomSep.ptsToUninit_add (by omega), show bs.length + (cap - bs.length) = cap by omega]; exact Entails.rfl

private theorem vecHeapOwn_zero_emp (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) : VecHeapOwn block 0 ptr bs ⊢ emp := by
  unfold VecHeapOwn; simp only [↓reduceIte, AtomSep.sepConj_emp]; exact AtomSep.pure_elim fun _ => Entails.rfl

private theorem ptsToU64_6_to_uninit (base w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗ ptsToU64 (base + 16#64) .full w2 ∗
     ptsToU64 (base + 24#64) .full w3 ∗ ptsToU64 (base + 32#64) .full w4 ∗ ptsToU64 (base + 40#64) .full w5) ⊢
      |==> ptsToUninit base 48 := by
  v5_forget_uninit

private theorem msb_bit_clear_of_lt63 {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64 != 0#64) = false := by
  rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_zero,
      show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
  exact Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hi : i = 63
    · subst hi; left; exact Nat.testBit_lt_two_pow hlt
    · right; simp [Ne.symm hi]

private theorem dirEntry_restore_slice (block : BitVec 64 → Nat → SepProp)
    (base kPtr vPtr : BitVec 64) (k v : List (BitVec 8)) (done rest : DirChanges) :
    let elemPtr := base + BitVec.ofNat 64 (48 * done.length)
    ptsToU64 (elemPtr + 8#64) .full kPtr ∗ ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
    ptsToU64 (elemPtr + 32#64) .full vPtr ∗ ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
    ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v ∗
    DirEntrySliceOwn block base .full done ∗ DirEntrySliceOwn block (elemPtr + 48#64) .full rest ⊢
    DirEntrySliceOwn block base .full ((done ++ [(k, v)]) ++ rest) := by
  intro elemPtr
  rw [show elemPtr + 40#64 = (elemPtr + 32#64) + 8#64 by fast_bv]
  refine Entails.trans (by v5_fast_perm : _ ⊢
    (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
     ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
     (ptsToU64 (elemPtr + 32#64) .full vPtr ∗ ptsToU64 ((elemPtr + 32#64) + 8#64) .full (BitVec.ofNat 64 v.length)) ∗
     ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v) ∗
    DirEntrySliceOwn block base .full done ∗ DirEntrySliceOwn block (elemPtr + 48#64) .full rest) ?_
  rw [ptsToU64_pair_eq (elemPtr + 32#64) vPtr (BitVec.ofNat 64 v.length)]
  refine Entails.trans (sepConj_mono (dirEntry_restore block elemPtr kPtr vPtr k v) Entails.rfl) ?_
  rw [List.append_assoc, List.singleton_append, dirEntrySliceOwn_append]
  dsimp only [DirEntrySliceOwn]; v5_fast_perm

/-- `b124..b127 -> b123 -> b128`: drop all `(k, v)` heap buffers in a non-empty `DirEntrySliceOwn`. -/
private theorem main_commit_free_entries_b124
    (bufPtr nW spTop cstrPtr nextIdx storesBase dirCapW : BitVec 64) (pa sa : Nat)
    (entries : DirChanges) (hne : entries ≠ []) (hlen_lt : 48 * entries.length < 2 ^ 63) :
    ∀ (base : BitVec 64) (remP : SepProp),
      (∀ (hdrP : SepProp), (hdrP ⊢ |==> ptsToUninit base (48 * entries.length)) →
        hdrP ∗ m.Heap pa sa ∗ remP ⊢
          mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 128
            [Val.int .w64 bufPtr, Val.int .w64 nW, Val.int .w64 spTop, Val.int .w64 cstrPtr,
             Val.int .w64 40#64, Val.int .w64 nextIdx, Val.int .w64 storesBase, Val.int .w64 dirCapW]) →
      DirEntrySliceOwn m.Block base .full entries ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 124
          [Val.int .w64 (BitVec.ofNat 64 entries.length), Val.int .w64 bufPtr, Val.int .w64 nW,
           Val.int .w64 spTop, Val.int .w64 (base + 32#64), Val.int .w64 cstrPtr,
           Val.int .w64 40#64, Val.int .w64 nextIdx, Val.int .w64 storesBase, Val.int .w64 dirCapW] := by
  induction entries with
  | nil => exact absurd rfl hne
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro base remP hCont
    dsimp only [DirEntrySliceOwn]
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (RustVecU8Own m.Block base .full k ∗ RustVecU8Own m.Block (base + 24#64) .full v) ∗ _) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono
      (rustVecU8Own_to_vecHeapOwn m.Block base k)
      (rustVecU8Own_to_vecHeapOwn m.Block (base + 24#64) v)) Entails.rfl) ?_
    v5_unpack
    rename_i kCap kPtr vCap vPtr hkp hvp
    rcases hkp with ⟨_, hkCap63⟩; rcases hvp with ⟨_, hvCap63⟩
    rw [show (base + 24#64) + 8#64 = base + 32#64 by fast_bv,
        show (base + 24#64) + 16#64 = base + 40#64 by fast_bv]
    let hdr6 : SepProp :=
      ptsToU64 base .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (base + 8#64) .full kPtr ∗
      ptsToU64 (base + 16#64) .full (BitVec.ofNat 64 k.length) ∗
      ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (base + 32#64) .full vPtr ∗ ptsToU64 (base + 40#64) .full (BitVec.ofNat 64 v.length)
    have hAfterV :
        hdr6 ∗ DirEntrySliceOwn m.Block (base + 48#64) .full rest ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 123
          [Val.int .w64 (BitVec.ofNat 64 (rest.length + 1)), Val.int .w64 bufPtr, Val.int .w64 nW,
           Val.int .w64 spTop, Val.int .w64 (base + 32#64), Val.int .w64 cstrPtr,
           Val.int .w64 40#64, Val.int .w64 nextIdx, Val.int .w64 storesBase, Val.int .w64 dirCapW] := by
      dsimp only [mainBlk]; prog_enter; prog_steps_block
      cases rest with
      | nil =>
        change _ ⊢ if (BitVec.ofNat 64 (0 + 1) == 1#64) = true then _ else _
        simp only [show (BitVec.ofNat 64 (0 + 1) == 1#64) = true by decide, ↓reduceIte]
        dsimp only [DirEntrySliceOwn]
        exact Entails.trans (by v5_fast_perm) (hCont hdr6 (ptsToU64_6_to_uninit base _ _ _ _ _ _))
      | cons kv2 rest2 =>
        have hlen2 : (kv2 :: rest2).length + 1 < 2 ^ 64 := by simp only [List.length_cons] at hlen_lt ⊢; omega
        have hNe1 : (BitVec.ofNat 64 ((kv2 :: rest2).length + 1) == 1#64) = false :=
          beq_eq_false_iff_ne.mpr fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen2] at this; simp at this
        rw [hNe1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show BitVec.ofNat 64 ((kv2 :: rest2).length + 1) - 1#64 = BitVec.ofNat 64 (kv2 :: rest2).length by
              rw [BitVec.ofNat_add]; fast_bv,
            show base + 80#64 = (base + 48#64) + 32#64 by fast_bv]
        exact Entails.trans (by v5_fast_perm) (ih (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hlen_lt ⊢; omega)
          (base + 48#64) (hdr6 ∗ remP) fun restHdrP hRestUn =>
            Entails.trans (by v5_fast_perm) (hCont (hdr6 ∗ restHdrP)
              (bupd_uninit_merge (ptsToU64_6_to_uninit base _ _ _ _ _ _) hRestUn rfl
                (by simp; omega) (by simp only [List.length_cons] at hlen_lt ⊢; omega))))
    have hAfterK :
        hdr6 ∗ VecHeapOwn m.Block vCap vPtr v ∗
        DirEntrySliceOwn m.Block (base + 48#64) .full rest ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 126
          [Val.int .w64 (BitVec.ofNat 64 (rest.length + 1)), Val.int .w64 bufPtr, Val.int .w64 nW,
           Val.int .w64 spTop, Val.int .w64 (base + 32#64), Val.int .w64 cstrPtr,
           Val.int .w64 40#64, Val.int .w64 nextIdx, Val.int .w64 storesBase, Val.int .w64 dirCapW] := by
      dsimp only [mainBlk, hdr6]; prog_enter; prog_steps_block
      by_cases hv0 : vCap = 0
      · subst hv0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
        refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block 0 vPtr v ∗ _) ?_
        refine Entails.trans (sepConj_mono (vecHeapOwn_zero_emp m.Block vPtr v) Entails.rfl) ?_
        exact Entails.trans (by rw [AtomSep.emp_sepConj]; dsimp only [hdr6]; v5_fast_perm) hAfterV
      · rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block vCap vPtr v ∗ _) ?_
        refine Entails.trans (sepConj_mono (vecHeapOwn_to_uninit m.Block vCap vPtr v hv0) Entails.rfl) ?_
        refine mainOps_call_bupd ?_
        v5_unpack; rename_i hvnz
        prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) vPtr vCap pa sa) => _
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]
        exact Entails.trans (by dsimp only [hdr6]; v5_fast_perm) hAfterV
    dsimp only [mainBlk]; prog_enter; prog_steps_block
    by_cases hk0 : kCap = 0
    · subst hk0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block 0 kPtr k ∗ _) ?_
      refine Entails.trans (sepConj_mono (vecHeapOwn_zero_emp m.Block kPtr k) Entails.rfl) ?_
      exact Entails.trans (by rw [AtomSep.emp_sepConj]; dsimp only [hdr6]; v5_fast_perm) hAfterK
    · rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block kCap kPtr k ∗ _) ?_
      refine Entails.trans (sepConj_mono (vecHeapOwn_to_uninit m.Block kCap kPtr k hk0) Entails.rfl) ?_
      refine mainOps_call_bupd ?_
      v5_unpack; rename_i hknz
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) kPtr kCap pa sa) => _
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]
      exact Entails.trans (by dsimp only [hdr6]; v5_fast_perm) hAfterK

/-- `b115..b121 -> b122`: commit loop for a `Dir` with empty `dirBytes = []`. -/
private theorem main_commit_empty_loop_b115
    (lenW nW spTop cstrPtr base : BitVec 64) (outBs errBs : List (BitVec 8))
    (todo : DirChanges) (hne : todo ≠ []) :
    ∀ (done : DirChanges) (tree : FsTree) (pa sa : Nat) (remP : SepProp),
      CommitDirValid [] tree todo →
      todo.length * COMMIT_ENTRY_PHYS ≤ pa →
      todo.length * COMMIT_ENTRY_SLOTS ≤ sa →
      48 * (done.length + todo.length) < 2 ^ 63 →
      (∀ pa' sa',
        pa - todo.length * COMMIT_ENTRY_PHYS ≤ pa' →
        sa - todo.length * COMMIT_ENTRY_SLOTS ≤ sa' →
        DirEntrySliceOwn m.Block base .full (done ++ todo) ∗ commitIoRes outBs errBs ∗
        fsTreeOwn .full (commitDirTree [] tree todo) ∗ m.Heap pa' sa' ∗ remP ⊢
          mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 122
            [Val.int .w64 lenW, Val.int .w64 nW, Val.int .w64 spTop, Val.int .w64 cstrPtr]) →
      DirEntrySliceOwn m.Block base .full (done ++ todo) ∗ commitIoRes outBs errBs ∗
      fsTreeOwn .full tree ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 115
          [Val.int .w64 lenW, Val.int .w64 nW, Val.int .w64 spTop, Val.int .w64 cstrPtr,
           Val.int .w64 (BitVec.ofNat 64 (48 * todo.length)),
           Val.int .w64 ((base + BitVec.ofNat 64 (48 * done.length)) + 40#64),
           Val.int .w64 0#64] := by
  induction todo with
  | nil => exact absurd rfl hne
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro done tree pa sa remP hvalid hpa hsa hlen63 hCont
    rcases hvalid with ⟨hEntry, hRestValid⟩
    dsimp only [CommitEntryValid] at hEntry
    dsimp only [commitIoRes] at hCont ⊢
    rw [show dirEffectivePath [] k = k by simp [dirEffectivePath]] at hEntry
    rcases hEntry with ⟨hk1, hk4096, _, hk4096', hNoNul, hvMax, hRel, hReg, hRes, hMode, hIno⟩
    have hCostP : mallocPhysCost k.length ≤ COMMIT_ENTRY_PHYS := by
      have := mallocPhysCost_le_io_step (req := k.length) (by dsimp [FILE_CAP]; omega)
      dsimp [COMMIT_ENTRY_PHYS, IO_STEP_PHYS] at *; omega
    have hCostS : mallocSlotsCost k.length ≤ COMMIT_ENTRY_SLOTS := by
      have := mallocSlotsCost_le_io_step k.length; dsimp [COMMIT_ENTRY_SLOTS, IO_STEP_SLOTS] at *; omega
    let elemPtr := base + BitVec.ofNat 64 (48 * done.length)
    rw [dirEntrySliceOwn_append]; dsimp only [DirEntrySliceOwn]
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (RustVecU8Own m.Block elemPtr .full k ∗ RustVecU8Own m.Block (elemPtr + 24#64) .full v) ∗ _) ?_
    refine Entails.trans (sepConj_mono (dirEntry_borrow m.Block elemPtr k v) Entails.rfl) ?_
    v5_unpack; rename_i kPtr vPtr hkvb; rcases hkvb with ⟨hkbnd, hvbnd⟩
    rw [← ptsToU64_pair_eq (elemPtr + 32#64) vPtr (BitVec.ofNat 64 v.length),
        show (elemPtr + 32#64) + 8#64 = elemPtr + 40#64 by fast_bv]
    dsimp only [mainBlk]; prog_enter; prog_steps_block
    rw [msb_bit_clear_of_lt63 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    rw [ofNat_beq_zero_false hk1 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! (mainCall_noAllocShim (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)) => _
    prog_steps_block
    have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    prog_ext_call! (mainCall_alloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) pa sa) => bufPtr
    · rw [hk_tn]
      exact ⟨hk1, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by change 1 ≤ k.length; omega,
        by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa; omega,
        by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa; omega⟩
    rw [hk_tn]; v5_unpack; rename_i hbufp; rcases hbufp with ⟨hbufNz, _, _, hbufBnd⟩
    prog_steps_block
    rw [beq_eq_false_iff_ne.mpr hbufNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    prog_ext_call! (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .full k) => _mcRet
    v5_unpack; rename_i _hmc; prog_steps_block
    prog_ext_call! (mainCall_writeFile (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) bufPtr vPtr .full .full tree k v outBs errBs) => wfRet
    v5_unpack; rename_i hwf; dsimp only [List.getD] at hwf; subst hwf
    prog_steps_block; prog_enter; prog_steps_block
    refine Entails.trans (by v5_fast_perm : _ ⊢ ptsTo bufPtr .full k ∗ _) ?_
    refine Entails.trans (sepConj_mono (bupd_forget_bytes bufPtr k rfl) Entails.rfl) ?_
    refine mainOps_call_bupd ?_
    prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) bufPtr k.length (pa - mallocPhysCost k.length) (sa - mallocSlotsCost k.length)) => _
    prog_steps_block
    let tree' := writeFileTree tree (normalizePath (cStringOfBytes k)) v
    cases rest with
    | nil =>
      change _ ⊢ if (BitVec.ofNat 64 (48 * (0 + 1)) != 48#64) = true then _ else _
      simp only [show (BitVec.ofNat 64 (48 * (0 + 1)) != 48#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono (dirEntry_restore_slice m.Block base kPtr vPtr k v done []) Entails.rfl) ?_)
      rw [List.append_nil, show writeFileTree tree (normalizePath (cStringOfBytes k)) v = commitDirTree [] tree [(k, v)] by simp [commitDirTree, dirEffectivePath]]
      exact Entails.trans (by v5_fast_perm) (hCont (pa - mallocPhysCost k.length) (sa - mallocSlotsCost k.length)
        (by simp only [List.length_singleton, Nat.one_mul] at *; omega)
        (by simp only [List.length_singleton, Nat.one_mul] at *; omega))
    | cons kv2 rest2 =>
      have hlen2 : 48 * ((k, v) :: kv2 :: rest2).length < 2 ^ 64 := by simp only [List.length_cons] at hlen63 ⊢; omega
      have hNe48 : (BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) != 48#64) = true :=
        bne_iff_ne.mpr fun h => by
          have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen2] at this; simp at this
      rw [hNe48]; simp only [↓reduceIte]
      rw [show BitVec.ofNat 64 (48 * ((k, v) :: kv2 :: rest2).length) - 48#64 = BitVec.ofNat 64 (48 * (kv2 :: rest2).length) by
            simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; rw [BitVec.ofNat_add]; fast_bv,
          show elemPtr + 88#64 = (base + BitVec.ofNat 64 (48 * (done ++ [(k, v)]).length)) + 40#64 by
            simp only [elemPtr, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]; rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fast_bv]
      refine Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono (dirEntry_restore_slice m.Block base kPtr vPtr k v done (kv2 :: rest2)) Entails.rfl) ?_)
      exact Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm)
        (ih (List.cons_ne_nil _ _) (done ++ [(k, v)]) tree'
          (pa - mallocPhysCost k.length) (sa - mallocSlotsCost k.length) remP
          hRestValid (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa ⊢; omega)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa ⊢; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen63 ⊢; omega)
          fun pa' sa' hpa' hsa' => by
            rw [List.append_assoc, List.singleton_append,
                show commitDirTree [] tree' (kv2 :: rest2) = commitDirTree [] tree ((k, v) :: kv2 :: rest2) by
                  simp [tree', commitDirTree, dirEffectivePath]]
            exact hCont pa' sa'
              (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa' ⊢; omega)
              (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa' ⊢; omega))

/-- `b104..b113 -> b122`: commit loop for a `Dir` with non-empty `dirBytes` (`1 ≤ dirBytes.length ≤ 32`). -/
private theorem main_commit_nonempty_loop_b104
    (lenW nW cstrPtr base pathPtr : BitVec 64)
    (dirBytes outBs errBs : List (BitVec 8))
    (hd1 : 1 ≤ dirBytes.length) (hd32 : dirBytes.length ≤ 32)
    (hPathBnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (todo : DirChanges) (hne : todo ≠ []) :
    ∀ (done : DirChanges) (tree : FsTree) (pa sa : Nat) (remP : SepProp),
      CommitDirValid dirBytes tree todo →
      todo.length * COMMIT_ENTRY_PHYS ≤ pa →
      todo.length * COMMIT_ENTRY_SLOTS ≤ sa →
      48 * (done.length + todo.length) < 2 ^ 63 →
      (∀ pa' sa',
        pa - todo.length * COMMIT_ENTRY_PHYS ≤ pa' →
        sa - todo.length * COMMIT_ENTRY_SLOTS ≤ sa' →
        DirEntrySliceOwn m.Block base .full (done ++ todo) ∗
        ptsToU64 (ab 0 + 64#64) .full pathPtr ∗ ptsTo pathPtr .discarded dirBytes ∗
        ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
        commitIoRes outBs errBs ∗ fsTreeOwn .full (commitDirTree dirBytes tree todo) ∗ m.Heap pa' sa' ∗ remP ⊢
          mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 122
            [Val.int .w64 lenW, Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr]) →
      DirEntrySliceOwn m.Block base .full (done ++ todo) ∗
      ptsToU64 (ab 0 + 64#64) .full pathPtr ∗ ptsTo pathPtr .discarded dirBytes ∗
      ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
      commitIoRes outBs errBs ∗ fsTreeOwn .full tree ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 104
          [Val.int .w64 lenW, Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
           Val.int .w64 (BitVec.ofNat 64 (48 * todo.length)),
           Val.int .w64 (BitVec.ofNat 64 dirBytes.length),
           Val.int .w64 ((base + BitVec.ofNat 64 (48 * done.length)) + 40#64)] := by
  have hd_tn : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1112_bnd : (ab 0 + 1112#64).toNat + 16 ≤ 2 ^ 64 := ab_bnd hab 1112 16 (by decide)
  have h1120 : (ab 0 + 1112#64) + 8#64 = ab 0 + 1120#64 := by fast_bv
  induction todo with
  | nil => exact absurd rfl hne
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro done tree pa sa remP hvalid hpa hsa hlen63 hCont
    rcases hvalid with ⟨hEntry, hRestValid⟩
    have hd_emp : dirBytes.isEmpty = false := by cases dirBytes <;> simp_all
    have heff : dirEffectivePath dirBytes k = dirBytes ++ [0x2f#8] ++ k := by
      simp [dirEffectivePath, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes, hd_emp]
    dsimp only [CommitEntryValid] at hEntry
    dsimp only [commitIoRes] at hCont ⊢; rw [heff] at hEntry
    rcases hEntry with ⟨hk1, hk4096, htot8192, heff4096, hNoNul, hvMax, hRel, hReg, hRes, hMode, hIno⟩
    let d := dirBytes.length
    let cap1 := rawVecGrowCapGen 1 d (d + 1)
    let cap2 := rawVecGrowCapGen 1 cap1 (d + 1 + k.length)
    have hcap1_ge : d + 1 ≤ cap1 :=
      le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hcap1_le64 : cap1 ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hcap2_ge : d + 1 + k.length ≤ cap2 :=
      le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hcap2_le8192 : cap2 ≤ 8192 := rawVecGrowCapGen_le_bound (by omega) (by dsimp [d]; omega) (by omega)
    have hCostP_d : mallocPhysCost d ≤ IO_STEP_PHYS := mallocPhysCost_le_io_step (by dsimp [FILE_CAP, d]; omega)
    have hCostP_c1 : reallocPhysCost cap1 ≤ IO_STEP_PHYS := reallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
    have hCostP_c2 : reallocPhysCost cap2 ≤ IO_STEP_PHYS := reallocPhysCost_le_io_step (by dsimp [FILE_CAP]; omega)
    have hCostS_d : mallocSlotsCost d ≤ IO_STEP_SLOTS := mallocSlotsCost_le_io_step d
    have hCostS_c1 : reallocSlotsCost cap1 ≤ IO_STEP_SLOTS := reallocSlotsCost_le_io_step cap1
    have hCostS_c2 : reallocSlotsCost cap2 ≤ IO_STEP_SLOTS := reallocSlotsCost_le_io_step cap2
    have hpa1 : COMMIT_ENTRY_PHYS ≤ pa := by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa; omega
    have hsa1 : COMMIT_ENTRY_SLOTS ≤ sa := by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa; omega
    have hCE_P : 3 * IO_STEP_PHYS ≤ COMMIT_ENTRY_PHYS := by dsimp [COMMIT_ENTRY_PHYS, IO_STEP_PHYS]; omega
    have hCE_S : 3 * IO_STEP_SLOTS ≤ COMMIT_ENTRY_SLOTS := by dsimp [COMMIT_ENTRY_SLOTS, IO_STEP_SLOTS]; omega
    let elemPtr := base + BitVec.ofNat 64 (48 * done.length)
    rw [dirEntrySliceOwn_append]; dsimp only [DirEntrySliceOwn]
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (RustVecU8Own m.Block elemPtr .full k ∗ RustVecU8Own m.Block (elemPtr + 24#64) .full v) ∗ _) ?_
    refine Entails.trans (sepConj_mono (dirEntry_borrow m.Block elemPtr k v) Entails.rfl) ?_
    v5_unpack; rename_i kPtr vPtr hkvb; rcases hkvb with ⟨hkbnd, hvbnd⟩
    rw [← ptsToU64_pair_eq (elemPtr + 32#64) vPtr (BitVec.ofNat 64 v.length),
        show (elemPtr + 32#64) + 8#64 = elemPtr + 40#64 by fast_bv]
    dsimp only [mainBlk]; prog_enter; prog_steps_block
    prog_ext_call! (mainCall_noAllocShim (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)) => _
    prog_steps_block
    prog_ext_call! (mainCall_alloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) pa sa) => buf0
    · rw [hd_tn]; exact ⟨hd1, by dsimp [MAX_MALLOC_REQ]; omega, by decide, by change 1 ≤ dirBytes.length; omega,
        by dsimp [d] at hCostP_d; omega, by dsimp [d] at hCostS_d; omega⟩
    rw [hd_tn]; v5_unpack; rename_i hbuf0p; rcases hbuf0p with ⟨hbuf0Nz, _, _, hbuf0Bnd⟩
    prog_steps_block
    rw [beq_eq_false_iff_ne.mpr hbuf0Nz]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
      (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .discarded dirBytes)
      (xs := [buf0, pathPtr, BitVec.ofNat 64 d]) (F := _) rfl rfl
      (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨hd_tn, rfl, hbuf0Bnd, hPathBnd⟩ Entails.rfl) Entails.rfl)) ?_
    intro _mc0; dsimp only []; v5_unpack; rename_i _hmc0
    v5_split_uninit (ab 0 + 1112#64) into [8, 8, 8]
    prog_steps_block
    have hcap1_eq : rawVecGrowCapGen 1 d ((BitVec.ofNat 64 d).toNat + (1#64).toNat) = cap1 := by rw [hd_tn]; rfl
    have hres1 : ptsToUninit (buf0 + BitVec.ofNat 64 d) (d - d) = emp := by
      rw [Nat.sub_self, AtomSep.ptsToUninit_zero]
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
    rw [← hres1]
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (mainCall_doReserve (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
        (ab 0 + 1112#64) buf0 d dirBytes (pa - mallocPhysCost d) (sa - mallocSlotsCost d))
      (xs := [ab 0 + 1112#64, BitVec.ofNat 64 d, 1#64, 1#64, 1#64]) (F := _) rfl rfl
      (by
        dsimp only [d, gprPre, doReserveGrowSpec, regsOfGpr, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64, ptsToU64]
        rw [h1120, hcap1_eq, Nat.one_mul]
        exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
          ⟨rfl, h1112_bnd, rfl, rfl, by decide, by decide, by decide, hd1, hbuf0Nz, Nat.le_refl _,
           by dsimp [MAX_MALLOC_REQ]; omega,
           by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa; rw [Nat.one_mul]; dsimp only [d] at hCostP_d ⊢; omega,
           by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa; rw [Nat.one_mul]; dsimp only [d] at hCostS_d ⊢; omega⟩ Entails.rfl) Entails.rfl)) ?_
    dsimp only [gprPost0, doReserveGrowSpec, regsOfGpr]; rw [h1120, hcap1_eq]
    v5_unpack; rename_i buf1 hbuf1p; rcases hbuf1p with ⟨hbuf1Nz, _, _, hbuf1Bnd⟩
    simp only [Nat.one_mul] at hbuf1Bnd ⊢
    refine Entails.trans (by v5_fast_perm : _ ⊢ m.Heap (pa - mallocPhysCost d - reallocPhysCost cap1 + freePhysRefund d) (sa - mallocSlotsCost d - reallocSlotsCost cap1) ∗ _) ?_
    refine Entails.trans (sepConj_mono (m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)) Entails.rfl) ?_
    have hSplitSlash : ptsToUninit (buf1 + BitVec.ofNat 64 d) (cap1 - d) =
        (ptsToUninit (buf1 + BitVec.ofNat 64 d) 1 ∗ ptsToUninit (buf1 + BitVec.ofNat 64 (d + 1)) (cap1 - (d + 1))) := by
      rw [← show 1 + (cap1 - (d + 1)) = cap1 - d by omega, AtomSep.ptsToUninit_add (by omega),
          show (buf1 + BitVec.ofNat 64 d) + 1#64 = buf1 + BitVec.ofNat 64 (d + 1) by rw [BitVec.ofNat_add]; fast_bv]
    rw [hSplitSlash]; prog_steps_block
    have hSlashPts : ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 d) .full [0x2f#8] =
        ptsTo buf1 .full (dirBytes ++ [0x2f#8]) := by dsimp only [d]; rw [AtomSep.ptsTo_append (by simp; omega)]
    have hTail : ∀ (buf : BitVec 64) (cap pa2 sa2 : Nat),
        1 ≤ cap → d + 1 + k.length ≤ cap → cap ≤ 8192 → buf ≠ 0#64 → buf.toNat + cap ≤ 2 ^ 64 →
        pa - COMMIT_ENTRY_PHYS ≤ pa2 → sa - COMMIT_ENTRY_SLOTS ≤ sa2 →
        ptsTo buf .full (dirBytes ++ [0x2f#8]) ∗ ptsToUninit (buf + BitVec.ofNat 64 (d + 1)) (cap - (d + 1)) ∗
        m.Block buf cap ∗ m.Heap pa2 sa2 ∗
        ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 1120#64) .full buf ∗
        ptsToU64 (ab 0 + 1128#64) .full (BitVec.ofNat 64 (d + 1)) ∗ ptsToU64 (ab 0 + 72#64) .full kPtr ∗
        ptsToU64 (elemPtr + 8#64) .full kPtr ∗ ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
        ptsToU64 (elemPtr + 32#64) .full vPtr ∗ ptsToU64 (elemPtr + 40#64) .full (BitVec.ofNat 64 v.length) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest m.Block elemPtr kPtr vPtr k v ∗
        DirEntrySliceOwn m.Block base .full done ∗ DirEntrySliceOwn m.Block (elemPtr + 48#64) .full rest ∗
        ptsToU64 (ab 0 + 64#64) .full pathPtr ∗ ptsTo pathPtr .discarded dirBytes ∗
        commitIoRes outBs errBs ∗ fsTreeOwn .full tree ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 107
          [Val.int .w64 lenW, Val.int .w64 buf, Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64),
           Val.int .w64 (BitVec.ofNat 64 k.length), Val.int .w64 cstrPtr,
           Val.int .w64 (BitVec.ofNat 64 (48 * (rest.length + 1))),
           Val.int .w64 (BitVec.ofNat 64 cap), Val.int .w64 (BitVec.ofNat 64 (d + 1)),
           Val.int .w64 (BitVec.ofNat 64 d), Val.int .w64 (elemPtr + 40#64)] := by
      intro buf cap pa2 sa2 hcap1 hcapGe hcapLe hbufNz hbufBnd hpa2 hsa2
      have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hSplitK : ptsToUninit (buf + BitVec.ofNat 64 (d + 1)) (cap - (d + 1)) =
          (ptsToUninit (buf + BitVec.ofNat 64 (d + 1)) k.length ∗
           ptsToUninit (buf + BitVec.ofNat 64 (d + 1 + k.length)) (cap - (d + 1 + k.length))) := by
        rw [← show k.length + (cap - (d + 1 + k.length)) = cap - (d + 1) by omega,
            AtomSep.ptsToUninit_add (by omega),
            show (buf + BitVec.ofNat 64 (d + 1)) + BitVec.ofNat 64 k.length = buf + BitVec.ofNat 64 (d + 1 + k.length) by
              rw [BitVec.ofNat_add]; fast_bv]
      rw [hSplitK]; dsimp only [mainBlk]; prog_enter; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
        (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .full k)
        (xs := [buf + BitVec.ofNat 64 (d + 1), kPtr, BitVec.ofNat 64 k.length]) (F := _) rfl rfl
        (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨hk_tn, rfl,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega, hkbnd⟩ Entails.rfl) Entails.rfl)) ?_
      intro _mcK; dsimp only []; v5_unpack; rename_i _hmcK
      have hFullPath : ptsTo buf .full (dirBytes ++ [0x2f#8]) ∗ ptsTo (buf + BitVec.ofNat 64 (d + 1)) .full k =
          ptsTo buf .full (dirBytes ++ [0x2f#8] ++ k) := by
        symm; rw [AtomSep.ptsTo_append (by simp; omega), show (dirBytes ++ [0x2f#8]).length = d + 1 by simp [d]]
      have hFullLen : BitVec.ofNat 64 (d + 1) + BitVec.ofNat 64 k.length =
          BitVec.ofNat 64 (dirBytes ++ [0x2f#8] ++ k).length := by
        rw [show (dirBytes ++ [0x2f#8] ++ k).length = d + 1 + k.length by simp [d]; omega, ← BitVec.ofNat_add]
      prog_steps_block
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo buf .full (dirBytes ++ [0x2f#8]) ∗ ptsTo (buf + BitVec.ofNat 64 (d + 1)) .full k) ∗ _) ?_
      rw [hFullPath]; dsimp only [commitIoRes]
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
        (mainCall_writeFile (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
          buf vPtr .full .full tree (dirBytes ++ [0x2f#8] ++ k) v outBs errBs)
        (xs := [buf, BitVec.ofNat 64 (d + 1) + BitVec.ofNat 64 k.length, vPtr, BitVec.ofNat 64 v.length]) (F := _) rfl rfl
        (by dsimp only [gprPre, writeFileOkSpec, regsOfGpr]
            exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
              ⟨rfl, hFullLen, rfl, rfl, heff4096, hNoNul, by simp only [List.length_append, List.length_singleton]; omega,
               hvbnd, hvMax, hRel, hReg, hRes, hMode, hIno⟩ Entails.rfl) Entails.rfl)) ?_
      intro wfRet; dsimp only [gprPost1, writeFileOkSpec, regsOfGpr]; v5_unpack; rename_i hwf; subst hwf
      prog_steps_block; prog_enter; prog_steps_block
      rw [ofNat_beq_zero_false hcap1 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hBufUn : ptsTo buf .full (dirBytes ++ [0x2f#8] ++ k) ∗
          ptsToUninit (buf + BitVec.ofNat 64 (d + 1 + k.length)) (cap - (d + 1 + k.length)) ⊢ |==> ptsToUninit buf cap :=
        bupd_uninit_merge (bupd_forget_bytes buf _ (by simp [d]; omega)) (AtomSep.bupd_intro _) rfl (by omega) (by omega)
      have hStkUn : ptsToU64 (ab 0 + 72#64) .full kPtr ∗
          (ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 1120#64) .full buf ∗ ptsToU64 (ab 0 + 1128#64) .full (BitVec.ofNat 64 (d + 1))) ⊢
          |==> (ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 1112#64) 24) :=
        entails_bupd_sep_pair (bupd_forget_u64 (ab 0 + 72#64) kPtr)
          (by simpa only [show (ab 0 + 1112#64) + 8#64 = ab 0 + 1120#64 by fast_bv, show (ab 0 + 1112#64) + 16#64 = ab 0 + 1128#64 by fast_bv] using
                ptsToU64_3_to_uninit (ab 0 + 1112#64) (BitVec.ofNat 64 cap) buf (BitVec.ofNat 64 (d + 1)))
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((ptsTo buf .full (dirBytes ++ [0x2f#8] ++ k) ∗ ptsToUninit (buf + BitVec.ofNat 64 (d + 1 + k.length)) (cap - (d + 1 + k.length))) ∗
         (ptsToU64 (ab 0 + 72#64) .full kPtr ∗
          (ptsToU64 (ab 0 + 1112#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 1120#64) .full buf ∗ ptsToU64 (ab 0 + 1128#64) .full (BitVec.ofNat 64 (d + 1))))) ∗ _) ?_
      refine Entails.trans (sepConj_mono (entails_bupd_sep_pair hBufUn hStkUn) Entails.rfl) (mainOps_call_bupd ?_)
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
        (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) buf cap pa2 sa2)
        (xs := [buf, BitVec.ofNat 64 cap, 1#64]) (F := _) rfl rfl
        (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hbufNz⟩ Entails.rfl) Entails.rfl)) ?_
      prog_steps_block
      let tree' := writeFileTree tree (normalizePath (cStringOfBytes (dirBytes ++ [0x2f#8] ++ k))) v
      cases rest with
      | nil =>
        change _ ⊢ if (BitVec.ofNat 64 (48 * (0 + 1)) != 48#64) = true then _ else _
        simp only [show (BitVec.ofNat 64 (48 * (0 + 1)) != 48#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        prog_enter; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]
        refine Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono (dirEntry_restore_slice m.Block base kPtr vPtr k v done []) Entails.rfl) ?_)
        rw [List.append_nil, show writeFileTree tree (normalizePath (cStringOfBytes (dirBytes ++ [0x2f#8] ++ k))) v =
              commitDirTree dirBytes tree [(k, v)] by simp [commitDirTree, dirEffectivePath, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes, hd_emp]]
        exact Entails.trans (by v5_fast_perm) (hCont pa2 sa2
          (by simp only [List.length_singleton, Nat.one_mul] at *; omega)
          (by simp only [List.length_singleton, Nat.one_mul] at *; omega))
      | cons kv2 rest2 =>
        have hlen2 : 48 * ((kv2 :: rest2).length + 1) < 2 ^ 64 := by simp only [List.length_cons] at hlen63 ⊢; omega
        have hNe48 : (BitVec.ofNat 64 (48 * ((kv2 :: rest2).length + 1)) != 48#64) = true :=
          bne_iff_ne.mpr fun h => by
            have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen2] at this; simp at this
        change _ ⊢ if (BitVec.ofNat 64 (48 * ((kv2 :: rest2).length + 1)) != 48#64) = true then _ else _
        rw [hNe48]; simp only [↓reduceIte]
        rw [show BitVec.ofNat 64 (48 * ((kv2 :: rest2).length + 1)) - 48#64 = BitVec.ofNat 64 (48 * (kv2 :: rest2).length) by
              rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]; fast_bv,
            show elemPtr + 88#64 = (base + BitVec.ofNat 64 (48 * (done ++ [(k, v)]).length)) + 40#64 by
              simp only [elemPtr, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]; rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fast_bv]
        refine Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono (dirEntry_restore_slice m.Block base kPtr vPtr k v done (kv2 :: rest2)) Entails.rfl) ?_)
        rw [show writeFileTree tree (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) v = tree' by simp [tree', heff]] at hRestValid
        exact Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm)
          (ih (List.cons_ne_nil _ _) (done ++ [(k, v)]) tree' pa2 sa2 remP hRestValid
            (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa ⊢; omega)
            (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa ⊢; omega)
            (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen63 ⊢; omega)
            fun pa' sa' hpa' hsa' => by
              rw [List.append_assoc, List.singleton_append,
                  show commitDirTree dirBytes tree' (kv2 :: rest2) = commitDirTree dirBytes tree ((k, v) :: kv2 :: rest2) by
                    simp [tree', commitDirTree, dirEffectivePath, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes, hd_emp]]
              exact hCont pa' sa'
                (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hpa' ⊢; omega)
                (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsa' ⊢; omega))
    have hd1_eq : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) := by rw [BitVec.ofNat_add]
    have hRemEq : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (d + 1) = BitVec.ofNat 64 (cap1 - (d + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hcap1_ge),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hd1_eq]
    by_cases hNeedGrow : cap1 - (d + 1) < k.length
    · have hUgt : BitVec.ult (BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (d + 1)) (BitVec.ofNat 64 k.length) = true := by
        rw [hRemEq, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
        exact hNeedGrow
      rw [hUgt]; simp only [↓reduceIte]
      prog_enter; prog_steps_block
      have hlenSlash : (dirBytes ++ [0x2f#8]).length = d + 1 := by simp [d]
      have hcap2_eq : rawVecGrowCapGen 1 cap1 ((BitVec.ofNat 64 (d + 1)).toNat + (BitVec.ofNat 64 k.length).toNat) = cap2 := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 d) .full [0x2f#8]) ∗ _) ?_
      rw [hSlashPts]
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
        (mainCall_doReserve (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
          (ab 0 + 1112#64) buf1 cap1 (dirBytes ++ [0x2f#8])
          (pa - mallocPhysCost d - reallocPhysCost cap1) (sa - mallocSlotsCost d - reallocSlotsCost cap1))
        (xs := [ab 0 + 1112#64, BitVec.ofNat 64 (d + 1), BitVec.ofNat 64 k.length, 1#64, 1#64]) (F := _) rfl rfl
        (by
          dsimp only [gprPre, doReserveGrowSpec, regsOfGpr]; rw [h1120, hcap2_eq, hlenSlash, Nat.one_mul]
          exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
            ⟨rfl, h1112_bnd, rfl, rfl, by decide, by decide, by decide, by omega, hbuf1Nz, hcap1_ge,
             by dsimp [MAX_MALLOC_REQ]; omega, by rw [Nat.one_mul]; omega, by rw [Nat.one_mul]; omega⟩ Entails.rfl) Entails.rfl)) ?_
      dsimp only [gprPost0, doReserveGrowSpec, regsOfGpr]; rw [h1120, hcap2_eq, hlenSlash]
      v5_unpack; rename_i buf2 hbuf2p; rcases hbuf2p with ⟨hbuf2Nz, _, _, hbuf2Bnd⟩
      simp only [Nat.one_mul] at hbuf2Bnd ⊢
      refine Entails.trans (by v5_fast_perm : _ ⊢ m.Heap (pa - mallocPhysCost d - reallocPhysCost cap1 - reallocPhysCost cap2 + freePhysRefund cap1) (sa - mallocSlotsCost d - reallocSlotsCost cap1 - reallocSlotsCost cap2) ∗ _) ?_
      refine Entails.trans (sepConj_mono (m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)) Entails.rfl) ?_
      prog_steps_block
      dsimp only [d] at hres1; rw [hres1]
      exact Entails.trans (by dsimp only [commitIoRes, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; v5_fast_cancel)
        (hTail buf2 cap2 (pa - mallocPhysCost d - reallocPhysCost cap1 - reallocPhysCost cap2)
          (sa - mallocSlotsCost d - reallocSlotsCost cap1 - reallocSlotsCost cap2)
          (by omega) hcap2_ge hcap2_le8192 hbuf2Nz hbuf2Bnd (by omega) (by omega))
    · have hUgt : BitVec.ult (BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (d + 1)) (BitVec.ofNat 64 k.length) = false := by
        rw [hRemEq, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false_iff_not]
        exact hNeedGrow
      rw [hUgt]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      rw [ofNat_beq_zero_false hk1 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo buf1 .full dirBytes ∗ ptsTo (buf1 + BitVec.ofNat 64 d) .full [0x2f#8]) ∗ _) ?_
      rw [hSlashPts]; dsimp only [d] at hres1; rw [hres1]; simp only [AtomSep.emp_sepConj]
      exact Entails.trans (by dsimp only [commitIoRes, ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]; v5_fast_cancel)
        (hTail buf1 cap1 (pa - mallocPhysCost d - reallocPhysCost cap1) (sa - mallocSlotsCost d - reallocSlotsCost cap1)
          (by omega) (by omega) (by omega) hbuf1Nz hbuf1Bnd (by omega) (by omega))

/-- `b99..b130`: commit one `Dir` at `storesBase + 40 * dirIdx` (`dirIdx < 8`), freeing its heap
entries and backing buffer, and arriving at `b130` with `dirHdrP ⊢ |==> ptsToUninit dirPtr 40`. -/
private theorem main_commit_one_dir_b99
    (nW cstrPtr storesBase pathPtr : BitVec 64)
    (dirIdx : Nat) (dirBytes : List (BitVec 8)) (changed : DirChanges)
    (outBs errBs : List (BitVec 8)) (tree : FsTree) (pa sa : Nat) (remP : SepProp)
    (_hdirIdx : dirIdx < 8) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hdLen32 : dirBytes.length ≤ 32)
    (hPathBnd : dirBytes ≠ [] → pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hvalid : CommitDirValid dirBytes tree changed)
    (hpa : changed.length * COMMIT_ENTRY_PHYS ≤ pa) (hsa : changed.length * COMMIT_ENTRY_SLOTS ≤ sa)
    (hCont : ∀ (dirHdrP : SepProp) (pa' sa' : Nat),
      (dirHdrP ⊢ |==> ptsToUninit (storesBase + BitVec.ofNat 64 (40 * dirIdx)) 40) →
      pa - changed.length * COMMIT_ENTRY_PHYS ≤ pa' → sa - changed.length * COMMIT_ENTRY_SLOTS ≤ sa' →
      dirHdrP ∗ ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
      (if dirBytes.isEmpty then emp else ptsTo pathPtr .discarded dirBytes) ∗
      commitIoRes outBs errBs ∗ fsTreeOwn .full (commitDirTree dirBytes tree changed) ∗ m.Heap pa' sa' ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 130
          [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
           Val.int .w64 40#64, Val.int .w64 (BitVec.ofNat 64 (dirIdx + 1)), Val.int .w64 storesBase]) :
    DirOwn m.Block (storesBase + BitVec.ofNat 64 (40 * dirIdx)) pathPtr dirBytes.length .full changed ∗
    ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
    (if dirBytes.isEmpty then emp else ptsTo pathPtr .discarded dirBytes) ∗
    commitIoRes outBs errBs ∗ fsTreeOwn .full tree ∗ m.Heap pa sa ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 99
        [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
         Val.int .w64 40#64, Val.int .w64 (BitVec.ofNat 64 dirIdx), Val.int .w64 storesBase] := by
  let dirPtr := storesBase + BitVec.ofNat 64 (40 * dirIdx)
  have hDirMul : BitVec.ofNat 64 dirIdx * 40#64 = BitVec.ofNat 64 (40 * dirIdx) := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hNextIdx : BitVec.ofNat 64 dirIdx + 1#64 = BitVec.ofNat 64 (dirIdx + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  refine Entails.trans (sepConj_mono (dirOwn_open_hdr5 m.Block dirPtr pathPtr dirBytes.length changed) Entails.rfl) ?_
  v5_unpack; rename_i cap bufPtr hdp; rcases hdp with ⟨_, hlenLeCap, hcap63, h48cap63, hbufNz, _, hbufBnd⟩
  have hDirHdrUn := dirHdr5_to_uninit dirPtr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 changed.length) pathPtr (BitVec.ofNat 64 dirBytes.length)
  dsimp only [mainBlk]; prog_enter
  rw [show dirPtr = storesBase + BitVec.ofNat 64 dirIdx * 40#64 by rw [hDirMul]]
  prog_steps_block
  rw [← show dirPtr = storesBase + BitVec.ofNat 64 dirIdx * 40#64 by rw [hDirMul], hNextIdx,
      beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero (by omega))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  cases changed with
  | nil =>
    dsimp only [List.length_nil]; conv_rhs => simp only [beq_self_eq_true, ↓reduceIte]
    dsimp only [commitDirTree] at hCont
    prog_enter; prog_steps_block
    by_cases hCap0 : cap = 0
    · subst hCap0; conv_rhs => simp only [beq_self_eq_true, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ DirHeapOwn m.Block 0 bufPtr [] ∗ _) ?_
      refine Entails.trans (sepConj_mono (dirHeapOwn_nil m.Block 0 bufPtr) Entails.rfl) ?_
      simp only [↓reduceIte, AtomSep.emp_sepConj]
      exact Entails.trans (by v5_fast_perm) (hCont _ pa sa hDirHdrUn (by omega) (by omega))
    · rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ DirHeapOwn m.Block cap bufPtr [] ∗ _) ?_
      refine Entails.trans (sepConj_mono (dirHeapOwn_nil m.Block cap bufPtr) Entails.rfl) ?_
      simp only [hCap0, ↓reduceIte]
      prog_enter; prog_steps_block
      refine Entails.trans (by v5_fast_perm : _ ⊢
        (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
         ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 0) ∗ ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
         ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hDirHdrUn Entails.rfl) (mainOps_call_bupd ?_)
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) bufPtr (48 * cap) pa sa) => _
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]
      exact Entails.trans (by v5_fast_perm) (hCont (ptsToUninit dirPtr 40) pa sa (AtomSep.bupd_intro _) (by omega) (by omega))
  | cons kv0 rest0 =>
    let changed' := kv0 :: rest0
    have hChangedNe : changed' ≠ [] := List.cons_ne_nil _ _
    have hcl_le : changed'.length ≤ cap := hlenLeCap
    have hCapNe0 : cap ≠ 0 := by simp at hlenLeCap; omega
    have hMul48 : ((BitVec.ofNat 64 changed'.length + (BitVec.ofNat 64 changed'.length <<< 1)) <<< 4) =
        BitVec.ofNat 64 (48 * changed'.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
      rw [Nat.mod_eq_of_lt (by omega : changed'.length < _), Nat.mod_eq_of_lt (by omega : changed'.length * 2 < _),
          Nat.mod_eq_of_lt (by omega : changed'.length + changed'.length * 2 < _),
          Nat.mod_eq_of_lt (by omega : (changed'.length + changed'.length * 2) * 16 < _),
          Nat.mod_eq_of_lt (by omega : 48 * changed'.length < _)]; omega
    have hOpenHeap : DirHeapOwn m.Block cap bufPtr changed' ⊢
        DirEntrySliceOwn m.Block bufPtr .full changed' ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed'.length)) (48 * (cap - changed'.length)) ∗
        m.Block bufPtr (48 * cap) := by
      unfold DirHeapOwn; v5_unpack; simp only [hCapNe0, ↓reduceIte]; v5_fast_perm
    rw [ofNat_beq_zero_false (by simp) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hAfter122 : ∀ (slot64P : SepProp) (pa' sa' : Nat),
        (slot64P ⊢ |==> ptsToUninit (ab 0 + 64#64) 16) →
        pa - changed'.length * COMMIT_ENTRY_PHYS ≤ pa' → sa - changed'.length * COMMIT_ENTRY_SLOTS ≤ sa' →
        DirEntrySliceOwn m.Block bufPtr .full changed' ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed'.length)) (48 * (cap - changed'.length)) ∗
        m.Block bufPtr (48 * cap) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
        ptsToU64 (ab 0 + 40#64) .full storesBase ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ∗
        slot64P ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed'.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        (if dirBytes.isEmpty then emp else ptsTo pathPtr .discarded dirBytes) ∗
        commitIoRes outBs errBs ∗ fsTreeOwn .full (commitDirTree dirBytes tree changed') ∗ m.Heap pa' sa' ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 122
          [Val.int .w64 (BitVec.ofNat 64 changed'.length), Val.int .w64 nW,
           Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr] := by
      intro slot64P pa' sa' hSlot64Un hpa' hsa'
      dsimp only [mainBlk]; prog_enter; prog_steps_block
      refine Entails.trans (by v5_fast_perm)
        (main_commit_free_entries_b124 bufPtr nW (ab 0 + 1152#64) cstrPtr
          (BitVec.ofNat 64 (dirIdx + 1)) storesBase (BitVec.ofNat 64 cap) pa' sa'
          changed' hChangedNe (by omega) bufPtr _ fun hdrP hHdrUn => ?_)
      dsimp only [mainBlk]; prog_enter; prog_steps_block
      rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hBufReclaim : hdrP ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed'.length)) (48 * (cap - changed'.length)) ⊢
          |==> ptsToUninit bufPtr (48 * cap) :=
        bupd_uninit_merge hHdrUn (AtomSep.bupd_intro _) rfl (by omega) (by omega)
      have hSlot24Un : ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 40#64) .full storesBase ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1)) ⊢
          |==> ptsToUninit (ab 0 + 24#64) 32 := by v5_forget_uninit
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((hdrP ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed'.length)) (48 * (cap - changed'.length))) ∗
         (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 32#64) .full bufPtr ∗
          ptsToU64 (ab 0 + 40#64) .full storesBase ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (dirIdx + 1))) ∗
         slot64P ∗
         (ptsToU64 dirPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) .full bufPtr ∗
          ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed'.length) ∗
          ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 dirBytes.length))) ∗ _) ?_
      refine Entails.trans (sepConj_mono
        (entails_bupd_sep_pair hBufReclaim (entails_bupd_sep_pair hSlot24Un (entails_bupd_sep_pair hSlot64Un hDirHdrUn)))
        Entails.rfl) (mainOps_call_bupd ?_)
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) bufPtr (48 * cap) pa' sa') => _
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]
      exact Entails.trans (by v5_fast_perm) (hCont (ptsToUninit dirPtr 40) pa' sa' (AtomSep.bupd_intro _) hpa' hsa')
    by_cases hDirEmp : dirBytes = []
    · subst hDirEmp; dsimp only [List.length_nil]
      conv_rhs => simp only [beq_self_eq_true, ↓reduceIte]
      v5_split_uninit (ab 0 + 24#64) into [8, 8, 8, 8]
      prog_enter; prog_steps_block; rw [hMul48]
      refine Entails.trans (by v5_fast_perm : _ ⊢ DirHeapOwn m.Block cap bufPtr changed' ∗ _) ?_
      refine Entails.trans (sepConj_mono hOpenHeap Entails.rfl) ?_
      rw [show DirEntrySliceOwn m.Block bufPtr .full changed' = DirEntrySliceOwn m.Block bufPtr .full ([] ++ changed') from rfl,
          show bufPtr + 40#64 = (bufPtr + BitVec.ofNat 64 (48 * ([] : DirChanges).length)) + 40#64 by simp]
      refine Entails.trans (by v5_fast_perm)
        (main_commit_empty_loop_b115 (BitVec.ofNat 64 changed'.length) nW (ab 0 + 1152#64) cstrPtr bufPtr
          outBs errBs changed' hChangedNe [] tree pa sa _ hvalid hpa hsa (by simp; omega) fun pa' sa' hpa' hsa' => ?_)
      rw [List.nil_append]
      exact Entails.trans (by v5_fast_perm) (hAfter122 (ptsToUninit (ab 0 + 64#64) 16) pa' sa' (AtomSep.bupd_intro _) hpa' hsa')
    · rw [ofNat_beq_zero_false (by cases dirBytes <;> simp_all) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hDEmpF : dirBytes.isEmpty = false := by cases dirBytes <;> simp_all
      simp only [hDEmpF, Bool.false_eq_true, ↓reduceIte] at hCont hAfter122 ⊢
      prog_enter; prog_steps_block
      rw [msb_bit_clear_of_lt63 (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_split_uninit (ab 0 + 24#64) into [8, 8, 8, 8]
      v5_split_uninit (ab 0 + 64#64) into [8, 8]
      prog_enter; prog_steps_block; rw [hMul48]
      refine Entails.trans (by v5_fast_perm : _ ⊢ DirHeapOwn m.Block cap bufPtr changed' ∗ _) ?_
      refine Entails.trans (sepConj_mono hOpenHeap Entails.rfl) ?_
      rw [show DirEntrySliceOwn m.Block bufPtr .full changed' = DirEntrySliceOwn m.Block bufPtr .full ([] ++ changed') from rfl,
          show bufPtr + 40#64 = (bufPtr + BitVec.ofNat 64 (48 * ([] : DirChanges).length)) + 40#64 by simp]
      refine Entails.trans (by v5_fast_perm)
        (main_commit_nonempty_loop_b104 (BitVec.ofNat 64 changed'.length) nW cstrPtr bufPtr pathPtr
          dirBytes outBs errBs (by cases dirBytes <;> simp_all) hdLen32 (hPathBnd hDirEmp) hab changed' hChangedNe
          [] tree pa sa _ hvalid hpa hsa (by simp; omega) fun pa' sa' hpa' hsa' => ?_)
      rw [List.nil_append]
      exact Entails.trans (by v5_fast_perm)
        (hAfter122 (ptsToU64 (ab 0 + 64#64) .full pathPtr ∗ ptsToUninit (ab 0 + 72#64) 8) pa' sa' (by v5_forget_uninit) hpa' hsa')

private theorem main_commit_b130_step {nW cstrPtr storesBase : BitVec 64} {k : Nat} (hk : k < 8) {P : SepProp}
    (h : P ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 99
      [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
       Val.int .w64 40#64, Val.int .w64 (BitVec.ofNat 64 k), Val.int .w64 storesBase]) :
    P ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 130
      [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
       Val.int .w64 40#64, Val.int .w64 (BitVec.ofNat 64 k), Val.int .w64 storesBase] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  have hne : (BitVec.ofNat 64 k != 8#64) = true := bne_iff_ne.mpr fun heq => by
    have := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; change k = 8 at this; omega
  rw [hne]; simp only [↓reduceIte]; exact h

private theorem main_commit_b130_done {nW cstrPtr storesBase : BitVec 64} {P : SepProp}
    (h : P ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 171
      [Val.int .w64 0#64, Val.int .w64 nW, Val.int .w64 cstrPtr, Val.int .w64 8#64, Val.int .w64 storesBase]) :
    P ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 130
      [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
       Val.int .w64 40#64, Val.int .w64 8#64, Val.int .w64 storesBase] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block; prog_enter
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, List.getD, List.map]; exact h

private def commitDirListTree (tree : FsTree) : List (BitVec 64 × List (BitVec 8) × DirChanges) → FsTree
  | [] => tree
  | (_, dBs, ch) :: rest => commitDirListTree (commitDirTree dBs tree ch) rest

private def commitDirListValid (tree : FsTree) : List (BitVec 64 × List (BitVec 8) × DirChanges) → Prop
  | [] => True
  | (pPtr, dBs, ch) :: rest =>
      dBs.length ≤ 32 ∧ (dBs ≠ [] → pPtr.toNat + dBs.length ≤ 2 ^ 64) ∧
      CommitDirValid dBs tree ch ∧ commitDirListValid (commitDirTree dBs tree ch) rest

private def commitDirListEntries : List (BitVec 64 × List (BitVec 8) × DirChanges) → Nat
  | [] => 0
  | (_, _, ch) :: rest => ch.length + commitDirListEntries rest

private def commitDirListOwn (block : BitVec 64 → Nat → SepProp) (sb : BitVec 64) :
    Nat → List (BitVec 64 × List (BitVec 8) × DirChanges) → SepProp
  | _, [] => emp
  | k, (pPtr, dBs, ch) :: rest =>
      DirOwn block (sb + BitVec.ofNat 64 (40 * k)) pPtr dBs.length .full ch ∗
      (if dBs.isEmpty then emp else ptsTo pPtr .discarded dBs) ∗
      commitDirListOwn block sb (k + 1) rest

private def commitDirListRo : List (BitVec 64 × List (BitVec 8) × DirChanges) → SepProp
  | [] => emp
  | (pPtr, dBs, _) :: rest =>
      (if dBs.isEmpty then emp else ptsTo pPtr .discarded dBs) ∗ commitDirListRo rest

private theorem main_commit_dir_list
    (nW cstrPtr : BitVec 64) (outBs errBs : List (BitVec 8))
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (dirs : List (BitVec 64 × List (BitVec 8) × DirChanges)) :
    ∀ (k : Nat) (tree : FsTree) (pa sa : Nat) (remP : SepProp),
      k < 8 →
      k + dirs.length = 8 →
      commitDirListValid tree dirs →
      commitDirListEntries dirs * COMMIT_ENTRY_PHYS ≤ pa →
      commitDirListEntries dirs * COMMIT_ENTRY_SLOTS ≤ sa →
      (∀ (hdrsP : SepProp) (pa' sa' : Nat),
        (hdrsP ⊢ |==> ptsToUninit ((ab 0 + 456#64) + BitVec.ofNat 64 (40 * k)) (40 * dirs.length)) →
        pa - commitDirListEntries dirs * COMMIT_ENTRY_PHYS ≤ pa' →
        sa - commitDirListEntries dirs * COMMIT_ENTRY_SLOTS ≤ sa' →
        hdrsP ∗ ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
        commitDirListRo dirs ∗ commitIoRes outBs errBs ∗ fsTreeOwn .full (commitDirListTree tree dirs) ∗ m.Heap pa' sa' ∗ remP ⊢
          mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 171
            [Val.int .w64 0#64, Val.int .w64 nW, Val.int .w64 cstrPtr, Val.int .w64 8#64, Val.int .w64 (ab 0 + 456#64)]) →
      commitDirListOwn m.Block (ab 0 + 456#64) k dirs ∗
      ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
      commitIoRes outBs errBs ∗ fsTreeOwn .full tree ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 99
          [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
           Val.int .w64 40#64, Val.int .w64 (BitVec.ofNat 64 k), Val.int .w64 (ab 0 + 456#64)] := by
  induction dirs with
  | nil => intro k _ _ _ _ hkl hk; simp at hk; omega
  | cons d rest ih =>
    rcases d with ⟨pPtr, dBs, ch⟩
    intro k tree pa sa remP hkl hk hval hpa hsa hCont
    rcases hval with ⟨hd32, hpb, hv, hrestV⟩
    dsimp only [commitDirListOwn, commitDirListEntries, commitDirListTree, commitDirListRo] at hpa hsa hCont ⊢
    simp only [Nat.add_mul] at hpa hsa
    refine Entails.trans (by v5_fast_perm)
      (main_commit_one_dir_b99 nW cstrPtr (ab 0 + 456#64) pPtr k dBs ch outBs errBs tree pa sa
        (commitDirListOwn m.Block (ab 0 + 456#64) (k + 1) rest ∗ remP)
        hkl hab hd32 hpb hv (by omega) (by omega) fun hdr0 pa0 sa0 hhdr0 hpa0 hsa0 => ?_)
    cases rest with
    | nil =>
      have hk8 : k + 1 = 8 := by simp at hk; omega
      rw [hk8]; apply main_commit_b130_done
      dsimp only [commitDirListOwn, commitDirListEntries, commitDirListTree, commitDirListRo] at hCont ⊢
      exact Entails.trans (by v5_fast_perm) (hCont hdr0 pa0 sa0 hhdr0 (by simp at *; omega) (by simp at *; omega))
    | cons d2 rest2 =>
      apply main_commit_b130_step (by simp at hk; omega)
      refine Entails.trans (by v5_fast_perm)
        (ih (k + 1) (commitDirTree dBs tree ch) pa0 sa0
          (hdr0 ∗ (if dBs.isEmpty then emp else ptsTo pPtr .discarded dBs) ∗ remP)
          (by simp at hk; omega) (by simp at hk ⊢; omega) hrestV (by omega) (by omega) fun hdrRest pa' sa' hhdrRest hpa' hsa' => ?_)
      have hMerge : (hdr0 ∗ hdrRest) ⊢
          |==> ptsToUninit ((ab 0 + 456#64) + BitVec.ofNat 64 (40 * k)) (40 * ((pPtr, dBs, ch) :: d2 :: rest2).length) :=
        bupd_uninit_merge hhdr0 hhdrRest
          (by rw [BitVec.add_assoc (ab 0 + 456#64), ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one])
          (by simp; omega)
          (by simp only [List.length_cons] at hk ⊢; omega)
      exact Entails.trans (by v5_fast_perm)
        (hCont (hdr0 ∗ hdrRest) pa' sa' hMerge
          (by rw [Nat.add_mul, ← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right hpa0 _) hpa')
          (by rw [Nat.add_mul, ← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right hsa0 _) hsa'))

/-- `b99..b131 -> b171`: commit all 8 `Dir` fields of `StoresOwn` at `storesBase = ab 0 + 456#64`. -/
private theorem main_commit_all_8_b99
    (nW cstrPtr : BitVec 64) (st : StoresState) (outBs errBs : List (BitVec 8))
    (tree : FsTree) (pa sa : Nat) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hRoBnd : dirRoBnd pl)
    (hvalid : CommitStoresValid tree st)
    (hpa : totalStoresEntries st * COMMIT_ENTRY_PHYS ≤ pa) (hsa : totalStoresEntries st * COMMIT_ENTRY_SLOTS ≤ sa)
    (hCont : ∀ (storesP : SepProp) (pa' sa' : Nat),
      (storesP ⊢ |==> ptsToUninit (ab 0 + 456#64) 320) →
      pa - totalStoresEntries st * COMMIT_ENTRY_PHYS ≤ pa' → sa - totalStoresEntries st * COMMIT_ENTRY_SLOTS ≤ sa' →
      storesP ∗ ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
      dirRoData pl ∗ commitIoRes outBs errBs ∗ fsTreeOwn .full (commitStoresTree tree st) ∗ m.Heap pa' sa' ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 171
          [Val.int .w64 0#64, Val.int .w64 nW, Val.int .w64 cstrPtr, Val.int .w64 8#64, Val.int .w64 (ab 0 + 456#64)]) :
    StoresOwn pl m.Block (ab 0 + 456#64) .full st ∗
    ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗
    dirRoData pl ∗ commitIoRes outBs errBs ∗ fsTreeOwn .full tree ∗ m.Heap pa sa ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 99
        [Val.int .w64 nW, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr,
         Val.int .w64 40#64, Val.int .w64 0#64, Val.int .w64 (ab 0 + 456#64)] := by
  let dirs : List (BitVec 64 × List (BitVec 8) × DirChanges) :=
    [(1#64, [], st.identityOwn),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id, identitiesDirBytes, st.identityPeers),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id, signedPreKeysDirBytes, st.signed),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id, oneTimeKyberDirBytes, st.kyberOneTime),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id, lastResortKyberDirBytes, st.kyberLastResort),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id, oneTimePreKeysDirBytes, st.oneTime),
     (pl.atomAddr cst8Atom.id, sessionsDirBytes, st.sessions),
     (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id, pubDirBytes, st.pubDir)]
  rcases hRoBnd with ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  rcases hvalid with ⟨_, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
  have hEntEq : commitDirListEntries dirs = totalStoresEntries st := by
    dsimp only [dirs, commitDirListEntries, totalStoresEntries]; omega
  have hTrEq : commitDirListTree tree dirs = commitStoresTree tree st := rfl
  have hVal : commitDirListValid tree dirs :=
    ⟨by decide, fun h => absurd rfl h, hv0,
     by decide, fun _ => hb1, hv1, by decide, fun _ => hb2, hv2,
     by decide, fun _ => hb3, hv3, by decide, fun _ => hb4, hv4,
     by decide, fun _ => hb5, hv5, by decide, fun _ => hb6, hv6,
     by decide, fun _ => hb7, hv7, trivial⟩
  have hDirNe : identitiesDirBytes.isEmpty = false ∧ signedPreKeysDirBytes.isEmpty = false ∧
      oneTimeKyberDirBytes.isEmpty = false ∧ lastResortKyberDirBytes.isEmpty = false ∧
      oneTimePreKeysDirBytes.isEmpty = false ∧ sessionsDirBytes.isEmpty = false ∧ pubDirBytes.isEmpty = false := by decide
  have hOwnEq : StoresOwn pl m.Block (ab 0 + 456#64) .full st ∗ dirRoData pl ⊢ commitDirListOwn m.Block (ab 0 + 456#64) 0 dirs := by
    unfold StoresOwn; v5_unpack; dsimp only [dirs, commitDirListOwn, dirRoData]
    simp only [List.isEmpty_nil, hDirNe.1, hDirNe.2.1, hDirNe.2.2.1, hDirNe.2.2.2.1, hDirNe.2.2.2.2.1, hDirNe.2.2.2.2.2.1, hDirNe.2.2.2.2.2.2,
      ↓reduceIte, Bool.false_eq_true, AtomSep.emp_sepConj, AtomSep.sepConj_emp, show (ab 0 + 456#64) + BitVec.ofNat 64 (40 * 0) = ab 0 + 456#64 by simp]
    v5_fast_perm
  have hRoEq : commitDirListRo dirs ⊢ dirRoData pl := by
    dsimp only [dirs, commitDirListRo, dirRoData]
    simp only [List.isEmpty_nil, hDirNe.1, hDirNe.2.1, hDirNe.2.2.1, hDirNe.2.2.2.1, hDirNe.2.2.2.2.1, hDirNe.2.2.2.2.2.1, hDirNe.2.2.2.2.2.2,
      ↓reduceIte, Bool.false_eq_true, AtomSep.emp_sepConj, AtomSep.sepConj_emp]; v5_fast_perm
  refine Entails.trans (by v5_fast_perm : _ ⊢ (StoresOwn pl m.Block (ab 0 + 456#64) .full st ∗ dirRoData pl) ∗ _) ?_
  refine Entails.trans (sepConj_mono hOwnEq Entails.rfl) ?_
  refine Entails.trans (by v5_fast_perm)
    (main_commit_dir_list nW cstrPtr outBs errBs hab dirs 0 tree pa sa remP (by omega) rfl hVal
      (hEntEq ▸ hpa) (hEntEq ▸ hsa) fun hdrsP pa' sa' hhdrs hpa' hsa' => ?_)
  rw [hEntEq] at hpa' hsa'; rw [hTrEq]
  refine Entails.trans (by v5_fast_perm : _ ⊢ commitDirListRo dirs ∗ _) ?_
  refine Entails.trans (sepConj_mono hRoEq Entails.rfl) ?_
  dsimp only [dirs, List.length_cons, List.length_nil] at hhdrs
  exact Entails.trans (by v5_fast_perm) (hCont hdrsP pa' sa' (by simpa using hhdrs) hpa' hsa')

/-! ## 5. `Stores::open()`, `cli::run`, & SIMD Relocation (`b96..b98`) -/

private theorem dirSimdBytes_split3 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (LibsignalBinary.Proofs.Cli.MainExecMain1.dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold LibsignalBinary.Proofs.Cli.MainExecMain1.dirSimdBytes
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
      show BitVec.ofNat 64 (leBytes128 a).length = 16#64 from rfl,
      show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl, AtomSep.sepConj_assoc]

private theorem storesSimdBytes_split24 (p : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    ptsTo p .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) =
      (ptsTo p .full (leBytes128 a0) ∗ ptsTo (p + 16#64) .full (leBytes128 b0) ∗ ptsTo (p + 32#64) .full (leBytes64 c0) ∗
       ptsTo (p + 40#64) .full (leBytes128 a1) ∗ ptsTo (p + 56#64) .full (leBytes128 b1) ∗ ptsTo (p + 72#64) .full (leBytes64 c1) ∗
       ptsTo (p + 80#64) .full (leBytes128 a2) ∗ ptsTo (p + 96#64) .full (leBytes128 b2) ∗ ptsTo (p + 112#64) .full (leBytes64 c2) ∗
       ptsTo (p + 120#64) .full (leBytes128 a3) ∗ ptsTo (p + 136#64) .full (leBytes128 b3) ∗ ptsTo (p + 152#64) .full (leBytes64 c3) ∗
       ptsTo (p + 160#64) .full (leBytes128 a4) ∗ ptsTo (p + 176#64) .full (leBytes128 b4) ∗ ptsTo (p + 192#64) .full (leBytes64 c4) ∗
       ptsTo (p + 200#64) .full (leBytes128 a5) ∗ ptsTo (p + 216#64) .full (leBytes128 b5) ∗ ptsTo (p + 232#64) .full (leBytes64 c5) ∗
       ptsTo (p + 240#64) .full (leBytes128 a6) ∗ ptsTo (p + 256#64) .full (leBytes128 b6) ∗ ptsTo (p + 272#64) .full (leBytes64 c6) ∗
       ptsTo (p + 280#64) .full (leBytes128 a7) ∗ ptsTo (p + 296#64) .full (leBytes128 b7) ∗ ptsTo (p + 312#64) .full (leBytes64 c7)) := by
  unfold storesSimdBytes
  iterate 7 rw [ptsTo_append (by simp)]
  simp only [List.length_append, LibsignalBinary.Proofs.Cli.MainExecMain1.dirSimdBytes_length,
             dirSimdBytes_split3, BitVec.add_assoc, AtomSep.sepConj_assoc]
  rfl

private theorem storesSimdBytes_head8 (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) (buf0 : BitVec 64) (cap0 : Nat)
    (ha0 : a0 = buf0 ++ BitVec.ofNat 64 cap0) :
    storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 =
      leBytes64 (BitVec.ofNat 64 cap0) ++
        (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).drop 8 := by
  have h1 : (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).take 8 =
      leBytes64 (BitVec.ofNat 64 cap0) := by
    unfold storesSimdBytes LibsignalBinary.Proofs.Cli.MainExecMain1.dirSimdBytes
    rw [ha0, AtomSep.Pure.leBytes128_append]; simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [← h1, List.take_append_drop]

/-- `b98 -> main_commit_all_8_b99 -> main_post_commit_b171 -> exit 0`. -/
private theorem main_reloc_and_commit_b98
    (cstrPtr inPtr w58 : BitVec 64) (n inCap : Nat) (inBs : List (BitVec 8))
    (st' : StoresState) (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64)
    (outBs prevOut prevErr : List (BitVec 8)) (tree : FsTree) (pa sa : Nat)
    (slot96P remP : SepProp)
    (hn : 1 ≤ n) (hn_lt : 16 * n < 2 ^ 63) (hptr : cstrPtr ≠ 0#64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hInCap_lt : inCap < 2 ^ 63) (hRoBnd : dirRoBnd pl)
    (hSlot96 : slot96P ⊢ |==> ptsToUninit (ab 0 + 96#64) 24)
    (hvalid : CommitStoresValid tree st')
    (hpa : totalStoresEntries st' * COMMIT_ENTRY_PHYS ≤ pa) (hsa : totalStoresEntries st' * COMMIT_ENTRY_SLOTS ≤ sa)
    (hQ : ∀ pa' sa',
      pa - totalStoresEntries st' * COMMIT_ENTRY_PHYS ≤ pa' → sa - totalStoresEntries st' * COMMIT_ENTRY_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ commitIoRes (prevOut ++ outBs) prevErr ∗ fsTreeOwn .full (commitStoresTree tree st') ∗ remP ⊢ Q [Val.int .w64 0#64]) :
    ptsTo (ab 0 + 440#64) .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗
    StoresRelocInv pl m.Block st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 ∗
    RustVecU8Own m.Block (ab 0 + 760#64) .full outBs ∗
    ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 32 ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
    ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗
    slot96P ∗ ptsToUninit (ab 0 + 120#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48 ∗
    RustVecU8Buf m.Block inCap inPtr inBs ∗ dirRoData pl ∗ commitIoRes prevOut prevErr ∗
    fsTreeOwn .full tree ∗ m.Heap pa sa ∗ ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 98
        [Val.int .w64 (ab 0 + 784#64), Val.int .w64 (ab 0 + 784#64), Val.int .w64 (BitVec.ofNat 64 n),
         Val.int .w64 (ab 0 + 1152#64), Val.int .w64 cstrPtr, Val.int .w64 (ab 0 + 120#64)] := by
  let bs320 := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
  have hbs320 : bs320.length = 320 := storesSimdBytes_length ..
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .full bs320 (n := 320))
    (xs := [ab 0 + 120#64, ab 0 + 440#64, 320#64]) (F := _) rfl rfl
    (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, hbs320, ab_bnd hab 120 320 (by omega), ab_bnd hab 440 320 (by omega)⟩ Entails.rfl) Entails.rfl)) ?_
  intro _mc1; dsimp only []; v5_unpack; rename_i _hmc1
  refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Own m.Block (ab 0 + 760#64) .full outBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (rustVecU8Own_to_vecHeapOwn m.Block (ab 0 + 760#64) outBs) Entails.rfl) ?_
  v5_unpack; rename_i outCap outPtr hOutP; rcases hOutP with ⟨_, hOutCap63⟩
  have h440_split : ptsTo (ab 0 + 440#64) .full bs320 =
      (ptsTo (ab 0 + 440#64) .full (bs320.take 8) ∗ ptsTo (ab 0 + 448#64) .full ((bs320.drop 8).take 8) ∗
       ptsTo (ab 0 + 456#64) .full (bs320.drop 16)) := by
    have h1 : bs320 = bs320.take 8 ++ ((bs320.drop 8).take 8 ++ bs320.drop 16) := by
      rw [show bs320.drop 16 = (bs320.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
    conv_lhs => rw [h1]
    rw [ptsTo_append (by simp [hbs320]), show BitVec.ofNat 64 (bs320.take 8).length = 8#64 by simp [hbs320],
        show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv,
        ptsTo_append (by simp [hbs320]), show BitVec.ofNat 64 ((bs320.drop 8).take 8).length = 8#64 by simp [hbs320],
        show (ab 0 + 448#64) + 8#64 = ab 0 + 456#64 by fast_bv]
  rw [show (ab 0 + 760#64) + 8#64 = ab 0 + 768#64 by fast_bv,
      show (ab 0 + 760#64) + 16#64 = ab 0 + 776#64 by fast_bv,
      h440_split, storesSimdBytes_split24 (ab 0 + 120#64)]
  v5_split_uninit (ab 0) into [8, 8, 8]
  v5_split_uninit (ab 0 + 784#64) into [16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  have hJ784 := (storesSimdBytes_split24 (ab 0 + 784#64) a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).symm
  have hJ120 := (storesSimdBytes_split24 (ab 0 + 120#64) a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJ784 hJ120
  have h456_uninit : ptsTo (ab 0 + 456#64) .full (bs320.drop 16) ∗ ptsToU64 (ab 0 + 760#64) .full (BitVec.ofNat 64 outCap) ∗
      ptsToU64 (ab 0 + 768#64) .full outPtr ⊢ |==> ptsToUninit (ab 0 + 456#64) 320 :=
    bupd_uninit_merge (bupd_forget_bytes (ab 0 + 456#64) (bs320.drop 16) (by simp [hbs320]))
      (bupd_uninit_merge (bupd_forget_u64 (ab 0 + 760#64) (BitVec.ofNat 64 outCap)) (bupd_forget_u64 (ab 0 + 768#64) outPtr) (by fast_bv) rfl (by decide))
      (by fast_bv) rfl (by decide)
  refine Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_mono (Entails.of_eq hJ784) (sepConj_mono (Entails.of_eq hJ120) (sepConj_mono h456_uninit Entails.rfl))) ?_)
  refine Entails.trans (by v5_fast_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 456#64) 320) ∗ _) (mainOps_call_bupd ?_)
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .full bs320 (n := 320))
    (xs := [ab 0 + 456#64, ab 0 + 784#64, 320#64]) (F := _) rfl rfl
    (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, hbs320, ab_bnd hab 456 320 (by omega), ab_bnd hab 784 320 (by omega)⟩ Entails.rfl) Entails.rfl)) ?_
  intro _mc2; dsimp only []; v5_unpack; rename_i _hmc2
  prog_steps_block
  refine Entails.trans (by v5_fast_perm : _ ⊢
    (ptsTo (ab 0 + 456#64) .full bs320 ∗
     StoresRelocInv pl m.Block st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) ∗ _) ?_
  refine Entails.trans (sepConj_mono (storesOwn_of_simdBytes pl m.Block (ab_bnd hab 456 320 (by omega)) st' cap0 buf0
    a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7) Entails.rfl) ?_
  v5_split_uninit (ab 0 + 1104#64) into [8, 24, 16]
  refine Entails.trans (by v5_fast_perm)
    (main_commit_all_8_b99 (BitVec.ofNat 64 n) cstrPtr st' prevOut prevErr tree pa sa _ hab hRoBnd hvalid hpa hsa
      fun storesP pa' sa' hStoresUn hpa' hsa' => ?_)
  have hStack1152 :
      ptsToU64 (ab 0) .full (BitVec.ofNat 64 outBs.length) ∗ ptsToU64 (ab 0 + 8#64) .full outPtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outCap) ∗ ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
      ptsToU64 (ab 0 + 80#64) .full inPtr ∗
      (ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToU64 (ab 0 + 88#64) .full 1#64 ∗ slot96P ∗
       ptsTo (ab 0 + 120#64) .full bs320 ∗ ptsTo (ab 0 + 440#64) .full (bs320.take 8) ∗ ptsToU64 (ab 0 + 448#64) .full 8#64 ∗
       storesP ∗ ptsToU64 (ab 0 + 776#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsTo (ab 0 + 784#64) .full bs320 ∗
       ptsToUninit (ab 0 + 1104#64) 8 ∗ ptsToUninit (ab 0 + 1112#64) 24 ∗ ptsToUninit (ab 0 + 1136#64) 16) ⊢
      |==> ptsToUninit (ab 0) 1152 := by
    have hDyn := entails_bupd_sep_pair hSlot96 (entails_bupd_sep_pair hStoresUn
      (entails_bupd_sep_pair (bupd_forget_bytes (ab 0 + 120#64) bs320 hbs320)
        (entails_bupd_sep_pair (bupd_forget_bytes (n := 8) (ab 0 + 440#64) (bs320.take 8) (by simp [hbs320]))
          (bupd_forget_bytes (ab 0 + 784#64) bs320 hbs320))))
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (slot96P ∗ storesP ∗ ptsTo (ab 0 + 120#64) .full bs320 ∗ ptsTo (ab 0 + 440#64) .full (bs320.take 8) ∗ ptsTo (ab 0 + 784#64) .full bs320) ∗ _) ?_
    refine Entails.trans (sepConj_mono hDyn Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) ?_)
    refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
    v5_forget_uninit
  refine Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm)
    (main_post_commit_b171 cstrPtr outPtr inPtr (ab 0 + 456#64) n outCap inCap pa' sa' outBs inBs prevOut
      hn (by omega) hptr (by omega) (by omega) hab _ _ hStack1152 ?_)
  exact Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm) (Entails.trans (hQ pa' sa' hpa' hsa') (AtomSep.bupd_intro _))

/-- `b96 -> b97` up to `call sym28 (cli::run)`: packs `CliCallOwn (ab 0 + 120#64)` and empty
`StoresOwn (ab 0 + 784#64) {}` while keeping all unrelated resources opaque inside `remP`. -/
private theorem main_b96_pack_stores_and_call
    (cstrPtr inPtr x21 x22 x25 x26 w40 w48 w58 : BitVec 64)
    (n inCap inLen : Nat) (call : CliCallVal) (remP : SepProp)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hCont : ∀ (v27 : BitVec 64),
      CliCallOwn m.Block (ab 0 + 120#64) .full call ∗ StoresOwn pl m.Block (ab 0 + 784#64) .full {} ∗ Cst16Ro pl ∗
      ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗
      ptsToU64 (ab 0 + 64#64) .full w40 ∗ ptsToU64 (ab 0 + 72#64) .full w48 ∗
      ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗ remP ⊢
        ProofLib.V4.wpOps
          (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } (fun o _ => onExit o))
          .erased (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } ab (fun o _ => onExit o)
          [.call 28 6 [36, 35, 26, 25, 24], .pure (.allocaAddr 0 440) [], .load .w64 0,
           .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
          ([Val.int .w64 (ab 0 + 1096#64), Val.int .w64 (ab 0 + 1088#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 1080#64),
            Val.int .w64 (ab 0 + 1056#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 1040#64),
            Val.int .w64 0#64, Val.int .w64 (ab 0 + 1000#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 960#64),
            Val.int .w64 0#64, Val.int .w64 (ab 0 + 920#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 880#64),
            Val.int .w64 0#64, Val.int .w64 (ab 0 + 840#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 816#64),
            Val.int .w64 0#64, Val.int .w64 (ab 0 + 824#64), Val.int .w64 0#64, Val.int .w64 (ab 0 + 800#64),
            Val.v128 (word128OfBytesLE cst16_off90Atom.bytes 0), Val.int .w64 (BitVec.ofNat 64 inLen), Val.int .w64 inPtr,
            Val.int .w64 (ab 0 + 784#64), Val.int .w64 6#64, Val.int .w64 v27,
            Val.int .w64 (ab 0 + 120#64), Val.int .w64 cstrPtr, Val.int .w64 (ab 0 + 1152#64), Val.int .w64 (BitVec.ofNat 64 n),
            Val.int .w64 (ab 0 + 784#64), Val.int .w64 (ab 0 + 784#64), Val.int .w64 (ab 0 + 120#64), Val.int .w64 (ab 0 + 440#64)])
          (fun env' =>
            ProofLib.V4.wpTerm
              (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } (fun o _ => onExit o))
              .erased (mainExt m rd re rp rs rstk abortRunEnv) 97
              (wpBlockTerm
                (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } (fun o _ => onExit o))
                .erased (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } cliMain_l2 ab
                (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
                (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs)) (fun o _ => onExit o))
              (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
              (fun rs => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ Q rs))
              (.condBr 0 140 [38, 36] 98 [40, 39, 38, 37, 36, 35]) env')) :
    CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗ Cst16Ro pl ∗
    ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToU64 (ab 0 + 64#64) .full w40 ∗ ptsToU64 (ab 0 + 72#64) .full w48 ∗
    ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗
    ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 96
        [Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
         Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 x26,
         Val.int .w64 (BitVec.ofNat 64 inCap), Val.int .w64 x25, Val.int .w64 (BitVec.ofNat 64 inLen)] := by
  have hc40 : cst16_off40Atom.bytes = leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0) := by decide
  have hc50 : cst16_off50Atom.bytes = leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0) := by decide
  have hc60 : cst16_off60Atom.bytes = leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0) := by decide
  have hc70 : cst16_off70Atom.bytes = leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0) := by decide
  have hc80 : cst16_off80Atom.bytes = leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0) := by decide
  have hc90 : cst16_off90Atom.bytes = leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0) := by decide
  have hProgSym : ∀ s : SymId,
      (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } (fun o _ => onExit o)).symAddr
        (mainExt m rd re rp rs rstk abortRunEnv) s = mainSymAddr pl s := fun _ => rfl
  have hSym15 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 15 = pl.atomAddr cst16_off50Atom.id := show mainSymAddr pl 15 = _ from mainSymAddr_dataRef rfl
  have hSym16 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 16 = pl.atomAddr cst16_off40Atom.id := show mainSymAddr pl 16 = _ from mainSymAddr_dataRef rfl
  have hSym17 : mainSymAddr pl 17 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id := resolveTarget_atom_zero pl _
  have hSym18 : mainSymAddr pl 18 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id := resolveTarget_atom_zero pl _
  have hSym19 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 19 = pl.atomAddr cst16_off70Atom.id := show mainSymAddr pl 19 = _ from mainSymAddr_dataRef rfl
  have hSym20 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 20 = pl.atomAddr cst16_off60Atom.id := show mainSymAddr pl 20 = _ from mainSymAddr_dataRef rfl
  have hSym21 : mainSymAddr pl 21 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id := resolveTarget_atom_zero pl _
  have hSym22 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 22 = pl.atomAddr cst16_off90Atom.id := show mainSymAddr pl 22 = _ from mainSymAddr_dataRef rfl
  have hSym23 : mainSymAddr pl 23 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id := resolveTarget_atom_zero pl _
  have hSym24 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 24 = pl.atomAddr cst16_off80Atom.id := show mainSymAddr pl 24 = _ from mainSymAddr_dataRef rfl
  have hSym25 : mainSymAddr pl 25 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id := resolveTarget_atom_zero pl _
  have hSym26 : mainSymAddr pl 26 = pl.atomAddr cst8Atom.id := resolveTarget_atom_zero pl _
  have hSym27 : mainSymAddr pl 27 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id := resolveTarget_atom_zero pl _
  unfold Cst16Ro; rw [hc40, hc50, hc60, hc70, hc80, hc90]
  v5_split_uninit (ab 0 + 120#64) into [8, 8, 8, 8, 8, 8, 8]
  v5_split_uninit (ab 0 + 784#64) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 8]
  dsimp only [mainBlk]; prog_enter
  conv_lhs => rw [← hSym16, ← hSym15, ← hSym20, ← hSym19, ← hSym24, ← hSym22]
  prog_steps_block; prog_enter; prog_steps_block
  conv_lhs =>
    rw [hProgSym 17, hProgSym 18, hProgSym 21, hProgSym 23, hProgSym 25, hProgSym 26, hProgSym 27,
        hSym17, hSym18, hSym21, hSym23, hSym25, hSym26, hSym27,
        hSym16, hSym15, hSym20, hSym19, hSym24, hSym22, ← hc40, ← hc50, ← hc60, ← hc70, ← hc80, ← hc90]
  have hPackCall : CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
      ptsToU64 (ab 0 + 120#64) .full x25 ∗ ptsToU64 (ab 0 + 128#64) .full w58 ∗
      ptsToU64 (ab 0 + 136#64) .full x22 ∗ ptsToU64 (ab 0 + 144#64) .full w40 ∗
      ptsToU64 (ab 0 + 152#64) .full w48 ∗ ptsToU64 (ab 0 + 160#64) .full x21 ∗
      ptsToU64 (ab 0 + 168#64) .full x26 ⊢ CliCallOwn m.Block (ab 0 + 120#64) .full call := by
    simpa only [show (ab 0 + 0x78#64) + 8#64 = ab 0 + 128#64 by fast_bv,
                show (ab 0 + 0x88#64) + 8#64 = ab 0 + 144#64 by fast_bv,
                show (ab 0 + 0x98#64) + 8#64 = ab 0 + 160#64 by fast_bv] using
      pack_callOwn_at_78 m.Block (ab 0) (ab_bnd hab 120 56 (by omega)) x21 x22 x25 x26 w40 w48 w58 call
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (sepConj_mono hPackCall (sepConj_mono (pack_empty_stores_at_310 pl m.Block (ab_bnd hab 784 320 (by omega))) Entails.rfl))
      (Entails.trans (by dsimp only [Cst16Ro]; v5_fast_perm) (hCont _)))

/-- `b96 -> b97 (cli::run) -> b98 (commit + stdout + exit 0) / b140 (err + exit 1) / panic`. -/
private theorem main_stores_open_and_run_b96 {abortEnv : SepProp}
    (cstrPtr inPtr coinsPtr x21 x22 x25 x26 w40 w48 w58 : BitVec 64)
    (n inCap coinsCap : Nat) (inBs coinsBs prevOut prevErr : List (BitVec 8))
    (call : CliCallVal) (tree : FsTree) (pa sa : Nat)
    (slot96P slot440P remP : SepProp)
    (hn : 1 ≤ n) (hn_lt : 16 * n < 2 ^ 63) (hptr : cstrPtr ≠ 0#64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hInCap_lt : inCap < 2 ^ 63) (hInLen30 : inBs.length < 2 ^ 30) (hCoinsCap_lt : coinsCap < 2 ^ 63)
    (_hCst16 : Cst16Pure pl) (hRoBnd : dirRoBnd pl)
    (hSlot96 : slot96P ⊢ |==> ptsToUninit (ab 0 + 96#64) 24)
    (hSlot440 : slot440P ⊢ |==> ptsToUninit (ab 0 + 440#64) 24)
    (hDom : rd tree call {} inBs coinsBs)
    (hCommit : ∀ st' out, re tree.entries call {} inBs coinsBs = .ok (st', out) → CommitStoresValid tree st')
    (hPaRun : rp inBs.length + COMMIT_PHYS ≤ pa) (hSaRun : rs inBs.length + COMMIT_SLOTS ≤ sa)
    (hQErr : re tree.entries call {} inBs coinsBs = .err →
      ∀ pa' sa' np' tp', pa - rp inBs.length ≤ pa' → sa - rs inBs.length ≤ sa' →
        m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
        commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 1#64])
    (hQOk : ∀ st' outBs, re tree.entries call {} inBs coinsBs = .ok (st', outBs) →
      ∀ pa' sa' np' tp',
        pa - (rp inBs.length + totalStoresEntries st' * COMMIT_ENTRY_PHYS) ≤ pa' →
        sa - (rs inBs.length + totalStoresEntries st' * COMMIT_ENTRY_SLOTS) ≤ sa' →
        m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
        commitIoRes (prevOut ++ outBs) prevErr ∗ fsTreeOwn .full (commitStoresTree tree st') ∗ remP ⊢ Q [Val.int .w64 0#64])
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
    CoinsGlobalsOwn pl coinsPtr coinsBs.length ∗ RustVecU8Buf m.Block coinsCap coinsPtr coinsBs ∗
    RustVecU8Buf m.Block inCap inPtr inBs ∗ Cst16Ro pl ∗ dirRoData pl ∗
    postParseStackTail ab w40 w48 w58 (ptsToU64 (ab 0 + 80#64) .full inPtr) slot96P slot440P ∗
    CliHwStorageInv pl ∗ stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗
    fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ m.Heap pa sa ∗
    (if (re tree.entries call {} inBs coinsBs).isPanic then abortEnv else stderrStream prevErr) ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 96
        [Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
         Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 x26,
         Val.int .w64 (BitVec.ofNat 64 inCap), Val.int .w64 x25, Val.int .w64 (BitVec.ofNat 64 inBs.length)] := by
  dsimp only [postParseStackTail]
  v5_split_uninit (ab 0) into [24, 32, 8]
  v5_split_uninit (ab 0 + 120#64) into [56, 264]
  refine Entails.trans (by v5_fast_perm)
    (main_b96_pack_stores_and_call cstrPtr inPtr x21 x22 x25 x26 w40 w48 w58 n inCap inBs.length call _ hab fun _v27 => ?_)
  refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block inCap inPtr inBs ∗ _) ?_
  refine Entails.trans (sepConj_mono (rustVecU8Buf_open_ptsTo m.Block inCap inPtr inBs) Entails.rfl) ?_
  v5_unpack; rename_i hInP; rcases hInP with ⟨hInBnd, _⟩
  have hSret344 : slot440P ∗ ptsToUninit (ab 0 + 464#64) 320 ⊢ |==> ptsToUninit (ab 0 + 440#64) 344 :=
    bupd_uninit_merge hSlot440 (AtomSep.bupd_intro _) (by fast_bv) rfl (by decide)
  have hSlot64Un : ptsToU64 (ab 0 + 64#64) .full w40 ∗ ptsToU64 (ab 0 + 72#64) .full w48 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16 := by
    v5_forget_uninit
  have hIfSplit :
      stdoutStream prevOut ∗ (if (re tree.entries call {} inBs coinsBs).isPanic = true then abortEnv else stderrStream prevErr) ⊢
      (if (re tree.entries call {} inBs coinsBs).isPanic = true then abortRunEnv else emp) ∗
      ((if (re tree.entries call {} inBs coinsBs).isPanic = true then emp else stdoutStream prevOut) ∗
       (if (re tree.entries call {} inBs coinsBs).isPanic = true then emp else stderrStream prevErr)) := by
    cases (re tree.entries call {} inBs coinsBs).isPanic
    · simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.emp_sepConj]; exact Entails.rfl
    · simp only [↓reduceIte, AtomSep.sepConj_emp]; exact Entails.trans (by v5_fast_perm) habort
  have hPrep := entails_bupd_sep_pair
    (rustVecU8Buf_leak_persist (pl := pl) (block := m.Block) (cap := coinsCap) (ptr := coinsPtr) (bs := coinsBs) hCoinsCap_lt)
    (entails_bupd_sep_pair hSret344 hSlot64Un)
  refine Entails.trans (by v5_fast_perm : _ ⊢
    ((CoinsGlobalsOwn pl coinsPtr coinsBs.length ∗ RustVecU8Buf m.Block coinsCap coinsPtr coinsBs) ∗
     (slot440P ∗ ptsToUninit (ab 0 + 464#64) 320) ∗
     (ptsToU64 (ab 0 + 64#64) .full w40 ∗ ptsToU64 (ab 0 + 72#64) .full w48)) ∗
    (stdoutStream prevOut ∗ (if (re tree.entries call {} inBs coinsBs).isPanic = true then abortEnv else stderrStream prevErr)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hPrep (sepConj_mono hIfSplit Entails.rfl)) ?_
  refine mainOps_call_bupd ?_
  rw [fdCredit_split3]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (mainCall_cliRun (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
      (ab 0 + 440#64) (ab 0 + 120#64) (ab 0 + 784#64) inPtr coinsPtr .full .full .discarded tree call {} inBs coinsBs pa sa)
    (xs := [ab 0 + 440#64, ab 0 + 120#64, ab 0 + 784#64, inPtr, BitVec.ofNat 64 inBs.length]) (F := _) rfl rfl
    (by
      dsimp only [gprPre, cliRunSpec, regsOfGpr, openatCap]
      refine Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
      exact ⟨rfl, rfl, rfl, rfl, rfl,
        ab_nz hab 440 (by omega) (by omega), ab_al8 hab hab8 440 (by omega) (by decide), ab_bnd hab 440 344 (by omega),
        ab_nz hab 120 (by omega) (by omega), ab_al8 hab hab8 120 (by omega) (by decide), ab_bnd hab 120 56 (by omega),
        ab_nz hab 784 (by omega) (by omega), ab_al8 hab hab8 784 (by omega) (by decide), ab_bnd hab 784 320 (by omega),
        hInBnd, hInLen30, fun _ => rfl, hDom, by omega, by omega⟩) ?_
  dsimp only [gprPost0, cliRunSpec, regsOfGpr]
  cases hRes : re tree.entries call {} inBs coinsBs with
  | panic => exact Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
  | err =>
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; v5_unpack
    rename_i pa1 sa1 np' tp' hp1; rcases hp1 with ⟨hpa1, hsa1⟩
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo inPtr .full inBs ∗ RustVecU8BufTail m.Block inCap inPtr inBs) ∗ CliRunResultOwn pl m.Block (ab 0 + 440#64) none ∗ _) ?_
    refine Entails.trans (sepConj_mono (rustVecU8Buf_close_ptsTo m.Block inCap inPtr inBs) Entails.rfl) ?_
    dsimp only [CliRunResultOwn]; v5_unpack; rename_i tail336 ht336; rcases ht336 with ⟨_, htail336⟩
    prog_steps_block
    rw [show (vecNoneNicheWord + 1#64 == 0#64) = true by decide]; simp only [↓reduceIte]
    have hStack1152 :
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 inCap) ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗
        (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 32 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
         ptsToU64 (ab 0 + 88#64) .full w58 ∗ slot96P ∗ ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264 ∗
         ptsToU64 (ab 0 + 440#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 448#64) .full tail336 ∗
         ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48) ⊢ |==> ptsToUninit (ab 0) 1152 := by
      have hDyn := entails_bupd_sep_pair hSlot96 (bupd_forget_bytes (ab 0 + 448#64) tail336 htail336)
      refine Entails.trans (by v5_fast_perm : _ ⊢ (slot96P ∗ ptsTo (ab 0 + 448#64) .full tail336) ∗ _) ?_
      refine Entails.trans (sepConj_mono hDyn Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) ?_)
      refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
      v5_forget_uninit
    dsimp only [openatCap]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗ _) ?_
    rw [← fdCredit_split3]
    refine Entails.trans (by v5_fast_perm)
      (main_cleanup_b140 cstrPtr inPtr n inCap pa1 sa1 inBs hn (by omega) hptr (by omega) hab _ _ hStack1152 ?_)
    exact Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm) (Entails.trans (hQErr hRes pa1 sa1 np' tp' hpa1 hsa1) (AtomSep.bupd_intro _))
  | ok resPair =>
    rcases resPair with ⟨st', outBs⟩
    simp only [HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte]; v5_unpack
    rename_i pa1 sa1 np' tp' hp1; rcases hp1 with ⟨hpa1, hsa1⟩
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo inPtr .full inBs ∗ RustVecU8BufTail m.Block inCap inPtr inBs) ∗ CliRunResultOwn pl m.Block (ab 0 + 440#64) (some (st', outBs)) ∗ _) ?_
    refine Entails.trans (sepConj_mono (rustVecU8Buf_close_ptsTo m.Block inCap inPtr inBs) Entails.rfl) ?_
    dsimp only [CliRunResultOwn]
    refine Entails.trans (by v5_fast_perm : _ ⊢ StoresOwn pl m.Block (ab 0 + 440#64) .full st' ∗ _) ?_
    refine Entails.trans (sepConj_mono (storesOwn_to_simdBytes pl m.Block (ab 0 + 440#64) st') Entails.rfl) ?_
    v5_unpack
    rename_i cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 hsimd _h440
    rcases hsimd with ⟨hCap0_63, ha0⟩
    let bs320 := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
    have hHead8 : ptsTo (ab 0 + 440#64) .full bs320 =
        (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cap0) ∗ ptsTo (ab 0 + 448#64) .full (bs320.drop 8)) := by
      conv_lhs => dsimp only [bs320]; rw [storesSimdBytes_head8 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7 buf0 cap0 ha0]
      rw [ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap0)).length = 8#64 from rfl,
          show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv]; rfl
    rw [hHead8]; prog_steps_block
    rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero (by omega))]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h120_merge : ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264 = ptsToUninit (ab 0 + 120#64) 320 := by
      rw [AtomSep.ptsToUninit_add (addr := ab 0 + 120#64) (m := 56) (n := 264) (by decide), show (ab 0 + 120#64) + 56#64 = ab 0 + 176#64 by fast_bv]
    rw [show (ab 0 + 440#64) + 320#64 = ab 0 + 760#64 by fast_bv]; dsimp only [openatCap]
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 cap0) ∗ ptsTo (ab 0 + 448#64) .full (bs320.drop 8)) ∗
      (ptsToUninit (ab 0 + 120#64) 56 ∗ ptsToUninit (ab 0 + 176#64) 264) ∗
      (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗ _) ?_
    rw [← hHead8, h120_merge, ← fdCredit_split3]
    have hCV := hCommit st' outBs hRes
    have hTotLe6 : totalStoresEntries st' ≤ 6 := hCV.1
    have hpa1_c : totalStoresEntries st' * COMMIT_ENTRY_PHYS ≤ pa1 := by
      have : 6 * COMMIT_ENTRY_PHYS = COMMIT_PHYS := rfl; have := Nat.mul_le_mul_right COMMIT_ENTRY_PHYS hTotLe6; omega
    have hsa1_c : totalStoresEntries st' * COMMIT_ENTRY_SLOTS ≤ sa1 := by
      have : 6 * COMMIT_ENTRY_SLOTS = COMMIT_SLOTS := rfl; have := Nat.mul_le_mul_right COMMIT_ENTRY_SLOTS hTotLe6; omega
    refine Entails.trans (by dsimp only [commitIoRes]; v5_fast_perm)
      (main_reloc_and_commit_b98 cstrPtr inPtr w58 n inCap inBs st' cap0 buf0
        a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7
        outBs prevOut prevErr tree pa1 sa1 slot96P
        (CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗ remP)
        hn hn_lt hptr hab hInCap_lt hRoBnd hSlot96 hCV hpa1_c hsa1_c
        fun pa2 sa2 hpa2 hsa2 => Entails.trans (by v5_fast_perm) (hQOk st' outBs hRes pa2 sa2 np' tp' (by omega) (by omega)))

/-! ## 6. Post-Parse Stdin/Coins Reading & Early-Exit Cleanup (`b78..b95, b132..b139`) -/

private theorem ovf_addU_sub1_2_zero : ProofLib.V4.evalOvfPred .addU .w64 (0#64 - 1#64) 2#64 = true := by decide
private theorem ovf_addU_sub1_2_neg1 : ProofLib.V4.evalOvfPred .addU .w64 (-1#64 - 1#64) 2#64 = true := by decide
private theorem ovf_addU_sub1_2_pos {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 n - 1#64) 2#64 = false := by
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; rw [decide_eq_false_iff_not]; fast_bv

private def expectedTagIdx : CliCallVal → Option (BitVec 64)
  | .init _ _ _ => some 1#64 | .send _ _ => some 2#64 | .recv _ _ => some 3#64 | .keygen _ _ _ => none

private def isSendCall : CliCallVal → Bool
  | .send _ _ => true | _ => false

private def callEffIn (call : CliCallVal) (origStdin : List (BitVec 8)) : List (BitVec 8) :=
  match call with | .init _ _ _ => [] | _ => origStdin

private def callWithinStdinCap (call : CliCallVal) (origStdin : List (BitVec 8)) : Bool :=
  match call with | .init _ _ _ => true | _ => decide (origStdin.length ≤ STDIN_CAP)

private theorem slt_zero_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 0#64 = false := by
  have hmsb := msb_ofNat_false_of_lt hn; rw [BitVec.sub_zero] at hmsb
  rw [BitVec.slt, BitVec.toInt_zero, BitVec.toInt_eq_msb_cond, hmsb]
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]; exact Int.natCast_nonneg _

private theorem callHeapAt678_init_props (block : BitVec 64 → Nat → SepProp)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (peerName : List (BitVec 8)) (peerDev : BitVec 8) (bundleBs : List (BitVec 8)) :
    CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.init peerName peerDev bundleBs) ⊢
      ⌜x25 ≠ 0x8000000000000002#64 ∧ BitVec.slt x25 0#64 = false⌝ ∗
      CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.init peerName peerDev bundleBs) := by
  dsimp only [CallHeapAt678]; v5_unpack; rename_i nc bc np bp hp
  have hne : x25 ≠ 0x8000000000000002#64 := fun heq => by
    have htn := congrArg BitVec.toNat (hp.2.2.2.2.2.1.symm.trans heq)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)] at htn; omega
  have hslt : BitVec.slt x25 0#64 = false := by rw [hp.2.2.2.2.2.1]; exact slt_zero_of_lt63 hp.2.1
  refine pure_sepConj_intro_left ⟨hne, hslt⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ bc)
  refine Entails.trans ?_ (sepExists_intro _ np); refine Entails.trans ?_ (sepExists_intro _ bp)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem callHeapAt678_send_x25 (block : BitVec 64 → Nat → SepProp)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (peerName : List (BitVec 8)) (peerDev : BitVec 8) :
    CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.send peerName peerDev) ⊢
      ⌜x25 = 0x8000000000000002#64⌝ ∗ CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.send peerName peerDev) := by
  dsimp only [CallHeapAt678]; v5_unpack; rename_i nc np hp
  refine pure_sepConj_intro_left hp.2.2.2.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
  exact pure_sepConj_intro_left hp Entails.rfl

private theorem callHeapAt678_recv_x25 (block : BitVec 64 → Nat → SepProp)
    (x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (peerName : List (BitVec 8)) (peerDev : BitVec 8) :
    CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.recv peerName peerDev) ⊢
      ⌜x25 = 0x8000000000000003#64⌝ ∗ CallHeapAt678 block x21 x22 x25 x26 w40 w48 w58 (.recv peerName peerDev) := by
  dsimp only [CallHeapAt678]; v5_unpack; rename_i nc np hp
  refine pure_sepConj_intro_left hp.2.2.2.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ nc); refine Entails.trans ?_ (sepExists_intro _ np)
  exact pure_sepConj_intro_left hp Entails.rfl

/-- `b138 -> b150 -> b151`: free one non-empty `VecHeapOwn` and `cstrBuf`, return `codeW`. -/
private theorem main_cleanup_b138
    (bufPtr cstrPtr : BitVec 64) (cap n pa sa : Nat) (bs : List (BitVec 8)) (codeW : BitVec 64)
    (hcap : cap ≠ 0) (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackP remP : SepProp) (hstack : stackP ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 codeW))]) :
    VecHeapOwn m.Block cap bufPtr bs ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ stackP ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 138
      [Val.int .w64 (BitVec.ofNat 64 cap), Val.int .w64 (BitVec.ofNat 64 n),
       Val.int .w64 cstrPtr, Val.int .w64 codeW, Val.int .w64 bufPtr] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  refine Entails.trans (sepConj_mono (vecHeapOwn_dealloc m.Block hcap) Entails.rfl) (mainOps_call_bupd ?_)
  v5_unpack; rename_i hp; rcases hp with ⟨hbnz, _, _⟩
  prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) bufPtr cap pa sa) => _
  prog_steps_block
  rw [ofNat_bne_zero_true hn hn_lt]; simp only [↓reduceIte]
  exact Entails.trans (by v5_fast_perm) (main_exit_b150 cstrPtr n pa sa codeW hptr hab stackP remP hstack hQ)

/-- `b93..b95, b132..b139 -> b149/b150 -> b151`: drop `CallHeapAt678` (for `init`/`send`/`recv`)
and `cstrBuf`, returning `codeW`. -/
private theorem main_cleanup_b93
    (cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx codeW : BitVec 64)
    (n pa sa : Nat) (call : CliCallVal)
    (hTag : expectedTagIdx call = some tagIdx)
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (stackRest remP : SepProp)
    (hstack : ptsToU64 (ab 0 + 72#64) .full w48 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 codeW))]) :
    CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
    ptsToU64 (ab 0 + 72#64) .full w48 ∗ stackRest ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 93
      [Val.int .w64 tagIdx, Val.int .w64 w58, Val.int .w64 (BitVec.ofNat 64 n),
       Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 codeW, Val.int .w64 x25, Val.int .w64 x22] := by
  cases call with
  | keygen _ _ _ => cases hTag
  | init peerName peerDev bundleBs =>
    cases hTag; dsimp only [CallHeapAt678]; v5_unpack
    rename_i nameCap bundleCap namePtr bundlePtr hp
    rcases hp with ⟨_, hnc63, hbc63, hx21, _, hx25, _, hw48, hw58⟩; subst hx21 hx25 hw48 hw58
    dsimp only [mainBlk]; iterate 3 (prog_enter; prog_steps_block)
    have hAt134 :
        VecHeapOwn m.Block bundleCap x21 bundleBs ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 bundleCap) ∗ stackRest ∗
        ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ remP ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 134
          [Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 codeW] := by
      dsimp only [mainBlk]; prog_enter; prog_steps_block
      by_cases hbc0 : bundleCap = 0
      · subst hbc0; simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        prog_enter; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
        refine Entails.trans (sepConj_mono (vecHeapOwn_zero_emp m.Block x21 bundleBs) Entails.rfl) ?_
        rw [AtomSep.emp_sepConj]
        exact Entails.trans (by v5_fast_perm) (main_exit_b149 cstrPtr n pa sa codeW hn hn_lt hptr hab _ remP hstack hQ)
      · rw [ofNat_bne_zero_true (by omega) (by omega)]; simp only [↓reduceIte]
        exact Entails.trans (by v5_fast_perm)
          (main_cleanup_b138 x21 cstrPtr bundleCap n pa sa bundleBs codeW hbc0 hn hn_lt hptr hab _ remP hstack hQ)
    by_cases hnc0 : nameCap = 0
    · subst hnc0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block 0 w58 peerName ∗ _) ?_
      refine Entails.trans (sepConj_mono (vecHeapOwn_zero_emp m.Block w58 peerName) Entails.rfl) ?_
      rw [AtomSep.emp_sepConj]; exact Entails.trans (by v5_fast_perm) hAt134
    · rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block nameCap w58 peerName ∗ _) ?_
      refine Entails.trans (sepConj_mono (vecHeapOwn_dealloc m.Block hnc0) Entails.rfl) (mainOps_call_bupd ?_)
      v5_unpack; rename_i hnp; rcases hnp with ⟨hnnz, _, _⟩
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) w58 nameCap pa sa) => _
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; exact Entails.trans (by v5_fast_perm) hAt134
  | send peerName peerDev | recv peerName peerDev =>
    cases hTag; dsimp only [CallHeapAt678]; v5_unpack
    rename_i nameCap namePtr hp; rcases hp with ⟨_, hnc63, hx22, _, _, hw58⟩; subst hx22 hw58
    dsimp only [mainBlk]; iterate 4 (prog_enter; prog_steps_block)
    by_cases hnc0 : nameCap = 0
    · subst hnc0; simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block 0 x22 peerName ∗ _) ?_
      refine Entails.trans (sepConj_mono (vecHeapOwn_zero_emp m.Block x22 peerName) Entails.rfl) ?_
      rw [AtomSep.emp_sepConj]
      exact Entails.trans (by v5_fast_perm) (main_exit_b149 cstrPtr n pa sa codeW hn hn_lt hptr hab _ remP hstack hQ)
    · rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.trans (by v5_fast_perm)
        (main_cleanup_b138 x22 cstrPtr nameCap n pa sa peerName codeW hnc0 hn hn_lt hptr hab _ remP hstack hQ)

/-- `b89..b92 -> b93`: free optional `coinsBuf` and `inBuf`, then `main_cleanup_b93` returning `2#64`. -/
private theorem main_cleanup_b89
    (coinsPtr coinsCapW inPtr inCapW cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx : BitVec 64)
    (n pa sa : Nat) (call : CliCallVal) (coinsBufP inBufP stackRest remP : SepProp)
    (hCoins : (coinsCapW = 0#64 ∨ coinsCapW = -1#64) ∧ (coinsBufP ⊢ emp) ∨
      ∃ (cap : Nat) (bs : List (BitVec 8)), 1 ≤ cap ∧ cap < 2 ^ 63 ∧
        coinsCapW = BitVec.ofNat 64 cap ∧ (coinsBufP ⊢ RustVecU8Buf m.Block cap coinsPtr bs))
    (hIn : (inCapW = 0#64 ∨ inCapW = -1#64) ∧ (inBufP ⊢ emp) ∨
      ∃ (cap : Nat) (bs : List (BitVec 8)), 1 ≤ cap ∧ cap < 2 ^ 63 ∧
        inCapW = BitVec.ofNat 64 cap ∧ (inBufP ⊢ RustVecU8Buf m.Block cap inPtr bs))
    (hTag : expectedTagIdx call = some tagIdx)
    (hn : 1 ≤ n) (hn_lt : n < 2 ^ 64) (hptr : cstrPtr ≠ 0#64) (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64)
    (hstack : ptsToU64 (ab 0 + 72#64) .full w48 ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗
        ptsToU64 (ab 0 + 88#64) .full w58 ∗ stackRest ⊢ |==> ptsToUninit (ab 0) 1152)
    (hQ : m.Heap pa sa ∗ remP ⊢ |==> Q [Val.int .w64 2#64]) :
    coinsBufP ∗ inBufP ∗ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
    ptsToU64 (ab 0 + 72#64) .full w48 ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗
    ptsToU64 (ab 0 + 88#64) .full w58 ∗ stackRest ∗
    ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 89
      [Val.int .w64 coinsPtr, Val.int .w64 coinsCapW, Val.int .w64 tagIdx,
       Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 x21,
       Val.int .w64 cstrPtr, Val.int .w64 inCapW, Val.int .w64 x25] := by
  have hAt93 := main_cleanup_b93 (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs)
    (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
    cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx 2#64 n pa sa call hTag hn hn_lt hptr hab
    (ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗ stackRest) remP
    (Entails.trans (by v5_fast_perm) hstack) hQ
  have hAt91 :
      inBufP ∗ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
      ptsToU64 (ab 0 + 72#64) .full w48 ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗
      ptsToU64 (ab 0 + 88#64) .full w58 ∗ stackRest ∗
      ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ m.Heap pa sa ∗ remP ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 91
        [Val.int .w64 tagIdx, Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n),
         Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 inCapW, Val.int .w64 x25] := by
    dsimp only [mainBlk]; prog_enter; prog_steps_block
    rcases hIn with ⟨hIn0, hInEmp⟩ | ⟨inCap, inBs, h1, h63, hInEq, hInBuf⟩
    · have hOvf : ProofLib.V4.evalOvfPred .addU .w64 (inCapW - 1#64) 2#64 = true := by
        rcases hIn0 with rfl | rfl; exact ovf_addU_sub1_2_zero; exact ovf_addU_sub1_2_neg1
      rw [hOvf]; simp only [↓reduceIte]
      refine Entails.trans (sepConj_mono hInEmp Entails.rfl) (by rw [AtomSep.emp_sepConj]; exact Entails.trans (by v5_fast_perm) hAt93)
    · subst hInEq; rw [ovf_addU_sub1_2_pos h1 h63]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      refine Entails.trans (sepConj_mono (Entails.trans hInBuf (rustVecU8Buf_to_uninit m.Block inCap inPtr inBs (by omega))) Entails.rfl) (mainOps_call_bupd ?_)
      v5_unpack; rename_i hp; rcases hp with ⟨_, _, hinz, _, _, _⟩
      prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) inPtr inCap pa sa) => _
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; exact Entails.trans (by v5_fast_perm) hAt93
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  rcases hCoins with ⟨hC0, hCEmp⟩ | ⟨cCap, cBs, h1, h63, hCEq, hCBuf⟩
  · have hOvf : ProofLib.V4.evalOvfPred .addU .w64 (coinsCapW - 1#64) 2#64 = true := by
      rcases hC0 with rfl | rfl; exact ovf_addU_sub1_2_zero; exact ovf_addU_sub1_2_neg1
    rw [hOvf]; simp only [↓reduceIte]
    exact Entails.trans (sepConj_mono hCEmp Entails.rfl) (by rw [AtomSep.emp_sepConj]; exact hAt91)
  · subst hCEq; rw [ovf_addU_sub1_2_pos h1 h63]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    refine Entails.trans (sepConj_mono (Entails.trans hCBuf (rustVecU8Buf_to_uninit m.Block cCap coinsPtr cBs (by omega))) Entails.rfl) (mainOps_call_bupd ?_)
    v5_unpack; rename_i hp; rcases hp with ⟨_, _, hcnz, _, _, _⟩
    prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) coinsPtr cCap pa sa) => _
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; exact Entails.trans (by v5_fast_perm) hAt91

/-- `b83..b88 -> main_cleanup_b89 | main_cleanup_b93 | main_stores_open_and_run_b96`:
reads `"coins"`, installs `NEXT`/`LEFT` globals, enforces `MAX_SEND_PLAINTEXT` for `send`,
and dispatches to `b96`. -/
private theorem main_after_stdin_b83 {abortEnv : SepProp}
    (cstrPtr inPtr x21_lo hi32 x21 x22 x25 x26 w40 w48 w58 tagIdx inCapW inLenW : BitVec 64)
    (n pa sa : Nat) (call : CliCallVal) (inValid : Bool) (inCap : Nat) (inBs : List (BitVec 8))
    (rawCoins? : Option (List (BitVec 8))) (prevOut prevErr : List (BitVec 8)) (tree : FsTree)
    (inBufP slot96P remP : SepProp)
    (hX21 : hi32 ||| x21_lo = x21) (hTag : expectedTagIdx call = some tagIdx)
    (hInValid : if inValid then
        inCap ≤ STDIN_CAP ∧ inCapW = BitVec.ofNat 64 inCap ∧ inLenW = BitVec.ofNat 64 inBs.length ∧
        (inBufP ⊢ RustVecU8Buf m.Block inCap inPtr inBs)
      else inCapW = -1#64 ∧ (inBufP ⊢ emp))
    (hn : 1 ≤ n) (hn_lt : 16 * n < 2 ^ 63) (hptr : cstrPtr ≠ 0#64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hCst16 : Cst16Pure pl)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCoinsValid : CoinsTreeValid tree rawCoins?) (hRoBnd : dirRoBnd pl)
    (hSlot96 : slot96P ⊢ |==> ptsToUninit (ab 0 + 96#64) 24)
    (hIoPa : IO_CALL_PHYS ≤ pa) (hIoSa : IO_CALL_SLOTS ≤ sa)
    (hRunBud : (rawCoins?.getD []).length ≤ FILE_CAP → inValid = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length) →
      rd tree call {} inBs (rawCoins?.getD []) ∧
      (∀ st' out, re tree.entries call {} inBs (rawCoins?.getD []) = .ok (st', out) → CommitStoresValid tree st') ∧
      IO_CALL_PHYS + rp inBs.length + COMMIT_PHYS ≤ pa ∧ IO_CALL_SLOTS + rs inBs.length + COMMIT_SLOTS ≤ sa)
    (hQOver : ¬ ((rawCoins?.getD []).length ≤ FILE_CAP ∧ inValid = true) →
      ∀ pa' sa', pa - IO_CALL_PHYS ≤ pa' → sa - IO_CALL_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ commitIoRes prevOut prevErr ∗
      fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 2#64])
    (hQSendBig : (rawCoins?.getD []).length ≤ FILE_CAP → inValid = true →
      isSendCall call = true → MAX_SEND_PLAINTEXT < inBs.length →
      ∀ pa' sa' cPtr, pa - IO_CALL_PHYS ≤ pa' → sa - IO_CALL_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗ CliHwStorageInv pl ∗
      commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 1#64])
    (hQErr : (rawCoins?.getD []).length ≤ FILE_CAP → inValid = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length) →
      re tree.entries call {} inBs (rawCoins?.getD []) = .err →
      ∀ pa' sa' np' tp', pa - IO_CALL_PHYS - rp inBs.length ≤ pa' → sa - IO_CALL_SLOTS - rs inBs.length ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
      commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 1#64])
    (hQOk : (rawCoins?.getD []).length ≤ FILE_CAP → inValid = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length) →
      ∀ st' out, re tree.entries call {} inBs (rawCoins?.getD []) = .ok (st', out) →
      ∀ pa' sa' np' tp',
      pa - IO_CALL_PHYS - rp inBs.length - COMMIT_PHYS ≤ pa' → sa - IO_CALL_SLOTS - rs inBs.length - COMMIT_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
      commitIoRes (prevOut ++ out) prevErr ∗ fsTreeOwn .full (commitStoresTree tree st') ∗ remP ⊢ Q [Val.int .w64 0#64])
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗ inBufP ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
    postParseStackTail ab w40 w48 w58 (ptsToU64 (ab 0 + 80#64) .full inPtr) slot96P (ptsToUninit (ab 0 + 440#64) 24) ∗
    CliHwStorageInv pl ∗ stdioOpenTok ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
    (if (rawCoins?.getD []).length ≤ FILE_CAP ∧ inValid = true ∧
        ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length) ∧
        (re tree.entries call {} inBs (rawCoins?.getD [])).isPanic = true
      then abortEnv else stderrStream prevErr) ∗
    m.Heap pa sa ∗ ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 83
      [Val.int .w64 tagIdx, Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
       Val.int .w64 x21_lo, Val.int .w64 cstrPtr, Val.int .w64 x26, Val.int .w64 inCapW,
       Val.int .w64 x25, Val.int .w64 hi32, Val.int .w64 inLenW] := by
  have hSym11 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 11 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id := show mainSymAddr pl 11 = _ from resolveTarget_atom_zero pl _
  have hSym13 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 13 = pl.atomAddr nextGlobalAtom.id := show mainSymAddr pl 13 = _ from mainSymAddr_dataRef rfl
  have hSym14 : (mainExt m rd re rp rs rstk abortRunEnv).symAddr 14 = pl.atomAddr leftGlobalAtom.id := show mainSymAddr pl 14 = _ from mainSymAddr_dataRef rfl
  have hProgSym : ∀ s,
      (ProofLib.Core.V5.progArch arm64V4Arch .erased mainProg (mainExt m rd re rp rs rstk abortRunEnv) { tlsBase := tp } (fun o _ => onExit o)).symAddr
        (mainExt m rd re rp rs rstk abortRunEnv) s = (mainExt m rd re rp rs rstk abortRunEnv).symAddr s := fun _ => rfl
  have hStackMerge : ∀ (s440P : SepProp), (s440P ⊢ |==> ptsToUninit (ab 0 + 440#64) 24) →
      ptsToU64 (ab 0 + 72#64) .full w48 ∗ ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 64#64) .full w40 ∗ slot96P ∗ ptsToUninit (ab 0 + 120#64) 320 ∗
       s440P ∗ ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48) ⊢
      |==> ptsToUninit (ab 0) 1152 := fun s440P hs440 =>
    Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm)
      (postParseStackTail_to_uninit ab w40 w48 w58 (ptsToU64 (ab 0 + 80#64) .full inPtr) slot96P s440P (by v5_forget_uninit) hSlot96 hs440)
  have hInClean : (inCapW = 0#64 ∨ inCapW = -1#64) ∧ (inBufP ⊢ emp) ∨
      ∃ (cap : Nat) (bs : List (BitVec 8)), 1 ≤ cap ∧ cap < 2 ^ 63 ∧
        inCapW = BitVec.ofNat 64 cap ∧ (inBufP ⊢ RustVecU8Buf m.Block cap inPtr bs) := by
    cases inValid with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hInValid; exact Or.inl ⟨Or.inr hInValid.1, hInValid.2⟩
    | true =>
      simp only [↓reduceIte] at hInValid; rcases hInValid with ⟨hcapLe, hInCapEq, _, hInBuf⟩
      by_cases hc0 : inCap = 0
      · subst hc0; exact Or.inl ⟨Or.inl hInCapEq, Entails.trans hInBuf (rustVecU8Buf_zero_emp m.Block inPtr inBs)⟩
      · exact Or.inr ⟨inCap, inBs, by omega, by dsimp [STDIN_CAP] at hcapLe; omega, hInCapEq, hInBuf⟩
  dsimp only [mainBlk, mainRoBundle, coinsRoData, postParseStackTail]; prog_enter; prog_steps_block
  rw [fdCredit_split3]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (mainCall_readFileCoins (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
      (ab 0 + 440#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .full tree rawCoins? pa sa)
    (xs := [pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id, 5#64]) (sretPtr := ab 0 + 440#64) (F := _)
    (by simp [ProofLib.V4.envGetList, hProgSym, hSym11]) rfl
    (by
      dsimp only [sretPre, readFileCoinsSpec, regsOfGpr, openatCap]
      refine Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
      exact ⟨rfl, rfl, rfl, ab_nz hab 440 (by omega) (by omega), ab_al8 hab hab8 440 (by omega) (by decide),
        ab_bnd hab 440 24 (by omega), hCoinsPathBnd, hCoinsValid, hIoPa, hIoSa⟩) ?_
  dsimp only [sretPost, readFileCoinsSpec, CoinsSretPost, regsOfGpr]
  by_cases hCoinsLe : (rawCoins?.getD []).length ≤ FILE_CAP
  · simp only [hCoinsLe, ↓reduceIte]; v5_unpack
    rename_i coinsCap coinsPtr pa1 sa1 hc1; rcases hc1 with ⟨hCoinsCapLe, hpa1, hsa1⟩
    rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv]
    prog_steps_block
    have hCCap63 : coinsCap < 2 ^ 63 := by dsimp [FILE_CAP] at hCoinsCapLe; omega
    rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hCCap63), hX21]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have h440Un : ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 coinsCap) ∗ ptsToU64 (ab 0 + 448#64) .full coinsPtr ∗
        ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) ⊢ |==> ptsToUninit (ab 0 + 440#64) 24 := by
      simpa only [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv] using
        ptsToU64_3_to_uninit (ab 0 + 440#64) (BitVec.ofNat 64 coinsCap) coinsPtr (BitVec.ofNat 64 (rawCoins?.getD []).length)
    cases inValid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hInValid
      simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte]
      rw [show (inCapW + 1#64 == 0#64) = true by rw [hInValid.1]; decide]; simp only [↓reduceIte]
      have hCoinsClean : (BitVec.ofNat 64 coinsCap = 0#64 ∨ BitVec.ofNat 64 coinsCap = -1#64) ∧
          (RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD []) ⊢ emp) ∨
          ∃ (cap : Nat) (bs : List (BitVec 8)), 1 ≤ cap ∧ cap < 2 ^ 63 ∧
            BitVec.ofNat 64 coinsCap = BitVec.ofNat 64 cap ∧
            (RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD []) ⊢ RustVecU8Buf m.Block cap coinsPtr bs) := by
        by_cases hc0 : coinsCap = 0
        · subst hc0; exact Or.inl ⟨Or.inl rfl, rustVecU8Buf_zero_emp m.Block coinsPtr _⟩
        · exact Or.inr ⟨coinsCap, rawCoins?.getD [], by omega, hCCap63, rfl, Entails.rfl⟩
      dsimp only [openatCap]
      refine Entails.trans (by v5_fast_perm : _ ⊢ (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗ _) ?_
      rw [← fdCredit_split3]
      exact Entails.trans (by dsimp only [commitIoRes, mainRoBundle, coinsRoData]; v5_fast_cancel)
        (main_cleanup_b89 coinsPtr (BitVec.ofNat 64 coinsCap) inPtr inCapW cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx
          n pa1 sa1 call (RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD [])) inBufP _
          (CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ∗ mainRoBundle pl)
          hCoinsClean hInClean hTag hn (by omega) hptr hab (hStackMerge _ h440Un)
          (Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_elim_left _ _)
            (Entails.trans (hQOver (by simp) pa1 sa1 hpa1 hsa1) (AtomSep.bupd_intro _)))))
    | true =>
      simp only [↓reduceIte] at hInValid
      rcases hInValid with ⟨hInCapLe, hInCapEq, hInLenEq, hInBuf⟩; subst hInCapEq hInLenEq
      have hInCap63 : inCap < 2 ^ 63 := by dsimp [STDIN_CAP] at hInCapLe; omega
      rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hInCap63)]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold CoinsGlobalsOwn; rw [← hSym13, ← hSym14]; prog_enter; prog_steps_block; rw [hSym13, hSym14]
      have hCoinsOwn : ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full coinsPtr ∗
          ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 (rawCoins?.getD []).length) =
          CoinsGlobalsOwn pl coinsPtr (rawCoins?.getD []).length := rfl
      conv_lhs => simp only [true_and, eq_self]
      refine Entails.trans (by v5_fast_perm : _ ⊢ inBufP ∗ _) ?_
      refine Entails.trans (sepConj_mono (Entails.trans hInBuf rustVecU8Buf_len_le_cap) Entails.rfl) ?_
      v5_unpack; rename_i hInLenLeCap
      let runStateP : SepProp :=
        CoinsGlobalsOwn pl coinsPtr (rawCoins?.getD []).length ∗
        openatCap ∗ fsTreeOwn .full tree ∗ mainRoBundle pl ∗
        postParseStackTail ab w40 w48 w58 (ptsToU64 (ab 0 + 80#64) .full inPtr) slot96P
          (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 coinsCap) ∗ ptsToU64 (ab 0 + 448#64) .full coinsPtr ∗
           ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length)) ∗
        RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD []) ∗ m.Heap pa1 sa1 ∗
        CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗ RustVecU8Buf m.Block inCap inPtr inBs ∗
        CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream prevOut ∗
        (if ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length) ∧
            (re tree.entries call {} inBs (rawCoins?.getD [])).isPanic = true
          then abortEnv else stderrStream prevErr) ∗
        ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP
      have hRunStep : ∀ (hNotSendBig : ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < inBs.length)),
          runStateP ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 96
            [Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
             Val.int .w64 x21, Val.int .w64 cstrPtr, Val.int .w64 x26,
             Val.int .w64 (BitVec.ofNat 64 inCap), Val.int .w64 x25, Val.int .w64 (BitVec.ofNat 64 inBs.length)] := fun hNotSendBig => by
        obtain ⟨hDom, hCommit, hPaTot, hSaTot⟩ := hRunBud hCoinsLe rfl hNotSendBig
        dsimp only [runStateP, openatCap, mainRoBundle]
        rw [if_congr (⟨fun h => h.2, fun h => ⟨hNotSendBig, h⟩⟩) rfl rfl]
        refine Entails.trans (by v5_fast_perm : _ ⊢ (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗ _) ?_
        rw [← fdCredit_split3]
        have hPaRun1 : rp inBs.length + COMMIT_PHYS ≤ pa1 := Nat.le_trans (Nat.le_sub_of_add_le' (by rw [← Nat.add_assoc]; exact hPaTot)) hpa1
        have hSaRun1 : rs inBs.length + COMMIT_SLOTS ≤ sa1 := Nat.le_trans (Nat.le_sub_of_add_le' (by rw [← Nat.add_assoc]; exact hSaTot)) hsa1
        exact Entails.trans (by v5_fast_perm)
          (main_stores_open_and_run_b96 cstrPtr inPtr coinsPtr x21 x22 x25 x26 w40 w48 w58
            n inCap coinsCap inBs (rawCoins?.getD []) prevOut prevErr call tree pa1 sa1 slot96P _ (remP ∗ coinsRoData pl)
            hn hn_lt hptr hab hab8 hInCap63 (by dsimp [STDIN_CAP] at hInCapLe; omega) hCCap63 hCst16
            hRoBnd hSlot96 h440Un hDom hCommit hPaRun1 hSaRun1
            (fun hRes pa' sa' np' tp' hpa' hsa' =>
              Entails.trans (by v5_fast_perm : _ ⊢ _ ∗ coinsRoData pl)
                (Entails.trans (sepConj_elim_left _ _)
                  (hQErr hCoinsLe rfl hNotSendBig hRes pa' sa' np' tp' (Nat.le_trans (Nat.sub_le_sub_right hpa1 _) hpa') (Nat.le_trans (Nat.sub_le_sub_right hsa1 _) hsa'))))
            (fun st' out hRes pa' sa' np' tp' hpa' hsa' => by
              have h6 := (hCommit st' out hRes).1
              have hp6 : totalStoresEntries st' * COMMIT_ENTRY_PHYS ≤ COMMIT_PHYS := Nat.mul_le_mul_right COMMIT_ENTRY_PHYS h6
              have hs6 : totalStoresEntries st' * COMMIT_ENTRY_SLOTS ≤ COMMIT_SLOTS := Nat.mul_le_mul_right COMMIT_ENTRY_SLOTS h6
              exact Entails.trans (by v5_fast_perm : _ ⊢ _ ∗ coinsRoData pl)
                (Entails.trans (sepConj_elim_left _ _) (hQOk hCoinsLe rfl hNotSendBig st' out hRes pa' sa' np' tp' (nat_sub3_mono_add hpa1 hpa' hp6) (nat_sub3_mono_add hsa1 hsa' hs6))))
            habort)
      cases call with
      | keygen _ _ _ => cases hTag
      | init peerName peerDev bundleBs =>
        refine Entails.trans (by v5_fast_perm : _ ⊢ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 (.init peerName peerDev bundleBs) ∗ _) ?_
        refine Entails.trans (sepConj_mono (callHeapAt678_init_props m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev bundleBs) Entails.rfl) ?_
        v5_unpack; rename_i hp; rw [bne_iff_ne.mpr hp.1]; simp only [↓reduceIte]
        exact Entails.trans (by dsimp only [runStateP, postParseStackTail, mainRoBundle, CoinsGlobalsOwn]; v5_fast_perm) (hRunStep (by simp [isSendCall]))
      | recv peerName peerDev =>
        refine Entails.trans (by v5_fast_perm : _ ⊢ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 (.recv peerName peerDev) ∗ _) ?_
        refine Entails.trans (sepConj_mono (callHeapAt678_recv_x25 m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev) Entails.rfl) ?_
        v5_unpack; rename_i hx25
        rw [hx25, show (0x8000000000000003#64 != 0x8000000000000002#64) = true by decide]; simp only [↓reduceIte]; rw [← hx25]
        exact Entails.trans (by dsimp only [runStateP, postParseStackTail, mainRoBundle, CoinsGlobalsOwn]; v5_fast_perm) (hRunStep (by simp [isSendCall]))
      | send peerName peerDev =>
        refine Entails.trans (by v5_fast_perm : _ ⊢ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 (.send peerName peerDev) ∗ _) ?_
        refine Entails.trans (sepConj_mono (callHeapAt678_send_x25 m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev) Entails.rfl) ?_
        v5_unpack; rename_i hx25
        rw [hx25, show (0x8000000000000002#64 != 0x8000000000000002#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hx25]
        prog_enter; prog_steps_block
        have hUleEq : (BitVec.ofNat 64 inBs.length ≤ 1000000#64) ↔ (inBs.length ≤ MAX_SEND_PLAINTEXT) := by
          simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inBs.length < 2 ^ 64), MAX_SEND_PLAINTEXT]
        by_cases hPtLe : inBs.length ≤ MAX_SEND_PLAINTEXT
        · rw [show BitVec.ule (BitVec.ofNat 64 inBs.length) 1000000#64 = true by rw [BitVec.ule]; exact decide_eq_true (hUleEq.mpr hPtLe)]
          simp only [↓reduceIte]; exact Entails.trans (by dsimp only [runStateP, postParseStackTail, mainRoBundle, CoinsGlobalsOwn]; v5_fast_perm) (hRunStep (by simp [isSendCall]; omega))
        · have hBig : MAX_SEND_PLAINTEXT < inBs.length := by omega
          rw [show BitVec.ule (BitVec.ofNat 64 inBs.length) 1000000#64 = false by rw [BitVec.ule]; exact decide_eq_false (mt hUleEq.mp hPtLe)]
          simp only [Bool.false_eq_true, ↓reduceIte, isSendCall, hBig, and_self, not_true_eq_false, false_and]
          prog_enter; prog_steps_block
          rw [ofNat_bne_zero_true (by omega) (by omega)]; simp only [↓reduceIte]
          prog_enter; prog_steps_block
          refine Entails.trans (by v5_fast_perm : _ ⊢ RustVecU8Buf m.Block inCap inPtr inBs ∗ _) ?_
          refine Entails.trans (sepConj_mono (rustVecU8Buf_to_uninit m.Block inCap inPtr inBs (by omega)) Entails.rfl) (mainOps_call_bupd ?_)
          v5_unpack; rename_i hinp; rcases hinp with ⟨_, _, hinz, _, _, _⟩
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
            (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) inPtr inCap pa1 sa1)
            (xs := [inPtr, BitVec.ofNat 64 inCap, 1#64]) (F := _) rfl rfl
            (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, hinz⟩ Entails.rfl) Entails.rfl)) ?_
          dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, openatCap]
          refine Entails.trans (by v5_fast_perm : _ ⊢ (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗
            (ptsToU64 (pl.atomAddr nextGlobalAtom.id) .full coinsPtr ∗
             ptsToU64 (pl.atomAddr leftGlobalAtom.id) .full (BitVec.ofNat 64 (rawCoins?.getD []).length)) ∗ _) ?_
          rw [← fdCredit_split3, hCoinsOwn]
          exact Entails.trans (by dsimp only [commitIoRes, mainRoBundle, coinsRoData]; v5_fast_cancel)
            (main_cleanup_b93 cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx 1#64 n pa1 sa1 (.send peerName peerDev) hTag hn (by omega) hptr hab
              (ptsToU64 (ab 0 + 80#64) .full inPtr ∗ ptsToU64 (ab 0 + 88#64) .full w58 ∗
               ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 64#64) .full w40 ∗ slot96P ∗ ptsToUninit (ab 0 + 120#64) 320 ∗
               (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 coinsCap) ∗ ptsToU64 (ab 0 + 448#64) .full coinsPtr ∗
                ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (rawCoins?.getD []).length)) ∗
               ptsToUninit (ab 0 + 464#64) 320 ∗ ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48)
              (CoinsGlobalsOwn pl coinsPtr (rawCoins?.getD []).length ∗ RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD []) ∗
               CliHwStorageInv pl ∗ commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ∗ mainRoBundle pl)
              (Entails.trans (by v5_fast_perm) (hStackMerge _ h440Un))
              (by
                change _ ⊢ |==> Q [Val.int .w64 1#64]
                refine Entails.trans (by v5_fast_perm : _ ⊢ (CoinsGlobalsOwn pl coinsPtr (rawCoins?.getD []).length ∗ RustVecU8Buf m.Block coinsCap coinsPtr (rawCoins?.getD [])) ∗ _) ?_
                refine Entails.trans (sepConj_mono (rustVecU8Buf_leak_persist (pl := pl) (block := m.Block) hCCap63) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
                exact Entails.trans (by v5_fast_perm : _ ⊢ _ ∗ mainRoBundle pl) (Entails.trans (sepConj_elim_left _ _) (hQSendBig hCoinsLe rfl rfl hBig pa1 sa1 coinsPtr hpa1 hsa1))))
  · simp only [hCoinsLe, ↓reduceIte, false_and]; v5_unpack
    rename_i pa1 sa1 hp1; rcases hp1 with ⟨hpa1, hsa1⟩
    rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv]
    v5_split_uninit (ab 0 + 448#64) into [8, 8]
    prog_steps_block; rename_i bs448 hbs448
    rw [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, hX21]; simp only [↓reduceIte]
    have hs440 : ptsToU64 (ab 0 + 440#64) .full (-1#64) ∗ ptsTo (ab 0 + 448#64) .full bs448 ∗ ptsToUninit (ab 0 + 456#64) 8 ⊢
        |==> ptsToUninit (ab 0 + 440#64) 24 :=
      bupd_uninit_merge (bupd_forget_u64 (ab 0 + 440#64) (-1#64))
        (bupd_uninit_merge (bupd_forget_bytes (ab 0 + 448#64) bs448 hbs448) (AtomSep.bupd_intro _) (by fast_bv) rfl (by decide))
        (by fast_bv) rfl (by decide)
    dsimp only [openatCap]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) ∗ _) ?_
    rw [← fdCredit_split3]
    exact Entails.trans (by dsimp only [commitIoRes, mainRoBundle, coinsRoData]; v5_fast_cancel)
      (main_cleanup_b89 _ (-1#64) inPtr inCapW cstrPtr x21 x22 x25 x26 w40 w48 w58 tagIdx
        n pa1 sa1 call emp inBufP _
        (CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ∗ mainRoBundle pl)
        (Or.inl ⟨Or.inr rfl, Entails.rfl⟩) hInClean hTag hn (by omega) hptr hab (hStackMerge _ hs440)
        (Entails.trans (by v5_fast_perm) (Entails.trans (sepConj_elim_left _ _)
          (Entails.trans (hQOver (by simp [hCoinsLe]) pa1 sa1 hpa1 hsa1) (AtomSep.bupd_intro _)))))

/-- `b78..b82 -> main_after_stdin_b83`: frees `strVec`, reads stdin on `send`/`recv` (or writes
empty `Vec` on `init`), and calls `main_after_stdin_b83`. -/
private theorem main_post_parse_b78 {abortEnv : SepProp}
    (strPtr cstrPtr x21_lo hi32 x21 x22 x25 x26 w40 w48 w58 : BitVec 64)
    (n strCap pa sa : Nat) (call : CliCallVal)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (tree : FsTree) (remP : SepProp)
    (hX21 : hi32 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo) = x21)
    (hNotKg : expectedTagIdx call ≠ none)
    (hn : 1 ≤ n) (hn_lt : 16 * n < 2 ^ 63) (hptr : cstrPtr ≠ 0#64)
    (hStrCap : 1 ≤ strCap) (hStrCap_lt : strCap < 2 ^ 64) (hStrPtr : strPtr ≠ 0#64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hCst16 : Cst16Pure pl)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCoinsValid : CoinsTreeValid tree rawCoins?) (hRoBnd : dirRoBnd pl)
    (hIo2Pa : 2 * IO_CALL_PHYS ≤ pa) (hIo2Sa : 2 * IO_CALL_SLOTS ≤ sa)
    (hRunBud : (rawCoins?.getD []).length ≤ FILE_CAP → callWithinStdinCap call origStdin = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < (callEffIn call origStdin).length) →
      rd tree call {} (callEffIn call origStdin) (rawCoins?.getD []) ∧
      (∀ st' out, re tree.entries call {} (callEffIn call origStdin) (rawCoins?.getD []) = .ok (st', out) → CommitStoresValid tree st') ∧
      2 * IO_CALL_PHYS + rp (callEffIn call origStdin).length + COMMIT_PHYS ≤ pa ∧
      2 * IO_CALL_SLOTS + rs (callEffIn call origStdin).length + COMMIT_SLOTS ≤ sa)
    (hQOver : ¬ ((rawCoins?.getD []).length ≤ FILE_CAP ∧ callWithinStdinCap call origStdin = true) →
      ∀ pa' sa', pa - 2 * IO_CALL_PHYS ≤ pa' → sa - 2 * IO_CALL_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ CliHwStorageInv pl ∗ commitIoRes prevOut prevErr ∗
      fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 2#64])
    (hQSendBig : (rawCoins?.getD []).length ≤ FILE_CAP → origStdin.length ≤ STDIN_CAP →
      isSendCall call = true → MAX_SEND_PLAINTEXT < origStdin.length →
      ∀ pa' sa' cPtr, pa - 2 * IO_CALL_PHYS ≤ pa' → sa - 2 * IO_CALL_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗ CliHwStorageInv pl ∗
      commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 1#64])
    (hQErr : (rawCoins?.getD []).length ≤ FILE_CAP → callWithinStdinCap call origStdin = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < (callEffIn call origStdin).length) →
      re tree.entries call {} (callEffIn call origStdin) (rawCoins?.getD []) = .err →
      ∀ pa' sa' np' tp', pa - 2 * IO_CALL_PHYS - rp (callEffIn call origStdin).length ≤ pa' →
      sa - 2 * IO_CALL_SLOTS - rs (callEffIn call origStdin).length ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
      commitIoRes prevOut prevErr ∗ fsTreeOwn .full tree ∗ remP ⊢ Q [Val.int .w64 1#64])
    (hQOk : (rawCoins?.getD []).length ≤ FILE_CAP → callWithinStdinCap call origStdin = true →
      ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < (callEffIn call origStdin).length) →
      ∀ st' out, re tree.entries call {} (callEffIn call origStdin) (rawCoins?.getD []) = .ok (st', out) →
      ∀ pa' sa' np' tp',
      pa - 2 * IO_CALL_PHYS - rp (callEffIn call origStdin).length - COMMIT_PHYS ≤ pa' →
      sa - 2 * IO_CALL_SLOTS - rs (callEffIn call origStdin).length - COMMIT_SLOTS ≤ sa' →
      m.Heap pa' sa' ∗ CoinsState pl .discarded np' tp' ∗ CliHwStorageInv pl ∗
      commitIoRes (prevOut ++ out) prevErr ∗ fsTreeOwn .full (commitStoresTree tree st') ∗ remP ⊢ Q [Val.int .w64 0#64])
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗
    ptsToUninit strPtr (16 * strCap) ∗ m.Block strPtr (16 * strCap) ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
    postParseStackTail ab w40 w48 w58 (ptsToUninit (ab 0 + 80#64) 8) (ptsToUninit (ab 0 + 96#64) 24) (ptsToUninit (ab 0 + 440#64) 24) ∗
    CliHwStorageInv pl ∗ stdinStream origStdin ∗ fdCredit (FsState.maxOpenFds - 3) ∗
    fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
    (if (rawCoins?.getD []).length ≤ FILE_CAP ∧ callWithinStdinCap call origStdin = true ∧
        ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < (callEffIn call origStdin).length) ∧
        (re tree.entries call {} (callEffIn call origStdin) (rawCoins?.getD [])).isPanic = true
      then abortEnv else stderrStream prevErr) ∗
    m.Heap pa sa ∗ ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 78
      [Val.int .w64 strPtr, Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
       Val.int .w64 x21_lo, Val.int .w64 cstrPtr, Val.int .w64 x26, Val.int .w64 (BitVec.ofNat 64 strCap),
       Val.int .w64 x25, Val.int .w64 hi32] := by
  dsimp only [mainBlk]; prog_enter; prog_steps_block
  rw [ofNat_beq_zero_false hStrCap hStrCap_lt]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  prog_ext_call! (mainCall_dealloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) strPtr (16 * strCap) pa sa) => _
  prog_steps_block
  let tagVal := if BitVec.slt x25 0#64 then x25 ^^^ 0x8000000000000000#64 else 1#64
  let postArgs : List Val := [Val.int .w64 tagVal, Val.int .w64 x22, Val.int .w64 (BitVec.ofNat 64 n), Val.int .w64 (ab 0 + 1152#64),
    Val.int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo)), Val.int .w64 cstrPtr, Val.int .w64 x26, Val.int .w64 x25, Val.int .w64 hi32]
  have hSR : ∀ (tagW tagI : BitVec 64),
      (CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ⊢ ⌜x25 = tagW⌝ ∗ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call) →
      expectedTagIdx call = some tagI → BitVec.slt tagW 0#64 = true → tagW ^^^ 0x8000000000000000#64 = tagI →
      BitVec.ult 1#64 tagI = true → callEffIn call origStdin = origStdin → callWithinStdinCap call origStdin = decide (origStdin.length ≤ STDIN_CAP) →
      m.Heap pa sa ∗ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗ CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
      postParseStackTail ab w40 w48 w58 (ptsToUninit (ab 0 + 80#64) 8) (ptsToUninit (ab 0 + 96#64) 24) (ptsToUninit (ab 0 + 440#64) 24) ∗
      CliHwStorageInv pl ∗ stdinStream origStdin ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
      (if (rawCoins?.getD []).length ≤ FILE_CAP ∧ callWithinStdinCap call origStdin = true ∧
          ¬ (isSendCall call = true ∧ MAX_SEND_PLAINTEXT < (callEffIn call origStdin).length) ∧
          (re tree.entries call {} (callEffIn call origStdin) (rawCoins?.getD [])).isPanic = true
        then abortEnv else stderrStream prevErr) ∗ ptsToUninit cstrPtr (16 * n) ∗ m.Block cstrPtr (16 * n) ∗ remP ⊢
      (if BitVec.ult 1#64 tagVal = true then mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 82 postArgs
       else mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 81 postArgs) :=
    fun tagW tagI hX25Pull hTagC hSltT hXor hUgt hEff hWin => by
      dsimp only [postArgs]
      refine Entails.trans (by v5_fast_perm : _ ⊢ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 call ∗ _) ?_
      refine Entails.trans (sepConj_mono hX25Pull Entails.rfl) ?_; v5_unpack; rename_i hx25
      rw [show tagVal = tagI by dsimp only [tagVal]; simp only [hx25, hSltT, ↓reduceIte, hXor], hUgt]
      simp only [↓reduceIte]; dsimp only [mainBlk, postParseStackTail]; prog_enter; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
        (mainCall_readStdin (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 96#64) origStdin pa sa)
        (xs := []) (sretPtr := ab 0 + 96#64) (F := _) rfl rfl
        (by
          dsimp only [sretPre, readStdinSpec, regsOfGpr]
          exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
            ⟨rfl, ab_nz hab 96 (by omega) (by omega), ab_al8 hab hab8 96 (by omega) (by decide),
             ab_bnd hab 96 24 (by omega), by omega, by omega⟩ Entails.rfl) Entails.rfl)) ?_
      dsimp only [sretPost, readStdinSpec, regsOfGpr]
      rw [show (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 by fast_bv, show (ab 0 + 96#64) + 16#64 = ab 0 + 112#64 by fast_bv, hEff, hWin]
      by_cases hStdinLe : origStdin.length ≤ STDIN_CAP
      · simp only [hStdinLe, ↓reduceIte, decide_true]; v5_unpack
        rename_i inCap inPtr pa1 sa1 hp1; rcases hp1 with ⟨hInCapLe, hpa1, hsa1⟩
        prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        refine Entails.trans (by v5_fast_perm : _ ⊢ stdinStream [] ∗ _) (Entails.trans (sepConj_mono (stdioOpenTok_intro []) Entails.rfl) ?_)
        have hSlot96Ok : ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 inCap) ∗ ptsToU64 (ab 0 + 104#64) .full inPtr ∗
            ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 origStdin.length) ⊢ |==> ptsToUninit (ab 0 + 96#64) 24 := by v5_forget_uninit
        have hGoal := main_after_stdin_b83 (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
          cstrPtr inPtr (BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo)) hi32
          x21 x22 x25 x26 w40 w48 w58 tagI (BitVec.ofNat 64 inCap) (BitVec.ofNat 64 origStdin.length)
          n pa1 sa1 call true inCap origStdin rawCoins? prevOut prevErr tree (RustVecU8Buf m.Block inCap inPtr origStdin) _ remP
          hX21 hTagC ⟨hInCapLe, rfl, rfl, Entails.rfl⟩ hn hn_lt hptr hab hab8 hCst16 hCoinsPathBnd hCoinsValid hRoBnd
          hSlot96Ok (nat_le_of_two_mul_sub hIo2Pa hpa1) (nat_le_of_two_mul_sub hIo2Sa hsa1)
          (fun hcl _ hns => by have hRB' := hRunBud hcl (by rw [hWin]; exact decide_eq_true hStdinLe) (by rw [hEff]; exact hns); rw [hEff] at hRB'; exact ⟨hRB'.1, hRB'.2.1, nat_add3_of_two_mul_sub hRB'.2.2.1 hpa1, nat_add3_of_two_mul_sub hRB'.2.2.2 hsa1⟩)
          (fun hno pa' sa' hpa' hsa' => hQOver (by rw [hWin]; simpa [hStdinLe] using hno) pa' sa' (nat_sub_two_mul hpa1 hpa') (nat_sub_two_mul hsa1 hsa'))
          (fun hcl _ hSend hBig pa' sa' cPtr hpa' hsa' => hQSendBig hcl hStdinLe hSend hBig pa' sa' cPtr (nat_sub_two_mul hpa1 hpa') (nat_sub_two_mul hsa1 hsa'))
          (fun hcl _ hns hRes pa' sa' np' tp' hpa' hsa' => by have hQE' := hQErr hcl (by rw [hWin]; exact decide_eq_true hStdinLe) (by rw [hEff]; exact hns) (by rw [hEff]; exact hRes); rw [hEff] at hQE'; exact hQE' pa' sa' np' tp' (nat_sub_two_mul_sub hpa1 hpa') (nat_sub_two_mul_sub hsa1 hsa'))
          (fun hcl _ hns st' out hRes pa' sa' np' tp' hpa' hsa' => by have hQK' := hQOk hcl (by rw [hWin]; exact decide_eq_true hStdinLe) (by rw [hEff]; exact hns) st' out (by rw [hEff]; exact hRes); rw [hEff] at hQK'; exact hQK' pa' sa' np' tp' (nat_sub_two_mul_sub2 hpa1 hpa') (nat_sub_two_mul_sub2 hsa1 hsa'))
          habort
        simp only [eq_self] at hGoal; exact Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm) hGoal
      · simp only [hStdinLe, ↓reduceIte, decide_false, Bool.false_eq_true, and_false, false_and]; v5_unpack
        rename_i remStdin pa1 sa1 hp1; rcases hp1 with ⟨hpa1, hsa1⟩
        v5_split_uninit (ab 0 + 104#64) into [8, 8]
        prog_steps_block; rename_i bs104 hbs104 bs112 hbs112
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        have hSlot96Bad : ptsToU64 (ab 0 + 96#64) .full (-1#64) ∗ ptsTo (ab 0 + 104#64) .full bs104 ∗ ptsTo (ab 0 + 112#64) .full bs112 ⊢
            |==> ptsToUninit (ab 0 + 96#64) 24 := by
          have hpair := entails_bupd_sep_pair (bupd_forget_bytes (ab 0 + 104#64) bs104 hbs104) (bupd_forget_bytes (ab 0 + 112#64) bs112 hbs112)
          refine Entails.trans (sepConj_mono Entails.rfl hpair) (Entails.trans (AtomSep.bupd_frame_l _ _) ?_)
          refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _)); v5_forget_uninit
        refine Entails.trans (by v5_fast_perm : _ ⊢ stdinStream remStdin ∗ _) (Entails.trans (sepConj_mono (stdioOpenTok_intro remStdin) Entails.rfl) ?_)
        have hGoal := main_after_stdin_b83 (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
          cstrPtr (ProofLib.V4.Val.decodeLE .w64 bs104).as64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo)) hi32
          x21 x22 x25 x26 w40 w48 w58 tagI (-1#64) (ProofLib.V4.Val.decodeLE .w64 bs112).as64
          n pa1 sa1 call false 0 origStdin rawCoins? prevOut prevErr tree emp _ remP
          hX21 hTagC ⟨rfl, Entails.rfl⟩ hn hn_lt hptr hab hab8 hCst16 hCoinsPathBnd hCoinsValid hRoBnd
          hSlot96Bad (nat_le_of_two_mul_sub hIo2Pa hpa1) (nat_le_of_two_mul_sub hIo2Sa hsa1)
          (fun _ h => by cases h) (fun _ pa' sa' hpa' hsa' => hQOver (by rw [hWin]; simp [hStdinLe]) pa' sa' (nat_sub_two_mul hpa1 hpa') (nat_sub_two_mul hsa1 hsa'))
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) habort
        simp only [Bool.false_eq_true, and_false, false_and, ↓reduceIte] at hGoal
        exact Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm) hGoal
  cases call with
  | keygen _ _ _ => exact False.elim (hNotKg rfl)
  | init peerName peerDev bundleBs =>
    dsimp only [callEffIn, callWithinStdinCap] at hRunBud hQOver hQErr hQOk ⊢
    refine Entails.trans (by v5_fast_perm : _ ⊢ CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 (.init peerName peerDev bundleBs) ∗ _) ?_
    refine Entails.trans (sepConj_mono (callHeapAt678_init_props m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev bundleBs) Entails.rfl) ?_
    v5_unpack; rename_i hp; rw [hp.2]; simp only [Bool.false_eq_true, ↓reduceIte, show (BitVec.ult 1#64 1#64) = false by decide]
    dsimp only [postParseStackTail]; v5_split_uninit (ab 0 + 96#64) into [16, 8]
    prog_enter; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE]
    have hSlot96Init : ptsTo (ab 0 + 96#64) .full (leBytes128 0x00000000000000010000000000000000#128) ∗
        ptsToU64 (ab 0 + 112#64) .full 0#64 ⊢ |==> ptsToUninit (ab 0 + 96#64) 24 := by v5_forget_uninit
    refine Entails.trans (by v5_fast_perm : _ ⊢ stdinStream origStdin ∗ _) (Entails.trans (sepConj_mono (stdioOpenTok_intro origStdin) Entails.rfl) ?_)
    have hGoal := main_after_stdin_b83 (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
      cstrPtr 1#64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo)) hi32
      x21 x22 x25 x26 w40 w48 w58 1#64 0#64 0#64 n pa sa (.init peerName peerDev bundleBs) true 0 []
      rawCoins? prevOut prevErr tree emp _ remP hX21 rfl
      ⟨Nat.zero_le _, rfl, rfl, by unfold RustVecU8Buf; simp only [↓reduceIte]; exact AtomSep.pure_intro ⟨trivial, by decide⟩⟩
      hn hn_lt hptr hab hab8 hCst16 hCoinsPathBnd hCoinsValid hRoBnd hSlot96Init (nat_le_of_two_mul hIo2Pa) (nat_le_of_two_mul hIo2Sa)
      (fun hcl _ hns => by obtain ⟨hd, hc, hp, hs⟩ := hRunBud hcl rfl hns; exact ⟨hd, hc, nat_add3_of_two_mul hp, nat_add3_of_two_mul hs⟩)
      (fun hno pa' sa' hpa' hsa' => hQOver hno pa' sa' (nat_sub_le_sub_two_mul hpa') (nat_sub_le_sub_two_mul hsa'))
      (fun _ _ h => by cases h)
      (fun hcl _ hns hRes pa' sa' np' tp' hpa' hsa' => hQErr hcl rfl hns hRes pa' sa' np' tp' (nat_sub_le_sub_two_mul_sub hpa') (nat_sub_le_sub_two_mul_sub hsa'))
      (fun hcl _ hns st' out hRes pa' sa' np' tp' hpa' hsa' => hQOk hcl rfl hns st' out hRes pa' sa' np' tp' (nat_sub_le_sub_two_mul_sub2 hpa') (nat_sub_le_sub_two_mul_sub2 hsa'))
      habort
    simp only [eq_self] at hGoal
    exact Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm) hGoal
  | send peerName peerDev =>
    exact hSR 0x8000000000000002#64 2#64 (callHeapAt678_send_x25 m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev) rfl (by decide) (by decide) (by decide) rfl rfl
  | recv peerName peerDev =>
    exact hSR 0x8000000000000003#64 3#64 (callHeapAt678_recv_x25 m.Block x21 x22 x25 x26 w40 w48 w58 peerName peerDev) rfl (by decide) (by decide) (by decide) rfl rfl

/-! ## 7. Argument Collection (`b0..b15`), Valid Dispatch (`b20..b46`), & Top-Level `AbiCallOk` -/

/-- `b7..b8`: `strlen` loop populating `cstrBuf` with `(ptr, len)` descriptors for `pairs`. -/
private theorem main_strlen_loop
    (argvPlus8 cstrBufPtr : BitVec 64) (p1 p2 : Val)
    (pairs : List (BitVec 64 × List (BitVec 8))) (k : Nat) (R : SepProp)
    (hk : k < pairs.length) (hn_le : pairs.length ≤ 4)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hcont : (CliArgvCstrsOwn argvPlus8 pairs ∗
        ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (sliceDescsBytes (pairs.drop k)) ∗ R) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 8
        [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)), p1, p2,
         .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length)]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗ ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (pairs.length - k)) ∗ R) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 7
        [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)), p1, p2, .int .w64 argvPlus8,
         .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (BitVec.ofNat 64 k)] := by
  suffices hgen : ∀ rem k (R : SepProp), k + rem = pairs.length → 0 < rem →
      ∀ (hcont : (CliArgvCstrsOwn argvPlus8 pairs ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (sliceDescsBytes (pairs.drop k)) ∗ R) ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 8
          [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)), p1, p2,
           .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length)]),
      (CliArgvCstrsOwn argvPlus8 pairs ∗ ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * rem) ∗ R) ⊢
        mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 7
          [.int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * k)), p1, p2, .int .w64 argvPlus8,
           .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (BitVec.ofNat 64 k)] from
    hgen (pairs.length - k) k R (by omega) (by omega) hcont
  intro rem
  induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k R hk_eq _ hcont
    have hk_lt : k < pairs.length := by omega
    have hcb_k : (cstrBufPtr + BitVec.ofNat 64 (16 * k)).toNat = cstrBufPtr.toNat + 16 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hadd16 : cstrBufPtr + BitVec.ofNat 64 (16 * k) + 16#64 = cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1
    have hsplit_uninit : ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (rem' + 1)) =
        (ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 8 ∗
         ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) 8 ∗
         ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) (16 * rem')) := by
      rw [show 16 * (rem' + 1) = 16 + 16 * rem' by omega,
          AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k)) (m := 16) (n := 16 * rem') (by omega),
          show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, hadd16,
          show (16 : Nat) = 8 + 8 from rfl,
          AtomSep.ptsToUninit_add (addr := cstrBufPtr + BitVec.ofNat 64 (16 * k)) (m := 8) (n := 8) (by omega),
          AtomSep.sepConj_assoc]
    have hshl3 : (BitVec.ofNat 64 k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    have hdrop_eq : sliceDescsBytes (pairs.drop k) =
        (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ++ sliceDescsBytes (pairs.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons hk_lt]; simp only [sliceDescsBytes, List.flatMap_cons, List.append_assoc]
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (cliArgvCstrsOwn_getElem hk_lt hargv_bnd))) ?_
    v5_unpack; rename_i pad
    rw [hsplit_uninit]; dsimp only [mainBlk]; prog_enter; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
      (mainCall_strlen (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) pairs[k].1 pairs[k].2 pad)
      (xs := [pairs[k].1]) (F := _) rfl rfl
      (Entails.trans (by v5_fast_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))) ?_
    intro rlen; dsimp only [gprPost1, strlenPaddedSpec, regsOfGpr]; v5_unpack; rename_i hrlen; subst hrlen
    prog_steps_block; rw [hadd16, hk1]
    have hpts_pair : (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 pairs[k].1)) ∗
        ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k) + 8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 pairs[k].2.length)))) =
        ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) := by
      change (ptsTo _ .full (leBytes64 pairs[k].1) ∗ ptsTo _ .full (leBytes64 (BitVec.ofNat 64 pairs[k].2.length))) = _
      rw [ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
    cases rem' with
    | zero =>
      have hk1_eq : k + 1 = pairs.length := by omega
      simp only [hk1_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hdrop_k : sliceDescsBytes (pairs.drop k) = leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length) := by
        rw [hdrop_eq, List.drop_eq_nil_of_le (by omega), show sliceDescsBytes [] = [] from rfl, List.append_nil]
      refine Entails.trans ?_ hcont; rw [hdrop_k, ← hpts_pair]; v5_fast_perm
    | succ rem'' =>
      have hneq : (BitVec.ofNat 64 pairs.length != BitVec.ofNat 64 (k + 1)) = true :=
        bne_iff_ne.mpr fun heq => by
          have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pairs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at htn; omega
      simp only [hneq, ↓reduceIte]
      refine Entails.trans (by rw [← hpts_pair]; v5_fast_perm)
        (ih (k + 1) (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ∗ R)
          (by omega) (by omega) ?_)
      have hmerge_k : ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (sliceDescsBytes (pairs.drop k)) =
          (ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ∗
           ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1))) .full (sliceDescsBytes (pairs.drop (k + 1)))) := by
        have hdl : (sliceDescsBytes (pairs.drop (k + 1))).length = 16 * (pairs.length - (k + 1)) := by rw [sliceDescsBytes_length, List.length_drop]
        have hlen16 : (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)).length = 16 := by simp
        rw [hdrop_eq, ptsTo_append (by omega), hlen16, show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, hadd16]
      refine Entails.trans ?_ hcont; rw [hmerge_k]; v5_fast_perm

/-- Single iteration of `b12 -> b13 -> b14` (`from_utf8` + append into `strPtr`, `strCap = 4`, `pushed < 3`). -/
private theorem main_push_str_step
    (argvPlus8 cstrBufPtr strPtr : BitVec 64) (q1 : Val)
    (pairs : List (BitVec 64 × List (BitVec 8))) (pushed : Nat) (w0 w1 w2 : BitVec 64) (R : SepProp)
    (hp_ge : 1 ≤ pushed) (hp_lt : pushed < pairs.length) (hn_le : pairs.length ≤ 3)
    (hlen63 : (pairs[pushed]'(by omega)).2.length < 2 ^ 63)
    (hutf8 : utf8Validate (pairs[pushed]'(by omega)).2 = none)
    (hargv_bnd : argvPlus8.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + 64 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hcb_nz : cstrBufPtr ≠ 0#64) (hcb_al : cstrBufPtr.toNat % 16 = 0)
    (hcont_next : pushed + 1 < pairs.length →
      (CliArgvCstrsOwn argvPlus8 pairs ∗
       ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
       ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
       ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
       ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
       ptsTo strPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (4 - (pushed + 1))) ∗
       MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 12
        [.int .w64 strPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
         .int .w64 (BitVec.ofNat 64 pairs.length), q1, .int .w64 (BitVec.ofNat 64 (pushed + 1)),
         .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 (16 * pushed)), .int .w64 (cstrBufPtr + 16#64)])
    (hcont_done : pushed + 1 = pairs.length →
      (CliArgvCstrsOwn argvPlus8 pairs ∗
       ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full (pairs[pushed]'(by omega)).1 ∗
       ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[pushed]'(by omega)).2.length) ∗
       ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
       ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pairs.length) ∗
       ptsTo strPtr .full (sliceDescsBytes pairs) ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) ∗
       MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 39
        [.int .w64 (BitVec.ofNat 64 pairs.length), q1, .int .w64 (BitVec.ofNat 64 pairs.length),
         .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)), .int .w64 4#64]) :
    (CliArgvCstrsOwn argvPlus8 pairs ∗
     ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2 ∗
     ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
     ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pushed) ∗
     ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (4 - pushed)) ∗
     MainCstrBufOwn m.Block cstrBufPtr pairs ∗ R) ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 12
      [.int .w64 strPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length)),
       .int .w64 (BitVec.ofNat 64 pairs.length), q1, .int .w64 (BitVec.ofNat 64 pushed),
       .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 (16 * (pushed - 1))), .int .w64 (cstrBufPtr + 16#64)] := by
  have hpe : pairs.isEmpty = false := by cases pairs with | nil => simp at hp_lt | cons _ _ => rfl
  have hcb_addr : (cstrBufPtr + 16#64) + BitVec.ofNat 64 (16 * (pushed - 1)) = cstrBufPtr + BitVec.ofNat 64 (16 * pushed) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
  have hcb_split : ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
      (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
       ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full pairs[pushed].1 ∗
       ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 pairs[pushed].2.length) ∗
       ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full (sliceDescsBytes (pairs.drop (pushed + 1)))) := by
    have hsplit_list : pairs = pairs.take pushed ++ pairs[pushed] :: pairs.drop (pushed + 1) := by
      have h1 := (List.take_append_drop pushed pairs).symm; rw [List.drop_eq_getElem_cons hp_lt] at h1; exact h1
    have hsd : sliceDescsBytes pairs = sliceDescsBytes (pairs.take pushed) ++
        (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) ++ sliceDescsBytes (pairs.drop (pushed + 1)) := by
      conv_lhs => rw [hsplit_list]
      simp only [sliceDescsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlt1 : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by rw [sliceDescsBytes_length, List.length_take]; omega
    have hlt2 : (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)).length = 16 := by simp
    have hlt3 : (sliceDescsBytes (pairs.drop (pushed + 1))).length = 16 * (pairs.length - (pushed + 1)) := by rw [sliceDescsBytes_length, List.length_drop]
    rw [hsd, ptsTo_append (by simp only [List.length_append, hlt1, hlt2, hlt3]; omega),
        List.length_append, hlt1, hlt2, show 16 * pushed + 16 = 16 * (pushed + 1) by omega,
        ptsTo_append (by simp only [hlt1, hlt2]; omega), hlt1,
        ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]; rfl
  have h440_uninit : ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2 ⊢
      |==> ptsToUninit (ab 0 + 440#64) 24 := by
    simpa only [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv] using
      ptsToU64_3_to_uninit (ab 0 + 440#64) w0 w1 w2
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (cliArgvCstrsOwn_slice_ptsTo hp_lt hargv_bnd))) ?_
  unfold MainCstrBufOwn; simp only [hpe, Bool.false_eq_true, ↓reduceIte]
  v5_unpack; rename_i hp_sl _hcb_p; rcases hp_sl with ⟨hp_nz, _, hp_bnd⟩
  rw [hcb_split]; dsimp only [mainBlk]; prog_enter; prog_steps_block; rw [hcb_addr]
  refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2) ∗ _) ?_
  refine Entails.trans (sepConj_mono h440_uninit Entails.rfl) (mainOps_call_bupd ?_)
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (mainCall_fromUtf8 (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv)
      pairs[pushed].1 (ab 0 + 440#64) pairs[pushed].2)
    (xs := [pairs[pushed].1, BitVec.ofNat 64 pairs[pushed].2.length]) (sretPtr := ab 0 + 440#64) (F := _) rfl rfl
    (by
      dsimp only [sretPre, fromUtf8Spec, regsOfGpr]
      exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, hp_nz, by omega, ab_nz hab 440 (by omega) (by omega),
         ab_al8 hab hab8 440 (by omega) (by decide), ab_bnd hab 440 24 (by omega), hlen63⟩ Entails.rfl) Entails.rfl)) ?_
  dsimp only [sretPost, fromUtf8Spec, regsOfGpr, FromUtf8ResultOwn]; simp only [hutf8]
  rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv]
  have h440_split : ptsToU64 (ab 0 + 440#64) .full 0#64 =
      (ptsTo (ab 0 + 440#64) .full [0#8, 0#8, 0#8, 0#8] ∗ ptsTo (ab 0 + 444#64) .full [0#8, 0#8, 0#8, 0#8]) := by
    unfold ptsToU64
    rw [show leBytes64 (0#64 : BitVec 64) = [0#8, 0#8, 0#8, 0#8] ++ [0#8, 0#8, 0#8, 0#8] by decide,
        ptsTo_append (by decide), show ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
        show (ab 0 + 440#64) + BitVec.ofNat 64 4 = ab 0 + 444#64 by fast_bv]
  rw [h440_split]; prog_steps_block; rw [← h440_split]; prog_branch_false
  prog_enter; prog_steps_block
  rw [show (BitVec.ofNat 64 pushed == 4#64) = false by
        rw [beq_eq_false_iff_ne]; intro h; have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (4#64 : BitVec 64).toNat = 4 from rfl] at htn; omega]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hstr_split : ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (4 - pushed)) =
      (ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed)) 8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) 8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (4 - (pushed + 1)))) := by
    have hstr_p : (strPtr + BitVec.ofNat 64 (16 * pushed)).toNat = strPtr.toNat + 16 * pushed := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * pushed < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have ha16 : strPtr + BitVec.ofNat 64 (16 * pushed) + BitVec.ofNat 64 16 = strPtr + BitVec.ofNat 64 (16 * (pushed + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (strPtr + BitVec.ofNat 64 ·) (by omega)
    rw [show 16 * (4 - pushed) = 16 + 16 * (4 - (pushed + 1)) by omega,
        AtomSep.ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 (16 * pushed)) (m := 16) (n := 16 * (4 - (pushed + 1))) (by omega),
        ha16, show (16 : Nat) = 8 + 8 from rfl,
        AtomSep.ptsToUninit_add (addr := strPtr + BitVec.ofNat 64 (16 * pushed)) (m := 8) (n := 8) (by omega), AtomSep.sepConj_assoc]
  rw [hstr_split]
  have hbo16 : BitVec.ofNat 64 (16 * (pushed - 1)) + 16#64 = BitVec.ofNat 64 (16 * pushed) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have hp1 : BitVec.ofNat 64 pushed + 1#64 = BitVec.ofNat 64 (pushed + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hcb_step : (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) + 16#64 = cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) := by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
  prog_enter; prog_steps_block; rw [hbo16, hp1, hcb_step]
  have htake_succ : (ptsTo strPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsTo (strPtr + BitVec.ofNat 64 (16 * pushed)) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 pairs[pushed].1)) ∗
      ptsTo (strPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 pairs[pushed].2.length)))) =
      ptsTo strPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) := by
    change (ptsTo strPtr .full _ ∗ ptsTo _ .full (leBytes64 pairs[pushed].1) ∗ ptsTo _ .full (leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) = _
    have hts : pairs.take (pushed + 1) = pairs.take pushed ++ [pairs[pushed]] := List.take_add_one (l := pairs) (i := pushed) ▸ by simp [hp_lt]
    have hsd : sliceDescsBytes (pairs.take (pushed + 1)) =
        sliceDescsBytes (pairs.take pushed) ++ (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) := by
      rw [hts]; simp only [sliceDescsBytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen1 : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by rw [sliceDescsBytes_length, List.length_take]; omega
    rw [hsd, ptsTo_append (by simp only [hlen1, List.length_append, leBytes64_len]; omega), hlen1,
        ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
  have hcb_repack : (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
      ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full pairs[pushed].1 ∗
      ptsToU64 (cstrBufPtr + BitVec.ofNat 64 (16 * pushed) + 8#64) .full (BitVec.ofNat 64 pairs[pushed].2.length) ∗
      ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full (sliceDescsBytes (pairs.drop (pushed + 1))) ∗
      m.Block cstrBufPtr (16 * pairs.length)) ⊢ MainCstrBufOwn m.Block cstrBufPtr pairs := by
    unfold MainCstrBufOwn; simp only [hpe, Bool.false_eq_true, ↓reduceIte]; rw [hcb_split]
    exact pure_sepConj_intro_left ⟨hcb_nz, hcb_al, hcb_bnd⟩ (by v5_fast_perm)
  refine Entails.trans (by v5_fast_perm)
    (Entails.trans (sepConj_mono (Entails.of_eq htake_succ) (sepConj_mono hcb_repack Entails.rfl)) ?_)
  dsimp only [ProofLib.V4.Val.encodeLE]
  by_cases hdone : pushed + 1 = pairs.length
  · rw [show (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) != cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) = false by
          rw [hdone]; exact bne_self_eq_false _]
    simp only [Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
    rw [List.take_of_length_le (by omega), hdone]
    exact Entails.trans (by v5_fast_perm) (hcont_done hdone)
  · rw [show (cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) != cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) = true by
          rw [bne_iff_ne]; intro heq; have htn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 16 * pairs.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * (pushed + 1) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega]
    simp only [↓reduceIte]; exact Entails.trans (by v5_fast_perm) (hcont_next (by omega))

private theorem mainBlk_bupd_elim {blkId : BlockId} {args : List Val} {P : SepProp}
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd cliMain_l2 10 blkId true = true := by decide)
    (h : P ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q blkId args) :
    (|==> P) ⊢ mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q blkId args := by
  dsimp only [mainBlk] at h ⊢
  exact Entails.trans (bupd_mono h)
    (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch) (fuel := 10) (postBupd := true)
      (fun _ _ => Entails.of_eq (AtomSep.bupd_trans _)) hAbs)

private theorem bv64_hi32_or_lo32 (x : BitVec 64) :
    (x &&& 0xffffffff00000000#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · have hm : ∀ j : Fin 32, (0xffffffff00000000#64 : BitVec 64).getLsbD j.val = false := by decide
    rw [hm ⟨i, h⟩]; simp [h, hi]
  · have hm : (0xffffffff00000000#64 : BitVec 64).getLsbD i = true := by revert i hi h; decide
    simp [h, hm, hi]

private theorem sliceDescsBytes_eq_2 (p : BitVec 64) (p0 p1 : BitVec 64 × List (BitVec 8)) :
    ptsTo p .full (sliceDescsBytes [p0, p1]) =
      (ptsToU64 p .full p0.1 ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
       ptsToU64 (p + 16#64) .full p1.1 ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 p1.2.length)) := by
  simp only [sliceDescsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [ptsTo_append (by simp), leBytes64_len, ptsTo_append (by simp), leBytes64_len,
      show (p + 8#64) + 8#64 = p + 16#64 by fast_bv, ptsTo_append (by simp), leBytes64_len,
      show (p + 16#64) + 8#64 = p + 24#64 by fast_bv]; rfl

private theorem sliceDescsBytes_eq_3 (p : BitVec 64) (p0 p1 p2 : BitVec 64 × List (BitVec 8)) :
    ptsTo p .full (sliceDescsBytes [p0, p1, p2]) =
      (ptsToU64 p .full p0.1 ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 p0.2.length) ∗
       ptsToU64 (p + 16#64) .full p1.1 ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
       ptsToU64 (p + 32#64) .full p2.1 ∗ ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 p2.2.length)) := by
  simp only [sliceDescsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [ptsTo_append (by simp), leBytes64_len, ptsTo_append (by simp), leBytes64_len,
      show (p + 8#64) + 8#64 = p + 16#64 by fast_bv, ptsTo_append (by simp), leBytes64_len,
      show (p + 16#64) + 8#64 = p + 24#64 by fast_bv, ptsTo_append (by simp), leBytes64_len,
      show (p + 24#64) + 8#64 = p + 32#64 by fast_bv, ptsTo_append (by simp), leBytes64_len,
      show (p + 32#64) + 8#64 = p + 40#64 by fast_bv]; rfl

set_option maxHeartbeats 800000 in
/-- `b39 -> b20..b35 | b40..b46 -> main_exit_b145 | main_post_parse_b78`: dispatch a valid
`init`/`send`/`recv` argv (`strCap = 4`, `pairs.length ∈ {2, 3}`) to `main_exit_b145` (if
`parseCliAddress` returns `none`) or `main_post_parse_b78` (if `some (peerName, peerDev)`). -/
private theorem main_dispatch_valid {abortEnv : SepProp}
    (argv0Ptr cstrBufPtr strPtr : BitVec 64)
    (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat) (w0 w1 w2 : BitVec 64)
    (hlen_eq : pairs.length = v.rawArgs.length)
    (hpair_k : ∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length), pairs[k].2 = bytesOfString v.rawArgs[k])
    (hfit : ArgvFitsInitialStack v.rawArgs)
    (hargv8_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hstr_nz : strPtr ≠ 0#64) (_hstr_bnd : strPtr.toNat + 64 ≤ 2 ^ 64)
    (hcb_nz : cstrBufPtr ≠ 0#64) (_hcb_al : cstrBufPtr.toNat % 16 = 0)
    (hcb_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 1152 ≤ 2 ^ 64) (hab8 : (ab 0).toNat % 8 = 0)
    (hCst16 : Cst16Pure pl)
    (hCoinsPathBnd : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64)
    (hCoinsValid : CoinsTreeValid tree rawCoins?) (hRoBnd : dirRoBnd pl)
    (hPaTot : mainValidPhys rp origStdin.length ≤ physAvail)
    (hSaTot : mainValidSlots rs origStdin.length ≤ slotsAvail)
    (hPaCur : physAvail - 2 * IO_STEP_PHYS ≤ pa) (hSaCur : slotsAvail - 2 * IO_STEP_SLOTS ≤ sa)
    (hRunDom : ∀ peerName peerDev, parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
      (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true →
      ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
      rd tree (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD []) ∧
      (∀ st' out, re tree.entries (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD []) = .ok (st', out) →
        CommitStoresValid tree st'))
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
    ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗
    ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 320 ∗
    ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
    ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pairs.length) ∗ ptsToUninit (ab 0 + 808#64) 344 ∗
    ptsTo strPtr .full (sliceDescsBytes pairs) ∗
    ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) ∗
    m.Block strPtr 64 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
    stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
    fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ m.Heap pa sa ∗
    (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ⊢
    mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp
      (fun rets => match rets with
        | [.int .w64 r0] => cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail { (default : MachineRegs) with x0 := r0 }
        | _ => ⌜False⌝)
      39 [.int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (ab 0 + 1152#64), .int .w64 (BitVec.ofNat 64 pairs.length),
          .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * (pairs.length - 1))), .int .w64 4#64] := by
  let Q : List Val → SepProp := fun rets => match rets with
    | [.int .w64 r0] => cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail { (default : MachineRegs) with x0 := r0 }
    | _ => ⌜False⌝
  have hPaU : 4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + Nat.max (rp 0) (rp (Nat.min STDIN_CAP origStdin.length)) + COMMIT_PHYS ≤ physAvail := hPaTot
  have hSaU : 4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + Nat.max (rs 0) (rs (Nat.min STDIN_CAP origStdin.length)) + COMMIT_SLOTS ≤ slotsAvail := hSaTot
  have hfit_props := argvFitsInitialStack_count_and_len hfit
  have h440_24_uninit : ∀ a b c : BitVec 64,
      ptsToU64 (ab 0 + 440#64) .full a ∗ ptsToU64 (ab 0 + 448#64) .full b ∗ ptsToU64 (ab 0 + 456#64) .full c ⊢
        |==> ptsToUninit (ab 0 + 440#64) 24 := fun a b c => by
    simpa only [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv] using
      ptsToU64_3_to_uninit (ab 0 + 440#64) a b c
  have h440_32_uninit : ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗
      ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 8 ⊢ |==> ptsToUninit (ab 0 + 440#64) 32 :=
    Entails.trans (by v5_fast_perm) (bupd_uninit_merge (h440_24_uninit w0 w1 w2) (AtomSep.bupd_intro (ptsToUninit (ab 0 + 464#64) 8)) (by fast_bv) rfl (by decide))
  have h464u : ∀ dw : BitVec 64, ptsToU64 (ab 0 + 464#64) .full dw ∗ ptsToUninit (ab 0 + 472#64) 312 ⊢ |==> ptsToUninit (ab 0 + 464#64) 320 :=
    fun dw => bupd_uninit_merge (bupd_forget_u64 (ab 0 + 464#64) dw) (AtomSep.bupd_intro _) (by fast_bv) rfl (by decide)
  have hStack_0_64 : ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 56 ⊢ |==> ptsToUninit (ab 0) 64 :=
    bupd_uninit_merge (bupd_forget_u64 (ab 0) 0#64) (AtomSep.bupd_intro _) rfl rfl (by decide)
  have hStack_784_1152 : ∀ (nW : BitVec 64),
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full nW ∗ ptsToUninit (ab 0 + 808#64) 344 ⊢
      |==> (ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48) := fun nW => by
    have h784m : ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ ptsToU64 (ab 0 + 800#64) .full nW ⊢
        |==> ptsToUninit (ab 0 + 784#64) 24 := by
      simpa only [show (ab 0 + 784#64) + 8#64 = ab 0 + 792#64 by fast_bv, show (ab 0 + 784#64) + 16#64 = ab 0 + 800#64 by fast_bv] using
        ptsToU64_3_to_uninit (ab 0 + 784#64) 4#64 strPtr nW
    have h368 : ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full nW ∗ ptsToUninit (ab 0 + 808#64) 344 ⊢ |==> ptsToUninit (ab 0 + 784#64) 368 :=
      Entails.trans (by v5_fast_perm) (bupd_uninit_merge h784m (AtomSep.bupd_intro (ptsToUninit (ab 0 + 808#64) 344)) (by fast_bv) rfl (by decide))
    exact Entails.trans h368 (bupd_mono (by
      rw [AtomSep.ptsToUninit_add (addr := ab 0 + 784#64) (m := 320) (n := 48) (by decide), show (ab 0 + 784#64) + 320#64 = ab 0 + 1104#64 by fast_bv]; exact Entails.rfl))
  have hStack_0_440 : ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ⊢
      |==> (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
            ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
            ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 320) := by
    v5_split_uninit (ab 0 + 8#64) into [56, 8, 8, 8, 8, 24, 320]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 56) ∗ _) ?_
    exact Entails.trans (sepConj_mono hStack_0_64 Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono (by v5_fast_perm)))
  have hStack_none : ∀ (nW : BitVec 64),
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToU64 (ab 0 + 440#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 448#64) 24 ∗ ptsToUninit (ab 0 + 472#64) 312 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full nW ∗ ptsToUninit (ab 0 + 808#64) 344 ⊢ |==> ptsToUninit (ab 0) 1152 := fun nW => by
    have h440 : ptsToU64 (ab 0 + 440#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 448#64) 24 ⊢ |==> ptsToUninit (ab 0 + 440#64) 32 :=
      bupd_uninit_merge (bupd_forget_u64 (ab 0 + 440#64) (-1#64)) (AtomSep.bupd_intro (ptsToUninit (ab 0 + 448#64) 24)) (by fast_bv) rfl (by decide)
    have h784 := hStack_784_1152 nW
    have h0 := bupd_forget_u64 (ab 0) 0#64
    refine Entails.trans (by v5_fast_perm : _ ⊢
      (ptsToU64 (ab 0) .full 0#64 ∗ (ptsToU64 (ab 0 + 440#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 448#64) 24) ∗
       (ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
        ptsToU64 (ab 0 + 800#64) .full nW ∗ ptsToUninit (ab 0 + 808#64) 344)) ∗ _) ?_
    refine Entails.trans (sepConj_mono (entails_bupd_sep_pair h0 (entails_bupd_sep_pair h440 h784)) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _)))
    v5_forget_uninit
  have hPostParse_ok : ∀ (peerName : List (BitVec 8)) (peerDev : BitVec 8)
      (x21_lo hi32 x21 x22 x25 x26 w40 w48 w58 : BitVec 64) (pa2 sa2 : Nat),
      parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
      hi32 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x21_lo) = x21 →
      physAvail - 4 * IO_STEP_PHYS ≤ pa2 → slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 →
      CallHeapAt678 m.Block x21 x22 x25 x26 w40 w48 w58 (v.toCallVal peerName peerDev) ∗
      ptsToUninit strPtr 64 ∗ m.Block strPtr 64 ∗ CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
      postParseStackTail ab w40 w48 w58 (ptsToUninit (ab 0 + 80#64) 8) (ptsToUninit (ab 0 + 96#64) 24) (ptsToUninit (ab 0 + 440#64) 24) ∗
      CliHwStorageInv pl ∗ stdinStream origStdin ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
      (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ∗
      m.Heap pa2 sa2 ∗ ptsToUninit cstrBufPtr (16 * pairs.length) ∗ m.Block cstrBufPtr (16 * pairs.length) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 78
        [.int .w64 strPtr, .int .w64 x22, .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (ab 0 + 1152#64),
         .int .w64 x21_lo, .int .w64 cstrBufPtr, .int .w64 x26, .int .w64 4#64, .int .w64 x25, .int .w64 hi32] :=
    fun peerName peerDev x21_lo hi32 x21 x22 x25 x26 w40 w48 w58 pa2 sa2 hAddr hX21 hpa2 hsa2 => by
      have hEff : callEffIn (v.toCallVal peerName peerDev) origStdin = validEffInput v origStdin := by cases v <;> rfl
      have hWin : callWithinStdinCap (v.toCallVal peerName peerDev) origStdin = validWithinStdinCap v origStdin := by cases v <;> rfl
      have hSend : isSendCall (v.toCallVal peerName peerDev) = validIsSend v := by cases v <;> rfl
      have hPanicEq : (cliMainWillPanic re v tree rawCoins? origStdin = true) ↔
          ((rawCoins?.getD []).length ≤ FILE_CAP ∧ callWithinStdinCap (v.toCallVal peerName peerDev) origStdin = true ∧
           ¬ (isSendCall (v.toCallVal peerName peerDev) = true ∧ MAX_SEND_PLAINTEXT < (callEffIn (v.toCallVal peerName peerDev) origStdin).length) ∧
           (re tree.entries (v.toCallVal peerName peerDev) {} (callEffIn (v.toCallVal peerName peerDev) origStdin) (rawCoins?.getD [])).isPanic = true) := by
        unfold cliMainWillPanic; rw [hAddr, hEff, hWin, hSend]
        cases v <;> simp [validIsSend, validEffInput, validWithinStdinCap, Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, and_assoc]
      have hLenPos : 1 ≤ pairs.length := by cases v <;> simp [ValidCliArgv.rawArgs] at hlen_eq <;> omega
      have hLenLt : 16 * pairs.length < 2 ^ 63 := by cases v <;> simp [ValidCliArgv.rawArgs] at hlen_eq <;> omega
      rw [if_congr hPanicEq rfl rfl]
      refine Entails.trans (by v5_fast_perm)
        (main_post_parse_b78 (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := tp) (Q := Q)
          strPtr cstrBufPtr x21_lo hi32 x21 x22 x25 x26 w40 w48 w58
          pairs.length 4 pa2 sa2 (v.toCallVal peerName peerDev) rawCoins? origStdin prevOut prevErr tree emp
          hX21 (by cases v <;> simp [ValidCliArgv.toCallVal, expectedTagIdx]) hLenPos hLenLt hcb_nz (by decide) (by decide) hstr_nz hab hab8
          hCst16 hCoinsPathBnd hCoinsValid hRoBnd
          (nat_valid_2io hPaU hpa2) (nat_valid_2io hSaU hsa2)
          (fun hcl hwc hns => by
            simp only [hEff, hWin, hSend] at hwc hns ⊢
            have hns' : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := by cases v <;> simp [validIsSend, validEffInput] at hns ⊢; exact hns
            obtain ⟨hd, hc⟩ := hRunDom peerName peerDev hAddr hcl hwc hns'
            exact ⟨hd, hc, nat_valid_run hPaU (effInput_cost_le rp v origStdin hwc) hpa2, nat_valid_run hSaU (effInput_cost_le rs v origStdin hwc) hsa2⟩)
          (fun hno pa' sa' hpa' hsa' => by
            dsimp only [Q, cliMainPost, commitIoRes]; rw [hWin] at hno; rw [hAddr]; dsimp only; rw [dite_eq_right hno]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
            exact pure_sepConj_intro_left ⟨by dsimp only [mainValidPhys]; exact nat_valid_over hpa2 hpa', by dsimp only [mainValidSlots]; exact nat_valid_over hsa2 hsa', rfl⟩ (by v5_fast_cancel))
          (fun hcl hwc hSnd hBig pa' sa' cPtr hpa' hsa' => by
            dsimp only [Q, cliMainPost, commitIoRes]; rw [hAddr]; dsimp only
            have hwc' : validWithinStdinCap v origStdin = true := by cases v <;> simp [ValidCliArgv.toCallVal, isSendCall] at hSnd; simp [validWithinStdinCap, hwc]
            rw [dite_eq_left ⟨hcl, hwc'⟩, ite_eq_left ⟨hSend.symm.trans hSnd, hBig⟩]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ cPtr); refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
            exact pure_sepConj_intro_left ⟨by dsimp only [mainValidPhys]; exact nat_valid_over hpa2 hpa', by dsimp only [mainValidSlots]; exact nat_valid_over hsa2 hsa', rfl⟩ (by v5_fast_cancel))
          (fun hcl hwc hns hRes pa' sa' np' tp' hpa' hsa' => by
            simp only [hEff, hWin, hSend] at hwc hns hRes hpa' hsa'
            have hns' : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := by cases v <;> simp [validIsSend, validEffInput] at hns ⊢; exact hns
            dsimp only [Q, cliMainPost, commitIoRes]; rw [hAddr]; dsimp only; rw [dite_eq_left ⟨hcl, hwc⟩, ite_eq_right hns', hRes]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp'); refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
            exact pure_sepConj_intro_left ⟨by dsimp only [mainValidPhys]; exact nat_valid_err (effInput_cost_le rp v origStdin hwc) hpa2 hpa', by dsimp only [mainValidSlots]; exact nat_valid_err (effInput_cost_le rs v origStdin hwc) hsa2 hsa', rfl⟩ (by v5_fast_cancel))
          (fun hcl hwc hns st' out hRes pa' sa' np' tp' hpa' hsa' => by
            simp only [hEff, hWin, hSend] at hwc hns hRes hpa' hsa'
            have hns' : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := by cases v <;> simp [validIsSend, validEffInput] at hns ⊢; exact hns
            dsimp only [Q, cliMainPost, commitIoRes]; rw [hAddr]; dsimp only; rw [dite_eq_left ⟨hcl, hwc⟩, ite_eq_right hns', hRes]
            refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp'); refine Entails.trans ?_ (sepExists_intro _ stdioOpenTok)
            exact pure_sepConj_intro_left ⟨by dsimp only [mainValidPhys]; exact nat_valid_ok (effInput_cost_le rp v origStdin hwc) hpa2 hpa', by dsimp only [mainValidSlots]; exact nat_valid_ok (effInput_cost_le rs v origStdin hwc) hsa2 hsa', rfl⟩ (by v5_fast_cancel))
          habort)
  have hExitNone : ∀ (pa1 sa1 : Nat),
      parseCliAddress uuidTryParse v.addrBytes = none →
      physAvail - 3 * IO_STEP_PHYS ≤ pa1 → slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 →
      ptsTo strPtr .full (sliceDescsBytes pairs) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) ∗
      m.Block strPtr 64 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
      ptsToU64 (ab 0 + 440#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 448#64) 24 ∗ ptsToUninit (ab 0 + 472#64) 312 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pairs.length) ∗ ptsToUninit (ab 0 + 808#64) 344 ∗
      CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
      fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
      (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ∗ m.Heap pa1 sa1 ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 145
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 cstrBufPtr, .int .w64 4#64] :=
    fun pa1 sa1 hNone hpa1 hsa1 => by
      rw [show cliMainWillPanic re v tree rawCoins? origStdin = false by unfold cliMainWillPanic; rw [hNone]]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLenPos : 1 ≤ pairs.length := by cases v <;> simp [ValidCliArgv.rawArgs] at hlen_eq <;> omega
      have hLenLe4 : pairs.length ≤ 4 := by cases v <;> simp [ValidCliArgv.rawArgs] at hlen_eq <;> omega
      have hStrUn : ptsTo strPtr .full (sliceDescsBytes pairs) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) ⊢
          |==> ptsToUninit strPtr 64 :=
        bupd_uninit_merge (bupd_forget_bytes strPtr _ (sliceDescsBytes_length pairs)) (AtomSep.bupd_intro _) rfl (by omega) (by decide)
      have hPrep := entails_bupd_sep_pair hStrUn (mainCstrBufOwn_dealloc m.Block (cstrBufPtr := cstrBufPtr) (pairs := pairs) (by cases pairs with | nil => simp at hLenPos | cons _ _ => rfl))
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((ptsTo strPtr .full (sliceDescsBytes pairs) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length))) ∗
         MainCstrBufOwn m.Block cstrBufPtr pairs) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPrep Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 145) (by decide) ?_))
      v5_unpack
      exact Entails.trans (by v5_fast_perm)
        (main_exit_b145 strPtr cstrBufPtr pairs.length 4 pa1 sa1 hLenPos (by omega) hcb_nz (by omega) (by omega) hstr_nz hab _
          (CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ stderrStream prevErr)
          (hStack_none (BitVec.ofNat 64 pairs.length))
          (by
            dsimp only [Q, cliMainPost]; rw [hNone]
            refine Entails.trans ?_ (AtomSep.bupd_intro _); refine Entails.trans ?_ (sepExists_intro _ pa1); refine Entails.trans ?_ (sepExists_intro _ sa1)
            exact pure_sepConj_intro_left ⟨by dsimp only [mainValidPhys]; exact nat_valid_exit hpa1, by dsimp only [mainValidSlots]; exact nat_valid_exit hsa1, rfl⟩ (by v5_fast_cancel)))
  have hSendRecv78 : ∀ (p0 p1 : BitVec 64 × List (BitVec 8)) (peerName : List (BitVec 8)) (peerDev : BitVec 8)
      (nameCap : Nat) (namePtr devWord x25Tag : BitVec 64) (pa1 sa1 : Nat),
      pairs = [p0, p1] → p0.2.length = 4 →
      parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
      nameCap < 2 ^ 63 → BitVec.truncate 8 devWord = peerDev →
      physAvail - 3 * IO_STEP_PHYS ≤ pa1 → slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 →
      (VecHeapOwn m.Block nameCap namePtr peerName ⊢
        CallHeapAt678 m.Block 2#64 namePtr x25Tag (cstrBufPtr + 16#64) (BitVec.ofNat 64 peerName.length) devWord (BitVec.ofNat 64 nameCap) (v.toCallVal peerName peerDev)) →
      VecHeapOwn m.Block nameCap namePtr peerName ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 56 ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 peerName.length) ∗
      ptsToU64 (ab 0 + 72#64) .full devWord ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 320 ∗
      ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nameCap) ∗ ptsToU64 (ab 0 + 448#64) .full namePtr ∗
      ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 peerName.length) ∗ ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312 ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ ptsToU64 (ab 0 + 800#64) .full 2#64 ∗ ptsToUninit (ab 0 + 808#64) 344 ∗
      ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
      ptsToUninit (strPtr + 32#64) 32 ∗ m.Block strPtr 64 ∗ MainCstrBufOwn m.Block cstrBufPtr [p0, p1] ∗
      CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
      fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ m.Heap pa1 sa1 ∗
      (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 78
        [.int .w64 strPtr, .int .w64 namePtr, .int .w64 2#64, .int .w64 (ab 0 + 1152#64), .int .w64 2#64,
         .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + 16#64), .int .w64 4#64, .int .w64 x25Tag, .int .w64 0#64] :=
    fun p0 p1 peerName peerDev nameCap namePtr devWord x25Tag pa1 sa1 hpEq hp0Len hAddrV _ _ hpa1 hsa1 hCallHeap => by
      subst hpEq
      have hStr2' : (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) =
          ptsTo strPtr .full (sliceDescsBytes [p0, p1]) := by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 p0.2.length by rw [hp0Len], ← sliceDescsBytes_eq_2]
      have hStrU : ptsTo strPtr .full (sliceDescsBytes [p0, p1]) ∗ ptsToUninit (strPtr + 32#64) 32 ⊢ |==> ptsToUninit strPtr 64 :=
        bupd_uninit_merge (bupd_forget_bytes strPtr _ (by simp [sliceDescsBytes_length])) (AtomSep.bupd_intro _) rfl rfl (by decide)
      have hPrep := entails_bupd_sep_pair hStack_0_64 (entails_bupd_sep_pair (hStack_784_1152 2#64)
        (entails_bupd_sep_pair (h440_24_uninit (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 peerName.length))
          (entails_bupd_sep_pair (h464u devWord) (entails_bupd_sep_pair hStrU (mainCstrBufOwn_dealloc m.Block (cstrBufPtr := cstrBufPtr) (pairs := [p0, p1]) rfl)))))
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) ∗ _) ?_
      rw [hStr2']
      refine Entails.trans (by v5_fast_perm : _ ⊢ ((ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 56) ∗
        (ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ ptsToU64 (ab 0 + 800#64) .full 2#64 ∗ ptsToUninit (ab 0 + 808#64) 344) ∗
        (ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nameCap) ∗ ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 peerName.length)) ∗
        (ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312) ∗
        ((ptsTo strPtr .full (sliceDescsBytes [p0, p1]) ∗ ptsToUninit (strPtr + 32#64) 32) ∗ MainCstrBufOwn m.Block cstrBufPtr [p0, p1])) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPrep Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 78) (by decide) ?_))
      v5_unpack
      refine Entails.trans (by v5_fast_perm : _ ⊢ VecHeapOwn m.Block nameCap namePtr peerName ∗ _) (Entails.trans (sepConj_mono hCallHeap Entails.rfl) ?_)
      exact Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm)
        (hPostParse_ok peerName peerDev 2#64 0#64 2#64 namePtr x25Tag (cstrBufPtr + 16#64)
          (BitVec.ofNat 64 peerName.length) devWord (BitVec.ofNat 64 nameCap) pa1 sa1 hAddrV (by decide) (by omega) (by omega))
  -- Split `v` into `.init`, `.send`, `.recv`
  cases v with
  | init addrStr bundleStr =>
    simp only [ValidCliArgv.rawArgs, List.length_cons, List.length_nil] at hlen_eq
    obtain ⟨p0, p1, p2, hp_eq⟩ := pairs_eq_of_len3 hlen_eq; subst hp_eq
    have hp0_bs : p0.2 = [0x69#8, 0x6e#8, 0x69#8, 0x74#8] := by simpa [ValidCliArgv.rawArgs, bytesOfString] using hpair_k 0 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hp1_bs : p1.2 = bytesOfString addrStr := by simpa [ValidCliArgv.rawArgs] using hpair_k 1 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hp2_bs : p2.2 = bytesOfString bundleStr := by simpa [ValidCliArgv.rawArgs] using hpair_k 2 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hAddrLenLe : p1.2.length ≤ 16384 := by rw [hp1_bs]; exact hfit_props.2 addrStr (by simp [ValidCliArgv.rawArgs])
    have hBunLenLe : p2.2.length ≤ 16384 := by rw [hp2_bs]; exact hfit_props.2 bundleStr (by simp [ValidCliArgv.rawArgs])
    have hAddrAllocLe : cliAddressAllocLen p1.2 ≤ FILE_CAP := Nat.le_trans (cliAddressAllocLen_le p1.2) (by dsimp [FILE_CAP]; omega)
    have hAddrPa : optAllocPhysCost (cliAddressAllocLen p1.2) ≤ pa := nat_valid_step2 hPaU hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hAddrSa : optAllocSlotsCost (cliAddressAllocLen p1.2) ≤ sa := nat_valid_step2 hSaU hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    have hs0 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1, p2]) (k := 0) (by simp) hargv8_bnd
    have hs1 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1, p2]) (k := 1) (by simp) hargv8_bnd
    have hs2 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1, p2]) (k := 2) (by simp) hargv8_bnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs0 hs1 hs2
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (Entails.of_eq (pers_dup _)))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono (sepConj_mono hs0 hs1) hs2)) ?_
    v5_unpack; rename_i hp0s hp1s hp2s; rcases hp1s with ⟨_, _, hp1_bnd⟩; rcases hp2s with ⟨_, _, hp2_bnd⟩
    have hStr3' : (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗
        ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
        ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length)) =
        ptsTo strPtr .full (sliceDescsBytes [p0, p1, p2]) := by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 p0.2.length by rw [hp0_bs]; rfl, ← sliceDescsBytes_eq_3]
    rw [sliceDescsBytes_eq_3, hp0_bs, show ptsTo p0.1 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] = AtomSep.ptsToU32 p0.1 .discarded 0x74696e69#32 from rfl]
    dsimp only [mainBlk]; iterate 5 (prog_enter; prog_steps_block)
    rw [show AtomSep.ptsToU32 p0.1 .discarded 0x74696e69#32 = ptsTo p0.1 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] from rfl]
    v5_split_uninit (ab 0 + 464#64) into [8, 312]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono h440_32_uninit Entails.rfl) (mainOps_call_bupd ?_)
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (mainCall_address (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 440#64) p1.1 .discarded p1.2 pa sa)
      (xs := [ab 0 + 440#64, p1.1, BitVec.ofNat 64 p1.2.length]) (F := _) rfl rfl
      (by dsimp only [gprPre, cliAddressSpec, regsOfGpr]
          exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, ab_bnd hab 440 32 (by decide), by omega, hAddrPa, hAddrSa⟩ Entails.rfl) Entails.rfl)) ?_
    dsimp only [gprPost0, cliAddressSpec, regsOfGpr]
    set pa1 := pa - optAllocPhysCost (cliAddressAllocLen p1.2); set sa1 := sa - optAllocSlotsCost (cliAddressAllocLen p1.2)
    have hpa1_ge : physAvail - 3 * IO_STEP_PHYS ≤ pa1 := nat_sub_step (k := 2) hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hsa1_ge : slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 := nat_sub_step (k := 2) hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    cases hAddr : parseCliAddress uuidTryParse p1.2 with
    | none =>
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliOptAddressOwn m.Block (ab 0 + 440#64) .full none ∗ _) ?_
      dsimp only [CliOptAddressOwn]; v5_unpack; rename_i tail24 ht24; rcases ht24 with ⟨_, htail24⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show vecNoneNicheWord = (-1#64 : BitVec 64) from rfl]
      prog_steps_block
      have hAddrV : parseCliAddress uuidTryParse (ValidCliArgv.init addrStr bundleStr).addrBytes = none := by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗ ptsTo p2.1 .discarded p2.2 ∗ mainRoBundle pl) ∗
        ptsTo (ab 0 + 448#64) .full tail24 ∗ (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗
        ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
        ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_; rw [hStr3']
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 448#64) tail24 htail24) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 145) (by decide) ?_))
      exact Entails.trans (by v5_fast_perm) (hExitNone pa1 sa1 hAddrV hpa1_ge hsa1_ge)
    | some addrVal =>
      rcases addrVal with ⟨peerName, peerDev⟩; dsimp only [CliOptAddressOwn]
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliAddressOwn m.Block (ab 0 + 440#64) .full peerName peerDev ∗ _) ?_
      refine Entails.trans (sepConj_mono (cliAddressOwn_to_words m.Block (ab 0 + 440#64) peerName peerDev) Entails.rfl) ?_
      v5_unpack; rename_i nameCap namePtr devWord haddrP; rcases haddrP with ⟨_, hnc63, hdevTr⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv,
          show (ab 0 + 440#64) + 24#64 = ab 0 + 464#64 by fast_bv]
      prog_steps_block; rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hnc63)]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      have hAddrV : parseCliAddress uuidTryParse (ValidCliArgv.init addrStr bundleStr).addrBytes = some (peerName, peerDev) := by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr
      have h440_sp : ptsToU64 (ab 0 + 440#64) .full 0#64 = (AtomSep.ptsToU32 (ab 0 + 440#64) .full 0#32 ∗ ptsTo (ab 0 + 444#64) .full [0#8, 0#8, 0#8, 0#8]) := by
        unfold ptsToU64 AtomSep.ptsToU32
        rw [show leBytes64 (0#64 : BitVec 64) = leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] by decide, ptsTo_append (by decide),
            show (leBytes32 0#32).length = 4 from rfl, show (ab 0 + 440#64) + BitVec.ofNat 64 4 = ab 0 + 444#64 by fast_bv]
      have hFinishInit : ∀ (bundleCap : Nat) (bundlePtr : BitVec 64) (pa2 sa2 : Nat),
          bundleCap < 2 ^ 63 → physAvail - 4 * IO_STEP_PHYS ≤ pa2 → slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 →
          VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr p2.2 ∗
          ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bundleCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bundlePtr ∗ ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312 ∗
          ptsToU64 (ab 0 + 64#64) .full devWord ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 bundleCap) ∗
          ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToU64 (ab 0 + 88#64) .full namePtr ∗
          ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 24 ∗ ptsToUninit (ab 0 + 120#64) 320 ∗
          ptsToUninit (ab 0 + 784#64) 320 ∗ ptsToUninit (ab 0 + 1104#64) 48 ∗
          ptsTo strPtr .full (sliceDescsBytes [p0, p1, p2]) ∗ ptsToUninit (strPtr + 48#64) 16 ∗ m.Block strPtr 64 ∗
          MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2] ∗ CoinsGlobalsOwn pl 1#64 0 ∗ mainRoBundle pl ∗
          stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
          m.Heap pa2 sa2 ∗ (if cliMainWillPanic re (.init addrStr bundleStr) tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ⊢
          mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab tp Q 35
            [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 peerName.length), .int .w64 3#64, .int .w64 (ab 0 + 1152#64),
             .int .w64 bundlePtr, .int .w64 cstrBufPtr, .int .w64 (BitVec.ofNat 64 p2.2.length), .int .w64 4#64, .int .w64 (BitVec.ofNat 64 nameCap)] :=
        fun bundleCap bundlePtr pa2 sa2 hbc63 hpa2 hsa2 => by
          dsimp only [mainBlk]; prog_enter; prog_steps_block
          have hStrU : ptsTo strPtr .full (sliceDescsBytes [p0, p1, p2]) ∗ ptsToUninit (strPtr + 48#64) 16 ⊢ |==> ptsToUninit strPtr 64 :=
            bupd_uninit_merge (bupd_forget_bytes strPtr _ (by simp [sliceDescsBytes_length])) (AtomSep.bupd_intro _) rfl rfl (by decide)
          have hPrep := entails_bupd_sep_pair (h440_24_uninit 0#64 (BitVec.ofNat 64 bundleCap) bundlePtr)
            (entails_bupd_sep_pair (h464u devWord) (entails_bupd_sep_pair hStrU (mainCstrBufOwn_dealloc m.Block (cstrBufPtr := cstrBufPtr) (pairs := [p0, p1, p2]) rfl)))
          refine Entails.trans (by v5_fast_perm : _ ⊢
            ((ptsToU64 (ab 0 + 440#64) .full 0#64 ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bundleCap) ∗ ptsToU64 (ab 0 + 456#64) .full bundlePtr) ∗
             (ptsToU64 (ab 0 + 464#64) .full devWord ∗ ptsToUninit (ab 0 + 472#64) 312) ∗
             ((ptsTo strPtr .full (sliceDescsBytes [p0, p1, p2]) ∗ ptsToUninit (strPtr + 48#64) 16) ∗ MainCstrBufOwn m.Block cstrBufPtr [p0, p1, p2])) ∗ _) ?_
          refine Entails.trans (sepConj_mono hPrep Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 78) (by decide) ?_))
          v5_unpack
          have hCallHeap : VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr p2.2 ⊢
              CallHeapAt678 m.Block bundlePtr (BitVec.ofNat 64 peerName.length) (BitVec.ofNat 64 nameCap) (BitVec.ofNat 64 p2.2.length)
                devWord (BitVec.ofNat 64 bundleCap) namePtr ((ValidCliArgv.init addrStr bundleStr).toCallVal peerName peerDev) := by
            rw [ValidCliArgv.toCallVal, ← hp2_bs]; unfold CallHeapAt678
            refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ bundleCap)
            refine Entails.trans ?_ (sepExists_intro _ namePtr); refine Entails.trans ?_ (sepExists_intro _ bundlePtr)
            exact pure_sepConj_intro_left ⟨hdevTr, hnc63, hbc63, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl
          refine Entails.trans (by v5_fast_perm : _ ⊢ (VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr p2.2) ∗ _) ?_
          refine Entails.trans (sepConj_mono hCallHeap Entails.rfl) ?_
          exact Entails.trans (by dsimp only [postParseStackTail]; v5_fast_perm)
            (hPostParse_ok peerName peerDev bundlePtr (bundlePtr &&& 0xffffffff00000000#64) bundlePtr
              (BitVec.ofNat 64 peerName.length) (BitVec.ofNat 64 nameCap) (BitVec.ofNat 64 p2.2.length)
              devWord (BitVec.ofNat 64 bundleCap) namePtr pa2 sa2 hAddrV (bv64_hi32_or_lo32 bundlePtr) hpa2 hsa2)
      have hPrepAlloc := entails_bupd_sep_pair (h440_24_uninit (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 peerName.length))
        (entails_bupd_sep_pair hStack_0_440 (hStack_784_1152 3#64))
      refine Entails.trans (by v5_fast_perm : _ ⊢
        ((ptsToU64 (ab 0 + 440#64) .full (BitVec.ofNat 64 nameCap) ∗ ptsToU64 (ab 0 + 448#64) .full namePtr ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 peerName.length)) ∗
         (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 432) ∗
         (ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ ptsToU64 (ab 0 + 800#64) .full 3#64 ∗ ptsToUninit (ab 0 + 808#64) 344)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPrepAlloc Entails.rfl) (mainOps_call_bupd ?_)
      by_cases hBun0 : p2.2.length = 0
      · refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
          (mainCall_tryAllocZero (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 440#64) 1 1)
          (xs := [ab 0 + 440#64, BitVec.ofNat 64 p2.2.length, 1#64, 1#64]) (F := _) rfl rfl
          (by dsimp only [gprPre, cliTryAllocateInZeroSpec, regsOfGpr]
              exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, by rw [hBun0], rfl, rfl, ab_bnd hab 440 24 (by decide), by decide, Or.inl rfl⟩ Entails.rfl) Entails.rfl)) ?_
        dsimp only [gprPost0, cliTryAllocateInZeroSpec, regsOfGpr]
        rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv, h440_sp]
        prog_steps_block; rw [← h440_sp]; prog_enter; prog_steps_block
        rw [show (BitVec.ofNat 64 p2.2.length == 0#64) = true by rw [hBun0]; decide]; simp only [↓reduceIte]
        have hBunVec : emp ⊢ VecHeapOwn m.Block 0 1#64 p2.2 := by unfold VecHeapOwn; simp only [↓reduceIte, AtomSep.sepConj_emp]; exact AtomSep.pure_intro ⟨by omega, by decide, by decide, by decide⟩
        refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8] ∗ ptsTo p2.1 .discarded p2.2) ∗ emp ∗
          (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
           ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length)) ∗ _) ?_
        refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_mono hBunVec Entails.rfl) ?_); rw [hStr3']
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        exact Entails.trans (by v5_fast_perm) (hFinishInit 0 1#64 pa1 sa1 (by decide) (by omega) (by omega))
      · have hBunPa : mallocPhysCost (1 * p2.2.length) ≤ pa1 := by rw [Nat.one_mul]; exact nat_valid_step3 hPaU hpa1_ge (mallocPhysCost_le_io_step (req := p2.2.length) (by dsimp [FILE_CAP]; omega))
        have hBunSa : mallocSlotsCost (1 * p2.2.length) ≤ sa1 := by rw [Nat.one_mul]; exact nat_valid_step3 hSaU hsa1_ge (mallocSlotsCost_le_io_step (req := p2.2.length))
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
          (mainCall_tryAllocFresh (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 440#64) p2.2.length 1 1 pa1 sa1)
          (xs := [ab 0 + 440#64, BitVec.ofNat 64 p2.2.length, 1#64, 1#64]) (F := _) rfl rfl
          (by dsimp only [gprPre, cliTryAllocateInFreshSpec, regsOfGpr]
              exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
                ⟨rfl, rfl, rfl, rfl, ab_bnd hab 440 24 (by decide), by omega, by decide, Or.inl rfl, by omega, by omega,
                 Nat.le_trans (by dsimp [FILE_CAP]; omega : 1 * p2.2.length ≤ FILE_CAP) file_cap_le_max_malloc_req, hBunPa, hBunSa⟩ Entails.rfl) Entails.rfl)) ?_
        dsimp only [gprPost0, cliTryAllocateInFreshSpec, regsOfGpr]; simp only [Nat.one_mul]
        v5_unpack; rename_i bundlePtr hbp; rcases hbp with ⟨hb_nz, _, _, hb_bnd⟩
        rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv, h440_sp]
        prog_steps_block; rw [← h440_sp]; prog_enter; prog_steps_block
        rw [ofNat_beq_zero_false (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps_block
        have hlenP2 : (BitVec.ofNat 64 p2.2.length).toNat = p2.2.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
          (mainCall_memcpy (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) .discarded p2.2)
          (xs := [bundlePtr, p2.1, BitVec.ofNat 64 p2.2.length]) (F := _) rfl rfl
          (Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨hlenP2, rfl, hb_bnd, by omega⟩ Entails.rfl) Entails.rfl)) ?_
        intro _rv; dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]; v5_unpack; rename_i _hrv
        have hBunVec : ptsTo bundlePtr .full p2.2 ∗ m.Block bundlePtr p2.2.length ⊢ VecHeapOwn m.Block p2.2.length bundlePtr p2.2 := by
          unfold VecHeapOwn; simp only [hBun0, ↓reduceIte, Nat.sub_self, AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]
          exact pure_sepConj_intro_left ⟨Nat.le_refl _, by omega, hb_nz, hb_bnd⟩ Entails.rfl
        refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p2.1 .discarded p2.2 ∗ ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x69#8, 0x6e#8, 0x69#8, 0x74#8]) ∗
          (ptsTo bundlePtr .full p2.2 ∗ m.Block bundlePtr p2.2.length) ∗
          (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length) ∗
           ptsToU64 (strPtr + 32#64) .full p2.1 ∗ ptsToU64 (strPtr + 40#64) .full (BitVec.ofNat 64 p2.2.length)) ∗ _) ?_
        refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_mono hBunVec Entails.rfl) ?_); rw [hStr3']
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
        have hpa2 : physAvail - 4 * IO_STEP_PHYS ≤ pa1 - mallocPhysCost p2.2.length := nat_sub_step (k := 3) hpa1_ge (mallocPhysCost_le_io_step (req := p2.2.length) (by dsimp [FILE_CAP]; omega))
        have hsa2 : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa1 - mallocSlotsCost p2.2.length := nat_sub_step (k := 3) hsa1_ge (mallocSlotsCost_le_io_step (req := p2.2.length))
        exact Entails.trans (by v5_fast_perm) (hFinishInit p2.2.length bundlePtr (pa1 - mallocPhysCost p2.2.length) (sa1 - mallocSlotsCost p2.2.length) (by omega) hpa2 hsa2)
  | send addrStr =>
    simp only [ValidCliArgv.rawArgs, List.length_cons, List.length_nil] at hlen_eq
    obtain ⟨p0, p1, hp_eq⟩ := pairs_eq_of_len2 hlen_eq; subst hp_eq
    have hp0_bs : p0.2 = [0x73#8, 0x65#8, 0x6e#8, 0x64#8] := by simpa [ValidCliArgv.rawArgs, bytesOfString] using hpair_k 0 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hp1_bs : p1.2 = bytesOfString addrStr := by simpa [ValidCliArgv.rawArgs] using hpair_k 1 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hAddrLenLe : p1.2.length ≤ 16384 := by rw [hp1_bs]; exact hfit_props.2 addrStr (by simp [ValidCliArgv.rawArgs])
    have hAddrAllocLe : cliAddressAllocLen p1.2 ≤ FILE_CAP := Nat.le_trans (cliAddressAllocLen_le p1.2) (by dsimp [FILE_CAP]; omega)
    have hAddrPa : optAllocPhysCost (cliAddressAllocLen p1.2) ≤ pa := nat_valid_step2 hPaU hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hAddrSa : optAllocSlotsCost (cliAddressAllocLen p1.2) ≤ sa := nat_valid_step2 hSaU hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    have hs0 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1]) (k := 0) (by simp) hargv8_bnd
    have hs1 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1]) (k := 1) (by simp) hargv8_bnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs0 hs1
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) (Entails.trans (sepConj_mono_left _ (sepConj_mono hs0 hs1)) ?_)
    v5_unpack; rename_i _ hp1s; rcases hp1s with ⟨_, _, hp1_bnd⟩
    have hStr2' : (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) =
        ptsTo strPtr .full (sliceDescsBytes [p0, p1]) := by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 p0.2.length by rw [hp0_bs]; rfl, ← sliceDescsBytes_eq_2]
    rw [sliceDescsBytes_eq_2, hp0_bs, show ptsTo p0.1 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] = AtomSep.ptsToU32 p0.1 .discarded 0x646e6573#32 from rfl]
    dsimp only [mainBlk]; iterate 4 (prog_enter; prog_steps_block)
    rw [show AtomSep.ptsToU32 p0.1 .discarded 0x646e6573#32 = ptsTo p0.1 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] from rfl]
    v5_split_uninit (ab 0 + 464#64) into [8, 312]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono h440_32_uninit Entails.rfl) (mainOps_call_bupd ?_)
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (mainCall_address (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 440#64) p1.1 .discarded p1.2 pa sa)
      (xs := [ab 0 + 440#64, p1.1, BitVec.ofNat 64 p1.2.length]) (F := _) rfl rfl
      (by dsimp only [gprPre, cliAddressSpec, regsOfGpr]
          exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, ab_bnd hab 440 32 (by decide), by omega, hAddrPa, hAddrSa⟩ Entails.rfl) Entails.rfl)) ?_
    dsimp only [gprPost0, cliAddressSpec, regsOfGpr]
    set pa1 := pa - optAllocPhysCost (cliAddressAllocLen p1.2); set sa1 := sa - optAllocSlotsCost (cliAddressAllocLen p1.2)
    have hpa1_ge : physAvail - 3 * IO_STEP_PHYS ≤ pa1 := nat_sub_step (k := 2) hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hsa1_ge : slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 := nat_sub_step (k := 2) hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    cases hAddr : parseCliAddress uuidTryParse p1.2 with
    | none =>
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliOptAddressOwn m.Block (ab 0 + 440#64) .full none ∗ _) ?_
      dsimp only [CliOptAddressOwn]; v5_unpack; rename_i tail24 ht24; rcases ht24 with ⟨_, htail24⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show vecNoneNicheWord = (-1#64 : BitVec 64) from rfl]; prog_steps_block
      have hAddrV : parseCliAddress uuidTryParse (ValidCliArgv.send addrStr).addrBytes = none := by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8] ∗ mainRoBundle pl) ∗
        ptsTo (ab 0 + 448#64) .full tail24 ∗ (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_; rw [hStr2']
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 448#64) tail24 htail24) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 145) (by decide) ?_))
      exact Entails.trans (by v5_fast_perm) (hExitNone pa1 sa1 hAddrV hpa1_ge hsa1_ge)
    | some addrVal =>
      rcases addrVal with ⟨peerName, peerDev⟩; dsimp only [CliOptAddressOwn]
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliAddressOwn m.Block (ab 0 + 440#64) .full peerName peerDev ∗ _) ?_
      refine Entails.trans (sepConj_mono (cliAddressOwn_to_words m.Block (ab 0 + 440#64) peerName peerDev) Entails.rfl) ?_
      v5_unpack; rename_i nameCap namePtr devWord haddrP; rcases haddrP with ⟨_, hnc63, hdevTr⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv, show (ab 0 + 440#64) + 24#64 = ab 0 + 464#64 by fast_bv]
      prog_steps_block; rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hnc63)]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_split_uninit (ab 0 + 8#64) into [56, 8, 8, 8, 8, 24, 320]; prog_enter; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x73#8, 0x65#8, 0x6e#8, 0x64#8]) ∗ _) (Entails.trans (sepConj_elim_right _ _) ?_)
      exact Entails.trans (by v5_fast_perm) (hSendRecv78 p0 p1 peerName peerDev nameCap namePtr devWord 0x8000000000000002#64 pa1 sa1 rfl (by simp [hp0_bs])
        (by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr) hnc63 hdevTr hpa1_ge hsa1_ge (by
          unfold ValidCliArgv.toCallVal CallHeapAt678; refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ namePtr)
          exact pure_sepConj_intro_left ⟨hdevTr, hnc63, rfl, rfl, rfl, rfl⟩ Entails.rfl))
  | recv addrStr =>
    simp only [ValidCliArgv.rawArgs, List.length_cons, List.length_nil] at hlen_eq
    obtain ⟨p0, p1, hp_eq⟩ := pairs_eq_of_len2 hlen_eq; subst hp_eq
    have hp0_bs : p0.2 = [0x72#8, 0x65#8, 0x63#8, 0x76#8] := by simpa [ValidCliArgv.rawArgs, bytesOfString] using hpair_k 0 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hp1_bs : p1.2 = bytesOfString addrStr := by simpa [ValidCliArgv.rawArgs] using hpair_k 1 (by simp) (by simp [ValidCliArgv.rawArgs])
    have hAddrLenLe : p1.2.length ≤ 16384 := by rw [hp1_bs]; exact hfit_props.2 addrStr (by simp [ValidCliArgv.rawArgs])
    have hAddrAllocLe : cliAddressAllocLen p1.2 ≤ FILE_CAP := Nat.le_trans (cliAddressAllocLen_le p1.2) (by dsimp [FILE_CAP]; omega)
    have hAddrPa : optAllocPhysCost (cliAddressAllocLen p1.2) ≤ pa := nat_valid_step2 hPaU hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hAddrSa : optAllocSlotsCost (cliAddressAllocLen p1.2) ≤ sa := nat_valid_step2 hSaU hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    have hs0 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1]) (k := 0) (by simp) hargv8_bnd
    have hs1 := cliArgvCstrsOwn_slice_ptsTo (pairs := [p0, p1]) (k := 1) (by simp) hargv8_bnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hs0 hs1
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) (Entails.trans (sepConj_mono_left _ (sepConj_mono hs0 hs1)) ?_)
    v5_unpack; rename_i _ hp1s; rcases hp1s with ⟨_, _, hp1_bnd⟩
    have hStr2' : (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) =
        ptsTo strPtr .full (sliceDescsBytes [p0, p1]) := by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 p0.2.length by rw [hp0_bs]; rfl, ← sliceDescsBytes_eq_2]
    rw [sliceDescsBytes_eq_2, hp0_bs, show ptsTo p0.1 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] = AtomSep.ptsToU32 p0.1 .discarded 0x76636572#32 from rfl]
    dsimp only [mainBlk]; iterate 5 (prog_enter; prog_steps_block)
    rw [show AtomSep.ptsToU32 p0.1 .discarded 0x76636572#32 = ptsTo p0.1 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] from rfl]
    v5_split_uninit (ab 0 + 464#64) into [8, 312]
    refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsToU64 (ab 0 + 440#64) .full w0 ∗ ptsToU64 (ab 0 + 448#64) .full w1 ∗ ptsToU64 (ab 0 + 456#64) .full w2 ∗ ptsToUninit (ab 0 + 464#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono h440_32_uninit Entails.rfl) (mainOps_call_bupd ?_)
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
      (mainCall_address (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab 0 + 440#64) p1.1 .discarded p1.2 pa sa)
      (xs := [ab 0 + 440#64, p1.1, BitVec.ofNat 64 p1.2.length]) (F := _) rfl rfl
      (by dsimp only [gprPre, cliAddressSpec, regsOfGpr]
          exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, ab_bnd hab 440 32 (by decide), by omega, hAddrPa, hAddrSa⟩ Entails.rfl) Entails.rfl)) ?_
    dsimp only [gprPost0, cliAddressSpec, regsOfGpr]
    set pa1 := pa - optAllocPhysCost (cliAddressAllocLen p1.2); set sa1 := sa - optAllocSlotsCost (cliAddressAllocLen p1.2)
    have hpa1_ge : physAvail - 3 * IO_STEP_PHYS ≤ pa1 := nat_sub_step (k := 2) hPaCur (optAllocPhysCost_le_io_step hAddrAllocLe)
    have hsa1_ge : slotsAvail - 3 * IO_STEP_SLOTS ≤ sa1 := nat_sub_step (k := 2) hSaCur (optAllocSlotsCost_le_io_step (cliAddressAllocLen p1.2))
    cases hAddr : parseCliAddress uuidTryParse p1.2 with
    | none =>
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliOptAddressOwn m.Block (ab 0 + 440#64) .full none ∗ _) ?_
      dsimp only [CliOptAddressOwn]; v5_unpack; rename_i tail24 ht24; rcases ht24 with ⟨_, htail24⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show vecNoneNicheWord = (-1#64 : BitVec 64) from rfl]; prog_steps_block
      have hAddrV : parseCliAddress uuidTryParse (ValidCliArgv.recv addrStr).addrBytes = none := by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8] ∗ mainRoBundle pl) ∗
        ptsTo (ab 0 + 448#64) .full tail24 ∗ (ptsToU64 strPtr .full p0.1 ∗ ptsToU64 (strPtr + 8#64) .full 4#64 ∗ ptsToU64 (strPtr + 16#64) .full p1.1 ∗ ptsToU64 (strPtr + 24#64) .full (BitVec.ofNat 64 p1.2.length)) ∗ _) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_; rw [hStr2']
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 448#64) tail24 htail24) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (mainBlk_bupd_elim (blkId := 145) (by decide) ?_))
      exact Entails.trans (by v5_fast_perm) (hExitNone pa1 sa1 hAddrV hpa1_ge hsa1_ge)
    | some addrVal =>
      rcases addrVal with ⟨peerName, peerDev⟩; dsimp only [CliOptAddressOwn]
      refine Entails.trans (by v5_fast_perm : _ ⊢ CliAddressOwn m.Block (ab 0 + 440#64) .full peerName peerDev ∗ _) ?_
      refine Entails.trans (sepConj_mono (cliAddressOwn_to_words m.Block (ab 0 + 440#64) peerName peerDev) Entails.rfl) ?_
      v5_unpack; rename_i nameCap namePtr devWord haddrP; rcases haddrP with ⟨_, hnc63, hdevTr⟩
      rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv, show (ab 0 + 440#64) + 24#64 = ab 0 + 464#64 by fast_bv]
      prog_steps_block; rw [beq_eq_false_iff_ne.mpr (ofNat_add_one_ne_zero hnc63)]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_split_uninit (ab 0 + 8#64) into [56, 8, 8, 8, 8, 24, 320]; prog_enter; prog_steps_block; dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as64]
      refine Entails.trans (by v5_fast_perm : _ ⊢ (ptsTo p1.1 .discarded p1.2 ∗ ptsTo p0.1 .discarded [0x72#8, 0x65#8, 0x63#8, 0x76#8]) ∗ _) (Entails.trans (sepConj_elim_right _ _) ?_)
      exact Entails.trans (by v5_fast_perm) (hSendRecv78 p0 p1 peerName peerDev nameCap namePtr devWord 0x8000000000000003#64 pa1 sa1 rfl (by simp [hp0_bs])
        (by simpa [ValidCliArgv.addrBytes, ValidCliArgv.addrStr, ← hp1_bs] using hAddr) hnc63 hdevTr hpa1_ge hsa1_ge (by
          unfold ValidCliArgv.toCallVal CallHeapAt678; refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ namePtr)
          exact pure_sepConj_intro_left ⟨hdevTr, hnc63, rfl, rfl, rfl, rfl⟩ Entails.rfl))

end MainWaves

/-- ProofLib V5 whole-function correctness theorem for `mainAtom` on well-shaped
`init`/`send`/`recv` command lines (`v : ValidCliArgv`), aligned to `v0.92.0` `FsTree`. -/
theorem cli_exec_main_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv abortRunEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortRunEnv)
    (argv0Ptr : BitVec 64)
    (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    AbiCallOk onExit (pl.atomAddr mainAtom.id) ctx
      (cliMainSpec m rd re rp rs rstk abortEnv argv0Ptr v pairs tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail)
      .sysv := by
  have hMainCore : ctx ⊢ CliMainCoreLoadedCtx pl := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hCst := rodata_cst16_all hMainCore
  have hData : ctx ⊢ CliMainDataCtx pl := Entails.trans hMainCore (by unfold CliMainCoreLoadedCtx; v5_fast_cancel)
  have hD1 : ctx ⊢ CliMainDataCtxPart1 pl := Entails.trans hData (by unfold CliMainDataCtx; v5_fast_cancel)
  have hD2 : ctx ⊢ CliMainDataCtxPart2 pl := Entails.trans hData (by unfold CliMainDataCtx; v5_fast_cancel)
  have hRo97 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes (Entails.trans hD2 (by unfold CliMainDataCtxPart2; v5_fast_cancel))
  have hRo51 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_51Atom identitiesDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRo46 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_46Atom signedPreKeysDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRo48 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_48Atom oneTimeKyberDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRo49 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_49Atom lastResortKyberDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRo47 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_47Atom oneTimePreKeysDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRoC8 := rodata_extract cst8Atom sessionsDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hRo53 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_53Atom pubDirBytes (Entails.trans hD1 (by unfold CliMainDataCtxPart1; v5_fast_cancel))
  have hCtxPack : ctx ⊢ ⌜Cst16Pure pl ∧ (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64 ∧ dirRoBnd pl⌝ ∗ mainRoBundle pl :=
    ctx_dup (ctx_pure_and hCst.1 (ctx_pure_and hRo97.1 (ctx_pure_and hRo51.1 (ctx_pure_and hRo46.1 (ctx_pure_and hRo48.1 (ctx_pure_and hRo49.1 (ctx_pure_and hRo47.1 (ctx_pure_and hRoC8.1 hRo53.1))))))))
      (ctx_dup hCst.2 (ctx_dup hRo97.2 (ctx_dup hRo51.2 (ctx_dup hRo46.2 (ctx_dup hRo48.2 (ctx_dup hRo49.2 (ctx_dup hRo47.2 (ctx_dup hRoC8.2 hRo53.2))))))))
  have haddr_eq : (mainExt m rd re rp rs rstk abortRunEnv).symAddr MAIN_ENTRY_SYM = pl.atomAddr mainAtom.id := rfl
  rw [← haddr_eq]
  refine abiCallOk_of_wpProgCall_gpr (P := mainProg) (ext := mainExt m rd re rp rs rstk abortRunEnv)
    (stackOf := mainStackOf m rstk) (sym := MAIN_ENTRY_SYM) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    (abiSpec := cliMainSpec m rd re rp rs rstk abortEnv argv0Ptr v pairs tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail)
    (mainLinked deps) rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ x1 = argv0Ptr ∧ pairs.length = v.rawArgs.length ∧
          (∀ k (hk : k < pairs.length) (hk' : k < v.rawArgs.length), pairs[k].2 = bytesOfString v.rawArgs[k]) ∧
          (∀ a ∈ v.rawArgs, PrintableAsciiArg a) ∧ ArgvFitsInitialStack v.rawArgs ∧
          (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧ CoinsTreeValid tree rawCoins? ∧
          mainValidPhys rp origStdin.length ≤ physAvail ∧ mainValidSlots rs origStdin.length ≤ slotsAvail ∧
          (∀ peerName peerDev, parseCliAddress uuidTryParse v.addrBytes = some (peerName, peerDev) →
            (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true →
            ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
            rd tree (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD []) ∧
            (∀ st' out, re tree.entries (v.toCallVal peerName peerDev) {} (validEffInput v origStdin) (rawCoins?.getD []) = .ok (st', out) → CommitStoresValid tree st'))⌝ ∗
        CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗
        fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ m.Heap physAvail slotsAvail ∗
        (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr)
      | _ => ⌜False⌝)
    (fun _ rets => match rets with
      | [r0] => cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail { (default : MachineRegs) with x0 := r0 }
      | _ => ⌜False⌝)
    (fun _ => by dsimp only [cliMainSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [cliMainSpec, cliMainPost, aapcs64GprVals]
      cases parseCliAddress uuidTryParse v.addrBytes with
      | none => exact Entails.rfl
      | some a =>
        by_cases hc : (rawCoins?.getD []).length ≤ FILE_CAP ∧ validWithinStdinCap v origStdin = true
        · simp only [hc]
          by_cases hb : validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length
          · simp only [hb]; exact Entails.rfl
          · simp only [hb, ↓reduceIte]; cases re tree.entries (v.toCallVal a.1 a.2) {} (validEffInput v origStdin) (rawCoins?.getD []) <;> exact Entails.rfl
        · simp only [hc]; exact Entails.rfl) ?_
  intro xs hlen; rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen; dsimp only
  refine Entails.trans (sepConj_mono hCtxPack Entails.rfl) ?_
  v5_unpack; rename_i hctxp hprep
  rcases hctxp with ⟨hCst16, hCoinsPathBnd, hRoBnd⟩
  rcases hprep with ⟨hx0, hx1, hlen_eq, hpair_k, hargs_ascii, hfit, hargv8_bnd, hCoinsValid, hPaTot, hSaTot, hRunDom⟩
  subst x0 x1
  have hn_23 : pairs.length = 2 ∨ pairs.length = 3 := by cases v <;> simp [ValidCliArgv.rawArgs] at hlen_eq <;> omega
  have hutf8_all : ∀ k (hk : k < pairs.length), utf8Validate pairs[k].2 = none := fun k hk => by
    rw [hpair_k k hk (by omega)]; exact (printableAsciiArg_bytesOfString (hargs_ascii v.rawArgs[k] (List.getElem_mem (by omega)))).2.2.2.2
  have hlen63_all : ∀ k (hk : k < pairs.length), pairs[k].2.length < 2 ^ 63 := fun k hk => by
    rw [hpair_k k hk (by omega)]
    have hle := (argvFitsInitialStack_count_and_len hfit).2 v.rawArgs[k] (List.getElem_mem (by omega))
    omega
  prog_inline; intro ab hab_pred
  have hab_al : (ab 0).toNat % 16 = 0 := by
    rcases hab_pred with ⟨sp0, hsp0_al, hab_eq⟩; rw [hab_eq]
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 cliMain_hints.frameSize cliMain_hints.chunks 0 = sp0 + BitVec.ofNat 64 (2 ^ 64 - 1248) := rfl
    rw [h0, BitVec.toNat_add, BitVec.toNat_ofNat]; have := sp0.isLt; omega
  have hab8 : (ab 0).toNat % 8 = 0 := by omega
  have hma_unfold : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliMain_l2.allocas ab =
      (⌜(ab 0).toNat + 1152 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1152 ∗ emp) := by
    rw [show cliMain_l2.allocas = [{ size := 1152, align := 16 }] by decide, ProofLib.Core.V5.midAllocaRes_singleton]; rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hma_unfold)) ?_
  v5_unpack; rename_i hab
  let mainQ : List Val → SepProp := fun rets => match rets with
    | [.int .w64 r0] => cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail { (default : MachineRegs) with x0 := r0 }
    | _ => ⌜False⌝
  have hpost_eq : (fun rets => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliMain_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 1 rets (fun gprs => match gprs with
          | [r0] => cliMainPost m re rp rs v tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail { (default : MachineRegs) with x0 := r0 }
          | _ => ⌜False⌝))) =
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliMain_l2.allocas ab ∗ mainQ rets)) := by
    funext rets; rcases rets with _ | ⟨v0, _ | ⟨v1, rest⟩⟩ <;> try rfl
    · cases v0 with | int w r => cases w <;> rfl | _ => rfl
    · cases v0 with | int w r => cases w <;> rfl | _ => rfl
  rw [hpost_eq, split_frame_argv_collect (ab 0) hab]
  have hBv23 :
      (BitVec.ofNat 64 (pairs.length + 1) <<< 32).sshiftRight 32 = BitVec.ofNat 64 (pairs.length + 1) ∧
      (BitVec.ofNat 64 (pairs.length + 1) == 0#64) = false ∧
      BitVec.ofNat 64 (pairs.length + 1) - 1#64 = BitVec.ofNat 64 pairs.length ∧
      BitVec.ofNat 64 pairs.length <<< 4 = BitVec.ofNat 64 (16 * pairs.length) ∧
      (BitVec.ofNat 64 (16 * pairs.length) == 0#64) = false ∧
      BitVec.ult (BitVec.truncate 32 (BitVec.ofNat 64 (pairs.length + 1))) 2#32 = false ∧
      (BitVec.ofNat 64 pairs.length == 1#64) = false ∧
      (BitVec.ofNat 64 pairs.length >>> 60 == 0#64) = true ∧
      BitVec.ule 0x7ffffffffffffff8#64 (BitVec.ofNat 64 (16 * pairs.length)) = false ∧
      (BitVec.ofNat 64 (16 * pairs.length) == 0x7ffffffffffffff8#64) = false := by
    rcases hn_23 with h | h <;> rw [h] <;> decide
  rcases hBv23 with ⟨hSext, hEq0, hSub1, hShl4, hB3Cond, hB5Cond, hB10Cond, hB0F, hB0Uge, hB0Eq⟩
  have hAllocLen : 16 * pairs.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
  have hAllocPa : mallocPhysCost (16 * pairs.length) ≤ physAvail := by have := mallocPhysCost_le_io_step hAllocLen; dsimp only [mainValidPhys] at hPaTot; omega
  have hAllocSa : mallocSlotsCost (16 * pairs.length) ≤ slotsAvail := by have := mallocSlotsCost_le_io_step (req := 16 * pairs.length); dsimp only [mainValidSlots] at hSaTot; omega
  prog_enter; prog_steps_block
  rw [hSext, hEq0]; simp only [Bool.false_eq_true, ↓reduceIte, show (BitVec.zeroExtend 64 (1#32 : BitVec 32)) = 1#64 from rfl, hSub1, hShl4, hB0F, hB0Uge, hB0Eq, Bool.not_false, Bool.and_true]
  prog_enter; prog_steps_block; rw [hB3Cond]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (mainCall_noAllocShim (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv))
    (xs := []) (F := _) rfl rfl (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
  prog_steps_block
  have hcb_sz : (BitVec.ofNat 64 (16 * pairs.length)).toNat = 16 * pairs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (mainCall_alloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) physAvail slotsAvail)
    (xs := [BitVec.ofNat 64 (16 * pairs.length), 8#64]) (F := _) rfl rfl
    (by dsimp only [allocV4Spec]; rw [hcb_sz]
        exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
          ⟨by omega, Nat.le_trans hAllocLen file_cap_le_max_malloc_req, by decide, by change 8 ≤ 16 * pairs.length; omega, hAllocPa, hAllocSa⟩ Entails.rfl) Entails.rfl)) ?_
  intro cstrBufPtr; dsimp only [allocV4Spec]; rw [hcb_sz]; v5_unpack; rename_i hcbp; rcases hcbp with ⟨hcb_nz, hcb_al, _, hcb_bnd⟩
  prog_steps_block; rw [beq_eq_false_iff_ne.mpr hcb_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block; rw [hB5Cond]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block; rw [hSub1]
  set pa1 := physAvail - mallocPhysCost (16 * pairs.length); set sa1 := slotsAvail - mallocSlotsCost (16 * pairs.length)
  have hpa1_ge : physAvail - IO_STEP_PHYS ≤ pa1 := by have := mallocPhysCost_le_io_step hAllocLen; dsimp [pa1]; omega
  have hsa1_ge : slotsAvail - IO_STEP_SLOTS ≤ sa1 := by have := mallocSlotsCost_le_io_step (req := 16 * pairs.length); dsimp [sa1]; omega
  have hStrLoop := main_strlen_loop (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := 0#64) (Q := mainQ)
    (argv0Ptr + 8#64) cstrBufPtr (.int .w64 (BitVec.ofNat 64 pairs.length)) (.int .w64 (ab 0 + 1152#64)) pairs 0
    (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗ ptsToUninit (ab 0 + 0x1b8#64) 24 ∗ ptsToUninit (ab 0 + 0x1d0#64) 320 ∗
     ptsToUninit (ab 0 + 0x310#64) 24 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗ mainRoBundle pl ∗
     CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗ fsTreeOwn .full tree ∗ stdoutStream prevOut ∗
     (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ∗ m.Block cstrBufPtr (16 * pairs.length) ∗ m.Heap pa1 sa1)
    (by omega) (by omega) hargv8_bnd hcb_bnd
  rw [show cstrBufPtr + BitVec.ofNat 64 (16 * 0) = cstrBufPtr by simp, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, List.drop_zero] at hStrLoop
  refine Entails.trans (by v5_fast_perm) (hStrLoop ?_)
  have hpe : pairs.isEmpty = false := by cases pairs with | nil => simp at hn_23 | cons _ _ => rfl
  have h0_lt : 0 < pairs.length := by omega
  have hcb_head : ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
      (ptsToU64 cstrBufPtr .full pairs[0].1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
       ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1))) := by
    rw [sliceDescsBytes_head_drop1 h0_lt, ptsTo_append (by simp [sliceDescsBytes_length]; omega), leBytes64_len,
        ptsTo_append (by simp [sliceDescsBytes_length]; omega), leBytes64_len, show (cstrBufPtr + 8#64) + 8#64 = cstrBufPtr + 16#64 by fast_bv]; rfl
  refine Entails.trans (by v5_fast_perm : _ ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup _))) (Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (cliArgvCstrsOwn_slice_ptsTo h0_lt hargv8_bnd))) ?_)
  v5_unpack; rename_i hp0s; rcases hp0s with ⟨hp0_nz, _, hp0_bnd⟩
  rw [hcb_head]; dsimp only [mainBlk]; prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret rfl
    (mainCall_fromUtf8 (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) pairs[0].1 (ab 0 + 440#64) pairs[0].2)
    (xs := [pairs[0].1, BitVec.ofNat 64 pairs[0].2.length]) (sretPtr := ab 0 + 440#64) (F := _) rfl rfl
    (by dsimp only [sretPre, fromUtf8Spec, regsOfGpr]
        exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, hp0_nz, by omega, ab_nz hab 440 (by omega) (by omega), ab_al8 hab hab8 440 (by omega) (by decide), ab_bnd hab 440 24 (by omega), hlen63_all 0 h0_lt⟩ Entails.rfl) Entails.rfl)) ?_
  dsimp only [sretPost, fromUtf8Spec, regsOfGpr, FromUtf8ResultOwn]; simp only [hutf8_all 0 h0_lt]
  rw [show (ab 0 + 440#64) + 8#64 = ab 0 + 448#64 by fast_bv, show (ab 0 + 440#64) + 16#64 = ab 0 + 456#64 by fast_bv]
  prog_steps_block; prog_enter; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 rfl
    (mainCall_noAllocShim (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv))
    (xs := []) (F := _) rfl rfl (Entails.of_eq (AtomSep.emp_sepConj _).symm) ?_
  prog_steps_block
  have hStrPa : mallocPhysCost 64 ≤ pa1 := nat_valid_step1 hPaTot hpa1_ge (mallocPhysCost_le_io_step (req := 64) (by dsimp [FILE_CAP]; decide))
  have hStrSa : mallocSlotsCost 64 ≤ sa1 := nat_valid_step1 hSaTot hsa1_ge (mallocSlotsCost_le_io_step (req := 64))
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 rfl
    (mainCall_alloc (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) pa1 sa1)
    (xs := [64#64, 8#64]) (F := _) rfl rfl
    (by dsimp only [allocV4Spec]
        exact Entails.trans (by v5_fast_perm) (sepConj_mono (pure_sepConj_intro_left
          ⟨by decide, Nat.le_trans (by dsimp [FILE_CAP]; decide : 64 ≤ FILE_CAP) file_cap_le_max_malloc_req, by decide, by decide, hStrPa, hStrSa⟩ Entails.rfl) Entails.rfl)) ?_
  intro strPtr; dsimp only [allocV4Spec]; v5_unpack; rename_i hstrp; rcases hstrp with ⟨hstr_nz, _hstr_al, _, hstr_bnd⟩
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hstr_bnd ⊢
  prog_steps_block; rw [beq_eq_false_iff_ne.mpr hstr_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_split_uninit strPtr into [8, 8, 48]
  v5_split_uninit (ab 0 + 784#64) into [8, 8, 8]
  prog_enter; prog_steps_block; rw [hB10Cond]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hstr_take1 : (ptsTo strPtr .full (leBytes64 pairs[0].1) ∗ ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 pairs[0].2.length))) =
      ptsTo strPtr .full (sliceDescsBytes (pairs.take 1)) := by
    rw [← sliceDescsBytes_take1 h0_lt, ptsTo_append (by simp only [leBytes64_len]; omega), leBytes64_len]
  have hcb_pack : (ptsToU64 cstrBufPtr .full pairs[0].1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 pairs[0].2.length) ∗
      ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1)) ∗ m.Block cstrBufPtr (16 * pairs.length)) ⊢ MainCstrBufOwn m.Block cstrBufPtr pairs := by
    unfold MainCstrBufOwn; simp only [hpe, Bool.false_eq_true, ↓reduceIte]; rw [hcb_head]; exact pure_sepConj_intro_left ⟨hcb_nz, hcb_al, hcb_bnd⟩ (by v5_fast_perm)
  set pa2 := pa1 - mallocPhysCost 64; set sa2 := sa1 - mallocSlotsCost 64
  have hpa2_ge : physAvail - 2 * IO_STEP_PHYS ≤ pa2 := nat_sub_step1 hpa1_ge (mallocPhysCost_le_io_step (req := 64) (by dsimp [FILE_CAP]; decide))
  have hsa2_ge : slotsAvail - 2 * IO_STEP_SLOTS ≤ sa2 := nat_sub_step1 hsa1_ge (mallocSlotsCost_le_io_step (req := 64))
  refine Entails.trans (by v5_fast_perm : _ ⊢ ptsTo (pairs[0]'h0_lt).1 .discarded (pairs[0]'h0_lt).2 ∗
    (ptsTo strPtr .full (leBytes64 (pairs[0]'h0_lt).1) ∗ ptsTo (strPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (pairs[0]'h0_lt).2.length))) ∗
    (ptsToU64 cstrBufPtr .full (pairs[0]'h0_lt).1 ∗ ptsToU64 (cstrBufPtr + 8#64) .full (BitVec.ofNat 64 (pairs[0]'h0_lt).2.length) ∗
     ptsTo (cstrBufPtr + 16#64) .full (sliceDescsBytes (pairs.drop 1)) ∗ m.Block cstrBufPtr (16 * pairs.length)) ∗ _) ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_; rw [hstr_take1]
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hcb_pack Entails.rfl)) ?_
  prog_enter; prog_steps_block
  set Rpush : SepProp :=
    ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsToUninit (ab 0 + 8#64) 432 ∗
    ptsToUninit (ab 0 + 0x1d0#64) 320 ∗ ptsToUninit (ab 0 + 0x328#64) 344 ∗ mainRoBundle pl ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ CliHwStorageInv pl ∗ fdCredit (FsState.maxOpenFds - 3) ∗
    fsTreeOwn .full tree ∗ stdoutStream prevOut ∗ (if cliMainWillPanic re v tree rawCoins? origStdin then abortEnv else stderrStream prevErr) ∗
    m.Block strPtr 64 ∗ m.Heap pa2 sa2
  have hDispCall : ∀ (idx : Nat) (hidx : idx < pairs.length), pairs.length - 1 = idx →
      CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ ptsToU64 (ab 0 + 440#64) .full 0#64 ∗
      ptsToU64 (ab 0 + 448#64) .full (pairs[idx]'hidx).1 ∗ ptsToU64 (ab 0 + 456#64) .full (BitVec.ofNat 64 (pairs[idx]'hidx).2.length) ∗
      ptsToU64 (ab 0 + 784#64) .full 4#64 ∗ ptsToU64 (ab 0 + 792#64) .full strPtr ∗ ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 pairs.length) ∗
      ptsTo strPtr .full (sliceDescsBytes pairs) ∗ ptsToUninit (strPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (4 - pairs.length)) ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ Rpush ⊢
      mainBlk onExit (mainExt m rd re rp rs rstk abortRunEnv) ab 0#64 mainQ 39
        [.int .w64 (BitVec.ofNat 64 pairs.length), .int .w64 (ab 0 + 1152#64), .int .w64 (BitVec.ofNat 64 pairs.length),
         .int .w64 cstrBufPtr, .int .w64 (cstrBufPtr + BitVec.ofNat 64 (16 * idx)), .int .w64 4#64] := fun idx hidx hEq => by
    have hD := main_dispatch_valid (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := 0#64)
      argv0Ptr cstrBufPtr strPtr v pairs tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail pa2 sa2
      0#64 (pairs[idx]'hidx).1 (BitVec.ofNat 64 (pairs[idx]'hidx).2.length)
      hlen_eq hpair_k hfit hargv8_bnd hstr_nz hstr_bnd hcb_nz hcb_al hcb_bnd hab hab8
      hCst16 hCoinsPathBnd hCoinsValid hRoBnd hPaTot hSaTot hpa2_ge hsa2_ge hRunDom habort
    rw [hEq] at hD; exact Entails.trans (by dsimp only [Rpush]; v5_fast_perm) hD
  refine Entails.trans (by dsimp only [Rpush]; v5_fast_perm)
    (main_push_str_step (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := 0#64) (Q := mainQ)
      (argv0Ptr + 8#64) cstrBufPtr strPtr (.int .w64 (ab 0 + 1152#64)) pairs 1 0#64 (pairs[0]'h0_lt).1 (BitVec.ofNat 64 (pairs[0]'h0_lt).2.length) Rpush
      (by decide) (by omega) (by omega) (hlen63_all 1 (by omega)) (hutf8_all 1 (by omega)) hargv8_bnd hcb_bnd hstr_bnd hab hab8 hcb_nz hcb_al ?_ (fun hEq2 => hDispCall 1 (by omega) (by omega)))
  intro hlt2
  refine Entails.trans ?_
    (main_push_str_step (m := m) (rd := rd) (re := re) (rp := rp) (rs := rs) (rstk := rstk) (abortRunEnv := abortRunEnv) (ab := ab) (tp := 0#64) (Q := mainQ)
      (argv0Ptr + 8#64) cstrBufPtr strPtr (.int .w64 (ab 0 + 1152#64)) pairs 2 0#64 (pairs[1]'(by omega)).1 (BitVec.ofNat 64 (pairs[1]'(by omega)).2.length) Rpush
      (by decide) (by omega) (by omega) (hlen63_all 2 (by omega)) (hutf8_all 2 (by omega)) hargv8_bnd hcb_bnd hstr_bnd hab hab8 hcb_nz hcb_al (fun h => by omega) (fun hEq3 => hDispCall 2 (by omega) (by omega)))
  v5_fast_perm

/-- ProofLib V5 whole-function correctness theorem for `pl.symAddr cliMainSym` (`"main"`) on
well-shaped `init`/`send`/`recv` command lines (`v : ValidCliArgv`), aligned to `v0.92.0` `FsTree`. -/
theorem cli_exec_main_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv abortRunEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortRunEnv)
    (argv0Ptr : BitVec 64)
    (v : ValidCliArgv) (pairs : List (BitVec 64 × List (BitVec 8))) (tree : FsTree)
    (rawCoins? : Option (List (BitVec 8))) (origStdin prevOut prevErr : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (habort : abortEnv ∗ stdoutStream prevOut ⊢ abortRunEnv) :
    AbiCallOk onExit (pl.symAddr cliMainSym) ctx
      (cliMainSpec m rd re rp rs rstk abortEnv argv0Ptr v pairs tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail)
      .sysv := by
  unfold cliMainSym; rw [deps.placement.cli.sym_main]
  exact cli_exec_main_atom_ok deps argv0Ptr v pairs tree rawCoins? origStdin prevOut prevErr physAvail slotsAvail habort

end LibsignalBinary.Proofs.Cli.MainExecMain4
