/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookSync -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.PanicFmtAny
public import BugInjection.Proofs.Computational.Bug17.Carve
public import BugInjection.Proofs.Computational.Bug17.MainSend1
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.MainExecParse5
import LibsignalBinary.Proofs.Cli.MainExecCommit1
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import GeneratedLean.CliAtoms

/-!
# Mutated `main` Suffix (`run` → Commit → Exfil → `panic_fmt`) for `Synthetic/Bug17` (`Bug17.MainSend2`)

Verifies `bug17MainAtom + 0x778 .. +0x1040` (`bl libsignal_cli::run`, `Stores` + `out` shuffle,
8-dir `Stores::commit` with 6 empty dirs + 2 singleton dirs `identities` & `sessions`,
`write_stdout(out)`, `read_file("identity-key-pair")`, `write_stdout(ik)`, optional `dealloc(ik)`,
`write_stdout(stdin)`, and `panic_fmt_static_any_ok` → `SIGABRT` with non-empty `stdout`) and
composes with `MainSend1.bug17_main_to_run_778` to establish `bug17_main_send_abort_ok`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug17.MainSend2

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow Reaches
  ValidRelFilePath cStringOfBytes updateFsEntries emp ptsTo ptsToU64 ptsToUninit ptsTo_append
  regsOwn fdCredit fsEntries stdinStream stdoutStream
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono sepConj_mono_left
  sepConj_mono_right sepConj_elim_left sepExists_elim sepExists_intro pers_dup
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 rawVecGrowCapGen rawVecGrowCapGen_ge_req
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Runtime.Defs (utf8Validate panicFmtSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookPlacement PanicHookLoadedCtx PanicLocationAt
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement PanicHookExtraCtx isZeroSlowPathSym
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (isZeroSlowPathSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicLocationAt_of_roAtoms)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress DirEntrySliceOwn DirOwn StoresState StoresOwn CliCallVal CliCallOwn
  CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identitiesDirBytes sessionsDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  HrmEval cliRunSpec cliRunSpec_frameX16 cliRunSpec_frameX30 cliRunAtom
)
open LibsignalBinary.Proofs.Cli.IoBase (
  write_stdout_sym_ok writeStdoutSpec_frameX16 writeStdoutSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  STDIN_CAP FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step
  reaches_inspect_regs reaches_bupd_focus reaches_extract_pure reaches_dealloc_vec_buf
  rustVecU8Buf_zero_pure bv_add_nat64 bv_sub_of_le64 out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  write_file_ok_sym_ok writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  read_file_existing_sym_ok readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliDoReserveAtom cli_do_reserve_grow_atom_ok ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath idKeyPairFileBytes)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  coinsPathBytes cmdSendBytes CommitEntryValid CommitDirValid CommitStoresValid
  commitDirChanges commitStoresEntries COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS
  DirHeapOwn dirHdrBytes dirOwn_to_hdrBytes dirOwn_of_hdrBytes
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn rustVecU8Own_to_vecHeapOwn
)
open LibsignalBinary.Proofs.Cli.MainExecCommit1 (
  DirEntryRest dirEntry_borrow dirEntry_restore rawVecGrowCapGen_le_bound getLsbD_63_false_of_lt
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (
  reaches_inspect_any reaches_rw2 reaches_ent1 reaches_forget_dirHdr40 dirOwn_open_hdr4
)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (reaches_add_ro reaches_join_pair)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  MAX_SEND_PLAINTEXT reaches_perm ofNat_add_one_ne_zero
)
open BugInjection.Proofs.Computational.Tier1b.PanicFmtAny (
  PanicHookAbortPreAny panicFmtArgsSpec panic_fmt_static_any_ok
)
open BugInjection.Proofs.Computational.Bug17.Carve (
  bug17Pl bug17FullPlacement bug17MainAtom bug17PanicStrAtom bug17PanicLocAtom bug17CliSrcStrAtom
)
open BugInjection.Proofs.Computational.Bug17.MainSend1 (
  Bug17MainDeps bug17MainStackNeed bug17MainStackRem spF_props_1264 spF1264_off_props
  bug17_main_to_run_778
)
open LibsignalBinary.Generated.Cli (
  cst8Atom lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  cliRunSpec_frameX16 cliRunSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  writeStdoutSpec_frameX16 writeStdoutSpec_frameX30
  readFileExistingSpec_frameX16 readFileExistingSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Relocation Equalities, SIMD `Stores` Packing, & `PanicLocationAt` -/

private theorem reaches_drop_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx Ro R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ R) post) :
    Reaches onExit pc (ctx ∗ Ro ∗ R) post :=
  Reaches.mono_pre (sepConj_mono_right _ (AtomSep.sepConj_elim_right Ro R)) h

private theorem reaches_ent1_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P A B Tail : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hab : A ⊢ B) (hperm : P ⊢ A ∗ Tail)
    (hcont : Reaches onExit pc (ctx ∗ regsOwn rb ∗ B ∗ Tail) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans hperm (sepConj_mono_left _ hab)))) hcont

private theorem reaches_dup_from_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx A R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ctx ⊢ A) (hcont : Reaches onExit pc (ctx ∗ regsOwn rb ∗ A ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.mono_pre (by
    refine Entails.trans (sepConj_mono_left _ (by
      conv_lhs => rw [pers_dup ctx]
      exact sepConj_mono Entails.rfl h)) ?_
    sep_perm) hcont

private theorem bug17_veneer_none (off : Nat) :
    bug17Pl.veneerAt bug17MainAtom.id off = none := rfl

private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem bug17_addr_run :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rNvCs1I412x8Eqqt_13libsignal_cli3runAtomId =
      bug17Pl.atomAddr cliRunAtom.id := by decide

private theorem bug17_addr_doReserve :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtomId =
      bug17Pl.atomAddr cliDoReserveAtom.id := by decide

private theorem bug17_addr_idKeyPair :
    bug17Pl.atomAddr CryptoVerification.BugInjection.MutantAtoms.lanon_003f00a79e91920624d59726495b7b90_17AtomId =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id := by decide

private def bug17CliSrcFileBytes : List (BitVec 8) :=
  bug17CliSrcStrAtom.bytes.take 14

private theorem panicLocationAt_of_bug17Loc {ctx : SepProp} [SepPersistent ctx]
    (hloc : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded bug17PanicLocAtom bug17Pl)
    (hfile : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded bug17CliSrcStrAtom bug17Pl) :
    ctx ⊢ PanicLocationAt (bug17Pl.atomAddr bug17PanicLocAtom.id) bug17CliSrcFileBytes 104#32 17#32 :=
  panicLocationAt_of_roAtoms bug17PanicLocAtom bug17CliSrcStrAtom 14 104#32 17#32
    hloc hfile (by decide) (by decide)

private theorem ctx_dup {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  conv => lhs; rw [pers_dup (P := ctx)]
  exact sepConj_mono hA hB

private def dirSimdBytes (q0 q1 : BitVec 128) (w4 : BitVec 64) : List (BitVec 8) :=
  leBytes128 q0 ++ leBytes128 q1 ++ leBytes64 w4

@[simp] private theorem dirSimdBytes_length (q0 q1 : BitVec 128) (w4 : BitVec 64) :
    (dirSimdBytes q0 q1 w4).length = 40 := rfl

private theorem dirHdrBytes_eq_simd (cap : Nat) (bufPtr : BitVec 64) (len : Nat)
    (pathPtr : BitVec 64) (pathLen : Nat) :
    dirHdrBytes cap bufPtr len pathPtr pathLen =
      dirSimdBytes (bufPtr ++ BitVec.ofNat 64 cap)
        (pathPtr ++ BitVec.ofNat 64 len) (BitVec.ofNat 64 pathLen) := by
  unfold dirHdrBytes dirSimdBytes
  rw [AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]
  simp only [List.append_assoc]

private def storesSimdBytes (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : List (BitVec 8) :=
  dirSimdBytes a0 b0 c0 ++ dirSimdBytes a1 b1 c1 ++ dirSimdBytes a2 b2 c2 ++ dirSimdBytes a3 b3 c3 ++
  dirSimdBytes a4 b4 c4 ++ dirSimdBytes a5 b5 c5 ++ dirSimdBytes a6 b6 c6 ++ dirSimdBytes a7 b7 c7

@[simp] private theorem storesSimdBytes_length
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
      c0 c1 c2 c3 c4 c5 c6 c7).length = 320 := by
  simp [storesSimdBytes]

private def StoresRelocInv (block : BitVec 64 → Nat → SepProp) (st : StoresState)
    (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : SepProp :=
  ∃ₛ (c1' c2' c3' c4' c5' c6' c7' : Nat) (p1 p2 p3 p4 p5 p6 p7 : BitVec 64),
    ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0 ∧
      b0 = (1#64 : BitVec 64) ++ BitVec.ofNat 64 st.identityOwn.length ∧ c0 = 0#64 ∧
      a1 = p1 ++ BitVec.ofNat 64 c1' ∧
      b1 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id ++
        BitVec.ofNat 64 st.identityPeers.length ∧ c1 = 10#64 ∧
      a2 = p2 ++ BitVec.ofNat 64 c2' ∧
      b2 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id ++
        BitVec.ofNat 64 st.signed.length ∧ c2 = 15#64 ∧
      a3 = p3 ++ BitVec.ofNat 64 c3' ∧
      b3 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id ++
        BitVec.ofNat 64 st.kyberOneTime.length ∧ c3 = 23#64 ∧
      a4 = p4 ++ BitVec.ofNat 64 c4' ∧
      b4 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id ++
        BitVec.ofNat 64 st.kyberLastResort.length ∧ c4 = 26#64 ∧
      a5 = p5 ++ BitVec.ofNat 64 c5' ∧
      b5 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id ++
        BitVec.ofNat 64 st.oneTime.length ∧ c5 = 17#64 ∧
      a6 = p6 ++ BitVec.ofNat 64 c6' ∧
      b6 = bug17Pl.atomAddr cst8Atom.id ++ BitVec.ofNat 64 st.sessions.length ∧ c6 = 8#64 ∧
      a7 = p7 ++ BitVec.ofNat 64 c7' ∧
      b7 = bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id ++
        BitVec.ofNat 64 st.pubDir.length ∧ c7 = 6#64⌝ ∗
    DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
    DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
    DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
    DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir

private theorem join_8x40_ptsTo (ptr : BitVec 64) {s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 8)}
    (h0 : s0.length = 40) (h1 : s1.length = 40) (h2 : s2.length = 40) (h3 : s3.length = 40)
    (h4 : s4.length = 40) (h5 : s5.length = 40) (h6 : s6.length = 40) (h7 : s7.length = 40) :
    (ptsTo ptr .full s0 ∗ ptsTo (ptr + 40#64) .full s1 ∗ ptsTo (ptr + 80#64) .full s2 ∗
      ptsTo (ptr + 120#64) .full s3 ∗ ptsTo (ptr + 160#64) .full s4 ∗
      ptsTo (ptr + 200#64) .full s5 ∗ ptsTo (ptr + 240#64) .full s6 ∗
      ptsTo (ptr + 280#64) .full s7) =
    ptsTo ptr .full (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) := by
  have l0 : BitVec.ofNat 64 s0.length = 40#64 := by rw [h0]
  have l1 : BitVec.ofNat 64 (s0 ++ s1).length = 80#64 := by simp [h0, h1]
  have l2 : BitVec.ofNat 64 (s0 ++ s1 ++ s2).length = 120#64 := by simp [h0, h1, h2]
  have l3 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3).length = 160#64 := by simp [h0, h1, h2, h3]
  have l4 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4).length = 200#64 := by simp [h0, h1, h2, h3, h4]
  have l5 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).length = 240#64 := by
    simp [h0, h1, h2, h3, h4, h5]
  have l6 : BitVec.ofNat 64 (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6).length = 280#64 := by
    simp [h0, h1, h2, h3, h4, h5, h6]
  rw [ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6, h7]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5, h6]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4, h5]),
      ptsTo_append (by simp [h0, h1, h2, h3, h4]),
      ptsTo_append (by simp [h0, h1, h2, h3]),
      ptsTo_append (by simp [h0, h1, h2]), ptsTo_append (by simp [h0, h1]),
      l0, l1, l2, l3, l4, l5, l6]
  simp only [AtomSep.sepConj_assoc]

private theorem exI {α : Type} {L : SepProp} {P : α → SepProp} {x : α} (h : L ⊢ P x) :
    L ⊢ ∃ₛ y, P y := Entails.trans h (sepExists_intro P x)

set_option maxHeartbeats 400000 in
private theorem storesOwn_to_simdBytes (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (st : StoresState) :
    StoresOwn bug17Pl block ptr .full st ⊢
      ∃ₛ (cap0 : Nat) (buf0 : BitVec 64)
        (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
        (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64),
        ⌜cap0 < 2 ^ 63 ∧ a0 = buf0 ++ BitVec.ofNat 64 cap0⌝ ∗
        ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
          c0 c1 c2 c3 c4 c5 c6 c7) ∗
        StoresRelocInv block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
          c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold StoresOwn; apply pure_sepConj_elim_left; intro _
  refine Entails.trans (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _)
    (sepConj_mono (dirOwn_to_hdrBytes block _ _ _ _) (dirOwn_to_hdrBytes block _ _ _ _)))))))) ?_
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro c7'; apply sepExists_elim; intro p7
  apply sepExists_elim; intro c6'; apply sepExists_elim; intro p6
  apply sepExists_elim; intro c5'; apply sepExists_elim; intro p5
  apply sepExists_elim; intro c4'; apply sepExists_elim; intro p4
  apply sepExists_elim; intro c3'; apply sepExists_elim; intro p3
  apply sepExists_elim; intro c2'; apply sepExists_elim; intro p2
  apply sepExists_elim; intro c1'; apply sepExists_elim; intro p1
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro buf0
  have hc0_pure : DirHeapOwn block cap0 buf0 st.identityOwn ⊢
      ⌜cap0 < 2 ^ 63⌝ ∗ DirHeapOwn block cap0 buf0 st.identityOwn := by
    unfold DirHeapOwn; apply pure_sepConj_elim_left; intro hp
    exact pure_sepConj_intro_left hp.2.1 (pure_sepConj_intro_left hp Entails.rfl)
  refine Entails.trans (Q := DirHeapOwn block cap0 buf0 st.identityOwn ∗
    ((ptsTo ptr .full (dirHdrBytes cap0 buf0 st.identityOwn.length 1#64 0) ∗
      ptsTo (ptr + 40#64) .full (dirHdrBytes c1' p1 st.identityPeers.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10) ∗
      ptsTo (ptr + 80#64) .full (dirHdrBytes c2' p2 st.signed.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15) ∗
      ptsTo (ptr + 120#64) .full (dirHdrBytes c3' p3 st.kyberOneTime.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23) ∗
      ptsTo (ptr + 160#64) .full (dirHdrBytes c4' p4 st.kyberLastResort.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26) ∗
      ptsTo (ptr + 200#64) .full (dirHdrBytes c5' p5 st.oneTime.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17) ∗
      ptsTo (ptr + 240#64) .full (dirHdrBytes c6' p6 st.sessions.length
        (bug17Pl.atomAddr cst8Atom.id) 8) ∗
      ptsTo (ptr + 280#64) .full (dirHdrBytes c7' p7 st.pubDir.length
        (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6)) ∗
     (DirHeapOwn block c1' p1 st.identityPeers ∗ DirHeapOwn block c2' p2 st.signed ∗
      DirHeapOwn block c3' p3 st.kyberOneTime ∗ DirHeapOwn block c4' p4 st.kyberLastResort ∗
      DirHeapOwn block c5' p5 st.oneTime ∗ DirHeapOwn block c6' p6 st.sessions ∗
      DirHeapOwn block c7' p7 st.pubDir)))
    (by sep_cancel) (Entails.trans (sepConj_mono_left _ hc0_pure) ?_)
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap0
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ ptsTo (ptr + 40#64) .full _ ∗
      ptsTo (ptr + 80#64) .full _ ∗ ptsTo (ptr + 120#64) .full _ ∗
      ptsTo (ptr + 160#64) .full _ ∗ ptsTo (ptr + 200#64) .full _ ∗
      ptsTo (ptr + 240#64) .full _ ∗ ptsTo (ptr + 280#64) .full _) ∗
     (DirHeapOwn block cap0 buf0 st.identityOwn ∗ DirHeapOwn block c1' p1 st.identityPeers ∗
      DirHeapOwn block c2' p2 st.signed ∗ DirHeapOwn block c3' p3 st.kyberOneTime ∗
      DirHeapOwn block c4' p4 st.kyberLastResort ∗ DirHeapOwn block c5' p5 st.oneTime ∗
      DirHeapOwn block c6' p6 st.sessions ∗ DirHeapOwn block c7' p7 st.pubDir))
    (by sep_cancel) ?_
  simp only [dirHdrBytes_eq_simd]; rw [join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]
  apply exI (x := cap0); apply exI (x := buf0); iterate 24 apply exI
  refine pure_sepConj_intro_left ⟨hcap0, rfl⟩ ?_; unfold storesSimdBytes StoresRelocInv
  refine sepConj_mono_right _ ?_
  apply exI (x := c1'); apply exI (x := c2'); apply exI (x := c3'); apply exI (x := c4')
  apply exI (x := c5'); apply exI (x := c6'); apply exI (x := c7')
  apply exI (x := p1); apply exI (x := p2); apply exI (x := p3); apply exI (x := p4)
  apply exI (x := p5); apply exI (x := p6); apply exI (x := p7)
  exact pure_sepConj_intro_left
    ⟨hcap0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl

set_option maxHeartbeats 400000 in
private theorem storesOwn_of_simdBytes (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} (hp320 : ptr.toNat + 320 ≤ 2 ^ 64) (st : StoresState)
    (cap0 : Nat) (buf0 : BitVec 64)
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) :
    (ptsTo ptr .full (storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
        c0 c1 c2 c3 c4 c5 c6 c7) ∗
      StoresRelocInv block st cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
        c0 c1 c2 c3 c4 c5 c6 c7) ⊢ StoresOwn bug17Pl block ptr .full st := by
  unfold StoresRelocInv storesSimdBytes; simp only [AtomSep.sepExists_sepConj_right]
  iterate 14 (apply sepExists_elim; intro)
  rename_i c1' c2' c3' c4' c5' c6' c7' p1 p2 p3 p4 p5 p6 p7
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← dirHdrBytes_eq_simd]
  rw [← join_8x40_ptsTo ptr rfl rfl rfl rfl rfl rfl rfl rfl]; unfold StoresOwn
  refine pure_sepConj_intro_left hp320 ?_
  refine Entails.trans (Q := (ptsTo ptr .full _ ∗ DirHeapOwn block cap0 buf0 st.identityOwn) ∗
    (ptsTo (ptr + 40#64) .full _ ∗ DirHeapOwn block c1' p1 st.identityPeers) ∗
    (ptsTo (ptr + 80#64) .full _ ∗ DirHeapOwn block c2' p2 st.signed) ∗
    (ptsTo (ptr + 120#64) .full _ ∗ DirHeapOwn block c3' p3 st.kyberOneTime) ∗
    (ptsTo (ptr + 160#64) .full _ ∗ DirHeapOwn block c4' p4 st.kyberLastResort) ∗
    (ptsTo (ptr + 200#64) .full _ ∗ DirHeapOwn block c5' p5 st.oneTime) ∗
    (ptsTo (ptr + 240#64) .full _ ∗ DirHeapOwn block c6' p6 st.sessions) ∗
    (ptsTo (ptr + 280#64) .full _ ∗ DirHeapOwn block c7' p7 st.pubDir)) (by sep_cancel) ?_
  exact sepConj_mono (dirOwn_of_hdrBytes block (by omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
    (sepConj_mono (dirOwn_of_hdrBytes block (by bv_omega))
      (dirOwn_of_hdrBytes block (by bv_omega))))))))

/-! ## 2. Stage A (`+0x778 .. +0x888`): `bl run`, `Stores` + `out` Shuffle, Second `memcpy` -/

private theorem split_dir40_16_16_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗
        ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes; rw [ptsTo_append (by simp), ptsTo_append (by simp),
    show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl,
    show BitVec.ofNat 64 (leBytes128 a).length = 16#64 from rfl]
  simp only [AtomSep.sepConj_assoc]

private theorem split_dir40_32_8 (p : BitVec 64) (a b : BitVec 128) (c : BitVec 64) :
    ptsTo p .full (dirSimdBytes a b c) =
      (ptsTo p .full (leBytes128 a ++ leBytes128 b) ∗ ptsTo (p + 32#64) .full (leBytes64 c)) := by
  unfold dirSimdBytes
  rw [ptsTo_append (by simp),
      show BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length = 32#64 from rfl]

private theorem split_320_uninit_at_320 (spF : BitVec 64) :
    ptsToUninit (spF + 0x320#64) 320 =
      (ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 8 ∗
        ptsToUninit (spF + 0x348#64) 16 ∗ ptsToUninit (spF + 0x358#64) 16 ∗
        ptsToUninit (spF + 0x368#64) 8 ∗ ptsToUninit (spF + 0x370#64) 32 ∗
        ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 16 ∗
        ptsToUninit (spF + 0x3a8#64) 16 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗
        ptsToUninit (spF + 0x3c0#64) 32 ∗ ptsToUninit (spF + 0x3e0#64) 8 ∗
        ptsToUninit (spF + 0x3e8#64) 16 ∗ ptsToUninit (spF + 0x3f8#64) 16 ∗
        ptsToUninit (spF + 0x408#64) 8 ∗ ptsToUninit (spF + 0x410#64) 16 ∗
        ptsToUninit (spF + 0x420#64) 16 ∗ ptsToUninit (spF + 0x430#64) 8 ∗
        ptsToUninit (spF + 0x438#64) 32 ∗ ptsToUninit (spF + 0x458#64) 8) := by
  have u32 : ∀ q : BitVec 64, ptsToUninit q 40 = (ptsToUninit q 32 ∗ ptsToUninit (q + 32#64) 8) :=
    fun q => AtomSep.ptsToUninit_add (addr := q) (m := 32) (n := 8) (by decide)
  have u16 : ∀ q : BitVec 64,
      ptsToUninit q 40 = (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 8) :=
    fun q => by
      rw [AtomSep.ptsToUninit_add (addr := q) (m := 16) (n := 24) (by decide),
          AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 16) (n := 8) (by decide),
          show (q + 16#64) + 16#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x320#64) (m := 40) (n := 280) (by decide),
      AtomSep.ptsToUninit_add (addr := (spF + 0x320#64) + 40#64) (m := 40) (n := 240) (by decide),
      AtomSep.ptsToUninit_add (addr := ((spF + 0x320#64) + 40#64) + 40#64) (m := 40) (n := 200) (by decide),
      AtomSep.ptsToUninit_add (addr := (((spF + 0x320#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 160) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 120) (by decide),
      AtomSep.ptsToUninit_add (addr := (((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 80) (by decide),
      AtomSep.ptsToUninit_add (addr := ((((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) (m := 40) (n := 40) (by decide),
      u32 (spF + 0x320#64), u16 ((spF + 0x320#64) + 40#64), u32 (((spF + 0x320#64) + 40#64) + 40#64),
      u16 ((((spF + 0x320#64) + 40#64) + 40#64) + 40#64),
      u32 (((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64),
      u16 ((((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64),
      u16 (((((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64),
      u32 ((((((((spF + 0x320#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64) + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]

private def Src7a0 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128)
    (c0 c1 c2 c3 c4 c5 c7 : BitVec 64) : SepProp :=
  ptsTo (spF + 0xa8#64) .full (leBytes64 c0) ∗
  ptsTo (spF + 0xb0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗
  ptsTo (spF + 0xd0#64) .full (leBytes64 c1) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 a2) ∗
  ptsTo (spF + 0xe8#64) .full (leBytes128 b2) ∗ ptsTo (spF + 0xf8#64) .full (leBytes64 c2) ∗
  ptsTo (spF + 0x100#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x110#64) .full (leBytes128 b3) ∗
  ptsTo (spF + 0x120#64) .full (leBytes64 c3) ∗
  ptsTo (spF + 0x128#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗
  ptsTo (spF + 0x148#64) .full (leBytes64 c4) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 a5) ∗
  ptsTo (spF + 0x160#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x170#64) .full (leBytes64 c5) ∗
  ptsTo (spF + 0x1c0#64) .full (leBytes64 c7)

private def Dst810 (spF : BitVec 64) (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128)
    (c1 c2 c3 : BitVec 64) : SepProp :=
  ptsTo (spF + 0x348#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x358#64) .full (leBytes128 b1) ∗
  ptsTo (spF + 0x368#64) .full (leBytes64 c1) ∗
  ptsTo (spF + 0x370#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗
  ptsTo (spF + 0x390#64) .full (leBytes64 c2) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 a3) ∗
  ptsTo (spF + 0x3a8#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3b8#64) .full (leBytes64 c3) ∗
  ptsTo (spF + 0x3c0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗
  ptsTo (spF + 0x3e8#64) .full (leBytes128 a5) ∗ ptsTo (spF + 0x3f8#64) .full (leBytes128 b5)

private def Uninit7a0 (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x348#64) 16 ∗ ptsToUninit (spF + 0x358#64) 16 ∗
  ptsToUninit (spF + 0x368#64) 8 ∗ ptsToUninit (spF + 0x370#64) 32 ∗
  ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 16 ∗
  ptsToUninit (spF + 0x3a8#64) 16 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗
  ptsToUninit (spF + 0x3c0#64) 32 ∗ ptsToUninit (spF + 0x3e8#64) 16 ∗
  ptsToUninit (spF + 0x3f8#64) 16

set_option maxHeartbeats 400000 in
private theorem bug17_step_7a0_to_810 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {rb : MachineRegs} {spF : BitVec 64}
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : BitVec 128) (c0 c1 c2 c3 c4 c5 c7 : BitVec 64)
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug17MainAtom bug17Pl) (hspF_al : spF.toNat % 16 = 0)
    (hsp : rb.sp = spF) (h20 : rb.x20 = spF + 0x320#64) (h24 : rb.x24 = spF + 0x88#64)
    (hk : ∀ r : MachineRegs, r.sp = spF → r.x1 = spF + 0x320#64 → r.x2 = 320#64 →
      r.x8 = c4 → r.x9 = c0 → r.x10 = c5 → r.x11 = c7 →
      r.x21 = rb.x21 → r.x22 = rb.x22 → r.x23 = rb.x23 →
      r.x24 = spF + 0x88#64 → r.x25 = rb.x25 → r.x29 = rb.x29 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x810#64)
        (ctx ∗ regsOwn r ∗ Src7a0 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗
          Dst810 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c1 c2 c3 ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x7a0#64)
      (ctx ∗ regsOwn rb ∗ Src7a0 spF a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7 ∗
        Uninit7a0 spF ∗ rest) post := by
  unfold Src7a0 Uninit7a0
  let rb_in : MachineRegs := { rb with sp := spF, x20 := spF + 0x320#64, x24 := spF + 0x88#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h20 h24 ⊢; rw [hsp, h20, h24]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 28
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
  exact reaches_perm
    (hk r (by rw [hr]) (by rw [hr]) (by rw [hr]; dsimp only; decide) (by rw [hr]) (by rw [hr])
      (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])
      (by rw [hr]) (by rw [hr]))
    (by unfold Src7a0 Dst810; sep_perm)

set_option maxHeartbeats 2400000 in
private theorem bug17_run_shuffle_778 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {inPtr cPtr : BitVec 64}
    {rName stdinBs coinsBs outBs : List (BitVec 8)} {rDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {st' : StoresState} {pa sa : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hdom : rd entries (.send rName rDev) {} stdinBs coinsBs)
    (heval : re entries (.send rName rDev) {} stdinBs coinsBs = .ok (st', outBs))
    (hstdin_lt : stdinBs.length < 2 ^ 30)
    (hphys : rp stdinBs.length ≤ pa) (hslots : rs stdinBs.length ≤ sa)
    (hin_bnd : inPtr.toNat + stdinBs.length ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 1264#64) (h0 : rb.x0 = (rb0.sp - 1264#64) + 0x1c8#64)
    (h1 : rb.x1 = (rb0.sp - 1264#64) + 0x88#64) (h2 : rb.x2 = (rb0.sp - 1264#64) + 0x320#64)
    (h3 : rb.x3 = inPtr) (h4 : rb.x4 = BitVec.ofNat 64 stdinBs.length)
    (h20 : rb.x20 = (rb0.sp - 1264#64) + 0x320#64) (h22 : rb.x22 = (rb0.sp - 1264#64) + 0x320#64)
    (h23 : rb.x23 = (rb0.sp - 1264#64) + 0x88#64) (h25 : rb.x25 = 0x8000000000000002#64)
    (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb888 : MachineRegs) (outCap pa' sa' : Nat) (outPtr : BitVec 64),
      pa - rp stdinBs.length ≤ pa' → sa - rs stdinBs.length ≤ sa' →
      rb888.sp = rb0.sp - 1264#64 → rb888.x21 = 0#64 →
      rb888.x23 = (rb0.sp - 1264#64) + 0x1d8#64 → rb888.x25 = 0x8000000000000002#64 →
      rb888.x27 = 40#64 → rb888.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
        (ctx ∗ regsOwn rb888 ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsTo (rb0.sp - 1264#64) .full (leBytes64 (BitVec.ofNat 64 outBs.length)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
          ptsTo ((rb0.sp - 1264#64) + 0x10#64) .full (leBytes64 outPtr) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x18#64) 48 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x50#64) .full (leBytes64 1#64) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 16 ∗
          StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x1d8#64) .full st' ∗
          VecHeapOwn m.Block outCap outPtr outBs ∗
          ptsTo inPtr .full stdinBs ∗
          fdCredit 1 ∗ fsEntries .full entries ∗ CliHwStorageInv bug17Pl ∗
          m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x778#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsTo (rb0.sp - 1264#64) .full (leBytes64 0#64) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x08#64) 64 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x50#64) 8 ∗
        CliCallOwn m.Block ((rb0.sp - 1264#64) + 0x88#64) .full (.send rName rDev) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0xc0#64) 264 ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 344 ∗
        StoresOwn bug17Pl m.Block ((rb0.sp - 1264#64) + 0x320#64) .full {} ∗
        ptsTo inPtr .full stdinBs ∗
        CoinsState bug17Pl .discarded cPtr coinsBs ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ CliHwStorageInv bug17Pl ∗
        m.Heap pa sa ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_778 := bug17_veneer_none 0x778
  have hven_79c := bug17_veneer_none 0x79c
  have hven_874 := bug17_veneer_none 0x874
  let rb_in : MachineRegs :=
    { rb with sp := spF, x0 := spF + 0x1c8#64, x1 := spF + 0x88#64, x2 := spF + 0x320#64,
              x3 := inPtr, x4 := BitVec.ofNat 64 stdinBs.length,
              x20 := spF + 0x320#64, x22 := spF + 0x320#64, x23 := spF + 0x88#64,
              x25 := 0x8000000000000002#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h0 h1 h2 h3 h4 h20 h22 h23 h25 h29 ⊢
    subst hsp h0 h1 h2 h3 h4 h20 h22 h23 h25 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 344 hspF_al hspF_ge hspF_bnd
  obtain ⟨h88_nz, h88_al, h88_bnd⟩ := spF1264_off_props 0x88 56 hspF_al hspF_ge hspF_bnd
  obtain ⟨h320_nz, h320_al, h320_bnd⟩ := spF1264_off_props 0x320 320 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz
  change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 344 ≤ 2 ^ 64 at h1c8_bnd
  change spF + 0x88#64 ≠ 0#64 at h88_nz
  change (spF + 0x88#64).toNat % 8 = 0 at h88_al
  change (spF + 0x88#64).toNat + 56 ≤ 2 ^ 64 at h88_bnd
  change spF + 0x320#64 ≠ 0#64 at h320_nz
  change (spF + 0x320#64).toNat % 8 = 0 at h320_al
  change (spF + 0x320#64).toNat + 320 ≤ 2 ^ 64 at h320_bnd
  have hrun_stk : rstk ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hcall_run := deps.run_ok (spF + 0x1c8#64) (spF + 0x88#64) (spF + 0x320#64)
    inPtr cPtr .full .full .discarded entries (.send rName rDev) {} stdinBs coinsBs pa sa
  rw [← bug17_addr_run] at hcall_run
  have hnot_panic : (re entries (.send rName rDev) {} stdinBs coinsBs).isPanic = false := by
    rw [heval]; rfl
  sym_call hcall_run
  rw [heval]; dsimp only
  sym_open_inv as ⟨pa1, sa1, _np', _tp', hpa1, hsa1⟩
  dsimp only [CliRunResultOwn]
  sym_open_inv as ⟨_⟩
  rw [show (spF + 0x1c8#64) + 320#64 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_ent1 (storesOwn_to_simdBytes m.Block (spF + 0x1c8#64) st')
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨cap0, buf0, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7,
    c0, c1, c2, c3, c4, c5, c6, c7, hcap0_63, ha0_eq⟩
  refine reaches_ent1 (rustVecU8Own_to_vecHeapOwn m.Block (spF + 0x308#64) outBs)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨outCap, outPtr, _, _⟩
  set S := storesSimdBytes a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
    c0 c1 c2 c3 c4 c5 c6 c7
  have hS320 : S.length = 320 := storesSimdBytes_length ..
  -- Inspect `cap0` at `[spF + 0x1c8]` (`cmn x8, #1; b.eq` not taken)
  have hhead8 : ptsTo (spF + 0x1c8#64) .full S =
      (ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
        ptsTo (spF + 0x1d0#64) .full (S.drop 8)) := by
    have ha0_le : leBytes128 a0 = leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 buf0 := by
      rw [ha0_eq, AtomSep.Pure.leBytes128_append]
    have htake : S = leBytes64 (BitVec.ofNat 64 cap0) ++ S.drop 8 := by
      dsimp only [S, storesSimdBytes, dirSimdBytes]
      rw [ha0_le]; simp only [List.append_assoc]
      have hl : (leBytes64 (BitVec.ofNat 64 cap0)).length = 8 := rfl
      rw [List.drop_append, hl, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (by omega), List.nil_append]
    conv_lhs => rw [htake]
    rw [ptsTo_append (by simp [List.length_drop, hS320]),
        show BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap0)).length = 8#64 from rfl,
        show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
  rw [hhead8]
  sym_steps 2; sym_branch hbr_err
  · exact absurd (beq_iff_eq.mp hbr_err) (ofNat_add_one_ne_zero hcap0_63)
  · refine reaches_rw2 hhead8.symm (by sep_frame; exact Entails.rfl) ?_
    -- Merge `spF + 0x88` (56 B) + `spF + 0xc0` (264 B) = `320` B for first `memcpy`
    have hu320_88 : (ptsToUninit (spF + 0x88#64) 56 ∗ ptsToUninit (spF + 0xc0#64) 264) =
        ptsToUninit (spF + 0x88#64) 320 := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x88#64) (m := 56) (n := 264) (by decide),
          show (spF + 0x88#64) + BitVec.ofNat 64 56 = spF + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_rw2 hu320_88 (by sep_frame; exact Entails.rfl) ?_
    sym_steps 5
    have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
    have h88_320 : (spF + 0x88#64).toNat + 320 ≤ 2 ^ 64 :=
      (spF1264_off_props 0x88 320 hspF_al hspF_ge hspF_bnd).2.2
    have h1c8_320 : (spF + 0x1c8#64).toNat + 320 ≤ 2 ^ 64 :=
      (spF1264_off_props 0x1c8 320 hspF_al hspF_ge hspF_bnd).2.2
    have hS_len : S.length = (320#64 : BitVec 64).toNat := hS320
    sym_call (AbiCallOk.mono_ctx deps.memcpyCtx
      (memcpy_uninit_sym_ok .full S bug17FullPlacement.cliAll.parse.sym_memcpy))
    sym_open_inv as ⟨_⟩
    -- Forget `[spF + 0x1c8 .. spF + 0x308)` (320 B) -> `8 + 8 + 304` uninit, and split `spF + 0x88` & `spF + 0x320`
    refine reaches_forget_ptsTo (spF + 0x1c8#64) 320 (by sep_frame; exact Entails.rfl) hS320 ?_
    have hsplit_08 : ptsToUninit (spF + 0x08#64) 64 =
        (ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 48) := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x08#64) (m := 16) (n := 48) (by decide),
          show (spF + 0x08#64) + 16#64 = spF + 0x18#64 by rw [BitVec.add_assoc]; rfl]
    have hsplit_1c8 : ptsToUninit (spF + 0x1c8#64) 320 =
        (ptsToUninit (spF + 0x1c8#64) 8 ∗ ptsToUninit (spF + 0x1d0#64) 8 ∗
          ptsToUninit (spF + 0x1d8#64) 304) := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 8) (n := 312) (by decide),
          show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x1d0#64) (m := 8) (n := 304) (by decide),
          show (spF + 0x1d0#64) + 8#64 = spF + 0x1d8#64 by rw [BitVec.add_assoc]; rfl]
    have hsplit88 : ptsTo (spF + 0x88#64) .full S =
        (ptsTo (spF + 0x88#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x98#64) .full (leBytes128 b0) ∗
          ptsTo (spF + 0xa8#64) .full (leBytes64 c0) ∗
          ptsTo (spF + 0xb0#64) .full (leBytes128 a1 ++ leBytes128 b1) ∗
          ptsTo (spF + 0xd0#64) .full (leBytes64 c1) ∗ ptsTo (spF + 0xd8#64) .full (leBytes128 a2) ∗
          ptsTo (spF + 0xe8#64) .full (leBytes128 b2) ∗ ptsTo (spF + 0xf8#64) .full (leBytes64 c2) ∗
          ptsTo (spF + 0x100#64) .full (leBytes128 a3) ∗ ptsTo (spF + 0x110#64) .full (leBytes128 b3) ∗
          ptsTo (spF + 0x120#64) .full (leBytes64 c3) ∗
          ptsTo (spF + 0x128#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗
          ptsTo (spF + 0x148#64) .full (leBytes64 c4) ∗ ptsTo (spF + 0x150#64) .full (leBytes128 a5) ∗
          ptsTo (spF + 0x160#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x170#64) .full (leBytes64 c5) ∗
          ptsTo (spF + 0x178#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗
          ptsTo (spF + 0x198#64) .full (leBytes64 c6) ∗
          ptsTo (spF + 0x1a0#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗
          ptsTo (spF + 0x1c0#64) .full (leBytes64 c7)) := by
      dsimp only [S, storesSimdBytes]
      rw [← join_8x40_ptsTo (spF + 0x88#64) rfl rfl rfl rfl rfl rfl rfl rfl,
          split_dir40_16_16_8 (spF + 0x88#64), split_dir40_32_8 ((spF + 0x88#64) + 40#64),
          split_dir40_16_16_8 ((spF + 0x88#64) + 80#64), split_dir40_16_16_8 ((spF + 0x88#64) + 120#64),
          split_dir40_32_8 ((spF + 0x88#64) + 160#64), split_dir40_16_16_8 ((spF + 0x88#64) + 200#64),
          split_dir40_32_8 ((spF + 0x88#64) + 240#64), split_dir40_32_8 ((spF + 0x88#64) + 280#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
    rw [hsplit_08, hsplit_1c8, hsplit88, split_320_uninit_at_320 spF,
        show (spF + 0x308#64) + 8#64 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 0x308#64) + 16#64 = spF + 0x318#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7a0 hrb7a0 => ?_
    refine reaches_perm
      (bug17_step_7a0_to_810 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 c0 c1 c2 c3 c4 c5 c7
        (rb := rb7a0) hcode hspF_al (by rw [hrb7a0]) (by rw [hrb7a0]) (by rw [hrb7a0])
        (rest := StackBelow spF (bug17MainStackRem m rstk) ∗
          ptsTo spF .full (leBytes64 0#64) ∗
          ptsToUninit (spF + 0x08#64) 16 ∗ ptsToUninit (spF + 0x18#64) 48 ∗
          ptsToUninit (spF + 0x50#64) 8 ∗
          ptsTo (spF + 0x88#64) .full (leBytes128 a0) ∗ ptsTo (spF + 0x98#64) .full (leBytes128 b0) ∗
          ptsTo (spF + 0x178#64) .full (leBytes128 a6 ++ leBytes128 b6) ∗
          ptsTo (spF + 0x198#64) .full (leBytes64 c6) ∗
          ptsTo (spF + 0x1a0#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗
          ptsToUninit (spF + 0x1c8#64) 8 ∗ ptsToUninit (spF + 0x1d0#64) 8 ∗
          ptsToUninit (spF + 0x1d8#64) 304 ∗
          ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
          ptsTo (spF + 0x310#64) .full (leBytes64 outPtr) ∗
          ptsTo (spF + 0x318#64) .full (leBytes64 (BitVec.ofNat 64 outBs.length)) ∗
          ptsToUninit (spF + 0x320#64) 32 ∗ ptsToUninit (spF + 0x340#64) 8 ∗
          ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗
          ptsToUninit (spF + 0x410#64) 16 ∗ ptsToUninit (spF + 0x420#64) 16 ∗
          ptsToUninit (spF + 0x430#64) 8 ∗ ptsToUninit (spF + 0x438#64) 32 ∗
          ptsToUninit (spF + 0x458#64) 8 ∗
          StoresRelocInv m.Block st' cap0 buf0 a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
            c0 c1 c2 c3 c4 c5 c6 c7 ∗
          VecHeapOwn m.Block outCap outPtr outBs ∗ ptsTo inPtr .full stdinBs ∗
          fdCredit 1 ∗ fsEntries .full entries ∗ CliHwStorageInv bug17Pl ∗
          m.Heap pa1 sa1 ∗ rest)
        fun r hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx21 hx22 hx23 hx24 hx25 hx29 => ?_)
      (by unfold Src7a0 Uninit7a0; sep_perm)
    let rb810_in : MachineRegs :=
      { r with sp := spF, x1 := spF + 0x320#64, x2 := 320#64, x8 := c4, x9 := c0, x10 := c5,
               x11 := c7, x21 := spF + 0x1c8#64, x22 := spF + 0x320#64, x23 := spF + 0x88#64,
               x24 := spF + 0x88#64, x25 := 0x8000000000000002#64, x29 := rb0.sp - 96#64 }
    have hrb810_eq : r = rb810_in := by
      cases r; dsimp only [rb810_in] at hs1 hx1 hx2 hx8 hx9 hx10 hx11 hx21 hx22 hx23 hx24 hx25 hx29 ⊢
      rw [hs1, hx1, hx2, hx8, hx9, hx10, hx11, hx21.trans (by rw [hrb7a0]),
          hx22.trans (by rw [hrb7a0]), hx23.trans (by rw [hrb7a0]), hx24,
          hx25.trans (by rw [hrb7a0]), hx29.trans (by rw [hrb7a0])]
    rw [show regsOwn r = regsOwn rb810_in from congrArg regsOwn hrb810_eq]; clear hrb810_eq
    sym_steps 25
    have hjoin320 :
        (ptsTo (spF + 0x320#64) .full (leBytes128 a0 ++ leBytes128 b0) ∗
          ptsTo (spF + 0x340#64) .full (leBytes64 c0) ∗
          ptsTo (spF + 0x348#64) .full (leBytes128 a1) ∗ ptsTo (spF + 0x358#64) .full (leBytes128 b1) ∗
          ptsTo (spF + 0x368#64) .full (leBytes64 c1) ∗
          ptsTo (spF + 0x370#64) .full (leBytes128 a2 ++ leBytes128 b2) ∗
          ptsTo (spF + 0x390#64) .full (leBytes64 c2) ∗ ptsTo (spF + 0x398#64) .full (leBytes128 a3) ∗
          ptsTo (spF + 0x3a8#64) .full (leBytes128 b3) ∗ ptsTo (spF + 0x3b8#64) .full (leBytes64 c3) ∗
          ptsTo (spF + 0x3c0#64) .full (leBytes128 a4 ++ leBytes128 b4) ∗
          ptsTo (spF + 0x3e0#64) .full (leBytes64 c4) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes128 a5) ∗
          ptsTo (spF + 0x3f8#64) .full (leBytes128 b5) ∗ ptsTo (spF + 0x408#64) .full (leBytes64 c5) ∗
          ptsTo (spF + 0x410#64) .full (leBytes128 a6) ∗ ptsTo (spF + 0x420#64) .full (leBytes128 b6) ∗
          ptsTo (spF + 0x430#64) .full (leBytes64 c6) ∗
          ptsTo (spF + 0x438#64) .full (leBytes128 a7 ++ leBytes128 b7) ∗
          ptsTo (spF + 0x458#64) .full (leBytes64 c7)) = ptsTo (spF + 0x320#64) .full S := by
      dsimp only [S, storesSimdBytes]
      rw [← join_8x40_ptsTo (spF + 0x320#64) rfl rfl rfl rfl rfl rfl rfl rfl,
          split_dir40_32_8 (spF + 0x320#64), split_dir40_16_16_8 ((spF + 0x320#64) + 40#64),
          split_dir40_32_8 ((spF + 0x320#64) + 80#64), split_dir40_16_16_8 ((spF + 0x320#64) + 120#64),
          split_dir40_32_8 ((spF + 0x320#64) + 160#64), split_dir40_16_16_8 ((spF + 0x320#64) + 200#64),
          split_dir40_16_16_8 ((spF + 0x320#64) + 240#64), split_dir40_32_8 ((spF + 0x320#64) + 280#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
    have hdst320 :
        (ptsToUninit (spF + 0x1d8#64) 304 ∗
          ptsTo (spF + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 outCap)) ∗
          ptsTo (spF + 0x310#64) .full (leBytes64 outPtr)) ⊢ |==> ptsToUninit (spF + 0x1d8#64) 320 := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x1d8#64) (m := 304) (n := 16) (by decide),
          show (spF + 0x1d8#64) + BitVec.ofNat 64 304 = spF + 0x308#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x308#64) (m := 8) (n := 8) (by decide),
          show (spF + 0x308#64) + 8#64 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl]
      change _ ⊢ |==> (ptsToUninit _ 304 ∗
        (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 outCap)).length ∗
          ptsToUninit _ (leBytes64 outPtr).length))
      sep_frame
    refine reaches_rw2 hjoin320 (by unfold Src7a0 Dst810; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_focus hdst320 (by sep_frame; exact Entails.rfl) Entails.rfl ?_
    have h1d8_320 : (spF + 0x1d8#64).toNat + 320 ≤ 2 ^ 64 :=
      (spF1264_off_props 0x1d8 320 hspF_al hspF_ge hspF_bnd).2.2
    sym_call (AbiCallOk.mono_ctx deps.memcpyCtx
      (memcpy_uninit_sym_ok .full S bug17FullPlacement.cliAll.parse.sym_memcpy))
    sym_open_inv as ⟨_⟩
    sym_steps 4
    refine reaches_ent1 (storesOwn_of_simdBytes m.Block h1d8_320 st' cap0 buf0
      a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 c0 c1 c2 c3 c4 c5 c6 c7)
      (by sep_frame; exact Entails.rfl) ?_
    have h1c8_16 : (ptsToUninit (spF + 0x1c8#64) 8 ∗ ptsTo (spF + 0x1d0#64) .full (leBytes64 8#64)) ⊢
        |==> ptsToUninit (spF + 0x1c8#64) 16 := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 8) (n := 8) (by decide),
          show (spF + 0x1c8#64) + 8#64 = spF + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
      change _ ⊢ |==> (ptsToUninit _ 8 ∗ ptsToUninit _ (leBytes64 8#64).length)
      sep_frame
    refine reaches_bupd_focus h1c8_16 (by sep_frame; exact Entails.rfl) Entails.rfl ?_
    rw [← ptsToU64_pair_eq (spF + 0x08#64),
        show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb888 hrb888 => ?_
    exact reaches_perm
      (hk rb888 outCap pa1 sa1 outPtr hpa1 hsa1
        (by rw [hrb888]) (by rw [hrb888]) (by rw [hrb888])
        (by rw [hrb888]) (by rw [hrb888]; dsimp only; decide) (by rw [hrb888]))
      (by sep_cancel)

/-! ## 3. Stage B (`+0x888 .. +0xab0`): Empty-`Dir` & Singleton-`Dir` `Stores::commit` Helpers -/

private theorem lsl48_cap {n : Nat} (hn : 48 * n < 2 ^ 63) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 n <<< 1).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = 3 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_shiftLeft, h2, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

set_option maxHeartbeats 400000 in
private theorem bug17_commit_dir_empty {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {dirPtr pathPtr : BitVec 64} {idx pathLen pa sa : Nat}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 8) (hdir : ((rb0.sp - 1264#64) + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hsp : rb.sp = rb0.sp - 1264#64) (h21 : rb.x21 = BitVec.ofNat 64 idx)
    (h23 : rb.x23 = (rb0.sp - 1264#64) + 0x1d8#64) (h25 : rb.x25 = 0x8000000000000002#64)
    (h27 : rb.x27 = 40#64) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp - 1264#64 → rb'.x21 = BitVec.ofNat 64 (idx + 1) →
      rb'.x23 = (rb0.sp - 1264#64) + 0x1d8#64 → rb'.x25 = 0x8000000000000002#64 →
      rb'.x27 = 40#64 → rb'.x29 = rb0.sp - 96#64 →
      Reaches onExit
        (if idx + 1 = 8 then bug17Pl.atomAddr bug17MainAtom.id + 0xab0#64
         else bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          ptsToUninit dirPtr 40 ∗ m.Heap pa sa ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        DirOwn m.Block dirPtr pathPtr pathLen .full [] ∗ m.Heap pa sa ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_aa4 := bug17_veneer_none 0xaa4
  refine reaches_ent1 (dirOwn_open_hdr4 m.Block dirPtr pathPtr pathLen [])
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨dirCap, bufPtr, _, hc63, h48, hbuf_nz, _, _⟩
  let rb_in : MachineRegs :=
    { rb with sp := spF, x21 := BitVec.ofNat 64 idx, x23 := spF + 0x1d8#64,
              x25 := 0x8000000000000002#64, x27 := 40#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h21 h23 h25 h27 h29 ⊢; subst hsp h21 h23 h25 h27 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2
  rw [show (spF + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr from hdir,
      bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (ofNat_add_one_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_cbz
    refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap) bufPtr 0#64 pathPtr
      (BitVec.ofNat 64 pathLen) (by sep_frame; exact Entails.rfl) ?_
    have hfinish : ∀ rbA : MachineRegs,
        rbA.sp = spF → rbA.x21 = BitVec.ofNat 64 (idx + 1) → rbA.x23 = spF + 0x1d8#64 →
        rbA.x25 = 0x8000000000000002#64 → rbA.x27 = 40#64 → rbA.x29 = rb0.sp - 96#64 →
        Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xaa8#64)
          (ctx ∗ regsOwn rbA ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
            ptsToUninit dirPtr 40 ∗ m.Heap pa sa ∗ rest) post := by
      intro rbA ha1 ha2 ha3 ha4 ha5 ha6
      let rba_in : MachineRegs :=
        { rbA with sp := spF, x21 := BitVec.ofNat 64 (idx + 1), x23 := spF + 0x1d8#64,
                   x25 := 0x8000000000000002#64, x27 := 40#64, x29 := rb0.sp - 96#64 }
      have heq : rbA = rba_in := by
        cases rbA; dsimp only [rba_in] at ha1 ha2 ha3 ha4 ha5 ha6 ⊢
        subst ha1 ha2 ha3 ha4 ha5 ha6; rfl
      rw [show regsOwn rbA = regsOwn rba_in from congrArg regsOwn heq]; clear heq
      sym_steps 1; sym_branch hbr_8
      · have hne8 : idx + 1 ≠ 8 := by
          intro h8; rw [h8] at hbr_8; simp at hbr_8
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
        have hk' := hk rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
          (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        simp only [hne8, ↓reduceIte] at hk'
        exact reaches_perm hk' (by sep_perm)
      · have heq8 : idx + 1 = 8 := by
          have hb := bne_eq_false_iff_eq.mp hbr_8
          have htn := congrArg BitVec.toNat hb
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; exact htn
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
        have hk' := hk rb' (by rw [hrb']) (by rw [hrb', heq8]) (by rw [hrb'])
          (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        simp only [heq8, ↓reduceIte] at hk'
        exact reaches_perm hk' (by sep_perm)
    unfold DirHeapOwn; sym_open_inv as ⟨_⟩
    by_cases hcap0 : dirCap = 0
    · subst hcap0; simp only [↓reduceIte, AtomSep.emp_sepConj]
      sym_branch hbr_c0
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
      exact reaches_perm (hfinish rbA (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])
        (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])) (by sep_perm)
    · simp only [hcap0, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      unfold DirEntrySliceOwn; rw [AtomSep.emp_sepConj]
      sym_branch hbr_c0
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_c0) hcap0
      · sym_steps 4; rw [lsl48_cap h48]
        have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by
          dsimp [bug17MainStackRem]; omega
        sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (48 * dirCap) pa sa
          bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
        exact reaches_perm (hfinish rbA (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])
          (by rw [hrbA]) (by rw [hrbA]) (by rw [hrbA])) (by sep_perm)

private theorem selfPtr_add16 (sp : BitVec 64) :
    ((sp - 96#64) - 0x28#64) + BitVec.ofNat 64 16 = (sp - 96#64) - 0x18#64 := by bv_omega
private theorem selfPtr_add8 (sp : BitVec 64) :
    (sp - 96#64) - 0x20#64 = ((sp - 96#64) - 0x28#64) + 8#64 := by bv_omega
private theorem selfPtr_eq_spF (sp : BitVec 64) :
    (sp - 96#64) - 0x28#64 = (sp - 1264#64) + 0x468#64 := by bv_omega

set_option maxHeartbeats 3200000 in
private theorem bug17_commit_singleton_tail {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {bufPtr kPtr vPtr buf2 : BitVec 64}
    {idx dirCap cap2 paFin saFin : Nat} {entries : FsPath → Option FsEntry}
    {dirBytes k v : List (BitVec 8)} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 7) (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hval : CommitEntryValid entries dirBytes k v)
    (hcap_fit : dirBytes.length + 1 + k.length ≤ cap2) (hcap_le : cap2 ≤ 8192)
    (hbuf2_nz : buf2 ≠ 0#64) (hbuf2_bnd : buf2.toNat + cap2 ≤ 2 ^ 64)
    (hk_bnd : kPtr.toNat + k.length ≤ 2 ^ 64) (hv_bnd : vPtr.toNat + v.length ≤ 2 ^ 64)
    (hcap1 : 1 ≤ dirCap) (hc63 : dirCap < 2 ^ 63) (h48 : 48 * dirCap < 2 ^ 63)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + 48 * dirCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 1264#64) (h20 : rb.x20 = 48#64) (h21 : rb.x21 = buf2)
    (h22 : rb.x22 = 1#64) (h23 : rb.x23 = BitVec.ofNat 64 cap2)
    (h24 : rb.x24 = BitVec.ofNat 64 (dirBytes.length + 1))
    (h26 : rb.x26 = BitVec.ofNat 64 k.length) (h27 : rb.x27 = bufPtr + 40#64)
    (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ rb' : MachineRegs,
      rb'.sp = rb0.sp - 1264#64 → rb'.x21 = BitVec.ofNat 64 (idx + 1) →
      rb'.x23 = (rb0.sp - 1264#64) + 0x1d8#64 → rb'.x25 = 0x8000000000000002#64 →
      rb'.x27 = 40#64 → rb'.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          fdCredit 1 ∗
          fsEntries .full (updateFsEntries entries
            (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x18#64) 48 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          m.Heap paFin saFin ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x940#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        fdCredit 1 ∗ fsEntries .full entries ∗
        ptsTo ((rb0.sp - 1264#64) + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 ((rb0.sp - 1264#64) + 0x1d8#64)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x38#64) 8 ∗
        ptsTo ((rb0.sp - 1264#64) + 0x40#64) .full (leBytes64 kPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (bufPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
        DirEntryRest m.Block bufPtr kPtr vPtr k v ∗
        ptsToUninit (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
        ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
        m.Block buf2 cap2 ∗ m.Heap paFin saFin ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_94c := bug17_veneer_none 0x94c
  have hven_95c := bug17_veneer_none 0x95c
  have hven_974 := bug17_veneer_none 0x974
  have hven_a74 := bug17_veneer_none 0xa74
  have hven_a88 := bug17_veneer_none 0xa88
  have hven_aa4 := bug17_veneer_none 0xaa4
  rcases hval with ⟨hk_pos, hk_le4096, _, heff_lt, heff_nnul, hv_max, heff_rel, heff_ndir, heff_anc⟩
  have hdir_ne : dirBytes.isEmpty = false := by
    cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_eq : dirEffectivePath dirBytes k = dirBytes ++ [0x2f#8] ++ k := by
    simp [dirEffectivePath, hdir_ne, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes]
  have heff_len : (dirEffectivePath dirBytes k).length = dirBytes.length + 1 + k.length := by
    rw [heff_eq]; simp [List.length_append]; omega
  let rb_in : MachineRegs :=
    { rb with sp := spF, x20 := 48#64, x21 := buf2, x22 := 1#64, x23 := BitVec.ofNat 64 cap2,
              x24 := BitVec.ofNat 64 (dirBytes.length + 1), x26 := BitVec.ofNat 64 k.length,
              x27 := bufPtr + 40#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h20 h21 h22 h23 h24 h26 h27 h29 ⊢
    subst hsp h20 h21 h22 h23 h24 h26 h27 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hd1_bnd : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat =
      buf2.toNat + (dirBytes.length + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  have hu_split : ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1))
      (cap2 - (dirBytes.length + 1)) =
      (ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length ∗
        ptsToUninit ((buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length)
          (cap2 - (dirBytes.length + 1 + k.length))) := by
    conv => lhs; rw [show cap2 - (dirBytes.length + 1) =
      k.length + (cap2 - (dirBytes.length + 1 + k.length)) by omega]
    exact AtomSep.ptsToUninit_add (by omega)
  rw [hu_split]
  sym_steps 3
  have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
  have hmc_dst : (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat +
      (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hd1_bnd, hk_tn]; omega
  have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
  rw [show ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) k.length =
    ptsToUninit (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 k.length).toNat
    by rw [hk_tn]]
  sym_call (AbiCallOk.mono_ctx deps.memcpyCtx
    (memcpy_uninit_sym_ok .full k bug17FullPlacement.cliAll.parse.sym_memcpy))
  sym_open_inv as ⟨_⟩
  sym_steps 3
  have hp_eff : (ptsTo buf2 .full (dirBytes ++ [0x2f#8]) ∗
      ptsTo (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full k) =
      ptsTo buf2 .full (dirEffectivePath dirBytes k) := by
    rw [heff_eq]
    have h := AtomSep.ptsTo_append (addr := buf2) (dq := .full)
      (bs1 := dirBytes ++ [0x2f#8]) (bs2 := k) (by simp [List.length_append]; omega)
    simp only [List.length_append, List.length_singleton] at h; exact h.symm
  have hadd_len : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 k.length =
      BitVec.ofNat 64 (dirEffectivePath dirBytes k).length := by
    rw [heff_len, bv_add_nat64 (by omega)]
  have hwf_stk : 4304 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hbuf2_eff : buf2.toNat + (dirEffectivePath dirBytes k).length ≤ 2 ^ 64 := by
    rw [heff_len]; omega
  refine reaches_rw2 hp_eff (by sep_frame; exact Entails.rfl) ?_; rw [hadd_len]
  sym_call (write_file_ok_sym_ok buf2 vPtr .full .full entries (dirEffectivePath dirBytes k) v
    bug17FullPlacement.cliAll.hrm.io deps.ioCtx)
  sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_wferr
  refine reaches_forget_ptsTo buf2 (dirBytes.length + 1 + k.length)
    (by sep_frame; exact Entails.rfl) heff_len ?_
  rw [show (buf2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 k.length =
      buf2 + BitVec.ofNat 64 (dirBytes.length + 1 + k.length) by
    rw [BitVec.add_assoc, bv_add_nat64 (by omega)]]
  refine reaches_merge_uninit buf2 (dirBytes.length + 1 + k.length)
    (cap2 - (dirBytes.length + 1 + k.length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rw [show (dirBytes.length + 1 + k.length) + (cap2 - (dirBytes.length + 1 + k.length)) = cap2 by omega]
  sym_branch hbr_cbz2
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz2) (by omega)
  · sym_steps 3
    have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by
      dsimp [bug17MainStackRem]; omega
    sym_call (dealloc_no_refund_in_runtime_ctx m buf2 cap2 paFin saFin
      bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
    sym_steps 2; sym_branch hbr_loop_done
    -- `+0xa3c .. +0xa64`: reload spills, free `k`, free `v`, free `bufPtr`
    sym_steps 8
    simp only [readSlice_zero_leBytes64_pair, word64OfBytesLE_leBytes64_pair_0,
               word64OfBytesLE_leBytes64_pair_8]
    have hspills_uninit :
        (ptsTo (spF + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
          ptsTo (spF + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 (spF + 0x1d8#64)) ∗
          ptsTo (spF + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
          ptsToUninit (spF + 0x38#64) 8 ∗
          ptsTo (spF + 0x40#64) .full (leBytes64 kPtr)) ⊢ |==> ptsToUninit (spF + 0x18#64) 48 := by
      rw [AtomSep.ptsToUninit_add (addr := spF + 0x18#64) (m := 8) (n := 40) (by decide),
          show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x20#64) (m := 16) (n := 24) (by decide),
          show (spF + 0x20#64) + 16#64 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x30#64) (m := 8) (n := 16) (by decide),
          show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by rw [BitVec.add_assoc]; rfl,
          AtomSep.ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 8) (by decide),
          show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by rw [BitVec.add_assoc]; rfl]
      change _ ⊢ |==> (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 dirCap)).length ∗
        (ptsToUninit _ (leBytes64 bufPtr ++ leBytes64 (spF + 0x1d8#64)).length ∗
          (ptsToUninit _ (leBytes64 (BitVec.ofNat 64 (idx + 1))).length ∗
            (ptsToUninit _ 8 ∗ ptsToUninit _ (leBytes64 kPtr).length))))
      sep_frame
    refine reaches_bupd_focus hspills_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
    -- Restore `RustVecU8Own` for `(k, v)` then open `(kCap, vCap)` to dealloc both
    rw [← ptsToU64_pair_eq (bufPtr + 8#64),
        show (bufPtr + 8#64) + 8#64 = bufPtr + 16#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    refine reaches_ent1 (dirEntry_restore m.Block bufPtr kPtr vPtr k v)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_ent1 (sepConj_mono (rustVecU8Own_to_vecHeapOwn m.Block bufPtr k)
      (rustVecU8Own_to_vecHeapOwn m.Block (bufPtr + 24#64) v))
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨kCap, kPtr', vCap, vPtr', hk24, hkc63, hv24, hvc63⟩
    rw [show (bufPtr + 24#64) + 8#64 = bufPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
        show (bufPtr + 24#64) + 16#64 = bufPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
    unfold ptsToU64
    -- Helper after freeing `k` (at `+0xa78`)
    have ha78 : ∀ rb78 : MachineRegs,
        rb78.sp = spF → rb78.x20 = bufPtr + 32#64 → rb78.x21 = BitVec.ofNat 64 (idx + 1) →
        rb78.x22 = 1#64 → rb78.x23 = spF + 0x1d8#64 → rb78.x24 = bufPtr →
        rb78.x25 = 0x8000000000000002#64 → rb78.x26 = BitVec.ofNat 64 dirCap →
        rb78.x27 = 40#64 → rb78.x29 = rb0.sp - 96#64 →
        Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xa78#64)
          (ctx ∗ regsOwn rb78 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
            ptsTo bufPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗
            ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr') ∗
            ptsTo (bufPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
            ptsTo (bufPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
            ptsTo (bufPtr + 32#64) .full (leBytes64 vPtr') ∗
            ptsTo (bufPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 v.length)) ∗
            VecHeapOwn m.Block vCap vPtr' v ∗
            ptsToUninit (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
            fdCredit 1 ∗
            fsEntries .full (updateFsEntries entries
              (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
            ptsToUninit (spF + 0x18#64) 48 ∗
            ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
            m.Heap paFin saFin ∗ rest) post := by
      intro rb78 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      let r78 : MachineRegs :=
        { rb78 with sp := spF, x20 := bufPtr + 32#64, x21 := BitVec.ofNat 64 (idx + 1),
                    x22 := 1#64, x23 := spF + 0x1d8#64, x24 := bufPtr,
                    x25 := 0x8000000000000002#64, x26 := BitVec.ofNat 64 dirCap,
                    x27 := 40#64, x29 := rb0.sp - 96#64 }
      have heq : rb78 = r78 := by
        cases rb78; dsimp only [r78] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ⊢
        subst s1 s2 s3 s4 s5 s6 s7 s8 s9 s10; rfl
      rw [show regsOwn rb78 = regsOwn r78 from congrArg regsOwn heq]; clear heq
      -- Helper after freeing `v` (at `+0xa58`)
      have ha58 : ∀ rb58 : MachineRegs,
          rb58.sp = spF → rb58.x20 = bufPtr + 32#64 → rb58.x21 = BitVec.ofNat 64 (idx + 1) →
          rb58.x22 = 1#64 → rb58.x23 = spF + 0x1d8#64 → rb58.x24 = bufPtr →
          rb58.x25 = 0x8000000000000002#64 → rb58.x26 = BitVec.ofNat 64 dirCap →
          rb58.x27 = 40#64 → rb58.x29 = rb0.sp - 96#64 →
          Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xa58#64)
            (ctx ∗ regsOwn rb58 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
              ptsTo bufPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗
              ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr') ∗
              ptsTo (bufPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
              ptsTo (bufPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
              ptsTo (bufPtr + 32#64) .full (leBytes64 vPtr') ∗
              ptsTo (bufPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 v.length)) ∗
              ptsToUninit (bufPtr + 48#64) (48 * (dirCap - 1)) ∗ m.Block bufPtr (48 * dirCap) ∗
              fdCredit 1 ∗
              fsEntries .full (updateFsEntries entries
                (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
              ptsToUninit (spF + 0x18#64) 48 ∗
              ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
              m.Heap paFin saFin ∗ rest) post := by
        intro rb58 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
        let r58 : MachineRegs :=
          { rb58 with sp := spF, x20 := bufPtr + 32#64, x21 := BitVec.ofNat 64 (idx + 1),
                      x22 := 1#64, x23 := spF + 0x1d8#64, x24 := bufPtr,
                      x25 := 0x8000000000000002#64, x26 := BitVec.ofNat 64 dirCap,
                      x27 := 40#64, x29 := rb0.sp - 96#64 }
        have heq58 : rb58 = r58 := by
          cases rb58; dsimp only [r58] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ⊢
          subst t1 t2 t3 t4 t5 t6 t7 t8 t9 t10; rfl
        rw [show regsOwn rb58 = regsOwn r58 from congrArg regsOwn heq58]; clear heq58
        sym_steps 2; sym_branch hbr_sub1
        sym_branch hbr_dcap0
        · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_dcap0) (by omega)
        · have hbuf_uninit :
              (ptsTo bufPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗
                ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr') ∗
                ptsTo (bufPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
                ptsTo (bufPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
                ptsTo (bufPtr + 32#64) .full (leBytes64 vPtr') ∗
                ptsTo (bufPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 v.length)) ∗
                ptsToUninit (bufPtr + 48#64) (48 * (dirCap - 1))) ⊢
              |==> ptsToUninit bufPtr (48 * dirCap) := by
            have h48_eq : 48 * dirCap = 48 + 48 * (dirCap - 1) := by omega
            rw [h48_eq, AtomSep.ptsToUninit_add (addr := bufPtr) (m := 48) (n := 48 * (dirCap - 1)) (by omega),
                AtomSep.ptsToUninit_add (addr := bufPtr) (m := 24) (n := 24) (by decide),
                show bufPtr + BitVec.ofNat 64 24 = bufPtr + 24#64 by rfl]
            have h1 := out24_to_uninit bufPtr (BitVec.ofNat 64 kCap) kPtr' (BitVec.ofNat 64 k.length)
            have h2 := out24_to_uninit (bufPtr + 24#64) (BitVec.ofNat 64 vCap) vPtr' (BitVec.ofNat 64 v.length)
            dsimp only [ptsToU64] at h1 h2
            rw [show (bufPtr + 24#64) + 8#64 = bufPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
                show (bufPtr + 24#64) + 16#64 = bufPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at h2
            refine Entails.trans (by sep_perm : _ ⊢
              ((ptsTo bufPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗
                ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr') ∗
                ptsTo (bufPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length))) ∗
                (ptsTo (bufPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
                ptsTo (bufPtr + 32#64) .full (leBytes64 vPtr') ∗
                ptsTo (bufPtr + 40#64) .full (leBytes64 (BitVec.ofNat 64 v.length)))) ∗
                ptsToUninit (bufPtr + 48#64) (48 * (dirCap - 1))) ?_
            refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _))) ?_
            exact AtomSep.bupd_frame_r _ _
          refine reaches_bupd_focus hbuf_uninit (by sep_frame; exact Entails.rfl) Entails.rfl ?_
          sym_steps 4; rw [lsl48_cap h48]
          sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (48 * dirCap) paFin saFin
            bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
          sym_steps 1; sym_branch hbr_lt8
          · refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb' hrb' => ?_
            exact reaches_perm (hk rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
              (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])) (by sep_perm)
          · exfalso
            have hb := bne_eq_false_iff_eq.mp hbr_lt8
            have htn := congrArg BitVec.toNat hb
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
            change idx + 1 = 8 at htn; omega
      have hv_off0 : (bufPtr + 32#64) + (-8#64) = bufPtr + 24#64 := by bv_omega
      sym_steps 1
      by_cases hvc0 : vCap = 0
      · subst hvc0
        rw [show VecHeapOwn m.Block 0 vPtr' v =
            ⌜v = [] ∧ vPtr' ≠ 0#64 ∧ vPtr'.toNat ≤ 2 ^ 64⌝ by simp [VecHeapOwn]]
        sym_open_inv as ⟨_⟩
        sym_branch hbr_v0
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb58 hrb58 => ?_
        exact reaches_perm (ha58 rb58 (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58])
          (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58])
          (by rw [hrb58]) (by rw [hrb58])) (by sep_perm)
      · sym_branch hbr_v0
        · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_v0) hvc0
        · refine reaches_bupd_focus
            (LibsignalBinary.Proofs.Cli.MainExecParse5.vecHeapOwn_dealloc m.Block hvc0)
            (by sep_frame; exact Entails.rfl)
            (postTarget := ⌜vPtr' ≠ 0#64 ∧ vCap < 2 ^ 63 ∧ vPtr'.toNat + vCap ≤ 2 ^ 64⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun ⟨hv_nz', _, _⟩ => ?_)
          sym_steps 2
          sym_call (dealloc_no_refund_in_runtime_ctx m vPtr' vCap paFin saFin
            bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
          sym_steps 1
          refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb58 hrb58 => ?_
          exact reaches_perm (ha58 rb58 (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58])
            (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58]) (by rw [hrb58])
            (by rw [hrb58]) (by rw [hrb58])) (by sep_perm)
    -- Free `k` at `+0xa64`
    have hk_off0 : (bufPtr + 32#64) + (-32#64) = bufPtr := by bv_omega
    have hk_off8 : (bufPtr + 32#64) + (-24#64) = bufPtr + 8#64 := by bv_omega
    sym_steps 1
    by_cases hkc0 : kCap = 0
    · subst hkc0
      rw [show VecHeapOwn m.Block 0 kPtr' k =
          ⌜k = [] ∧ kPtr' ≠ 0#64 ∧ kPtr'.toNat ≤ 2 ^ 64⌝ by simp [VecHeapOwn]]
      sym_open_inv as ⟨_⟩
      sym_branch hbr_k0
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb78 hrb78 => ?_
      exact reaches_perm (ha78 rb78 (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78])
        (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78])
        (by rw [hrb78]; dsimp only; decide) (by rw [hrb78])) (by sep_perm)
    · sym_branch hbr_k0
      · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_k0) hkc0
      · refine reaches_bupd_focus
          (LibsignalBinary.Proofs.Cli.MainExecParse5.vecHeapOwn_dealloc m.Block hkc0)
          (by sep_frame; exact Entails.rfl)
          (postTarget := ⌜kPtr' ≠ 0#64 ∧ kCap < 2 ^ 63 ∧ kPtr'.toNat + kCap ≤ 2 ^ 64⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun ⟨hk_nz', _, _⟩ => ?_)
        sym_steps 2
        sym_call (dealloc_no_refund_in_runtime_ctx m kPtr' kCap paFin saFin
          bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb78 hrb78 => ?_
        exact reaches_perm (ha78 rb78 (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78])
          (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78]) (by rw [hrb78])
          (by rw [hrb78]; dsimp only; decide) (by rw [hrb78])) (by sep_perm)

set_option maxHeartbeats 3200000 in
private theorem bug17_commit_dir_singleton {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {dirPtr pathPtr : BitVec 64} {idx pa sa : Nat}
    {dirBytes k v : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hidx : idx < 7) (hdir : ((rb0.sp - 1264#64) + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr)
    (hdir_pos : 1 ≤ dirBytes.length) (hdir_le : dirBytes.length ≤ 32)
    (hpath_bnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hctx_dir : ctx ⊢ ptsTo pathPtr .discarded dirBytes)
    (hval : CommitEntryValid entries dirBytes k v)
    (hphys : COMMIT_ENTRY_PHYS ≤ pa) (hslots : COMMIT_ENTRY_SLOTS ≤ sa)
    (hsp : rb.sp = rb0.sp - 1264#64) (h21 : rb.x21 = BitVec.ofNat 64 idx)
    (h23 : rb.x23 = (rb0.sp - 1264#64) + 0x1d8#64) (h25 : rb.x25 = 0x8000000000000002#64)
    (h27 : rb.x27 = 40#64) (h29 : rb.x29 = rb0.sp - 96#64)
    (hk : ∀ (rb' : MachineRegs) (pa' sa' : Nat),
      pa - COMMIT_ENTRY_PHYS ≤ pa' → sa - COMMIT_ENTRY_SLOTS ≤ sa' →
      rb'.sp = rb0.sp - 1264#64 → rb'.x21 = BitVec.ofNat 64 (idx + 1) →
      rb'.x23 = (rb0.sp - 1264#64) + 0x1d8#64 → rb'.x25 = 0x8000000000000002#64 →
      rb'.x27 = 40#64 → rb'.x29 = rb0.sp - 96#64 →
      Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
          fdCredit 1 ∗
          fsEntries .full (updateFsEntries entries
            (normalizePath (cStringOfBytes (dirEffectivePath dirBytes k))) (some (.file v))) ∗
          ptsToUninit ((rb0.sp - 1264#64) + 0x18#64) 48 ∗
          ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
          ptsToUninit dirPtr 40 ∗
          ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
          m.Heap pa' sa' ∗ rest) post) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x888#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        fdCredit 1 ∗ fsEntries .full entries ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x18#64) 48 ∗
        ptsTo ((rb0.sp - 1264#64) + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        DirOwn m.Block dirPtr pathPtr dirBytes.length .full [(k, v)] ∗
        ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        m.Heap pa sa ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_8d4 := bug17_veneer_none 0x8d4
  have hven_8e0 := bug17_veneer_none 0x8e0
  have hven_8f4 := bug17_veneer_none 0x8f4
  have hven_914 := bug17_veneer_none 0x914
  have hven_99c := bug17_veneer_none 0x99c
  have hk_pos := hval.1; have hk_le4096 := hval.2.1
  have hdir_ne : dirBytes.isEmpty = false := by
    cases dirBytes with | nil => simp at hdir_pos | cons _ _ => rfl
  have heff_lt4096 : dirBytes.length + 1 + k.length < 4096 := by
    have h := hval.2.2.2.1
    simp [dirEffectivePath, hdir_ne, LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes] at h; omega
  refine reaches_ent1 (dirOwn_open_hdr4 m.Block dirPtr pathPtr dirBytes.length [(k, v)])
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨dirCap, bufPtr, hle_cap, hc63, h48, hbuf_nz, _, hbuf_bnd⟩
  simp only [List.length_singleton] at hle_cap ⊢
  have hcap_ne : dirCap ≠ 0 := by omega
  unfold DirHeapOwn; simp only [hcap_ne, ↓reduceIte, List.length_singleton]
  sym_open_inv as ⟨_⟩
  simp only [DirEntrySliceOwn, AtomSep.sepConj_emp]
  refine reaches_ent1 (dirEntry_borrow m.Block bufPtr k v) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  have hkpair : (ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (bufPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length))) =
      ptsTo (bufPtr + 8#64) .full (leBytes64 kPtr ++ leBytes64 (BitVec.ofNat 64 k.length)) := by
    rw [show bufPtr + 16#64 = (bufPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    exact ptsToU64_pair_eq (bufPtr + 8#64) _ _
  refine reaches_rw2 hkpair (by sep_frame; exact Entails.rfl) ?_
  have hu48_split : ptsToUninit (spF + 0x18#64) 48 =
      (ptsToUninit (spF + 0x18#64) 16 ∗ ptsToUninit (spF + 0x28#64) 16 ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 8) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x18#64) (m := 16) (n := 32) (by decide),
        show (spF + 0x18#64) + 16#64 = spF + 0x28#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x28#64) (m := 16) (n := 16) (by decide),
        show (spF + 0x28#64) + 16#64 = spF + 0x38#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 8) (by decide),
        show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu48_split]
  let rb_in : MachineRegs :=
    { rb with sp := spF, x21 := BitVec.ofNat 64 idx, x23 := spF + 0x1d8#64,
              x25 := 0x8000000000000002#64, x27 := 40#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h21 h23 h25 h27 h29 ⊢; subst hsp h21 h23 h25 h27 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 2
  rw [show (spF + 0x1d8#64) + BitVec.ofNat 64 idx * 40#64 = dirPtr from hdir,
      bv_add_nat64 (a := idx) (b := 1) (by omega)]
  sym_steps 2; sym_branch hbr_cmn
  · exact absurd (beq_iff_eq.mp hbr_cmn) (ofNat_add_one_ne_zero hc63)
  · sym_steps 1; sym_branch hbr_cbz
    sym_steps 3; sym_branch hbr_d0
    · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_d0) (by omega)
    · sym_branch hbr_tbnz
      · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
      · sym_steps 7
        refine reaches_forget_dirHdr40 dirPtr (BitVec.ofNat 64 dirCap) bufPtr 1#64 pathPtr
          (BitVec.ofNat 64 dirBytes.length) (by sep_frame; exact Entails.rfl) ?_
        -- `rust_no_alloc_shim` + `rust_alloc(dirBytes.length, 1)`
        sym_call (deps.runtime.rust_no_alloc_shim_ok deps.runtimeCtx)
        sym_steps 2
        have hd_tn : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hmp_d := mallocPhysCost_le_io_step (show dirBytes.length ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
        have hms_d := mallocSlotsCost_le_io_step dirBytes.length
        have halloc_stk : m.mallocStackNeed ≤ bug17MainStackRem m rstk := by
          dsimp [bug17MainStackRem]; omega
        have hal_1 : 1 ≤ (BitVec.ofNat 64 dirBytes.length).toNat := by rw [hd_tn]; omega
        have hal_max : (BitVec.ofNat 64 dirBytes.length).toNat ≤ MAX_MALLOC_REQ := by
          rw [hd_tn]; exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
        have hal_al : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤
            (BitVec.ofNat 64 dirBytes.length).toNat := by rw [hd_tn]; change 1 ≤ _; omega
        have hal_p : mallocPhysCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ pa := by
          rw [hd_tn]; dsimp [COMMIT_ENTRY_PHYS] at hphys; omega
        have hal_s : mallocSlotsCost (BitVec.ofNat 64 dirBytes.length).toNat ≤ sa := by
          rw [hd_tn]; dsimp [COMMIT_ENTRY_SLOTS] at hslots; omega
        sym_call (deps.runtime.rust_alloc_ok m pa sa deps.runtimeCtx deps.mallocCtx)
        let buf0 := rb_ret.x0
        sym_open_inv as ⟨hbuf0_nz, _, _, hbuf0_bnd⟩
        rw [hd_tn] at hbuf0_bnd ⊢
        let pa1 := pa - mallocPhysCost dirBytes.length
        let sa1 := sa - mallocSlotsCost dirBytes.length
        sym_branch hbr_oom
        · exact absurd (beq_iff_eq.mp hbr_oom) hbuf0_nz
        · sym_steps 3
          -- `memcpy(buf0, pathPtr, dirBytes.length)`
          refine reaches_add_ro (P := True) (AtomSep.pure_intro trivial) hctx_dir fun _ => ?_
          have htoD : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢ ctx := sepConj_elim_left _ _
          have hcodeD : (ctx ∗ ptsTo pathPtr .discarded dirBytes) ⊢
              CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans htoD hcode
          have hmc_stk : (0 : Nat) ≤ bug17MainStackRem m rstk := Nat.zero_le _
          have hmc_dst : buf0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by
            rw [hd_tn]; exact hbuf0_bnd
          have hmc_src : pathPtr.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by
            rw [hd_tn]; exact hpath_bnd
          rw [show ptsToUninit buf0 dirBytes.length =
            ptsToUninit buf0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hd_tn]]
          sym_call (AbiCallOk.mono_ctx (Entails.trans htoD deps.memcpyCtx)
            (memcpy_uninit_sym_ok .discarded dirBytes bug17FullPlacement.cliAll.parse.sym_memcpy))
          sym_open_inv as ⟨_⟩
          refine reaches_drop_ro ?_
          refine reaches_forget_ptsTo (spF + 0x38#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
          -- Repack spills `(dirCap, bufPtr)` + `(spF+0x1d8, idx+1)` into `(dirCap)` + `(bufPtr ++ spF+0x1d8)` + `(idx+1)`
          have hrepack :
              (ptsTo (spF + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap) ++ leBytes64 bufPtr) ∗
                ptsTo (spF + 0x28#64) .full (leBytes64 (spF + 0x1d8#64) ++ leBytes64 (BitVec.ofNat 64 (idx + 1)))) =
              (ptsTo (spF + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 dirCap)) ∗
                ptsTo (spF + 0x20#64) .full (leBytes64 bufPtr ++ leBytes64 (spF + 0x1d8#64)) ∗
                ptsTo (spF + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1)))) := by
            rw [← ptsToU64_pair_eq (spF + 0x18#64), ← ptsToU64_pair_eq (spF + 0x28#64),
                ← ptsToU64_pair_eq (spF + 0x20#64)]
            unfold ptsToU64
            rw [show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by rw [BitVec.add_assoc]; rfl,
                show (spF + 0x20#64) + 8#64 = spF + 0x28#64 by rw [BitVec.add_assoc]; rfl,
                show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by rw [BitVec.add_assoc]; rfl]
            simp only [AtomSep.sepConj_assoc]
          refine reaches_rw2 hrepack (by sep_frame; exact Entails.rfl) ?_
          -- `do_reserve_and_handle` #1 (`dirBytes.length`, `+1`)
          have hself_split : ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ⊢
              ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 16 ∗
                ptsToUninit ((rb0.sp - 96#64) - 0x18#64) 8 := by
            rw [AtomSep.ptsToUninit_add (addr := (rb0.sp - 96#64) - 0x28#64) (m := 16) (n := 8) (by decide),
                selfPtr_add16 rb0.sp]
            exact Entails.rfl
          refine reaches_ent1 hself_split (by sep_frame; exact Entails.rfl) ?_
          sym_steps 7
          rw [← selfPtr_add16 rb0.sp, show BitVec.ofNat 64 16 = 16#64 from rfl,
              ← ptsToU64_pair_eq ((rb0.sp - 96#64) - 0x28#64)]
          let cap1 := rawVecGrowCapGen 1 dirBytes.length (dirBytes.length + 1)
          have hcap1_le64 : cap1 ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
          have hcap1_ge : dirBytes.length + 1 ≤ cap1 :=
            rawVecGrowCapGen_ge_req 1 dirBytes.length (dirBytes.length + 1)
          have hmp_c1 := reallocPhysCost_le_io_step (show cap1 ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
          have hms_c1 := reallocSlotsCost_le_io_step cap1
          have hdr1_eq : rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) = cap1 := by
            rw [hd_tn]; rfl
          have hdr_stk : 112 + Nat.max 64 m.reallocStackNeed ≤ bug17MainStackRem m rstk := by
            unfold Nat.max; dsimp [bug17MainStackRem]; omega
          have hself_bnd : ((rb0.sp - 96#64) - 0x28#64).toNat + 16 ≤ 2 ^ 64 := by
            dsimp [bug17MainStackNeed] at hsp0_bnd; bv_omega
          have hdr1_max : 1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ≤ MAX_MALLOC_REQ := by
            rw [hdr1_eq, Nat.one_mul]
            exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
          have hdr1_p : reallocPhysCost (1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ pa1 := by
            rw [hdr1_eq, Nat.one_mul]; dsimp [pa1, COMMIT_ENTRY_PHYS] at *; omega
          have hdr1_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 dirBytes.length
              ((BitVec.ofNat 64 dirBytes.length).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤ sa1 := by
            rw [hdr1_eq, Nat.one_mul]; dsimp [sa1, COMMIT_ENTRY_SLOTS] at *; omega
          rw [show m.Block buf0 dirBytes.length =
            (ptsToUninit (buf0 + BitVec.ofNat 64 dirBytes.length) (1 * dirBytes.length - dirBytes.length) ∗
              m.Block buf0 (1 * dirBytes.length)) by simp [AtomSep.ptsToUninit_zero, AtomSep.emp_sepConj]]
          have hcall_dr1 := cli_do_reserve_grow_atom_ok m ((rb0.sp - 96#64) - 0x28#64) buf0
            1 1 dirBytes.length dirBytes pa1 sa1
            bug17FullPlacement.cliAll.parse deps.parseCtx deps.runtimeCtx deps.mallocCtx
          rw [← bug17_addr_doReserve] at hcall_dr1
          sym_call hcall_dr1
          sym_open_inv as ⟨buf1, hbuf1_nz, _, _, hbuf1_bnd⟩
          rw [hdr1_eq, Nat.one_mul] at hbuf1_bnd; rw [hdr1_eq, Nat.one_mul, Nat.one_mul]
          let pa2 := pa1 - reallocPhysCost cap1 +
            VerifiedLibraries.Mallocng.Pure.freePhysRefund dirBytes.length
          let sa2 := sa1 - reallocSlotsCost cap1
          have hp16_1 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf1) ∗
              ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 dirBytes.length))) =
              ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full
                (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 dirBytes.length)) := by
            rw [show ((rb0.sp - 96#64) - 0x28#64) + 16#64 = (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by
                  rw [BitVec.add_assoc]; rfl]
            exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
          have hu1_split : ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) =
              (ptsToUninit (buf1 + BitVec.ofNat 64 dirBytes.length) 1 ∗
                ptsToUninit (buf1 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap1 - (dirBytes.length + 1))) := by
            conv => lhs; rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega]
            rw [AtomSep.ptsToUninit_add (by omega), BitVec.add_assoc, bv_add_nat64 (by omega)]
          unfold ptsToU64 at *; rw [hu1_split]
          refine reaches_rw2 hp16_1 (by sep_frame; exact Entails.rfl) ?_
          rw [← selfPtr_add8 rb0.sp]
          sym_steps 5; rw [selfPtr_add8 rb0.sp, ← hp16_1, selfPtr_add16 rb0.sp]
          sym_steps 3
          have hslash_join : (ptsTo buf1 .full dirBytes ∗
              ptsTo (buf1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
              ptsTo buf1 .full (dirBytes ++ [0x2f#8]) :=
            (AtomSep.ptsTo_append (addr := buf1) (dq := .full) (bs1 := dirBytes)
              (bs2 := [0x2f#8]) (by simp; omega)).symm
          refine reaches_rw2 hslash_join (by sep_frame; exact Entails.rfl) ?_
          have hd1_add : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) :=
            bv_add_nat64 (by omega)
          have hrem_sub : BitVec.ofNat 64 cap1 - (BitVec.ofNat 64 dirBytes.length + 1#64) =
              BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by
            rw [hd1_add, bv_sub_of_le64 (by omega) hcap1_ge]
          have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          sym_branch hbr_hi
          · -- Branch 1: `k.length > cap1 - (d + 1)` → `do_reserve_and_handle` #2 at `+0x988`
            sym_steps 5
            let cap2 := rawVecGrowCapGen 1 cap1 ((dirBytes.length + 1) + k.length)
            have hcap2_le : cap2 ≤ 8192 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
            have hcap2_fit : dirBytes.length + 1 + k.length ≤ cap2 :=
              rawVecGrowCapGen_ge_req 1 cap1 ((dirBytes.length + 1) + k.length)
            have hmp_c2 := reallocPhysCost_le_io_step (show cap2 ≤ FILE_CAP by dsimp [FILE_CAP]; omega)
            have hms_c2 := reallocSlotsCost_le_io_step cap2
            have hd1_tn : (BitVec.ofNat 64 (dirBytes.length + 1)).toNat = dirBytes.length + 1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hdr2_eq : rawVecGrowCapGen 1 cap1
                ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) = cap2 := by
              rw [hd1_add, hd1_tn, hk_tn]
            have hdr2_max : 1 * rawVecGrowCapGen 1 cap1
                ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat) ≤
                MAX_MALLOC_REQ := by
              rw [hdr2_eq, Nat.one_mul]
              exact Nat.le_trans (by dsimp [FILE_CAP]; omega) file_cap_le_max_malloc_req
            have hdr2_p : reallocPhysCost (1 * rawVecGrowCapGen 1 cap1
                ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ pa2 := by
              rw [hdr2_eq, Nat.one_mul]; dsimp [pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega
            have hdr2_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 cap1
                ((BitVec.ofNat 64 dirBytes.length + 1#64).toNat + (BitVec.ofNat 64 k.length).toNat)) ≤ sa2 := by
              rw [hdr2_eq, Nat.one_mul]; dsimp [sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega
            have hdr2_len : (dirBytes ++ [0x2f#8]).length ≤ 1 * cap1 := by
              simp [List.length_append]; omega
            rw [show cap1 - (dirBytes.length + 1) = 1 * cap1 - (dirBytes.length + 1) by rw [Nat.one_mul],
                show m.Block buf1 cap1 = m.Block buf1 (1 * cap1) by rw [Nat.one_mul],
                ← selfPtr_add16 rb0.sp]
            have hcall_dr2 := cli_do_reserve_grow_atom_ok m ((rb0.sp - 96#64) - 0x28#64) buf1
              1 1 cap1 (dirBytes ++ [0x2f#8]) pa2 sa2
              bug17FullPlacement.cliAll.parse deps.parseCtx deps.runtimeCtx deps.mallocCtx
            rw [← bug17_addr_doReserve] at hcall_dr2
            sym_call hcall_dr2
            sym_open_inv as ⟨buf2, hbuf2_nz, _, _, hbuf2_bnd⟩
            rw [hdr2_eq, Nat.one_mul] at hbuf2_bnd; rw [hdr2_eq, Nat.one_mul, Nat.one_mul]
            let pa3 := pa2 - reallocPhysCost cap2 +
              VerifiedLibraries.Mallocng.Pure.freePhysRefund cap1
            let sa3 := sa2 - reallocSlotsCost cap2
            have hp16_2 : (ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full (leBytes64 buf2) ∗
                ptsTo (((rb0.sp - 96#64) - 0x28#64) + 16#64) .full
                  (leBytes64 (BitVec.ofNat 64 dirBytes.length + 1#64))) =
                ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full
                  (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1))) := by
              rw [hd1_add, show ((rb0.sp - 96#64) - 0x28#64) + 16#64 =
                    (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
              exact ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64) _ _
            unfold ptsToU64 at *; refine reaches_rw2 hp16_2 (by sep_frame; exact Entails.rfl) ?_
            rw [← selfPtr_add8 rb0.sp]; sym_steps 3; rw [selfPtr_add8 rb0.sp]
            have hrv24 :
                (ptsTo ((rb0.sp - 96#64) - 0x28#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
                  ptsTo (((rb0.sp - 96#64) - 0x28#64) + 8#64) .full
                    (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 (dirBytes.length + 1)))) ⊢
                |==> ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 := by
              rw [← ptsToU64_pair_eq (((rb0.sp - 96#64) - 0x28#64) + 8#64)]
              dsimp only [ptsToU64]
              rw [show (((rb0.sp - 96#64) - 0x28#64) + 8#64) + 8#64 =
                    ((rb0.sp - 96#64) - 0x28#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
              exact out24_to_uninit ((rb0.sp - 96#64) - 0x28#64) _ _ _
            refine reaches_bupd_focus hrv24 (by sep_frame; exact Entails.rfl) Entails.rfl ?_
            refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_
            exact reaches_perm
              (bug17_commit_singleton_tail deps hsp0_al hsp0_bnd hidx hdir_pos hdir_le hval
                hcap2_fit hcap2_le hbuf2_nz hbuf2_bnd hk_bnd hv_bnd hle_cap hc63 h48 hbuf_nz hbuf_bnd
                (rb := rbT) (paFin := pa3) (saFin := sa3)
                (by rw [hrbT]) (by rw [hrbT]; dsimp only; decide) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
                (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
                (rest := ptsToUninit dirPtr 40 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ rest)
                fun rb' a1 a2 a3 a4 a5 a6 => reaches_perm
                  (hk rb' pa3 sa3 (by dsimp [pa3, pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega)
                    (by dsimp [sa3, sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega) a1 a2 a3 a4 a5 a6)
                  (by sep_perm))
              (by sep_perm)
          · -- Branch 2: `k.length ≤ cap1 - (d + 1)`
            have hk_fit : dirBytes.length + 1 + k.length ≤ cap1 := by
              rw [hrem_sub] at hbr_hi; simp only [decide_eq_false_iff_not] at hbr_hi
              rw [BitVec.lt_def, hk_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hbr_hi
              omega
            sym_branch hbr_cbz_k
            · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_cbz_k) (by omega)
            · rw [← selfPtr_add16 rb0.sp]
              refine reaches_forget_vecHdr24 ((rb0.sp - 96#64) - 0x28#64) (BitVec.ofNat 64 cap1)
                buf1 (BitVec.ofNat 64 dirBytes.length + 1#64) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbT hrbT => ?_
              exact reaches_perm
                (bug17_commit_singleton_tail deps hsp0_al hsp0_bnd hidx hdir_pos hdir_le hval
                  hk_fit (by omega) hbuf1_nz hbuf1_bnd hk_bnd hv_bnd hle_cap hc63 h48 hbuf_nz hbuf_bnd
                  (rb := rbT) (paFin := pa2) (saFin := sa2)
                  (by rw [hrbT]) (by rw [hrbT]; dsimp only; decide) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
                  (by rw [hrbT]; exact hd1_add) (by rw [hrbT]) (by rw [hrbT]) (by rw [hrbT])
                  (rest := ptsToUninit dirPtr 40 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗ rest)
                  fun rb' a1 a2 a3 a4 a5 a6 => reaches_perm
                    (hk rb' pa2 sa2 (by dsimp [pa2, pa1, COMMIT_ENTRY_PHYS] at *; omega)
                      (by dsimp [sa2, sa1, COMMIT_ENTRY_SLOTS] at *; omega) a1 a2 a3 a4 a5 a6)
                    (by sep_perm))
                (by sep_perm)

/-! ## 4. Stage C (`+0xab0 .. +0x1040`): Post-Commit Exfiltration & `panic_fmt` Abort -/

private theorem vecHeapOwn_borrow_ptsTo (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    VecHeapOwn block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs ∗
        (ptsTo ptr .full bs -∗ VecHeapOwn block cap ptr bs) := by
  unfold VecHeapOwn
  apply pure_sepConj_elim_left; rintro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left (by omega) ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs
    simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
    refine AtomSep.sepImp_intro ?_
    rw [AtomSep.sepConj_emp]
    exact pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full bs ∗
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ?_
    refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
    exact pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ (by sep_perm)

private theorem rustVecU8Buf_borrow_ptsTo (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs ∗
        (ptsTo ptr .full bs -∗ RustVecU8Buf block cap ptr bs) := by
  unfold RustVecU8Buf
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    refine AtomSep.pure_elim fun ⟨hbs, hnz⟩ => ?_; subst hbs
    refine pure_sepConj_intro_left (by have := ptr.isLt; simp; omega) ?_
    rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
    refine AtomSep.sepImp_intro ?_
    rw [AtomSep.sepConj_emp]; exact AtomSep.pure_intro ⟨rfl, hnz⟩
  · simp only [hc, ↓reduceIte]
    apply pure_sepConj_elim_left; intro hp
    refine pure_sepConj_intro_left (by omega) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full bs ∗
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap)) ?_
    refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
    exact pure_sepConj_intro_left hp (by sep_perm)

set_option maxHeartbeats 2400000 in
private theorem bug17_post_commit_exfil_panic {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {outPtr inPtr tp envpPtr : BitVec 64}
    {outCap inCap pa sa : Nat} {lseFlag : BitVec 8}
    {outBs stdinBs ikBs prevOut : List (BitVec 8)}
    {entries' : FsPath → Option FsEntry} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hplPh : PanicHookPlacement bug17Pl) (hplEx : PanicHookExtraPlacement bug17Pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx bug17Pl) (hctxEx : ctx ⊢ PanicHookExtraCtx bug17Pl)
    (htp : ctx ⊢ AtomSep.tpidrOwn .discarded tp)
    (htid : ctx ⊢ AtomSep.ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron bug17Pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (bug17Pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64))
    (hik_file : entries' (normalizePath (cStringOfBytes idKeyPairFileBytes)) = some (.file ikBs))
    (hik_anc : ancestorWalkErrno? { entries := entries' } (cStringOfBytes idKeyPairFileBytes) = none)
    (hik_le : ikBs.length ≤ FILE_CAP)
    (hout_lt : outBs.length < 2 ^ 64) (hin_lt : stdinBs.length < 2 ^ 64)
    (hphys : IO_CALL_PHYS ≤ pa) (hslots : IO_CALL_SLOTS ≤ sa)
    (hsp : rb.sp = rb0.sp - 1264#64) (h21 : rb.x21 = 8#64)
    (h25 : rb.x25 = 0x8000000000000002#64) (h29 : rb.x29 = rb0.sp - 96#64) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0xab0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1264#64) (bug17MainStackRem m rstk) ∗
        ptsTo (rb0.sp - 1264#64) .full (leBytes64 (BitVec.ofNat 64 outBs.length)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x10#64) .full (leBytes64 outPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x58#64) .full (leBytes64 inPtr) ∗
        ptsTo ((rb0.sp - 1264#64) + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
        ptsToUninit ((rb0.sp - 1264#64) + 0x1c8#64) 24 ∗
        VecHeapOwn m.Block outCap outPtr outBs ∗
        RustVecU8Buf m.Block inCap inPtr stdinBs ∗
        fdCredit 1 ∗ fsEntries .full entries' ∗ stdoutStream prevOut ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full entries') -∗
            PanicHookAbortPreAny onExit bug17Pl tp) ∗
        m.Heap pa sa ∗ rest) post := by
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  have hcode := deps.codeMain
  have hven_f64 := bug17_veneer_none 0xf64
  have hven_ff0 := bug17_veneer_none 0xff0
  have hven_1008 := bug17_veneer_none 0x1008
  have hven_101c := bug17_veneer_none 0x101c
  have hven_1028 := bug17_veneer_none 0x1028
  have hven_1040 := bug17_veneer_none 0x1040
  let rb_in : MachineRegs :=
    { rb with sp := spF, x21 := 8#64, x25 := 0x8000000000000002#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h21 h25 h29 ⊢; subst hsp h21 h25 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  -- `+0xab0 -> +0xc30 -> +0xf50`
  sym_steps 3; sym_branch hbr_eq8
  sym_steps 2; sym_branch hbr_w20
  -- `write_stdout(outPtr, outBs.length)` at `+0xf64`
  refine reaches_ent1 (vecHeapOwn_borrow_ptsTo m.Block outCap outPtr outBs)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hout_bnd⟩
  sym_steps 2
  have hws_stk : 96 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have hout_tn : (BitVec.ofNat 64 outBs.length).toNat = outBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout_lt]
  sym_call (write_stdout_sym_ok outPtr .full outBs prevOut bug17FullPlacement.cliAll.hrm.io deps.ioCtx)
  sym_open_inv as ⟨hx0_ws1⟩; rw [hx0_ws1]
  -- `+0xf68 .. +0xf80`: `cmp x25, 0x8000000000000002` (eq!) and `tbz w0, #0, +0xfe0` (taken!)
  sym_steps 5; sym_branch hbr_ne_send
  sym_branch hbr_tbz_ok
  -- `+0xfe0 .. +0xff0`: `read_file("identity-key-pair", 17)` with `sret = spF + 0x1c8`
  have hro17 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_17Atom idKeyPairFileBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  refine reaches_add_ro hro17.1 hro17.2 fun h17_bnd => ?_
  have hto17_0 : (ctx ∗ ptsTo (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      .discarded idKeyPairFileBytes) ⊢ ctx := sepConj_elim_left _ _
  have hcode17_0 : (ctx ∗ ptsTo (bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      .discarded idKeyPairFileBytes) ⊢ CodeAtomLoaded bug17MainAtom bug17Pl :=
    Entails.trans hto17_0 hcode
  sym_steps 4
  rw [show (0x204458#64 : BitVec 64) =
      bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id by decide,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 17#64) = 17#64 by decide]
  clear hto17_0 hcode17_0
  generalize bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id = p17 at h17_bnd ⊢
  have hto17 : (ctx ∗ ptsTo p17 .discarded idKeyPairFileBytes) ⊢ ctx := sepConj_elim_left _ _
  have hcode17 : (ctx ∗ ptsTo p17 .discarded idKeyPairFileBytes) ⊢ CodeAtomLoaded bug17MainAtom bug17Pl :=
    Entails.trans hto17 hcode
  obtain ⟨h1c8_nz, h1c8_al, h1c8_bnd⟩ := spF1264_off_props 0x1c8 24 hspF_al hspF_ge hspF_bnd
  change spF + 0x1c8#64 ≠ 0#64 at h1c8_nz
  change (spF + 0x1c8#64).toNat % 8 = 0 at h1c8_al
  change (spF + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 at h1c8_bnd
  have hrf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤
      bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
  have h17_valid : ValidRelFilePath (cStringOfBytes idKeyPairFileBytes) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h17_nnul : 0#8 ∉ idKeyPairFileBytes := by decide
  sym_call (AbiCallOk.mono_ctx hto17
    (read_file_existing_sym_ok m (spF + 0x1c8#64) p17 .full .discarded
      entries' idKeyPairFileBytes ikBs pa sa
      bug17FullPlacement.cliAll.hrm.io deps.ioCtx deps.mallocCtx))
  refine reaches_drop_ro ?_
  simp only [hik_le, ↓reduceIte]
  sym_open_inv as ⟨ikCap, ikPtr, pa1, sa1, hikCap_le, _, _⟩
  unfold ptsToU64 at *
  refine reaches_join_pair (spF + 0x1d0#64) (spF + 0x1d8#64) ikPtr (BitVec.ofNat 64 ikBs.length)
    (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_
  sym_steps 2; sym_branch hbr_ik_err
  · exact absurd (beq_iff_eq.mp hbr_ik_err)
      (ofNat_add_one_ne_zero (by dsimp [FILE_CAP] at hikCap_le; omega))
  · -- `write_stdout(ikPtr, ikBs.length)` at `+0x1008`
    refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block ikCap ikPtr ikBs)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨hik_bnd⟩
    sym_steps 2
    have hik_tn : (BitVec.ofNat 64 ikBs.length).toNat = ikBs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [FILE_CAP] at hik_le; omega)]
    sym_call (write_stdout_sym_ok ikPtr .full ikBs (prevOut ++ outBs)
      bug17FullPlacement.cliAll.hrm.io deps.ioCtx)
    sym_open_inv as ⟨_⟩
    -- Restore `RustVecU8Buf` for `ik`, then optional `dealloc(ik)` at `+0x100c .. +0x101c`
    refine reaches_ent1 (AtomSep.sepImp_mp (ptsTo ikPtr .full ikBs) (RustVecU8Buf m.Block ikCap ikPtr ikBs))
      (by sep_frame; exact Entails.rfl) ?_
    -- Continuation at `+0x1020`: `write_stdout(inPtr, stdinBs.length)` → `panic_fmt`
    have h1020 : ∀ rb20 : MachineRegs, rb20.sp = spF →
        Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id + 0x1020#64)
          (ctx ∗ regsOwn rb20 ∗ StackBelow spF (bug17MainStackRem m rstk) ∗
            ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
            ptsTo (spF + 0x58#64) .full (leBytes64 inPtr) ∗
            RustVecU8Buf m.Block inCap inPtr stdinBs ∗
            fsEntries .full entries' ∗ stdoutStream (prevOut ++ outBs ++ ikBs) ∗
            (∀ₛ outNow : List (BitVec 8),
              ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
              (stdoutStream outNow ∗ fsEntries .full entries') -∗
                PanicHookAbortPreAny onExit bug17Pl tp) ∗
            rest) post := by
      intro rb20 hsp20
      let r20 : MachineRegs := { rb20 with sp := spF }
      have heq20 : rb20 = r20 := by cases rb20; dsimp only [r20] at hsp20 ⊢; subst hsp20; rfl
      rw [show regsOwn rb20 = regsOwn r20 from congrArg regsOwn heq20]; clear heq20
      refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block inCap inPtr stdinBs)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨hin_bnd⟩
      sym_steps 2
      have hin_tn : (BitVec.ofNat 64 stdinBs.length).toNat = stdinBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin_lt]
      sym_call (write_stdout_sym_ok inPtr .full stdinBs (prevOut ++ outBs ++ ikBs)
        bug17FullPlacement.cliAll.hrm.io deps.ioCtx)
      sym_open_inv as ⟨_⟩
      -- Apply abort-pre wand + attach `PanicLocationAt` + call `panic_fmt_static_any_ok`!
      have habort_ent :
          ((∀ₛ outNow : List (BitVec 8),
              ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
              (stdoutStream outNow ∗ fsEntries .full entries') -∗
                PanicHookAbortPreAny onExit bug17Pl tp) ∗
            stdoutStream (prevOut ++ outBs ++ ikBs ++ stdinBs) ∗ fsEntries .full entries') ⊢
          PanicHookAbortPreAny onExit bug17Pl tp := by
        refine Entails.trans (sepConj_mono_left _
          (AtomSep.sepForall_elim _ (prevOut ++ outBs ++ ikBs ++ stdinBs))) ?_
        have h1 : (⌜prevOut ++ outBs ++ ikBs ++ stdinBs = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
            (stdoutStream (prevOut ++ outBs ++ ikBs ++ stdinBs) ∗ fsEntries .full entries') -∗
              PanicHookAbortPreAny onExit bug17Pl tp) ⊢
            ((stdoutStream (prevOut ++ outBs ++ ikBs ++ stdinBs) ∗ fsEntries .full entries') -∗
              PanicHookAbortPreAny onExit bug17Pl tp) := by
          rw [← AtomSep.sepConj_emp (⌜_⌝ -∗ _)]
          exact Entails.trans (sepConj_mono Entails.rfl (AtomSep.pure_intro rfl)) (AtomSep.sepImp_mp _ _)
        refine Entails.trans (sepConj_mono_left _ h1) ?_
        exact AtomSep.sepImp_mp _ _
      have hloc_at := panicLocationAt_of_bug17Loc deps.panicLocRo deps.cliSrcStrRo
      refine reaches_dup_from_ctx hloc_at ?_
      sym_steps 5
      refine reaches_ent1_tail habort_ent (by sep_frame; exact Entails.rfl) ?_
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 59#64) = 59#64 by decide]
      have hpf_stk : 192 + 1680 ≤ bug17MainStackRem m rstk := by dsimp [bug17MainStackRem]; omega
      have h381_ne0 : bug17Pl.atomAddr
          VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64 := by
        decide
      have hpf :=
        panic_fmt_static_any_ok bug17PanicStrAtom tp envpPtr
          (bug17Pl.atomAddr bug17PanicLocAtom.id)
          lseFlag bug17CliSrcFileBytes 104#32 17#32
          deps.panicStrRo rfl (by decide) (by decide) h381_ne0
          hplPh bug17FullPlacement.runtime hplEx hctxPh deps.runtimeCtx hctxEx
          htp htid hlse henv his_zero
      rw [show bug17Pl.atomAddr bug17PanicStrAtom.id = 0x204d3d#64 by decide,
          show bug17Pl.atomAddr bug17PanicLocAtom.id = 0x204d60#64 by decide,
          show BitVec.ofNat 64 (2 * bug17PanicStrAtom.bytes.length + 1) = 59#64 by decide] at hpf
      rw [show bug17Pl.atomAddr bug17PanicLocAtom.id = 0x204d60#64 by decide]
      have htoLoc : (ctx ∗ PanicLocationAt 0x204d60#64 bug17CliSrcFileBytes 104#32 17#32) ⊢ ctx :=
        sepConj_elim_left _ _
      have hcodeLoc : (ctx ∗ PanicLocationAt 0x204d60#64 bug17CliSrcFileBytes 104#32 17#32) ⊢
          CodeAtomLoaded bug17MainAtom bug17Pl := Entails.trans htoLoc hcode
      sym_call (AbiCallOk.mono_ctx htoLoc hpf)
      exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim
    by_cases hik0 : ikCap = 0
    · subst hik0
      sym_branch hbr_ik0
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb20 hrb20 => ?_
      exact reaches_perm (h1020 rb20 (by rw [hrb20])) (by sep_cancel)
    · sym_branch hbr_ik0
      · exact absurd ((ofNat64_eq_zero_iff (by dsimp [FILE_CAP] at hikCap_le; omega)).mp hbr_ik0) hik0
      · refine reaches_dealloc_vec_buf hik0 (by sep_frame; exact Entails.rfl) fun hik_nz => ?_
        sym_steps 3
        have hfree_stk : m.freeStackNeed ≤ bug17MainStackRem m rstk := by
          dsimp [bug17MainStackRem]; omega
        sym_call (dealloc_no_refund_in_runtime_ctx m ikPtr ikCap pa1 sa1
          bug17FullPlacement.cliAll.storesDrop deps.runtimeCtx deps.mallocCtx)
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb20 hrb20 => ?_
        exact reaches_perm (h1020 rb20 (by rw [hrb20])) (by sep_cancel)

/-! ## 5. Top-Level Mutated `Bug17` `main` Aborting Contract (`bug17_main_send_abort_ok`) -/

set_option maxHeartbeats 3200000 in
/-- Complete `0-sorry` execution proof of mutated `Bug17` `main` (`+0x000 .. +0x1040`) on
`["send", peerAddr]` when `run` returns `.ok (st', outBs)` with singleton `identityPeers` &
`sessions` directories and `"identity-key-pair"` present in `entries'`: commits `st'`, writes
`outBs ++ ikBs ++ stdinBs` to `stdout`, and terminates via `panic_fmt` (`SIGABRT`). -/
theorem bug17_main_send_abort_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit bug17Pl}
    {rd re rp rs rstk abortEnv} (deps : Bug17MainDeps onExit ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr sendPtr addrPtr next0 tp envpPtr : BitVec 64}
    {addrBs rName stdinBs coinsBs outBs ikBs idPeerK idPeerV sessK sessV prevOut : List (BitVec 8)}
    {rDev lseFlag : BitVec 8} {entries : FsPath → Option FsEntry}
    {left0 physAvail slotsAvail : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : bug17MainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = 3#64) (hx1 : rb0.x1 = argv0Ptr)
    (haddr_len : addrBs.length ≤ 16384)
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 16 ≤ 2 ^ 64)
    (hutf8_addr : utf8Validate addrBs = none)
    (hparse_addr : parseCliAddress uuidTryParse addrBs = some (rName, rDev))
    (hstdin_le : stdinBs.length ≤ MAX_SEND_PLAINTEXT)
    (hcoins_file : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_anc : ancestorWalkErrno? { entries := entries } (cStringOfBytes coinsPathBytes) = none)
    (hcoins_le : coinsBs.length ≤ FILE_CAP)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) [(sendPtr, cmdSendBytes), (addrPtr, addrBs)])
    (st' : StoresState)
    (hst'_eq : st' = { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] })
    (hdom : rd entries (.send rName rDev) {} stdinBs coinsBs)
    (heval : re entries (.send rName rDev) {} stdinBs coinsBs = .ok (st', outBs))
    (hcommit : CommitStoresValid entries st')
    (hout_lt : outBs.length < 2 ^ 64)
    (hik_file : (commitStoresEntries entries st')
      (normalizePath (cStringOfBytes idKeyPairFileBytes)) = some (.file ikBs))
    (hik_anc : ancestorWalkErrno? { entries := commitStoresEntries entries st' }
      (cStringOfBytes idKeyPairFileBytes) = none)
    (hik_le : ikBs.length ≤ FILE_CAP)
    (hplPh : PanicHookPlacement bug17Pl) (hplEx : PanicHookExtraPlacement bug17Pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx bug17Pl) (hctxEx : ctx ⊢ PanicHookExtraCtx bug17Pl)
    (htp : ctx ⊢ AtomSep.tpidrOwn .discarded tp)
    (htid : ctx ⊢ AtomSep.ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ AtomSep.ptsToU8 (bug17Pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron bug17Pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (bug17Pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64))
    (hphys : 3 * IO_STEP_PHYS + 3 * IO_CALL_PHYS + rp stdinBs.length + 2 * COMMIT_ENTRY_PHYS ≤ physAvail)
    (hslots : 3 * IO_STEP_SLOTS + 3 * IO_CALL_SLOTS + rs stdinBs.length + 2 * COMMIT_ENTRY_SLOTS ≤ slotsAvail) :
    Reaches onExit (bug17Pl.atomAddr bug17MainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (bug17MainStackNeed m rstk) ∗
        CoinsGlobalsOwn bug17Pl next0 left0 ∗
        fdCredit 1 ∗ fsEntries .full entries ∗ stdinStream stdinBs ∗ stdoutStream prevOut ∗
        CliHwStorageInv bug17Pl ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries entries st')) -∗
            PanicHookAbortPreAny onExit bug17Pl tp) ∗
        m.Heap physAvail slotsAvail ∗ rest) post := by
  subst hst'_eq
  let spF := rb0.sp - 1264#64
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props_1264 m rstk hsp0_al hsp0_bnd
  refine reaches_perm
    (bug17_main_to_run_778 deps hsp0_al hsp0_bnd hx0 hx1 haddr_len hargv_bnd hutf8_addr hparse_addr
      hstdin_le hcoins_file hcoins_anc hcoins_le hctx_argv
      (next0 := next0) (left0 := left0)
      (physAvail := physAvail) (slotsAvail := slotsAvail) (by omega) (by omega)
      (rest := stdoutStream prevOut ∗ CliHwStorageInv bug17Pl ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries entries
            { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] })) -∗
            PanicHookAbortPreAny onExit bug17Pl tp) ∗ rest)
      fun rb778 inPtr cPtr inCap pa1 sa1 hpa1 hsa1 _hinCap_le
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9 => ?_)
    (by sep_perm)
  refine reaches_ent1 (rustVecU8Buf_borrow_ptsTo m.Block inCap inPtr stdinBs)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hin_bnd⟩
  refine reaches_perm
    (bug17_run_shuffle_778 deps hsp0_al hsp0_bnd hdom heval
      (by dsimp [MAX_SEND_PLAINTEXT] at hstdin_le; omega)
      (cPtr := cPtr) (pa := pa1) (sa := sa1) (by omega) (by omega) hin_bnd
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s25 s9
      (rest := ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 stdinBs.length)) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 inPtr) ∗
        ptsTo (spF + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
        ptsTo (spF + 0x68#64) .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit (spF + 0x460#64) 48 ∗
        (ptsTo inPtr .full stdinBs -∗ RustVecU8Buf m.Block inCap inPtr stdinBs) ∗
        stdinStream [] ∗ stdoutStream prevOut ∗
        (∀ₛ outNow : List (BitVec 8),
          ⌜outNow = prevOut ++ outBs ++ ikBs ++ stdinBs⌝ -∗
          (stdoutStream outNow ∗ fsEntries .full (commitStoresEntries entries
            { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] })) -∗
            PanicHookAbortPreAny onExit bug17Pl tp) ∗ rest)
      fun rb888 outCap pa2 sa2 outPtr hpa2 hsa2 r0 r1 r2 r3 r4 r5 => ?_)
    (by sep_perm)
  -- Unpack `StoresOwn` (8 `DirOwn`s), split `spF + 0x460` (`8 + 24 + 16`), & extract `.rodata` dir names
  unfold StoresOwn; dsimp only
  sym_open_inv as ⟨_⟩
  have hu460 : ptsToUninit (spF + 0x460#64) 48 =
      (ptsToUninit (spF + 0x460#64) 8 ∗ ptsToUninit ((rb0.sp - 96#64) - 0x28#64) 24 ∗
        ptsToUninit (spF + 0x480#64) 16) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x460#64) (m := 8) (n := 40) (by decide),
        show (spF + 0x460#64) + 8#64 = spF + 0x468#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x468#64) (m := 24) (n := 16) (by decide),
        show (spF + 0x468#64) + 24#64 = spF + 0x480#64 by rw [BitVec.add_assoc]; rfl,
        ← selfPtr_eq_spF rb0.sp]
  rw [hu460]
  have hro51 := rodata_extract lanon_003f00a79e91920624d59726495b7b90_51Atom identitiesDirBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  have hro8 := rodata_extract cst8Atom sessionsDirBytes
    (Entails.trans deps.mainDataCtx (by unfold CliMainDataCtx CliMainDataCtxPart1; sep_cancel))
  refine Reaches.assert_pure (Entails.trans (AtomSep.sepConj_elim_left _ _) hro51.1) fun h51_bnd => ?_
  refine Reaches.assert_pure (Entails.trans (AtomSep.sepConj_elim_left _ _) hro8.1) fun h8_bnd => ?_
  have hval1 : CommitEntryValid entries identitiesDirBytes idPeerK idPeerV := hcommit.2.2.1.1
  let e1 := updateFsEntries entries
    (normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes idPeerK))) (some (.file idPeerV))
  have hval6 : CommitEntryValid e1 sessionsDirBytes sessK sessV := hcommit.2.2.2.2.2.2.2.1.1
  let e6 := updateFsEntries e1
    (normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes sessK))) (some (.file sessV))
  have he6_eq : commitStoresEntries entries
      { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] } = e6 := rfl
  -- Dir 0 (`identityOwn = []`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 0)
      (dirPtr := (rb0.sp - 1264#64) + 0x1d8#64) (pathPtr := 1#64) (pathLen := 0)
      (pa := pa2) (sa := sa2) (by decide) (by simp)
      r0 r1 r2 r3 r4 r5 fun rb1 a0 a1 a2 a3 a4 a5 => ?_)
    (by dsimp only [spF]; sep_frame; exact Entails.rfl)
  simp only [show ¬(0 + 1 = 8) by decide, ↓reduceIte]
  -- Dir 1 (`identityPeers = [(idPeerK, idPeerV)]`)
  refine reaches_perm
    (bug17_commit_dir_singleton deps hsp0_al hsp0_bnd (idx := 1)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 40#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id)
      (dirBytes := identitiesDirBytes) (k := idPeerK) (v := idPeerV) (entries := entries)
      (by decide) (by simp) (by decide) (by decide) h51_bnd hro51.2 hval1
      (pa := pa2) (sa := sa2) (by omega) (by omega)
      a0 a1 a2 a3 a4 a5 fun rb2 pa3 sa3 hpa3 hsa3 b0 b1 b2 b3 b4 b5 => ?_)
    (by sep_frame; exact Entails.rfl)
  -- Dir 2 (`signed = []`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 2)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 80#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)
      (pathLen := 15) (pa := pa3) (sa := sa3) (by decide) (by simp)
      b0 b1 b2 b3 b4 b5 fun rb3 c0 c1 c2 c3 c4 c5 => ?_)
    (by sep_frame; exact Entails.rfl)
  simp only [show ¬(2 + 1 = 8) by decide, ↓reduceIte]
  -- Dir 3 (`kyberOneTime = []`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 3)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 120#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (pathLen := 23) (pa := pa3) (sa := sa3) (by decide) (by simp)
      c0 c1 c2 c3 c4 c5 fun rb4 d0 d1 d2 d3 d4 d5 => ?_)
    (by sep_frame; exact Entails.rfl)
  simp only [show ¬(3 + 1 = 8) by decide, ↓reduceIte]
  -- Dir 4 (`kyberLastResort = []`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 4)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 160#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)
      (pathLen := 26) (pa := pa3) (sa := sa3) (by decide) (by simp)
      d0 d1 d2 d3 d4 d5 fun rb5 e0 e1' e2 e3 e4 e5 => ?_)
    (by sep_frame; exact Entails.rfl)
  simp only [show ¬(4 + 1 = 8) by decide, ↓reduceIte]
  -- Dir 5 (`oneTime = []`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 5)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 200#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id)
      (pathLen := 17) (pa := pa3) (sa := sa3) (by decide) (by simp)
      e0 e1' e2 e3 e4 e5 fun rb6 f0 f1 f2 f3 f4 f5 => ?_)
    (by sep_frame; exact Entails.rfl)
  simp only [show ¬(5 + 1 = 8) by decide, ↓reduceIte]
  -- Dir 6 (`sessions = [(sessK, sessV)]`)
  refine reaches_perm
    (bug17_commit_dir_singleton deps hsp0_al hsp0_bnd (idx := 6)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 240#64)
      (pathPtr := bug17Pl.atomAddr cst8Atom.id)
      (dirBytes := sessionsDirBytes) (k := sessK) (v := sessV) (entries := e1)
      (by decide) (by simp) (by decide) (by decide) h8_bnd hro8.2 hval6
      (pa := pa3) (sa := sa3) (by omega) (by omega)
      f0 f1 f2 f3 f4 f5 fun rb7 pa4 sa4 hpa4 hsa4 g0 g1 g2 g3 g4 g5 => ?_)
    (by sep_frame; exact Entails.rfl)
  -- Dir 7 (`pubDir = []`) → exits commit loop at `+0xab0` (`x21 = 8#64`)
  refine reaches_perm
    (bug17_commit_dir_empty deps hsp0_al hsp0_bnd (idx := 7)
      (dirPtr := ((rb0.sp - 1264#64) + 0x1d8#64) + 280#64)
      (pathPtr := bug17Pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pathLen := 6) (pa := pa4) (sa := sa4) (by decide) (by simp)
      g0 g1 g2 g3 g4 g5 fun rb8 h0 h1 _h2 h3 _h4 h5 => ?_)
    (by sep_frame; exact Entails.rfl)
  simp only [show 7 + 1 = 8 by decide, ↓reduceIte]
  -- Merge `[spF + 0x1c8 .. spF + 0x1e0)` (`16 + 8 = 24` B) & restore `RustVecU8Buf` for `stdinBs`
  have hu24_1c8 : (ptsToUninit (spF + 0x1c8#64) 16 ∗ ptsToUninit (spF + 0x1d8#64) 40) =
      (ptsToUninit (spF + 0x1c8#64) 24 ∗ ptsToUninit (spF + 0x1e0#64) 32) := by
    rw [AtomSep.ptsToUninit_add (addr := spF + 0x1d8#64) (m := 8) (n := 32) (by decide),
        show (spF + 0x1d8#64) + 8#64 = spF + 0x1e0#64 by rw [BitVec.add_assoc]; rfl,
        ← AtomSep.sepConj_assoc,
        show spF + 0x1d8#64 = (spF + 0x1c8#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        ← AtomSep.ptsToUninit_add (addr := spF + 0x1c8#64) (m := 16) (n := 8) (by decide)]
  dsimp only [spF] at hu24_1c8
  refine reaches_rw2 hu24_1c8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_ent1 (AtomSep.sepImp_mp (ptsTo inPtr .full stdinBs)
      (RustVecU8Buf m.Block inCap inPtr stdinBs))
    (by sep_frame; exact Entails.rfl) ?_
  rw [he6_eq] at hik_file hik_anc ⊢
  have hin_lt : stdinBs.length < 2 ^ 64 := by dsimp [MAX_SEND_PLAINTEXT] at hstdin_le; omega
  exact reaches_perm
    (bug17_post_commit_exfil_panic deps hsp0_al hsp0_bnd hplPh hplEx hctxPh hctxEx
      htp htid hlse henv his_zero hik_file hik_anc hik_le hout_lt hin_lt
      (outPtr := outPtr) (inPtr := inPtr) (outCap := outCap) (inCap := inCap)
      (pa := pa4) (sa := sa4) (by omega) (by omega) h0 h1 h3 h5)
    (by dsimp only [e6]; sep_frame; exact Entails.rfl)

end BugInjection.Proofs.Computational.Bug17.MainSend2
