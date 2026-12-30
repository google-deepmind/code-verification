/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude
import LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk
import LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
import GeneratedLean.CliAtoms
import GeneratedLean.VDec.CliV5ParseAddressDecomp
import GeneratedLean.VDec.CliV5DirGetDecomp
import GeneratedLean.VDec.CliV5MainRunDecompShards.Meta

/-!
# `libsignal_cli::run` `Call::Keygen` Top-Level Assembly (`Cli.MainRunKeygenTop`)

Composes `MainRunKeygenPrelude`, `MainRunKeygenLoopOpk`, and `MainRunKeygenLoopKyber`
by induction on `n - k` into `run_keygen_loop_b195_ok`, `run_keygen_b24_ok`, and the
whole-function `DeserHeap0` `AbiCallOk` contract `cli_run_keygen_deser_atom_ok` in ProofLib V5.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenTop

open Arm64 (
  FsPath FsEntry FsTree FsState normalizePath AT_FDCWD_W32 resolveAtPath
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName MachineRegs AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU64 ptsToUninit fsTreeOwn fsResolveTargetIno?
  ptsTo_nil ptsToUninit_add bupd_intro bupd_mono bupd_frame_l bupd_frame_r
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ValidRelFilePath cStringOfBytes
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt CallSig atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId CallConvTable SymId V4CallSpec V4Fn Val
  wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc Arm64AbiLowerSoundTermNoTpidrWith
  aapcs64CallConv aapcs64Sret callConvToCallSig?
  arm64V4Arch arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin
  FrameChunksAbLayout FrameChunksAbLayoutMin
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidProg midAllocaRes progArch wpProgCall wpBlockTerm_bupd_of_absorbs
  wpBlockTerm_bupd_of_absorbs_false
)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee Arm64ProgLinked aapcs64GprVals matchGprList mkV4SretSpec
  arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr
  fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret
)
open VerifiedLibraries.MuslRust (
  ErrnoOwn memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngHeapPAt_eq_errno_sep)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rustDeallocSym
  memrchrSym memrchrSpec memrchr_sym_ok
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open VerifiedLibraries.RustStd.Pure (findLastByte)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (rdlAllocDeserReqSpec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirOwn StoresState StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (readFileMissingSpec)
open LibsignalBinary.Proofs.Cli.Io (read_file_missing_sym_ok)
open LibsignalBinary.Proofs.Cli.StoresDefs (DirValidRead)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliRunAtom
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores cliAllLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  RunAbOk runWpBlock cliRunHintsSplit abiCallOk_of_run_wpBlock
)
open LibsignalBinary.Proofs.Cli.MainRun1 (run_b0_keygen_entry_ok)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  rustDeallocDeserSpec
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff keygenStoresFinal KeygenRunDeps KeygenEpilogueFrame KeygenLoopInv
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude (
  run_keygen_prelude_b24_ok run_keygen_epilogue_b213_ok
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk (run_keygen_loop_opk_b195_ok)
open LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber (
  elimBupd_runWpBlock_197 run_keygen_loop_kyber_b197_ok
)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom cst16_off10Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)
open GeneratedLean.VDec.CliV5ParseAddressDecomp (
  cliParseAddress_l2 cliParseAddress_hints cliParseAddress_ccTable
  cliParseAddress_lowerSoundWith
)
open GeneratedLean.VDec.CliV5DirGetDecomp (
  cliDirGet_cc cliDirGet_ccTable cliDirGet_hints cliDirGet_l1 cliDirGet_l2
  cliDirGet_atom_ok cliDirGet_no_tpidr
)
open GeneratedLean.VDec.CliV5MainRunDecomp (cliRun_cc)

/-! ## 1. Helper Atoms (`cli_address_empty_atom_ok` and `dir_get_missing_empty_deser_atom_ok`) -/

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (abi : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  abi.pre (regsOfGpr xs)

private abbrev gprPost (abi : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  abi.post (regsOfGpr xs) (regsOfGpr rs)

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (gprPre abi) (gprPost abi)

private abbrev abiToV4Sret2 (ccId : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 2
    (fun x8 xs => match xs with
      | [x0, x1] => abi.pre { (default : MachineRegs) with x0, x1, x8 }
      | _ => ⌜False⌝)
    (fun x8 xs => match xs with
      | [x0, x1] => abi.post { (default : MachineRegs) with x0, x1, x8 } default
      | _ => ⌜False⌝)

private theorem stackOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem symAddrOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem abiCallOk_conseq_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) : AbiCallOk onExit entry ctx target := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp (Nat.le_trans hneed hcap)
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.mono_post ?_ h1)
  · conv_lhs => rw [AtomSep.pers_dup ctx]
    refine Entails.trans (by sep_perm : _ ⊢ (ctx ∗ target.pre rb) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ (hpre rb)) (by sep_perm)
  · intro pc'
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' => ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))

private theorem abiCallOk_of_midFn_ext_extra
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (extraSymAddr : SymId → BitVec 64) (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack .sysv abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_self_of_not_mem callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_self_of_not_mem callees hSelfNotIn] using hRes

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ emp :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm) (AtomSep.sepConj_elim_right ctx emp)

private theorem ctx_entails_no_veneers {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} (hNo : ∀ off, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans ctx_entails_emp (atomVeneersLoaded_of_noVeneers hNo)

private theorem matchGprList_false (n : Nat) (args : List Val) :
    matchGprList n args (fun _ => ⌜False⌝) ⊢ ⌜False⌝ := by
  induction n generalizing args with
  | zero => cases args <;> exact Entails.rfl
  | succ n ih =>
    cases args with
    | nil => exact Entails.rfl
    | cons v rest =>
      cases v with
      | int w _ => cases w <;> first | exact ih rest | exact Entails.rfl
      | v128 _ | bool _ => exact Entails.rfl

private theorem elim_v4_ret0 {cc nArgs : Nat} {spec : AbiSpec} {args : List Val} {F : SepProp}
    {Q : List Val → SepProp}
    (h : ((abiToV4Gpr cc nArgs 0 spec).post args [] ∗ F) ⊢ Q []) :
    ∀ rets : List Val, ((abiToV4Gpr cc nArgs 0 spec).post args rets ∗ F) ⊢ Q rets := by
  intro rets
  cases rets with
  | nil => exact h
  | cons _ _ =>
    dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList]
    exact Entails.trans (sepConj_mono_left F (matchGprList_false nArgs args)) (pure_sepConj_elim_left False.elim)

private theorem elim_v4_sret_ret0 {cc : Nat} {spec : AbiSpec} {args : List Val} {F : SepProp}
    {Q : List Val → SepProp}
    (h : ((abiToV4Sret2 cc spec).post args [] ∗ F) ⊢ Q []) :
    ∀ rets : List Val, ((abiToV4Sret2 cc spec).post args rets ∗ F) ⊢ Q rets := by
  intro rets
  cases rets with
  | nil => exact h
  | cons _ _ =>
    dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList]
    exact Entails.trans (sepConj_mono_left F (matchGprList_false 3 args)) (pure_sepConj_elim_left False.elim)

private theorem ptsToU64_pair_w128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (Val.encodeLE .w128 (.v128 (b ++ a))) := by
  dsimp only [ptsToU64, Val.encodeLE, Val.as128]
  have h8 : (Arm64.leBytes64 a).length = 8 := by simp [Arm64.leBytes64]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (Arm64.leBytes64 a).length by rw [h8],
    ← AtomSep.ptsTo_append (by simp [Arm64.leBytes64])]
  congr 1
  exact (ProofLib.Core.V5.leBytes128_append64 b a).symm

private theorem ptsTo_bupd_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl rfl

private theorem bupd_sep_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (AtomSep.bupd_trans _))))

private def cliAddressEmptySpec (sretPtr strPtr : BitVec 64) : AbiSpec where
  stackNeed := 1200
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = 0#64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 24

private theorem cli_address_empty_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr strPtr : BitVec 64)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
      (cliAddressEmptySpec sretPtr strPtr) := by
  have hparse := cliAllLoadedCtx_to_parse hctx
  have hcode : ctx ⊢ CodeAtomLoaded rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hmr_ctx : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr .full []) :=
    (memrchr_sym_ok strPtr .full [] hpl.sym_memrchr).mono_ctx hmr_ctx
  let callees : List (Arm64ExtCallee onExit ctx cliParseAddress_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 2 (pl.symAddr memrchrSym)
        (gprPre (memrchrSpec strPtr .full [])) (gprPost (memrchrSpec strPtr .full []))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemrchr ]
  let extraSym : SymId → BitVec 64 := fun s =>
    match s with
    | 1 => pl.symAddr LibsignalBinary.Proofs.Cli.ParseDefs.serviceIdParseSym
    | 2 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
    | 3 => pl.symAddr rustNoAllocShimSym
    | 4 => pl.symAddr rustAllocSym
    | 5 => pl.symAddr "memcpy"
    | _ => 0#64
  refine abiCallOk_of_midFn_ext_extra 100 0 3 0 (abiSpec := cliAddressEmptySpec sretPtr strPtr)
    cliParseAddress_l2 callees extraSym (96 + 1104)
    (gprPre (cliAddressEmptySpec sretPtr strPtr))
    (gprPost (cliAddressEmptySpec sretPtr strPtr))
    (fun rb => by dsimp only [gprPre, regsOfGpr, cliAddressEmptySpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hCalls =>
      cliParseAddress_lowerSoundWith onExit pl ctx envCtx 1104
        (fun d => Arm64ExtCallee.stackOf 100 (96 + 1104) callees d.sym)
        hcode (ctx_entails_no_veneers (hpl.hrm.no_veneers rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id))
        (by
          intro d hd
          simp only [cliParseAddress_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, memrchrSpec])
        (Arm64ExtCallee.lowerCallsBridge hCalls (by
          intro d hd
          simp only [cliParseAddress_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, memrchrSym,
              LibsignalBinary.Proofs.Cli.ParseDefs.serviceIdParseSym,
              rustNoAllocShimSym, rustAllocSym])))
    (fun xs hxs => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hxs
      dsimp only [gprPre, regsOfGpr, cliAddressEmptySpec, List.map]
      refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hsret32⟩ => ?_
      subst x0 x1 x2
      prog_inline; intro ab _
      have hAllocas : cliParseAddress_l2.allocas = [{ size := 32, align := 16 }] := rfl
      have hMidAlloc : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddress_l2.allocas ab =
          (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := by
        rw [hAllocas]; rfl
      change (ptsToUninit sretPtr 32 ∗
        midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliParseAddress_l2.allocas ab) ⊢ _
      rw [hMidAlloc]
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 32)) ?_
      refine pure_sepConj_elim_left fun hab0 => ?_
      prog_steps_block
      prog_steps_block
      have hMrPre : (ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 32) ⊢
          (⌜strPtr = strPtr ∧ (0#64 : BitVec 64) = BitVec.ofNat 64 ([] : List (BitVec 8)).length ∧
            strPtr.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length < 2 ^ 64⌝ ∗
          ptsTo strPtr .full []) ∗ (ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 32) := by
        rw [ptsTo_nil strPtr .full]
        refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, by simp; exact Nat.le_of_lt strPtr.isLt, by decide⟩ Entails.rfl))
        sep_perm
      refine Entails.trans hMrPre ?_
      prog_ext_call! => (mrTag, mrIdx)
      dsimp only [gprPost, regsOfGpr, memrchrSpec]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hmr => ?_
      have hfind : findLastByte ([] : List (BitVec 8)) ((0x2e#64 : BitVec 64).truncate 8) = none := rfl
      rw [hfind] at hmr; subst hmr
      rw [ptsTo_nil strPtr .full, AtomSep.emp_sepConj]
      prog_steps_block
      conv_lhs => rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 24) (by decide)]
      prog_steps_block
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [matchGprList, gprPost, regsOfGpr, Val.encodeLE,
        ptsToU64, vecNoneNicheWord]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0 Entails.rfl))
      sep_perm)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

private def dirGetMissingEmptyDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName dqFs : Dfrac)
    (tree : FsTree)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 8432
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧ rb.x3 = 7#64 ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ namePtr.toNat + 7 ≤ 2 ^ 64 ∧
      DirValidRead tree [] [] addressFileBytes ∧
      tree.entries (normalizePath "address") = none ∧
      poolAllocPhys 7 ≤ remPhys ∧ poolAllocSlots6400 7 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] ∗
    ptsTo namePtr dqName addressFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 24#64) .full 0#64 ∗
    ptsToUninit (sretPtr + 32#64) 16 ∗
    DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] ∗
    ptsTo namePtr dqName addressFileBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7)

private abbrev dirGetDeserStackOf : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 4880
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 8432
  | 10 => 1680
  | 99 => 112 + 8432
  | _ => 0

private def dirGetDeserSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "bcmp"
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id
  | 5 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 6 => pl.symAddr readFileSym
  | 7 => pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id
  | 8 => pl.atomAddr cst16_off10Atom.id
  | 9 => pl.atomAddr cst4_offcAtom.id
  | 10 => pl.symAddr rustDeallocSym
  | 99 => pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | _ => 0#64

private def dirGetDeserExt (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : Arm64EnvCtx where
  symAddr := dirGetDeserSymAddr pl
  callConvs := cliDirGet_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym ccId sp =>
    (sym = 1 ∧ ccId = 2 ∧ sp = abiToV4Gpr 2 0 0 rustNoAllocShimSpec) ∨
    (sym = 2 ∧ ccId = 3 ∧
      sp = abiToV4Gpr 3 2 1 (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 7 remPhys remSlots6400)) ∨
    (sym = 3 ∧ ccId = 1 ∧ ∃ dqSrc,
      sp = abiToV4Gpr 1 3 1 (memcpyUninitSpec dqSrc addressFileBytes)) ∨
    (sym = 6 ∧ ccId = 6 ∧ ∃ sretP pathP dqF dqP tr,
      sp = abiToV4Sret2 6 (readFileMissingSpec sretP pathP dqF dqP tr addressFileBytes)) ∨
    (sym = 10 ∧ ccId = 7 ∧ ∃ ptr,
      sp = abiToV4Gpr 7 3 0 (rustDeallocDeserSpec γ pl ptr 7 gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7)))

private def dirGetDeserProg : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := cliDirGet_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (112 + 8432) 112 cliDirGet_hints.chunks }

private theorem dirGetDeser_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    Arm64ProgLinked onExit ctx dirGetDeserProg
      (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      dirGetDeserStackOf .sysv where
  extSound sym ccId cc sig sp _ hCall hLk hSig := by
    have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
      Entails.trans (cliAllLoadedCtx_to_parse hctx) (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
    have hio_ctx : ctx ⊢ Cli.IoBase.IoLoadedCtx pl :=
      Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by unfold Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, dqSrc, rfl⟩ |
      ⟨rfl, rfl, sretP, pathP, dqF, dqP, tr, rfl⟩ | ⟨rfl, rfl, ptr, rfl⟩
    · have hcc : cc = aapcs64CallConv 0 0 0 0 false :=
        Option.some.inj (hLk.symm.trans (by decide : cliDirGet_ccTable.lookup 2 = _))
      subst hcc
      have hsigEq : sig = CallSig.c 0 0 (dirGetDeserStackOf 1) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)
    · have hcc : cc = aapcs64CallConv 2 1 0 0 false :=
        Option.some.inj (hLk.symm.trans (by decide : cliDirGet_ccTable.lookup 3 = _))
      subst hcc
      have hsigEq : sig = CallSig.c 2 1 (dirGetDeserStackOf 2) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 7 remPhys remSlots6400)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false :=
        Option.some.inj (hLk.symm.trans (by decide : cliDirGet_ccTable.lookup 1 = _))
      subst hcc
      have hsigEq : sig = CallSig.c 3 1 (dirGetDeserStackOf 3) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        ((memcpy_uninit_sym_ok dqSrc addressFileBytes hpl.hrm.sym_memcpy).mono_ctx hmc_ctx)
    · have hcc : cc = aapcs64Sret 2 :=
        Option.some.inj (hLk.symm.trans (by decide : cliDirGet_ccTable.lookup 6 = _))
      subst hcc
      have hsigEq : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (dirGetDeserStackOf 6) .sysv :=
        Option.some.inj (hSig.symm.trans (ProofLib.Arm64.V4.callConvToCallSig?_aapcs64Sret2 (dirGetDeserStackOf 6)))
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_sret (ccId := 6) (nArgs := 2) (stackNeed := dirGetDeserStackOf 6)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (read_file_missing_sym_ok sretP pathP dqF dqP tr addressFileBytes hpl.io hio_ctx)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false :=
        Option.some.inj (hLk.symm.trans (by decide : cliDirGet_ccTable.lookup 7 = _))
      subst hcc
      have hsigEq : sig = CallSig.c 3 0 (dirGetDeserStackOf 10) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (deps.pool.rust_dealloc_ok ptr 7 gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7))
  fnLower sym mf cc envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : sym = 99
    · subst hEq
      unfold dirGetDeserProg at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      have hccEq : cc = cliDirGet_cc :=
        Option.some.inj (hC.symm.trans (by decide : cliDirGet_ccTable.lookup 0 = _))
      subst hccEq
      have hstores := cliAllLoadedCtx_to_stores hctx
      have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom pl :=
        Entails.trans hstores (by
          unfold Cli.StoresSpecs.CliStoresLoadedCtx Cli.StoresSpecs.CliStoresCodeCtxPart1
            Cli.StoresSpecs.CliStoresCodeCtxPart2 Cli.StoresSpecs.CliStoresCodeCtxPart3
          sep_cancel)
      have hven : ctx ⊢ AtomVeneersLoaded rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom pl :=
        ctx_entails_no_veneers (hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id)
      have hStackLe : ∀ d ∈ cliDirGet_hints.callees, dirGetDeserStackOf d.sym ≤ 8432 := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
          desc ∈ cliDirGet_hints.callees →
          cliDirGet_ccTable.lookup desc.ccId = some calleeCc →
          callConvToCallSig? calleeCc (dirGetDeserStackOf desc.sym) desc.flavor = some sig →
          envCtx.calls desc.sym desc.ccId spec →
          pl.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
        intro desc calleeCc sig spec hd hLk hSig hCall
        simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by rfl, ?_⟩ <;>
          · have hfn := hEnv _ _ calleeCc sig spec hLk hSig hCall
            simp only [dirGetDeserExt, dirGetDeserSymAddr, LinkPlacement.resolveTarget_sym_zero,
              LinkPlacement.resolveTarget_atom_zero] at hfn ⊢
            exact hfn
      have hDataRefs : ∀ d ∈ cliDirGet_hints.dataRefs,
          envCtx.symAddr d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]; simp only [dirGetDeserExt, dirGetDeserSymAddr, LinkPlacement.resolveTarget_atom_zero]
        exact BitVec.add_zero _
      have hSyms : ∀ d ∈ cliDirGet_hints.syms,
          envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          (rw [hSym]; simp only [dirGetDeserExt, dirGetDeserSymAddr, LinkPlacement.resolveTarget_atom_zero]; rfl)
      have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cliDirGet_cc.preservedLocs := by
        intro l hl; simp only [Arm64Loc.aapcs64Preserved, cliDirGet_cc,
          List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
      have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit
        rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom pl ctx
        cliDirGet_ccTable cliDirGet_cc cliDirGet_hints cliDirGet_l1 envCtx
        8432 (fun d => dirGetDeserStackOf d.sym)
        (by decide) hPres hcode hven cliDirGet_atom_ok cliDirGet_no_tpidr
        hStackLe hCalls (hDataRefs := hDataRefs) (hSyms := hSyms)
      have hPersEmp : arm64V4Arch.logic.Persistent emp :=
        ⟨Entails.of_eq AtomSep.pers_emp.symm⟩
      exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (ctxRef := emp)
        (fnHi := cliDirGet_l2) (fnLo := cliDirGet_l1)
        (hPers := hPersEmp) (by decide) ctx_entails_emp
        (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp
          cliDirGet_l1 .default (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        hL1
    · unfold dirGetDeserProg at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

private theorem dirGetDeserExt_noAlloc (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 1 2
      (abiToV4Gpr 2 0 0 rustNoAllocShimSpec) :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem dirGetDeserExt_alloc (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 2 3
      (abiToV4Gpr 3 2 1 (rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor 7 remPhys remSlots6400)) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem dirGetDeserExt_memcpy (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (dqSrc : Dfrac) :
    (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 3 1
      (abiToV4Gpr 1 3 1 (memcpyUninitSpec dqSrc addressFileBytes)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqSrc, rfl⟩))

private theorem dirGetDeserExt_readMissing (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (sretP pathP : BitVec 64) (dqF dqP : Dfrac) (tr : FsTree) :
    (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 6 6
      (abiToV4Sret2 6 (readFileMissingSpec sretP pathP dqF dqP tr addressFileBytes)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sretP, pathP, dqF, dqP, tr, rfl⟩)))

private theorem dirGetDeserExt_dealloc (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (ptr : BitVec 64) :
    (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).calls 10 7
      (abiToV4Gpr 7 3 0 (rustDeallocDeserSpec γ pl ptr 7 gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7))) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, rfl⟩)))

private theorem ab0_dirGet_props {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin (112 + 8432) 112 cliDirGet_hints.chunks ab) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 48 ≤ 2 ^ 64 := by
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff 112 cliDirGet_hints.chunks 0 = -(112 : Int) := by decide
  have hNe : ab 0 ≠ 0#64 := hAb.ab_ne_zero hOff (by decide) (by decide)
  obtain ⟨sp0, hSp16, hMin, hEq⟩ := hAb
  have hGe : 112 + 8432 ≤ sp0.toNat := hMin (by decide)
  have hAb0 : ab 0 = sp0 - 112#64 := by
    rw [hEq]
    have hNeg : ProofLib.V4.L1.intToBv64
        ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-(112 : Int)) 0 cliDirGet_hints.chunks).getD (-(112 : Int))) =
        -(112#64 : BitVec 64) := by decide
    change sp0 + ProofLib.V4.L1.intToBv64
      ((ProofLib.Arm64.V4.frameChunkAllocaOffAux (-(112 : Int)) 0 cliDirGet_hints.chunks).getD (-(112 : Int))) =
      sp0 - 112#64
    rw [hNeg]; bv_omega
  have hToNat : (ab 0).toNat = sp0.toNat - 112 := by
    rw [hAb0, BitVec.toNat_sub]
    have : (112#64 : BitVec 64).toNat = 112 := rfl
    have hlt := sp0.isLt
    omega
  exact ⟨hNe, by omega, by have hlt := sp0.isLt; omega⟩

private theorem dir_get_missing_empty_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName dqFs : Dfrac)
    (tree : FsTree)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
      (dirGetMissingEmptyDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dqFs tree
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hLinked := dirGetDeser_linked deps gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl hctx hrt
  have hCc0 : (dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).callConvs.lookup 0 =
      some (aapcs64CallConv 4 0 0 0 false) := by
    dsimp only [dirGetDeserExt]; decide
  change AbiCallOk onExit ((dirGetDeserExt γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).symAddr 99) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 0)
    hLinked hCc0 (Nat.le_refl _)
    (gprPre (dirGetMissingEmptyDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dqFs tree
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (gprPost (dirGetMissingEmptyDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dqFs tree
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400))
    (fun rb => by dsimp only [gprPre, regsOfGpr, dirGetMissingEmptyDeserSpec, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hxs => ?_)
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs
  dsimp only [gprPre, regsOfGpr, dirGetMissingEmptyDeserSpec, List.map]
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hsret48, hname7, hvalid, hentNone, hphys7, hslots7⟩ => ?_
  subst x0 x1 x2 x3
  have hcstr : cStringOfBytes addressFileBytes = "address" := by decide
  have hvalid' : addressFileBytes.length < 4096 ∧ 0#8 ∉ addressFileBytes ∧
      ValidRelFilePath "address" ∧
      fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
        "address" (followLast := true)) = some none := by
    dsimp only [DirValidRead, Cli.StoresDefs.dirLookup, Cli.StoresDefs.dirEffectivePath] at hvalid
    simp only [List.isEmpty_nil, ↓reduceIte, hcstr, hentNone] at hvalid
    exact ⟨hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2⟩
  -- Open `DirOwn` for empty `changed` (`[]`)
  refine Entails.trans (by sep_perm :
    _ ⊢ DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] ∗
      (ptsToUninit sretPtr 48 ∗ ptsTo namePtr dqName addressFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) ?_
  refine Entails.trans (sepConj_mono_left _ (by unfold DirOwn; exact Entails.rfl)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ => ?_
  have hfold_dir : (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dirPtr + 8#64) dqDir bufPtr ∗
      ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length) ∗
      ptsToU64 (dirPtr + 24#64) dqDir 1#64 ∗
      ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 0) ∗
      (if cap = 0 then emp
       else Cli.ExtDepsTypes.DirEntrySliceOwn (MallocngBlock γ) bufPtr dqDir [] ∗
         if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * ([] : List (List (BitVec 8) × List (BitVec 8))).length)) (48 * (cap - ([] : List (List (BitVec 8) × List (BitVec 8))).length)) ∗
           MallocngBlock γ bufPtr (48 * cap) else emp)) ⊢
      DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] := by
    unfold DirOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ Entails.rfl
  prog_inline; intro ab hAb
  have ⟨hAb0Nz, hAb0Al8, hAbBnd48⟩ := ab0_dirGet_props hAb
  have hAllocas : cliDirGet_l2.allocas = [{ size := 48, align := 16 }] := rfl
  have hMidAlloc : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliDirGet_l2.allocas ab =
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) := by
    rw [hAllocas]; rfl
  rw [hMidAlloc]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 48 ∗
      ptsToU64 dirPtr dqDir (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dirPtr + 8#64) dqDir bufPtr ∗
      ptsToU64 (dirPtr + 16#64) dqDir 0#64 ∗
      ptsToU64 (dirPtr + 24#64) dqDir 1#64 ∗
      ptsToU64 (dirPtr + 32#64) dqDir 0#64 ∗
      (if cap = 0 then emp
       else Cli.ExtDepsTypes.DirEntrySliceOwn (MallocngBlock γ) bufPtr dqDir [] ∗
         if dqDir = .full then ptsToUninit (bufPtr + 0#64) (48 * cap) ∗ MallocngBlock γ bufPtr (48 * cap) else emp) ∗
      ptsToUninit sretPtr 48 ∗ ptsTo namePtr dqName addressFileBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) ?_
  refine pure_sepConj_elim_left fun hab48 => ?_
  -- Step `B0` → `B3` → `B9` → `B12` → `B14` (`call 1 2`)
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_steps_block
  prog_steps_block
  -- Call `rustNoAllocShim` (sym 1, cc 2)
  prog_ext_call! (dirGetDeserExt_noAlloc γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  refine elim_v4_ret0 ?_
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, gprPost, regsOfGpr, rustNoAllocShimSpec]
  prog_steps_block
  -- Call `rustAlloc(7, 1)` (sym 2, cc 3)
  prog_ext_call! (dirGetDeserExt_alloc γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) => effPtr
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, gprPost, regsOfGpr, rdlAllocDeserReqSpec]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨heffNe, _, _, heffBnd⟩ => ?_
  prog_steps_block
  prog_branch_false by exact beq_eq_false_iff_ne.mpr heffNe
  prog_steps_block
  -- Call `memcpy(effPtr, namePtr, 7)` (sym 3, cc 1)
  rw [show ptsToUninit effPtr 7 = ptsToUninit effPtr (7#64 : BitVec 64).toNat from rfl]
  prog_ext_call! (dirGetDeserExt_memcpy γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqName) => _mcRet
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, gprPost, regsOfGpr, memcpyUninitSpec]
  -- Split `ab 0` (48 B) into `24 + 8 + 8 + 8`, split `ErrnoOwn` out of `DeserHeap0`, call `read_file` (sym 6, cc 6)
  conv_lhs =>
    rw [ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 24#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := ab 0 + 24#64 + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_steps_block
  have hSplitErrno : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) ⊢
      (ErrnoOwn ∗
        VerifiedLibraries.Mallocng.MallocngHeapCorePAt .gib2
          (LibsignalBinary.Proofs.Protocol.PoolAlloc5d.DeserPoolBPred gid0 ma0 m0 0 0
            (paFloor + (remPhys - poolAllocPhys 7)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 7)))
          γ pl 0 0) :=
    Entails.of_eq (MallocngHeapPAt_eq_errno_sep .gib2 _ γ pl 0 0)
  have hRejoinErrno : (ErrnoOwn ∗
        VerifiedLibraries.Mallocng.MallocngHeapCorePAt .gib2
          (LibsignalBinary.Proofs.Protocol.PoolAlloc5d.DeserPoolBPred gid0 ma0 m0 0 0
            (paFloor + (remPhys - poolAllocPhys 7)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 7)))
          γ pl 0 0) ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) :=
    Entails.of_eq (MallocngHeapPAt_eq_errno_sep .gib2 _ γ pl 0 0).symm
  have hRfPure : (ab 0) ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 24 ≤ 2 ^ 64 ∧
      addressFileBytes.length < 4096 ∧ 0#8 ∉ addressFileBytes ∧
      effPtr.toNat + addressFileBytes.length ≤ 2 ^ 64 ∧
      ValidRelFilePath (cStringOfBytes addressFileBytes) ∧
      tree.entries (normalizePath (cStringOfBytes addressFileBytes)) = none ∧
      fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
        (cStringOfBytes addressFileBytes) (followLast := true)) = some none := by
    rw [hcstr]
    exact ⟨hAb0Nz, hAb0Al8, by omega, hvalid'.1, hvalid'.2.1, heffBnd, hvalid'.2.2.1, hentNone, hvalid'.2.2.2⟩
  refine Entails.trans (by sep_perm :
    _ ⊢ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplitErrno) ?_
  prog_ext_call! (dirGetDeserExt_readMissing γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    (ab 0) effPtr dqFs .full tree)
  refine elim_v4_sret_ret0 ?_
  dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList, readFileMissingSpec,
    List.reverse, List.reverseAux]
  -- Rejoin `DeserHeap0`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ErrnoOwn ∗
      VerifiedLibraries.Mallocng.MallocngHeapCorePAt .gib2
        (LibsignalBinary.Proofs.Protocol.PoolAlloc5d.DeserPoolBPred gid0 ma0 m0 0 0
          (paFloor + (remPhys - poolAllocPhys 7)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 7)))
        γ pl 0 0) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hRejoinErrno) ?_
  -- Pack `sretPtr` (`48` B = `8 + 16 + 8 + 16`) and pair `ab 0 .. +16` as `w128` for `B24`'s 16-byte copy
  conv_lhs =>
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := sretPtr + 24#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 1#64) ∗ _) ?_
  rw [ptsToU64_pair_w128 (ab 0) 0#64 1#64]
  prog_steps_block
  prog_branch_false by decide
  prog_steps_block
  -- Forget `effPtr` (`ptsTo effPtr .full addressFileBytes` → `|==> ptsToUninit effPtr 7`) before `rust_dealloc`
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo effPtr .full addressFileBytes ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit effPtr addressFileBytes)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    (wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) (fn := cliDirGet_l2) (fuel := 16) (blkId := 26) (by decide +kernel))
  conv_lhs => rw [show addressFileBytes.length = 7 from rfl]
  prog_steps_block
  prog_ext_call! (dirGetDeserExt_dealloc γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 effPtr)
  refine elim_v4_ret0 ?_
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, gprPost, regsOfGpr, rustDeallocDeserSpec]
  prog_steps_block
  -- Split `ab 0 .. +16` and `sretPtr + 8 .. +24` back to `u64` pairs, reclaim `ab 0`, fold `DirOwn`
  rw [show Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 0 (Arm64.leBytes64 7#64))) =
      Val.int ProofLib.V4.W.w64 7#64 by decide,
      show Val.encodeLE ProofLib.V4.MemW.w128
        (Val.decodeLE ProofLib.V4.MemW.w128 (List.take 16 (List.drop 0 (Arm64.leBytes128 (1#64 ++ 0#64))))) =
        Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (1#64 ++ 0#64)) by decide,
      show Arm64.leBytes128 (1#64 ++ 0#64) = Val.encodeLE ProofLib.V4.MemW.w128 (Val.v128 (1#64 ++ 0#64)) from rfl]
  rw [← ptsToU64_pair_w128 (ab 0) 0#64 1#64]
  have hsret8 : ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w128 (.v128 (1#64 ++ 0#64))) =
      ptsToU64 (sretPtr + 8#64) .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full 1#64 := by
    have h := (ptsToU64_pair_w128 (sretPtr + 8#64) 0#64 1#64).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  rw [hsret8]
  -- Reclaim `ab 0` (6 `u64`s → `48` B uninit) and fold `DirOwn`
  have hReclaimAb : (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsToU64 (ab 0 + 24#64) .full 7#64 ∗
      ptsToU64 (ab 0 + 32#64) .full effPtr ∗ ptsToU64 (ab 0 + 40#64) .full 7#64) ⊢
      |==> ptsToUninit (ab 0) 48 := by
    have h0 : ptsToU64 (ab 0) .full 0#64 ⊢ |==> ptsToUninit (ab 0) 8 := ptsTo_bupd_uninit _ _
    have h1 : ptsToU64 (ab 0 + 8#64) .full 1#64 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := ptsTo_bupd_uninit _ _
    have h2 : ptsToU64 (ab 0 + 16#64) .full 0#64 ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 := ptsTo_bupd_uninit _ _
    have h3 : ptsToU64 (ab 0 + 24#64) .full 7#64 ⊢ |==> ptsToUninit (ab 0 + 24#64) 8 := ptsTo_bupd_uninit _ _
    have h4 : ptsToU64 (ab 0 + 32#64) .full effPtr ⊢ |==> ptsToUninit (ab 0 + 32#64) 8 := ptsTo_bupd_uninit _ _
    have h5 : ptsToU64 (ab 0 + 40#64) .full 7#64 ⊢ |==> ptsToUninit (ab 0 + 40#64) 8 := ptsTo_bupd_uninit _ _
    refine Entails.trans (bupd_sep_pair h0 (bupd_sep_pair h1 (bupd_sep_pair h2 (bupd_sep_pair h3 (bupd_sep_pair h4 h5))))) (bupd_mono ?_)
    have m1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by decide)
    have m2 := ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by decide)
    have m3 := ptsToUninit_add (addr := ab 0) (m := 24) (n := 8) (by decide)
    have m4 := ptsToUninit_add (addr := ab 0) (m := 32) (n := 8) (by decide)
    have m5 := ptsToUninit_add (addr := ab 0) (m := 40) (n := 8) (by decide)
    rw [← sepConj_assoc, ← m1, ← sepConj_assoc, ← m2, ← sepConj_assoc, ← m3, ← sepConj_assoc, ← m4, ← m5]
    exact Entails.rfl
  dsimp only [matchGprList, gprPost, regsOfGpr, Val.encodeLE, resultOkNeg2Word]
  refine Entails.trans (by
    dsimp only [ptsToU64, Val.encodeLE]
    simp only [BitVec.add_zero]
    sep_cancel :
    _ ⊢ (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 16#64) .full 0#64 ∗ ptsToU64 (ab 0 + 24#64) .full 7#64 ∗
      ptsToU64 (ab 0 + 32#64) .full effPtr ∗ ptsToU64 (ab 0 + 40#64) .full 7#64) ∗
      (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) dqDir bufPtr ∗
        ptsToU64 (dirPtr + 16#64) dqDir 0#64 ∗ ptsToU64 (dirPtr + 24#64) dqDir 1#64 ∗
        ptsToU64 (dirPtr + 32#64) dqDir 0#64 ∗
        (if cap = 0 then emp
         else Cli.ExtDepsTypes.DirEntrySliceOwn (MallocngBlock γ) bufPtr dqDir [] ∗
           if dqDir = .full then ptsToUninit (bufPtr + 0#64) (48 * cap) ∗ MallocngBlock γ bufPtr (48 * cap) else emp)) ∗
      (ptsToU64 sretPtr .full 0xfffffffffffffffe#64 ∗
        ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
        ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
        ptsToU64 (sretPtr + 24#64) .full 0#64 ∗
        ptsToUninit (sretPtr + 32#64) 16 ∗
        ptsTo namePtr dqName addressFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7))) ?_
  refine Entails.trans (sepConj_mono hReclaimAb (sepConj_mono hfold_dir Entails.rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab48 Entails.rfl))
  sep_perm

/-! ## 2. Inductive `Call::Keygen` Loop & Arm Assembly (`B195`, `B24`) -/

private theorem run_keygen_loop_b195_aux
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (x26 x27 : BitVec 64) (F : SepProp) :
    ∀ (rem : Nat) (inv : KeygenLoopInv pl γ) (w8 w22 : BitVec 64),
      inv.n - inv.k = rem →
      inv.spF = ab 0 →
      w8.truncate 32 = BitVec.ofNat 32 inv.n →
      w22.truncate 32 = BitVec.ofNat 32 (inv.k + 1) →
      ((ctx ∗
        KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
        StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
          (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
        ptsTo inv.nextPtr inv.dqTape
          (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
        CoinsState pl inv.dqTape
          (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
          (inv.tape.drop (keygenCoinsOff inv.n)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
          (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
          (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
          ([inv.storesPtr, inv.x23Val, inv.x28Val].map (Val.int .w64))) →
      (ctx ∗ inv.sepProp ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
          ([w8, inv.storesPtr, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64)) := by
  intro rem
  induction rem with
  | zero =>
    intro inv _ _ hrem
    have := inv.hk_lt; omega
  | succ d ih =>
    intro inv w8 w22 hrem hSpF hw8 hw22 hExit
    refine Entails.trans (by sep_perm : _ ⊢ inv.sepProp ∗ (ctx ∗ F)) ?_
    refine run_keygen_loop_opk_b195_ok deps inv w8 w22 x26 x27 (ctx ∗ F)
      hAb hSpF (by omega) hw8 hw22
      (fun w21 => elimBupd_runWpBlock_197 _)
      (fun mid w21 hbase hw21 => ?_)
    have hSpF_m : mid.base.spF = ab 0 := hbase ▸ hSpF
    have hw21_m : w21.truncate 32 =
        BitVec.ofNat 32 (if mid.base.k + 1 < mid.base.n then mid.base.k + 2 else mid.base.k + 1) := by
      rw [hbase]; exact hw21
    have hw22_m : w22.truncate 32 = BitVec.ofNat 32 (mid.base.k + 1) := by
      rw [hbase]; exact hw22
    have hkyb := run_keygen_loop_kyber_b197_ok (retPost := retPost) (tailPost := tailPost)
      deps mid w21 x26 x27 w22 (ctx ∗ F)
      hpl hctx hrt hntt hAb hSpF_m hStack hw21_m hw22_m
      (fun hlt => by
        dsimp only
        let invNext : KeygenLoopInv pl γ := { mid.base with k := mid.base.k + 1, hk_lt := hlt }
        have hrem' : invNext.n - invNext.k = d := by dsimp only [invNext]; rw [hbase]; omega
        have hSpF' : invNext.spF = ab 0 := by dsimp only [invNext]; exact hSpF_m
        have hw8' : ((BitVec.ofNat 32 mid.base.n).zeroExtend 64).truncate 32 = BitVec.ofNat 32 invNext.n := by
          dsimp only [invNext]; bv_omega
        have hw22' : ((BitVec.ofNat 32 (mid.base.k + 2)).zeroExtend 64).truncate 32 =
            BitVec.ofNat 32 (invNext.k + 1) := by
          dsimp only [invNext]; bv_omega
        have hExit' : (ctx ∗
            KeygenEpilogueFrame γ invNext.spF invNext.sretPtr invNext.storesPtr invNext.n invNext.tape invNext.x23Val invNext.x28Val ∗
            StoresOwn pl (MallocngBlock γ) invNext.storesPtr .full
              (keygenStoresFinal invNext.meName invNext.meDev invNext.n invNext.tape) ∗
            ptsTo invNext.nextPtr invNext.dqTape
              (invNext.tape.take (Nat.min (keygenCoinsOff invNext.n) invNext.tape.length)) ∗
            CoinsState pl invNext.dqTape
              (invNext.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff invNext.n) invNext.tape.length))
              (invNext.tape.drop (keygenCoinsOff invNext.n)) ∗
            Sha512HwStorageInv pl ∗
            DeserHeap0 γ pl invNext.gid0 invNext.ma0 invNext.m0 invNext.paFloor invNext.saFloor
              (invNext.remPhys0 - invNext.n * ITER_POOL_PHYS)
              (invNext.remSlots0 - invNext.n * ITER_POOL_SLOTS6400) ∗ F) ⊢
            runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
              ([invNext.storesPtr, invNext.x23Val, invNext.x28Val].map (Val.int .w64)) := by
          dsimp only [invNext]; rw [hbase]; exact hExit
        refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ invNext.sepProp ∗ F) ?_
        exact ih invNext _ _ hrem' hSpF' hw8' hw22' hExit')
      (fun _ => by
        dsimp only; rw [hbase]
        exact Entails.trans (by sep_perm) hExit)
    have hGoalEq : ([mid.base.storesPtr, w21, x26, x27, mid.base.x23Val, mid.base.fp, mid.base.x28Val, w22].map (Val.int .w64)) =
        ([inv.storesPtr, w21, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64)) := by
      rw [hbase]
    rw [hGoalEq] at hkyb
    refine Entails.trans ?_ hkyb
    conv_lhs => rw [AtomSep.pers_dup ctx]
    sep_perm

/-- Inductive `Call::Keygen` loop (`B195`..`B212` → `B213`) discharging all remaining
iterations `k .. n - 1` in ProofLib V5. -/
theorem run_keygen_loop_b195_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (inv : KeygenLoopInv pl γ) (w8 w22 x26 x27 : BitVec 64) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (hSpF : inv.spF = ab 0)
    (hw8 : w8.truncate 32 = BitVec.ofNat 32 inv.n)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (inv.k + 1))
    (hExit :
      (ctx ∗
        KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
        StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
          (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
        ptsTo inv.nextPtr inv.dqTape
          (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
        CoinsState pl inv.dqTape
          (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
          (inv.tape.drop (keygenCoinsOff inv.n)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
          (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
          (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 213
          ([inv.storesPtr, inv.x23Val, inv.x28Val].map (Val.int .w64))) :
    (ctx ∗ inv.sepProp ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
        ([w8, inv.storesPtr, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64)) :=
  run_keygen_loop_b195_aux deps hpl hctx hrt hntt hAb hStack x26 x27 F
    (inv.n - inv.k) inv w8 w22 rfl hSpF hw8 hw22 hExit

/-- End-to-end `Call::Keygen` arm (`B24` → `B308`) on `DeserHeap0` in ProofLib V5. -/
theorem run_keygen_b24_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hAb : RunAbOk maxCallee ab) (hStack : 65536 ≤ maxCallee)
    (storesPtr sretPtr callPtr fp x28Val nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hname : meName.length ≤ 8180) (hn_le : n ≤ 100)
    (hphys : PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys)
    (hslots : PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (F : SepProp)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr
          (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
          (remSlots6400 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400) ∗ F) ⊢ retPost []) :
    (ctx ∗
      ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
      CoinsState pl dqTape nextPtr tape ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗ F) ⊢
    runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 24
      ([storesPtr, sretPtr, 0xffffffffffffffff#64, callPtr, ab 0 + 5968#64, fp, x28Val].map (Val.int .w64)) := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ctx ∗ ptsToUninit (ab 0) 10736 ∗
      CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
      CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
      (ptsToUninit sretPtr 344 ∗ F)) ?_
  refine run_keygen_prelude_b24_ok deps hpl hctx hrt hntt hAb hStack
    storesPtr sretPtr callPtr fp x28Val nextPtr dqTape meName meDev n tape
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hname hn_le hphys hslots
    (ptsToUninit sretPtr 344 ∗ F)
    (fun x23Val hn0 => by
      subst hn0
      simp only [Nat.zero_mul, Nat.sub_zero] at hRet
      refine Entails.trans (by sep_perm)
        (run_keygen_epilogue_b213_ok deps hpl hctx hAb hStack
          sretPtr storesPtr nextPtr x23Val x28Val dqTape meName meDev 0 tape
          gid0 ma0 m0 paFloor saFloor
          (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400)
          hsret hstores (ptsToUninit callPtr 56 ∗ Sha512HwStorageInv pl ∗ F)
          (Entails.trans (by sep_perm) hRet)))
    (fun hlt x23Val x26 x27 => by
      dsimp only
      let inv0 : KeygenLoopInv pl γ :=
        { k := 0, n := n, hk_lt := hlt, hn_le := hn_le,
          spF := ab 0, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
          x23Val := x23Val, x28Val := x28Val,
          meName := meName, meDev := meDev, tape := tape,
          nextPtr := nextPtr, dqTape := dqTape,
          gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
          remPhys0 := remPhys - PRELUDE_POOL_PHYS,
          remSlots0 := remSlots6400 - PRELUDE_POOL_SLOTS6400,
          hphys_rem := by omega, hslots_rem := by omega }
      refine Entails.trans (by sep_perm :
        _ ⊢ ctx ∗ inv0.sepProp ∗ (ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ F)) ?_
      refine run_keygen_loop_b195_ok deps inv0 ((BitVec.ofNat 32 n).zeroExtend 64) 1#64 x26 x27
        (ptsToUninit callPtr 56 ∗ ptsToUninit sretPtr 344 ∗ F)
        hpl hctx hrt hntt hAb hStack rfl (by dsimp only [inv0]; bv_omega) rfl ?_
      dsimp only [inv0]
      exact Entails.trans (by sep_perm)
        (run_keygen_epilogue_b213_ok deps hpl hctx hAb hStack
          sretPtr storesPtr nextPtr x23Val x28Val dqTape meName meDev n tape
          gid0 ma0 m0 paFloor saFloor
          (remPhys - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
          (remSlots6400 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)
          hsret hstores (ptsToUninit callPtr 56 ∗ Sha512HwStorageInv pl ∗ F)
          (Entails.trans (by sep_perm) hRet)))

/-! ## 3. Whole-Function `libsignal_cli::run` `Call::Keygen` Contract (`cli_run_keygen_deser_atom_ok`) -/

/-- Whole-function `libsignal_cli::run` `AbiSpec` specialized to `Call::Keygen` on `DeserHeap0`
(handling the unconditional `s.identity.address()?` prologue on empty/valid directories). -/
@[expose] noncomputable def cliRunKeygenDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (input tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 98304
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 input.length ∧
      sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + input.length ≤ 2 ^ 64 ∧
      meName.length ≤ 8180 ∧ n ≤ 100 ∧ DirValidRead tree [] [] addressFileBytes ∧
      tree.entries (Arm64.normalizePath "address") = none ∧
      poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys ∧
      poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
    StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
    ptsTo inputPtr dqIn input ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    CliRunResultOwn pl (MallocngBlock γ) sretPtr
      (some (keygenStoresFinal meName meDev n tape, [])) ∗
    ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
    ptsTo inputPtr dqIn input ∗
    ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
    CoinsState pl dqTape
      (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
      (tape.drop (keygenCoinsOff n)) ∗
    CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
      (remSlots6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)

#derive_abi_frames cliRunKeygenDeserSpec

/-- Whole-function `cliRunAtom` `AbiCallOk` contract for `Call::Keygen` on `DeserHeap0`. -/
theorem cli_run_keygen_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (input tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        tree meName meDev n input tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplK; have _ := hctxK
  have hcode : ctx ⊢ CodeAtomLoaded cliRunAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by
      unfold Cli.ExtDepsPlacement.CliMainCoreLoadedCtx Cli.ExtDepsPlacement.CliMainCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded cliRunAtom pl :=
    ctx_entails_no_veneers (hpl.hrm.no_veneers cliRunAtom.id)
  let targetSpec := cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
    tree meName meDev n input tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2, Val.int .w64 a3, Val.int .w64 a4] =>
          ⌜a0 = sretPtr ∧ a1 = callPtr ∧ a2 = storesPtr ∧
            a3 = inputPtr ∧ a4 = BitVec.ofNat 64 input.length ∧
            sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
            inputPtr.toNat + input.length ≤ 2 ^ 64 ∧
            meName.length ≤ 8180 ∧ n ≤ 100 ∧ DirValidRead tree [] [] addressFileBytes ∧
            tree.entries (Arm64.normalizePath "address") = none ∧
            poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys ∧
            poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
          ctx ∗
          ptsToUninit sretPtr 344 ∗
          CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
          ptsTo inputPtr dqIn input ∗
          CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        | _ => ⌜False⌝
      post := fun _ _ => targetSpec.post default default }
  have hMain := abiCallOk_of_run_wpBlock (onExit := onExit) (pl := pl) (ctx := ctx)
    87472 v4Spec hcode hven (fun args ab hAb => by
      dsimp only [v4Spec]
      split
      · rename_i a0 a1 a2 a3 a4
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, ha3, ha4, hsret, hstores, _hin, hname, hn_le,
            hvalid, hentNone, hphys, hslots⟩ => ?_
        subst a0 a1 a2 a3 a4
        -- Unfold `StoresOwn` only for `identityOwn` (`DirOwn` at `storesPtr`) around `Dir::get`
        let dirPre : SepProp :=
          DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        let dirPost : SepProp :=
          DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7)
        let restStores : SepProp :=
          DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full [] ∗
          DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []
        have hDirOk : AbiCallOk onExit
            (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
            { stackNeed := 112 + 8432
              pre := fun rb =>
                ⌜rb.x0 = ab 0 + 1232#64 ∧ rb.x1 = storesPtr ∧
                  rb.x2 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id ∧ rb.x3 = 7#64 ∧
                  (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧
                  (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat + 7 ≤ 2 ^ 64⌝ ∗
                ptsToUninit (ab 0 + 1232#64) 48 ∗
                ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
                dirPre
              post := fun _ _ =>
                ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
                ptsToU64 (ab 0 + 1240#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 1248#64) .full 1#64 ∗
                ptsToU64 (ab 0 + 1256#64) .full 0#64 ∗
                ptsToUninit (ab 0 + 1264#64) 16 ∗
                ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes ∗
                dirPost } :=
          AbiCallOk.conseq
            (spec := dirGetMissingEmptyDeserSpec γ pl (ab 0 + 1232#64) storesPtr
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
              .full .discarded dqFs tree gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
            (Nat.le_refl _)
            (fun rb => by
              dsimp only [dirGetMissingEmptyDeserSpec, dirPre]
              refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h48, h7⟩ => ?_
              exact pure_sepConj_intro_left
                ⟨h0, h1, h2, h3, h48, h7, hvalid, hentNone, by omega, by omega⟩ (by sep_perm))
            (fun _ _ => by dsimp only [dirGetMissingEmptyDeserSpec, dirPost]; sep_perm)
            (dir_get_missing_empty_deser_atom_ok deps (ab 0 + 1232#64) storesPtr
              (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
              .full .discarded dqFs tree gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl hctx hrt)
        have hAddrEmptyOk := cli_address_empty_atom_ok (onExit := onExit) (ab 0 + 5968#64) 1#64 hpl hctx
        dsimp only [cliAddressEmptySpec] at hAddrEmptyOk
        rw [show (ab 0 + 5968#64) + 8#64 = ab 0 + 5976#64 by bv_omega] at hAddrEmptyOk
        have hUnfoldSt : StoresOwn pl (MallocngBlock γ) storesPtr .full {} ⊢
            DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗ restStores := by
          unfold StoresOwn; refine pure_sepConj_elim_left fun _ => by dsimp only [restStores]; sep_perm
        have hFoldSt : (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗ restStores) ⊢
            StoresOwn pl (MallocngBlock γ) storesPtr .full {} := by
          unfold StoresOwn; exact pure_sepConj_intro_left hstores (by dsimp only [restStores]; sep_perm)
        refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hUnfoldSt) ?_
        refine Entails.trans (by dsimp only [dirPre]; sep_perm :
          _ ⊢ ctx ∗ ptsToUninit (ab 0) 10736 ∗ dirPre ∗
            CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
            (restStores ∗ ptsToUninit sretPtr 344 ∗ ptsTo inputPtr dqIn input ∗
              CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ Sha512HwStorageInv pl)) ?_
        refine run_b0_keygen_entry_ok (MallocngBlock γ) sretPtr callPtr storesPtr inputPtr
          input.length meName meDev (BitVec.ofNat 32 n) dirPre dirPost
          (restStores ∗ ptsToUninit sretPtr 344 ∗ ptsTo inputPtr dqIn input ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ Sha512HwStorageInv pl)
          hpl hctx hrt hAb (112 + 8432) (by omega) hDirOk 1200 (by omega) hAddrEmptyOk
          (fun lPtr => by
            dsimp only [dirPost]
            refine Entails.trans (by sep_perm :
              _ ⊢ (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗ restStores) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ hFoldSt) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ ctx ∗ ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
                CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
                StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
                CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
                DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
                  (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) ∗
                (ptsTo inputPtr dqIn input ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)) ?_
            exact run_keygen_b24_ok deps hpl hctx hrt hntt hAb (by omega)
              storesPtr sretPtr callPtr (ab 0 + 10736#64) lPtr nextPtr dqTape meName meDev n tape
              gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7)
              hname hn_le (by omega) (by omega) hsret hstores
              (ptsTo inputPtr dqIn input ∗ CliHwStorageInv pl ∗ openatCap ∗ fsTreeOwn dqFs tree)
              (Entails.trans (by dsimp only [targetSpec, cliRunKeygenDeserSpec]; sep_perm) (bupd_intro _)))
      · exact pure_sepConj_elim_left False.elim)
  refine abiCallOk_conseq_ctx (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cliRun_cc (cliRunHintsSplit.frameSize + 87472) v4Spec)
    (target := targetSpec)
    (by change cliRunHintsSplit.frameSize + 87472 ≤ 98304; decide)
    (fun rb => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvArgs,
        Arm64Loc.readMachineRegs, cliRun_cc, v4Spec, targetSpec, cliRunKeygenDeserSpec, List.map]
      sep_perm)
    (fun _ _ => by
      dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, ProofLib.Arm64.V4.readCallConvRets,
        cliRun_cc, v4Spec, targetSpec, cliRunKeygenDeserSpec, List.map]
      exact Entails.rfl)
    hMain

end LibsignalBinary.Proofs.Cli.MainRunKeygenTop
