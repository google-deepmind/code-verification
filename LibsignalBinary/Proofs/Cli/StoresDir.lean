/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDir3 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5DirGetDecomp
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.StoresDirPath
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `libsignal_cli::stores::Dir` Contracts (`Cli.StoresDir`)

Proves `0-sorry` `AbiCallOk` contract `dir_get_ok` (ProofLib V5 unified contract across in-memory
hits, missing disk files, bounded disk files, and over-cap disk files), re-exports
`dir_get_hit_ok`, `dir_put_string_ok`, and `dir_put_str_ok`, and packages
`cliStoresIntraDeps_of_parse` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDir

export LibsignalBinary.Proofs.Cli.StoresDir2 (dir_put_string_atom_ok dir_put_string_ok)
export LibsignalBinary.Proofs.Cli.StoresDir3 (dir_put_str_atom_ok dir_put_str_ok dir_get_hit_atom_ok dir_get_hit_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  ptsToUninit_zero ptsToUninit_add fsTreeOwn cStringOfBytes ValidRelFilePath
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt)
open ProofLib.V4 (SymId BlockId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith
  FrameChunksAbLayoutMin arm64V4Arch arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin
  aapcs64CallConv aapcs64Sret)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall progArch)
open ProofLib.Arm64.V5 (Arm64ProgLinked aapcs64GprVals matchGprList mkV4SretSpec
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret)
open GeneratedLean.VDec.CliV5DirGetDecomp (
  cliDirGet_cc cliDirGet_ccTable cliDirGet_hints cliDirGet_l1 cliDirGet_l2
  cliDirGet_atom_ok cliDirGet_no_tpidr
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok ErrnoOwn)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustAllocSym rustDeallocSym
  rustNoAllocShimSpec rdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec openatCap)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (bcmp_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readFileMissingSpec readFileExistingSpec
  file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirEntrySliceOwn DirOwn freeBlockNoRefundSpec
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirEffectivePath DirValidRead dirGetOpt
  PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  decimalSpec pathSpec addressTextSpec decodeKyberPreKeySpec
  dirGetHitSpec dirGetSpec)
open LibsignalBinary.Proofs.Cli.StoresDirPath (DIR_PATH_PHYS dirPath4096Spec
  mallocPhysCost_small stores_path_4096_ok)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresDataCtxPart1
  CliStoresDirPutCtx CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresDir1 (dropPl_of_stores VecU8Tail rustVecU8Own_open_slice
  rustVecU8Own_close_slice dirEntrySliceOwn_cons)
open LibsignalBinary.Proofs.Cli.StoresDir2 (dirPutStringAtom dirGetAtom mul48_shift_simple)
open LibsignalBinary.Proofs.Cli.StoresDir3 (dirPutStrAtom pack_ok_vec_sret)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (rodata_dir_ptsTo)
open LibsignalBinary.Generated.Cli (cst4_offcAtom cst16_off0Atom cst16_off10Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom)

abbrev pathAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
abbrev errReadMsgAtom := lanon_003f00a79e91920624d59726495b7b90_65Atom

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ emp := by
  sep_cancel

private theorem entails_ite_true {c : Prop} [Decidable c] {P A B : SepProp}
    (hc : c) (h : P ⊢ A) : P ⊢ if c then A else B := by
  simp only [hc, ↓reduceIte]; exact h

private theorem entails_ite_false {c : Prop} [Decidable c] {P A B : SepProp}
    (hc : ¬c) (h : P ⊢ B) : P ⊢ if c then A else B := by
  simp only [hc, ↓reduceIte]; exact h

private theorem ctx_entails_no_veneers {ctx : SepProp} [SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt atom.id off = none) : ctx ⊢ AtomVeneersLoaded atom pl := by
  unfold AtomVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := ctx)) (AtomSep.pers_mono ?_)
  refine AtomSep.sepForall_intro fun r => AtomSep.sepForall_intro fun v => AtomSep.sepImp_intro ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_sepConj_elim_left fun h => ?_)
  have hv := h.2.2; rw [hno] at hv; cases hv

private theorem abiCallOk_of_stackNeed_gt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hgt : 0xfffffffffffffff0 < spec.stackNeed) :
    AbiCallOk onExit entry ctx spec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have hle : rb.sp.toNat ≤ 0xfffffffffffffff0 := by
    have hlt := rb.sp.isLt; omega
  refine Reaches.mono_pre (by unfold StackBelow; sep_perm :
      (ctx ∗ AtomSep.regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
        ⌜cap ≤ rb.sp.toNat⌝ ∗ _) ?_
  exact Reaches.pure_left fun h => False.elim (by omega)

private theorem roDataAtomLoaded_cst16_off10 {pl : LinkPlacement}
    (hshf : pl.atomAddr cst16_off10Atom.id = pl.atomAddr cst16_off0Atom.id) :
    RODataAtomLoaded cst16_off0Atom pl ⊢ RODataAtomLoaded cst16_off10Atom pl := by
  unfold RODataAtomLoaded; apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal' : AtomSep.ObjLink.dataAtomRealizesSlice cst16_off10Atom pl slice = true := by
    unfold AtomSep.ObjLink.dataAtomRealizesSlice at hreal ⊢; rw [hshf]; exact hreal
  rw [← hshf]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s => ⌜AtomSep.ObjLink.dataAtomRealizesSlice cst16_off10Atom pl s = true⌝ ∗
      ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded s) slice)

private theorem cst16_bytes_eq :
    Arm64.leBytes128 (Arm64.word128OfBytesLE cst16_off10Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64 := by decide +kernel

private theorem rustVecU8Buf_to_tail (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Buf block cap ptr bs ⊢
      ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full bs ∗ VecU8Tail block cap ptr .full bs := by
  unfold RustVecU8Buf VecU8Tail
  by_cases hc : cap = 0
  · subst hc; simp only [↓reduceIte]
    apply AtomSep.pure_elim; rintro ⟨hbs, hne⟩; subst hbs
    simp only [ptsTo_nil, emp_sepConj]
    exact pure_sepConj_intro_left ⟨by decide, by decide, hne, by simp [Nat.le_of_lt ptr.isLt]⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hne, _, _, hbnd⟩
    exact pure_sepConj_intro_left ⟨hle, hc63, hne, hbnd⟩ (by sep_cancel)

private theorem pack_err_read_sret (block : BitVec 64 → Nat → SepProp)
    {sretPtr msgBuf : BitVec 64} (pl : LinkPlacement)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hmsgNe : msgBuf ≠ 0#64) (hmsgBnd : msgBuf.toNat + 22 ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf ++ leBytes64 22#64) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64) ∗
      ptsTo msgBuf .full errReadMsgAtom.bytes ∗ block msgBuf 22) ⊢
      ResultNeg2AnyErrOwn block 24 (RustVecU8Own block) sretPtr .full none := by
  have hs8 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have herr_len : errReadMsgAtom.bytes.length = 22 := by decide +kernel
  sep_rw [Entails.of_eq (ptsToU64_pair_eq sretPtr (speTagBaseWord + 1#64) 22#64).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (sretPtr + 16#64) msgBuf 22#64).symm]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 22#64 ∗ ptsToU64 (sretPtr + 16#64) .full msgBuf ∗
      ptsToU64 ((sretPtr + 16#64) + 8#64) .full 22#64 ∗
      ptsTo msgBuf .full errReadMsgAtom.bytes ∗ block msgBuf 22) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full errReadMsgAtom.bytes := by
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega,
        show ((sretPtr + 8#64) + 8#64) + 8#64 = (sretPtr + 8#64) + 16#64 by bv_omega,
        show (22#64 : BitVec 64) = BitVec.ofNat 64 22 from rfl]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 22); refine Entails.trans ?_ (sepExists_intro _ msgBuf)
    rw [herr_len]; refine pure_sepConj_intro_left ⟨hs8, Nat.le_refl 22, by decide, hmsgNe, hmsgBnd⟩ ?_
    simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_cancel
  sep_rw [hvec]; unfold ResultNeg2AnyErrOwn SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 errReadMsgAtom.bytes
    (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64)))
  dsimp only [SignalProtocolErrorValOwn]; refine pure_sepConj_intro_left ⟨hsret48, by decide, by simp⟩ ?_
  rw [show BitVec.ofNat 64 1 = 1#64 from rfl]; sep_cancel

private theorem dir_get_pa2_le {physAvail pa2 : Nat} (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    physAvail - DIR_GET_PHYS ≤ pa2 := by
  rw [show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl, show DIR_PATH_PHYS = 1100000 from rfl] at *
  generalize IO_CALL_PHYS = c at *; omega

private theorem dir_get_sa2_le {slotsAvail sa2 : Nat} (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    slotsAvail - DIR_GET_SLOTS ≤ sa2 := by unfold PATH_SLOTS DIR_GET_SLOTS IO_CALL_SLOTS at *; omega

private theorem dir_get_err_pa2 {physAvail pa2 : Nat} (hp : DIR_GET_PHYS ≤ physAvail)
    (h : physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ pa2) :
    mallocPhysCost 22 ≤ pa2 ∧ physAvail - DIR_GET_PHYS ≤ pa2 - mallocPhysCost 22 := by
  have hm : mallocPhysCost 22 = 132128 := by decide +kernel
  rw [hm, show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl, show DIR_PATH_PHYS = 1100000 from rfl] at *
  generalize IO_CALL_PHYS = c at *; omega

private theorem dir_get_err_sa2 {slotsAvail sa2 : Nat} (hs : DIR_GET_SLOTS ≤ slotsAvail)
    (h : slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ sa2) :
    mallocSlotsCost 22 ≤ sa2 ∧ slotsAvail - DIR_GET_SLOTS ≤ sa2 - mallocSlotsCost 22 := by
  have hm : mallocSlotsCost 22 = 32 := by decide +kernel
  rw [hm]; unfold PATH_SLOTS DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega

/-! ## 2. ProofLib V5 `dirGet` Linking (`MidProg`, `dirGetExt`, `dirGetLinked`) -/

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | _ => default

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) (regsOfGprList rs))

private abbrev abiToV4Sret2 (ccId : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId 2
    (fun x8 xs => match xs with
      | [x0, x1] => abi.pre { (default : MachineRegs) with x0, x1, x8 }
      | _ => ⌜False⌝)
    (fun x8 xs => match xs with
      | [x0, x1] => abi.post { (default : MachineRegs) with x0, x1, x8 } default
      | _ => ⌜False⌝)

section
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl}
  {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
  {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
  {sessDeserBounded : List (BitVec 8) → Prop}
  {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
  {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}

private abbrev dirGetMaxCalleeStack (m : MallocngIface onExit pl) : Nat :=
  8432 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private abbrev dirGetStackOf (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 0
  | 1 => 0
  | 2 => m.mallocStackNeed
  | 3 => 0
  | 4 => 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  | 5 => 0
  | 6 => 8432 + Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)
  | 10 => m.freeStackNeed
  | 99 => 112 + dirGetMaxCalleeStack m
  | _ => 0

private def dirGetSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "bcmp"
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.atomAddr pathAtom.id
  | 5 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 6 => pl.symAddr readFileSym
  | 7 => pl.atomAddr errReadMsgAtom.id
  | 8 => pl.atomAddr cst16_off10Atom.id
  | 9 => pl.atomAddr cst4_offcAtom.id
  | 10 => pl.symAddr rustDeallocSym
  | 99 => pl.atomAddr dirGetAtom.id
  | _ => 0#64

private def dirGetExt (pl : LinkPlacement) (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := dirGetSymAddr pl
  callConvs := cliDirGet_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym ccId sp =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ p1 p2 dq1 dq2 bs1 bs2,
      sp = abiToV4Gpr 1 3 1 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) ∨
    (sym = 1 ∧ ccId = 2 ∧ sp = abiToV4Gpr 2 0 0 rustNoAllocShimSpec) ∨
    (sym = 2 ∧ ccId = 3 ∧ ∃ pa sa,
      sp = abiToV4Gpr 3 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) ∨
    (sym = 3 ∧ ccId = 1 ∧ ∃ dqSrc srcBs,
      sp = abiToV4Gpr 1 3 1 (memcpyUninitSpec dqSrc srcBs)) ∨
    (sym = 4 ∧ ccId = 4 ∧ ∃ sretP dirP nameP dqD dqN d n pa sa,
      sp = abiToV4Gpr 4 5 0 (dirPath4096Spec m sretP dirP nameP dqD dqN d n pa sa)) ∨
    (sym = 6 ∧ ccId = 6 ∧
      ((∃ sretP pathP dqF dqP tr pb,
        sp = abiToV4Sret2 6 (readFileMissingSpec sretP pathP dqF dqP tr pb)) ∨
       (∃ sretP pathP dqF dqP tr pb content pa sa,
        sp = abiToV4Sret2 6 (readFileExistingSpec m sretP pathP dqF dqP tr pb content pa sa)))) ∨
    (sym = 10 ∧ ccId = 7 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 7 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))

private def dirGetProg (m : MallocngIface onExit pl) : MidProg :=
  MidProg.add MidProg.empty 99
    { fn := cliDirGet_l2, cc := 0,
      abPred := FrameChunksAbLayoutMin (112 + dirGetMaxCalleeStack m) 112 cliDirGet_hints.chunks }

private theorem dirGet_linked
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded
      sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) :
    Arm64ProgLinked onExit ctx (dirGetProg m) (dirGetExt pl m) (dirGetStackOf m) .sysv where
  extSound sym ccId cc sig sp _ hCall hLk hSig := by
    have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
      Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
    rcases hCall with ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dqSrc, srcBs, rfl⟩ |
      ⟨rfl, rfl, sretP, dirP, nameP, dqD, dqN, d, n, pa, sa, rfl⟩ |
      ⟨rfl, rfl, hrf⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 3 1 (dirGetStackOf m 0) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (bcmp_in_runtime_ctx hpl.runtime hext.runtimeCtx p1 p2 dq1 dq2 bs1 bs2)
    · have hcc : cc = aapcs64CallConv 0 0 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 0 0 (dirGetStackOf m 1) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx)
    · have hcc : cc = aapcs64CallConv 2 1 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 2 1 (dirGetStackOf m 2) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 3 1 (dirGetStackOf m 3) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSrc srcBs hpl.sym_memcpy))
    · have hcc : cc = aapcs64CallConv 5 0 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 4 = some (aapcs64CallConv 5 0 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 5 0 (dirGetStackOf m 4) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (stores_path_4096_ok m sretP dirP nameP dqD dqN d n pa sa hpl hctx hext.runtimeCtx hext.mallocCtx)
    · have hcc : cc = aapcs64Sret 2 := by
        have h1 : cliDirGet_ccTable.lookup 6 = some (aapcs64Sret 2) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (dirGetStackOf m 6) .sysv :=
        Option.some.inj (hSig.symm.trans (ProofLib.Arm64.V4.callConvToCallSig?_aapcs64Sret2 (dirGetStackOf m 6)))
      subst hsigEq
      rcases hrf with ⟨sretP, pathP, dqF, dqP, tr, pb, rfl⟩ |
        ⟨sretP, pathP, dqF, dqP, tr, pb, content, pa, sa, rfl⟩
      · exact fnSpecAt_of_abiCallOk_sret (ccId := 6) (nArgs := 2) (stackNeed := dirGetStackOf m 6)
          (by simp only [readFileMissingSpec, dirGetStackOf]; omega)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hext.read_file_missing_ok sretP pathP dqF dqP tr pb)
      · exact fnSpecAt_of_abiCallOk_sret (ccId := 6) (nArgs := 2) (stackNeed := dirGetStackOf m 6)
          (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hext.read_file_existing_ok sretP pathP dqF dqP tr pb content pa sa)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := by
        have h1 : cliDirGet_ccTable.lookup 7 = some (aapcs64CallConv 3 0 0 0 false) := by decide
        exact Option.some.inj (hLk.symm.trans h1)
      subst hcc
      have hsigEq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (dirGetStackOf m 10) .sysv :=
        Option.some.inj (hSig.symm.trans rfl)
      subst hsigEq
      exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa (dropPl_of_stores hpl) hext.runtimeCtx hext.mallocCtx)
  fnLower sym mf cc envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : sym = 99
    · subst hEq
      unfold dirGetProg at hLookup
      rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      have hccEq : cc = cliDirGet_cc := by
        have h1 : cliDirGet_ccTable.lookup 0 = some cliDirGet_cc := by decide
        exact Option.some.inj (hC.symm.trans h1)
      subst hccEq
      have hcode : ctx ⊢ CodeAtomLoaded dirGetAtom pl :=
        Entails.trans hctx (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
      have hven : ctx ⊢ AtomVeneersLoaded dirGetAtom pl :=
        ctx_entails_no_veneers (hpl.no_veneers dirGetAtom.id)
      have hStackLe : ∀ d ∈ cliDirGet_hints.callees, dirGetStackOf m d.sym ≤ dirGetMaxCalleeStack m := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [dirGetStackOf, dirGetMaxCalleeStack, Nat.max_def]; split_ifs <;> omega)
      have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
          (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
          desc ∈ cliDirGet_hints.callees →
          cliDirGet_ccTable.lookup desc.ccId = some calleeCc →
          ProofLib.Arm64.V4.callConvToCallSig? calleeCc (dirGetStackOf m desc.sym) desc.flavor = some sig →
          envCtx.calls desc.sym desc.ccId spec →
          pl.isUndefWeakTarget desc.target = false ∧
          ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec) := by
        intro desc calleeCc sig spec hd hLk hSig hCall
        simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by rfl, ?_⟩ <;>
          · have hfn := hEnv _ _ calleeCc sig spec hLk hSig hCall
            simp only [dirGetExt, dirGetSymAddr, LinkPlacement.resolveTarget_sym_zero,
              LinkPlacement.resolveTarget_atom_zero] at hfn ⊢
            exact hfn
      have hDataRefs : ∀ d ∈ cliDirGet_hints.dataRefs,
          envCtx.symAddr d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl
        rw [hSym]; simp only [dirGetExt, dirGetSymAddr, LinkPlacement.resolveTarget_atom_zero]
        exact BitVec.add_zero _
      have hSyms : ∀ d ∈ cliDirGet_hints.syms,
          envCtx.symAddr d.sym = pl.resolveTarget d.target d.addend := by
        intro d hd; simp only [cliDirGet_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          (rw [hSym]; simp only [dirGetExt, dirGetSymAddr, LinkPlacement.resolveTarget_atom_zero]; rfl)
      have hPres : ∀ l ∈ ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, l ∈ cliDirGet_cc.preservedLocs := by
        intro l hl; simp only [ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved, cliDirGet_cc,
          List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; tauto
      have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit dirGetAtom pl ctx
        cliDirGet_ccTable cliDirGet_cc cliDirGet_hints cliDirGet_l1 envCtx
        (dirGetMaxCalleeStack m) (fun d => dirGetStackOf m d.sym)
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
    · unfold dirGetProg at hLookup
      rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-! ## 3. Modular V5 Miss-Path Block Proofs (`B3`/`B4`/`B2`, `B8`..`B20`, `B21`..`B26`) -/

private abbrev dirGetWpBlk (pl : LinkPlacement) (m : MallocngIface onExit pl)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased (dirGetProg m) (dirGetExt pl m) { tlsBase := 0#64 }
    (fun o _ => onExit o)) .erased (dirGetExt pl m) { tlsBase := 0#64 } cliDirGet_l2 ab
    post post (fun o _ => onExit o) blkId args

private theorem dirGetWpBlk_cast {ab : ProofLib.V4.AllocaId → BitVec 64} {post : List Val → SepProp}
    {blkId : BlockId} {P : SepProp} {args1 args2 : List Val}
    (hEq : args1 = args2) (h : P ⊢ dirGetWpBlk pl m ab post blkId args2) :
    P ⊢ dirGetWpBlk pl m ab post blkId args1 := by
  rw [hEq]; exact h

private theorem dirGetWpBlk_bupd {ab : ProofLib.V4.AllocaId → BitVec 64} {post : List Val → SepProp}
    {blkId : BlockId} {args : List Val}
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd cliDirGet_l2 16 blkId false = true) :
    (|==> dirGetWpBlk pl m ab post blkId args) ⊢ dirGetWpBlk pl m ab post blkId args := by
  unfold dirGetWpBlk
  exact ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) hAbs

private theorem matchGprList_false (n : Nat) (args : List Val) :
    matchGprList n args (fun _ => ⌜False⌝) ⊢ ⌜False⌝ := by
  induction n generalizing args with
  | zero =>
    cases args with
    | nil => exact Entails.rfl
    | cons _ _ => exact Entails.rfl
  | succ n ih =>
    cases args with
    | nil => exact Entails.rfl
    | cons v rest =>
      cases v with
      | int w _ =>
        cases w with
        | w64 => exact ih rest
        | w8 | w16 | w32 => exact Entails.rfl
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

private theorem dirGetExt_bcmp (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    (dirGetExt pl m).calls 0 1 (abiToV4Gpr 1 3 1 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)) :=
  Or.inl ⟨rfl, rfl, p1, p2, dq1, dq2, bs1, bs2, rfl⟩

private theorem dirGetExt_noAlloc :
    (dirGetExt pl m).calls 1 2 (abiToV4Gpr 2 0 0 rustNoAllocShimSpec) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem dirGetExt_alloc (pa sa : Nat) :
    (dirGetExt pl m).calls 2 3 (abiToV4Gpr 3 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pa, sa, rfl⟩))

private theorem dirGetExt_memcpy (dqSrc : Dfrac) (srcBs : List (BitVec 8)) :
    (dirGetExt pl m).calls 3 1 (abiToV4Gpr 1 3 1 (memcpyUninitSpec dqSrc srcBs)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dqSrc, srcBs, rfl⟩)))

private theorem dirGetExt_path (sretP dirP nameP : BitVec 64) (dqD dqN : Dfrac)
    (d n : List (BitVec 8)) (pa sa : Nat) :
    (dirGetExt pl m).calls 4 4 (abiToV4Gpr 4 5 0 (dirPath4096Spec m sretP dirP nameP dqD dqN d n pa sa)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sretP, dirP, nameP, dqD, dqN, d, n, pa, sa, rfl⟩))))

private theorem dirGetExt_readMissing (sretP pathP : BitVec 64) (dqF dqP : Dfrac)
    (tr : FsTree) (pb : List (BitVec 8)) :
    (dirGetExt pl m).calls 6 6 (abiToV4Sret2 6 (readFileMissingSpec sretP pathP dqF dqP tr pb)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨sretP, pathP, dqF, dqP, tr, pb, rfl⟩⟩)))))

private theorem dirGetExt_readExisting (sretP pathP : BitVec 64) (dqF dqP : Dfrac)
    (tr : FsTree) (pb content : List (BitVec 8)) (pa sa : Nat) :
    (dirGetExt pl m).calls 6 6 (abiToV4Sret2 6 (readFileExistingSpec m sretP pathP dqF dqP tr pb content pa sa)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨sretP, pathP, dqF, dqP, tr, pb, content, pa, sa, rfl⟩⟩)))))

private theorem dirGetExt_dealloc (ptr : BitVec 64) (req pa sa : Nat) :
    (dirGetExt pl m).calls 10 7 (abiToV4Gpr 7 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩)))))

private theorem ptsToU64_pair_w128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (Val.encodeLE .w128 (.v128 (b ++ a))) := by
  rw [ptsToU64_pair_eq]
  congr 1
  change leBytes64 a ++ leBytes64 b = Arm64.leBytes128 (b ++ a)
  exact (ProofLib.Core.V5.leBytes128_append64 b a).symm

private theorem ptsTo_bupd_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 Entails.rfl rfl rfl

private theorem vecTail_to_uninit (block : BitVec 64 → Nat → SepProp) {cap : Nat} {bufPtr : BitVec 64}
    {bs : List (BitVec 8)} (hcap : cap ≠ 0) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ VecU8Tail block cap bufPtr .full bs) ⊢
      |==> (ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold VecU8Tail
  simp only [hcap, ↓reduceIte]
  have h1 : ptsTo bufPtr .full bs ⊢ |==> ptsToUninit bufPtr bs.length := ptsTo_bupd_uninit bufPtr bs
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo bufPtr .full bs ∗
      (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) ?_
  refine Entails.trans (sepConj_mono_left _ h1) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  have hadd := ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)
  rw [Nat.add_sub_cancel' hle] at hadd
  rw [← sepConj_assoc, ← hadd]
  exact Entails.rfl

private theorem open_vec_slice {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 → bufPtr.toNat + bs.length ≤ 2 ^ 64 →
      ((ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr dq bs ∗ VecU8Tail block cap bufPtr dq bs) ∗ R) ⊢ Q) :
    (RustVecU8Own block hdrPtr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (rustVecU8Own_open_slice block hdrPtr dq bs)) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  exact Entails.trans (by sep_perm) (h cap bufPtr h1 h2 h3 h4 h5 h6)

private theorem open_dirOwn {block : BitVec 64 → Nat → SepProp} {dirPtr pathPtr : BitVec 64}
    {pathLen : Nat} {dq : Dfrac} {changed : List (List (BitVec 8) × List (BitVec 8))} {R Q : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      dirPtr.toNat + 40 ≤ 2 ^ 64 → changed.length ≤ cap → cap < 2 ^ 63 → 48 * cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + 48 * cap ≤ 2 ^ 64 →
      ((ptsToU64 dirPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (dirPtr + 8#64) dq bufPtr ∗
        ptsToU64 (dirPtr + 16#64) dq (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) dq pathPtr ∗ ptsToU64 (dirPtr + 32#64) dq (BitVec.ofNat 64 pathLen) ∗
        (if cap = 0 then emp else DirEntrySliceOwn block bufPtr dq changed ∗
          (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
            block bufPtr (48 * cap) else emp))) ∗ R) ⊢ Q) :
    (DirOwn block dirPtr pathPtr pathLen dq changed ∗ R) ⊢ Q := by
  unfold DirOwn
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact Entails.trans (by sep_perm) (h cap bufPtr h1 h2 h3 h4 h5 h6 h7)

private theorem ab0_layout_props {maxCallee : Nat} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin (112 + maxCallee) 112 cliDirGet_hints.chunks ab)
    (hPos : 0 < maxCallee) (hMax : 112 + maxCallee ≤ 0xfffffffffffffff0) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 48 ≤ 2 ^ 64 := by
  have hOff : ProofLib.Arm64.V4.frameChunkAllocaOff 112 cliDirGet_hints.chunks 0 = -(112 : Int) := by decide
  have hNe : ab 0 ≠ 0#64 := hAb.ab_ne_zero hOff (by omega) hMax
  obtain ⟨sp0, hSp16, hMin, hEq⟩ := hAb
  have hGe : 112 + maxCallee ≤ sp0.toNat := hMin hMax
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
  have hAl8 : (ab 0).toNat % 8 = 0 := by omega
  have hBnd48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := by have hlt := sp0.isLt; omega
  exact ⟨hNe, hAl8, hBnd48⟩

private theorem ofNat64_mul48_ne_48 {n : Nat} (h1 : 1 ≤ n) (hbnd : 48 * (n + 1) < 2 ^ 63) :
    ¬ ((BitVec.ofNat 64 (48 * (n + 1)) == 48#64) = true) := by
  rw [beq_iff_eq]; intro h
  have h1' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1'
  change 48 * (n + 1) = 48 at h1'
  omega

private theorem ofNat64_mul48_sub_48 {n : Nat} (hbnd : 48 * (n + 1) < 2 ^ 63) :
    BitVec.ofNat 64 (48 * (n + 1)) - 48#64 = BitVec.ofNat 64 (48 * n) := by
  have h1 : (BitVec.ofNat 64 (48 * (n + 1))).toNat = 48 * (n + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 (48 * n)).toNat = 48 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, h1, h2, show (48#64 : BitVec 64).toNat = 48 from rfl]; omega

private theorem ofNat64_bne_of_ne {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hne : a ≠ b) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true := by
  rw [bne_iff_ne]; intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact hne h1

private theorem ofNat64_toNat_of_lt63 {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem next48_bnd {p : BitVec 64} {n : Nat} (h1 : 1 ≤ n)
    (h : p.toNat + 48 * (n + 1) ≤ 2 ^ 64) :
    (p + 48#64).toNat + 48 * n ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add]
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  rw [h48, Nat.mod_eq_of_lt (by omega)]; omega

/-- Loop miss scan: starting at `B3` over a non-empty `DirEntrySliceOwn` whose `dirLookup` is `none`,
reaches `B8` with all slice ownership preserved. -/
private theorem dirGet_scan_miss (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hnBnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (xs : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (F : SepProp),
      xs ≠ [] → dirLookup xs nameBytes = none →
      elemPtr.toNat + 48 * xs.length ≤ 2 ^ 64 → 48 * xs.length < 2 ^ 63 →
      ((DirEntrySliceOwn m.Block elemPtr dqDir xs ∗ ptsTo namePtr dqName nameBytes ∗ F) ⊢
        dirGetWpBlk pl m ab post 8 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
          .int .w64 dirPtr, .int .w64 namePtr]) →
      (DirEntrySliceOwn m.Block elemPtr dqDir xs ∗ ptsTo namePtr dqName nameBytes ∗ F) ⊢
        dirGetWpBlk pl m ab post 3 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
          .int .w64 dirPtr, .int .w64 namePtr,
          .int .w64 (elemPtr + 40#64), .int .w64 (BitVec.ofNat 64 (48 * xs.length))] := by
  intro xs
  induction xs with
  | nil => intro _ _ hne; exact (hne rfl).elim
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    intro elemPtr F _ hlook hbnd h48 hB8
    unfold dirLookup at hlook
    split at hlook
    · cases hlook
    rename_i hk_ne
    rw [dirEntrySliceOwn_cons]
    rw [sepConj_assoc]
    refine open_vec_slice fun kCap kBuf hkHdr hkLe hk63 hkNe hkCapBnd hkBnd => ?_
    have hCloseK : (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
        ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
        ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k) ⊢
        RustVecU8Own m.Block elemPtr dqDir k :=
      rustVecU8Own_close_slice m.Block hkHdr hkLe hk63 hkNe hkCapBnd
    have hAtB2 : (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
        ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
        ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k ∗
        RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
        DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir rest ∗
        ptsTo namePtr dqName nameBytes ∗ F) ⊢
        dirGetWpBlk pl m ab post 2 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
          .int .w64 dirPtr, .int .w64 namePtr,
          .int .w64 (elemPtr + 40#64), .int .w64 (BitVec.ofNat 64 (48 * (rest.length + 1)))] := by
      prog_steps_block
      cases rest with
      | nil =>
        have hEq48 : (BitVec.ofNat 64 (48 * (0 + 1)) == 48#64) = true := by decide
        refine entails_ite_true hEq48 ?_
        rw [dirEntrySliceOwn_cons] at hB8
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
            ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
            ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k) ∗
          (RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
            DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir [] ∗
            ptsTo namePtr dqName nameBytes ∗ F)) ?_
        exact Entails.trans (sepConj_mono_left _ hCloseK) (Entails.trans (by sep_perm) hB8)
      | cons kv' rest' =>
        have h48' : 48 * ((kv' :: rest').length + 1) < 2 ^ 63 := h48
        refine entails_ite_false (ofNat64_mul48_ne_48 (Nat.succ_le_succ (Nat.zero_le _)) h48') ?_
        have hSub := ofNat64_mul48_sub_48 h48'
        have hAdd : elemPtr + 88#64 = (elemPtr + 48#64) + 40#64 := by rw [BitVec.add_assoc]; rfl
        refine dirGetWpBlk_cast (args2 := [Val.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
            .int .w64 dirPtr, .int .w64 namePtr,
            .int .w64 ((elemPtr + 48#64) + 40#64),
            .int .w64 (BitVec.ofNat 64 (48 * (kv' :: rest').length))])
          (by simp only [hSub, hAdd]) ?_
        have hNextBnd := next48_bnd (Nat.succ_le_succ (Nat.zero_le _)) hbnd
        have hNext48 : 48 * (kv' :: rest').length < 2 ^ 63 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 (Nat.le_succ _)) h48'
        refine Entails.trans (by sep_perm) (ih (elemPtr + 48#64)
          (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
            ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
            ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k ∗
            RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗ F)
          (List.cons_ne_nil _ _) hlook hNextBnd hNext48 ?_)
        rw [dirEntrySliceOwn_cons] at hB8
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 elemPtr dqDir (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) dqDir kBuf ∗
            ptsToU64 (elemPtr + 16#64) dqDir (BitVec.ofNat 64 k.length) ∗
            ptsTo kBuf dqDir k ∗ VecU8Tail m.Block kCap kBuf dqDir k) ∗
          (RustVecU8Own m.Block (elemPtr + 24#64) dqDir v ∗
            DirEntrySliceOwn m.Block (elemPtr + 48#64) dqDir (kv' :: rest') ∗
            ptsTo namePtr dqName nameBytes ∗ F)) ?_
        exact Entails.trans (sepConj_mono_left _ hCloseK) (Entails.trans (by sep_perm) hB8)
    simp only [List.length_cons]
    prog_steps_block
    by_cases hlen : k.length = nameBytes.length
    · have hEqLen : ¬ ((BitVec.ofNat 64 k.length != BitVec.ofNat 64 nameBytes.length) = true) := by
        simp [hlen]
      refine entails_ite_false hEqLen ?_
      prog_steps_block
      prog_ext_call! (dirGetExt_bcmp kBuf namePtr dqDir dqName k nameBytes) => r0
      · dsimp only [abiToV4Gpr, regsOfGprList, bcmpSpec]
        exact ⟨rfl, rfl, hlen.symm ▸ ofNat64_toNat_of_lt63 hname63, hlen, hkBnd, hnBnd⟩
      · dsimp only [abiToV4Gpr, regsOfGprList, bcmpSpec]
        rw [sepConj_assoc]
        apply pure_sepConj_elim_left; intro hbcmp
        have hNz : (r0.truncate 32 != 0#32) = true := by
          rw [bne_iff_ne]; intro hz; exact hk_ne (hbcmp.mp hz)
        prog_steps_block
        refine entails_ite_true hNz ?_
        exact Entails.trans (by sep_perm) hAtB2
    · refine entails_ite_true (ofNat64_bne_of_ne (Nat.lt_of_le_of_lt hkLe hk63) hname63 hlen) ?_
      exact Entails.trans (by sep_perm) hAtB2

private theorem ofNat64_and_sign_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h63 : i = 63
  · subst h63
    have htb : n.testBit 63 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
    simp only [BitVec.getLsbD_ofNat, show (63 : Nat) < 64 by decide, decide_true, Bool.true_and,
      htb, Bool.false_and]
  · have hm : ∀ j : Fin 64, j.1 ≠ 63 → (0x8000000000000000#64 : BitVec 64).getLsbD j.1 = false := by decide
    rw [hm ⟨i, hi⟩ h63, Bool.and_false]

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega] at h2
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl] at h1
  conv_lhs => rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem ab0_add24_bnd {p : BitVec 64} (h : p.toNat + 48 ≤ 2 ^ 64) :
    (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

/-- Build effective path `eff := dirEffectivePath dirBytes nameBytes` into `ab 0 + 24..48` starting at `B8`,
converging at `B21` with unified `effCap`/`effPtr` ownership and `m.Heap (pa - DIR_PATH_PHYS) (sa - PATH_SLOTS)`. -/
private theorem dirGet_build_eff_at_8 (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) (F : SepProp)
    (hsum8192 : dirBytes.length + 1 + nameBytes.length ≤ 8192)
    (heff4096 : (dirEffectivePath dirBytes nameBytes).length < 4096)
    (hpBnd : pathPtr.toNat + dirBytes.length ≤ 2 ^ 64)
    (hnBnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hab48 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hpa : DIR_PATH_PHYS ≤ physAvail) (hsa : PATH_SLOTS ≤ slotsAvail)
    (hB21 : ∀ (effCap : Nat) (effPtr : BitVec 64),
      (dirEffectivePath dirBytes nameBytes).length ≤ effCap → effCap < 2 ^ 63 →
      effPtr ≠ 0#64 → effPtr.toNat + effCap ≤ 2 ^ 64 →
      effPtr.toNat + (dirEffectivePath dirBytes nameBytes).length ≤ 2 ^ 64 →
      (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
        ptsToU64 (ab 0 + 32#64) .full effPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length) ∗
        ptsTo effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
        VecU8Tail m.Block effCap effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
        ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
        ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
        ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
        m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) ∗ F) ⊢
        dirGetWpBlk pl m ab post 21 [.int .w64 sretPtr,
          .int .w64 (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length),
          .int .w64 effPtr]) :
    (ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
      ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
      ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
      ptsToUninit (ab 0 + 24#64) 24 ∗ m.Heap physAvail slotsAvail ∗ F) ⊢
      dirGetWpBlk pl m ab post 8 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
        .int .w64 dirPtr, .int .w64 namePtr] := by
  prog_steps_block
  cases dirBytes with
  | nil =>
    have hDir0 : (BitVec.ofNat 64 ([] : List (BitVec 8)).length == 0#64) = true := by decide
    refine entails_ite_true hDir0 ?_
    have hEffEq : dirEffectivePath [] nameBytes = nameBytes := rfl
    have hName4096 : nameBytes.length < 4096 := hEffEq ▸ heff4096
    prog_steps_block
    have hSign0 : ((BitVec.ofNat 64 nameBytes.length &&& 0x8000000000000000#64) == 0#64) = true := by
      rw [ofNat64_and_sign_zero (by omega)]; decide
    refine entails_ite_true hSign0 ?_
    prog_steps_block
    cases nameBytes with
    | nil =>
      have hN0 : (BitVec.ofNat 64 ([] : List (BitVec 8)).length == 0#64) = true := by decide
      refine entails_ite_true hN0 ?_
      rw [ptsToUninit_split24 (ab 0 + 24#64),
        show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega,
        show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by bv_omega]
      prog_steps_block
      prog_steps_block
      have hAt21 := hB21 0 1#64 (Nat.le_refl 0) (by decide) (by decide) (by decide) (by decide)
      simp only [dirEffectivePath, List.isEmpty, ↓reduceIte, VecU8Tail, List.length_nil,
        ptsTo_nil, emp_sepConj] at hAt21 ⊢
      have hHeapMono : m.Heap physAvail slotsAvail ⊢ m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) :=
        m.Heap_mono (Nat.sub_le _ _) (Nat.sub_le _ _)
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ hHeapMono) (Entails.trans (by sep_perm) hAt21)
    | cons nb nrest =>
      have hLenPos : 1 ≤ (nb :: nrest).length := Nat.succ_le_succ (Nat.zero_le _)
      have hLen4096 : (nb :: nrest).length < 4096 := hName4096
      have hNne : ¬ ((BitVec.ofNat 64 (nb :: nrest).length == 0#64) = true) := by
        rw [beq_iff_eq]; intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        change (nb :: nrest).length = 0 at this; omega
      refine entails_ite_false hNne ?_
      prog_steps_block
      prog_ext_call! (dirGetExt_noAlloc (pl := pl) (m := m))
      refine elim_v4_ret0 ?_
      dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, rustNoAllocShimSpec, regsOfGprList]
      prog_steps_block
      have hPhysCost : mallocPhysCost (nb :: nrest).length ≤ DIR_PATH_PHYS := by
        have hsm := mallocPhysCost_small (req := (nb :: nrest).length) (by omega)
        rw [show DIR_PATH_PHYS = 1100000 from rfl]; omega
      have hSlotsCost : mallocSlotsCost (nb :: nrest).length ≤ PATH_SLOTS := by
        have hsl := mallocSlotsCost_le_io_step (nb :: nrest).length
        unfold PATH_SLOTS; omega
      have hToNat : (BitVec.ofNat 64 (nb :: nrest).length).toNat = (nb :: nrest).length :=
        ofNat64_toNat_of_lt63 (by omega)
      prog_ext_call! (dirGetExt_alloc (pl := pl) (m := m) physAvail slotsAvail) => effPtr
      · dsimp only [abiToV4Gpr, regsOfGprList, rdlAllocSpec]
        rw [hToNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
        have hMaxReq : (nb :: nrest).length ≤ MAX_MALLOC_REQ :=
          Nat.le_trans (by unfold FILE_CAP; omega : (nb :: nrest).length ≤ FILE_CAP) file_cap_le_max_malloc_req
        exact ⟨hLenPos, hMaxReq, by decide, hLenPos, Nat.le_trans hPhysCost hpa, Nat.le_trans hSlotsCost hsa⟩
      · dsimp only [abiToV4Gpr, regsOfGprList, rdlAllocSpec]
        rw [hToNat, sepConj_assoc]
        apply pure_sepConj_elim_left
        rintro ⟨heffNe, _, _, heffBnd⟩
        prog_steps_block
        have hPtrNe : ¬ ((effPtr == 0#64) = true) := by rw [beq_iff_eq]; exact heffNe
        refine entails_ite_false hPtrNe ?_
        prog_steps_block
        have hUnEq : ptsToUninit effPtr (nb :: nrest).length =
            ptsToUninit effPtr (BitVec.ofNat 64 (nb :: nrest).length).toNat :=
          congrArg (ptsToUninit effPtr) hToNat.symm
        rw [hUnEq]
        prog_ext_call! (dirGetExt_memcpy (pl := pl) (m := m) dqName (nb :: nrest)) => r0
        · dsimp only [abiToV4Gpr, regsOfGprList, memcpyUninitSpec]
          rw [hToNat]; exact ⟨rfl, heffBnd, hnBnd⟩
        · dsimp only [abiToV4Gpr, regsOfGprList, memcpyUninitSpec]
          rw [ptsToUninit_split24 (ab 0 + 24#64),
            show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by bv_omega,
            show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by bv_omega]
          prog_steps_block
          have hAt21 := hB21 (nb :: nrest).length effPtr (Nat.le_refl _) (by omega) heffNe heffBnd heffBnd
          simp only [dirEffectivePath, List.isEmpty, ↓reduceIte, VecU8Tail,
            show (nb :: nrest).length ≠ 0 by omega, Nat.sub_self, ptsToUninit_zero, emp_sepConj] at hAt21
          have hHeapMono : m.Heap (physAvail - mallocPhysCost (nb :: nrest).length)
              (slotsAvail - mallocSlotsCost (nb :: nrest).length) ⊢
              m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) :=
            m.Heap_mono (by omega) (by omega)
          refine Entails.trans (by sep_perm : _ ⊢
            m.Heap (physAvail - mallocPhysCost (nb :: nrest).length)
              (slotsAvail - mallocSlotsCost (nb :: nrest).length) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ hHeapMono) (Entails.trans (by sep_cancel) hAt21)
  | cons db drest =>
    have hDirLt : (db :: drest).length < 8192 := by
      simp only [List.length_cons] at hsum8192 ⊢; omega
    have hDirNe : ¬ ((BitVec.ofNat 64 (db :: drest).length == 0#64) = true) := by
      rw [beq_iff_eq]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      change (db :: drest).length = 0 at this; simp at this
    refine entails_ite_false hDirNe ?_
    prog_steps_block
    have hEffEq : dirEffectivePath (db :: drest) nameBytes = pathBytes (db :: drest) nameBytes := rfl
    have hSum4096 : (db :: drest).length + 1 + nameBytes.length < 4096 := by
      have hlen : (pathBytes (db :: drest) nameBytes).length = (db :: drest).length + 1 + nameBytes.length := by
        simp [pathBytes, List.length_append]; omega
      rw [hEffEq, hlen] at heff4096; exact heff4096
    prog_ext_call! (dirGetExt_path (pl := pl) (m := m) (ab 0 + 24#64) pathPtr namePtr
      dqPath dqName (db :: drest) nameBytes physAvail slotsAvail)
    · dsimp only [abiToV4Gpr, regsOfGprList, dirPath4096Spec]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ab0_add24_bnd hab48, hpBnd, hnBnd, hSum4096, hpa, hsa⟩
    · refine elim_v4_ret0 ?_
      dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, dirPath4096Spec, regsOfGprList,
        List.reverse_nil, List.nil_append]
      rw [sepConj_assoc]
      refine open_vec_slice fun effCap effPtr _ heffLe heff63 heffNe heffCapBnd heffBnd => ?_
      have hAdd32 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by bv_omega
      have hAdd40 : (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 := by bv_omega
      rw [hAdd32, hAdd40]
      prog_steps_block
      have hAt21 := hB21 effCap effPtr heffLe heff63 heffNe heffCapBnd heffBnd
      rw [hEffEq] at hAt21
      exact Entails.trans (by sep_perm) hAt21

/-- Deallocate non-empty `effPath` buffer at `B26` and return `[]`. -/
private theorem dirGet_free_eff_at_26 (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (effCap : Nat) (effPtr : BitVec 64) (eff : List (BitVec 8)) (pa sa : Nat) (F : SepProp)
    (hcap : effCap ≠ 0) (hle : eff.length ≤ effCap) (hc63 : effCap < 2 ^ 63) (hne : effPtr ≠ 0#64)
    (hPost : (m.Heap pa sa ∗ F) ⊢ post []) :
    (ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗ m.Heap pa sa ∗ F) ⊢
      dirGetWpBlk pl m ab post 26 [.int .w64 (BitVec.ofNat 64 effCap), .int .w64 effPtr] := by
  have hUninit := vecTail_to_uninit m.Block (bufPtr := effPtr) hcap hle (by omega)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff) ∗ (m.Heap pa sa ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ hUninit) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (P := _) (Q := dirGetWpBlk pl m ab post 26 _) ?_)
    (dirGetWpBlk_bupd (by decide +kernel))
  prog_steps_block
  prog_ext_call! (dirGetExt_dealloc (pl := pl) (m := m) effPtr effCap pa sa)
  refine elim_v4_ret0 ?_
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, freeBlockNoRefundSpec, regsOfGprList]
  prog_steps_block
  exact Entails.trans (by sep_perm) hPost

private theorem dirGet_symAddr_7 :
    (progArch arm64V4Arch .erased (dirGetProg m) (dirGetExt pl m) {} (fun o _ => onExit o)).symAddr
      (dirGetExt pl m) 7 = pl.atomAddr errReadMsgAtom.id := rfl

private theorem dirGet_symAddr_8 :
    (progArch arm64V4Arch .erased (dirGetProg m) (dirGetExt pl m) {} (fun o _ => onExit o)).symAddr
      (dirGetExt pl m) 8 = pl.atomAddr cst16_off10Atom.id := rfl

private theorem dirGet_symAddr_9 :
    (progArch arm64V4Arch .erased (dirGetProg m) (dirGetExt pl m) {} (fun o _ => onExit o)).symAddr
      (dirGetExt pl m) 9 = pl.atomAddr cst4_offcAtom.id := rfl

private theorem bv64_page_add (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0x0000000000000fff#64) = 0#64 := by
    rw [BitVec.and_comm (a &&& 0xfffffffffffff000#64) (a &&& 0x0000000000000fff#64),
      BitVec.and_assoc, ← BitVec.and_assoc 0x0000000000000fff#64,
      BitVec.and_comm 0x0000000000000fff#64 a, BitVec.and_assoc,
      show (0x0000000000000fff#64 : BitVec 64) &&& 0xfffffffffffff000#64 = 0#64 by decide,
      BitVec.and_zero, BitVec.and_zero]
  have hor : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0x0000000000000fff#64) = a := by
    rw [← BitVec.and_or_distrib_left,
      show (0xfffffffffffff000#64 : BitVec 64) ||| 0x0000000000000fff#64 = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, hor]

private theorem ptsToUninit_split32_ok (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 24) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 16) (n := 8) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by bv_omega] at h2
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl] at h1
  conv_lhs => rw [show (32 : Nat) = 8 + 24 from rfl, h1, show (24 : Nat) = 16 + 8 from rfl, h2]

private theorem ptsToUninit_split32_err (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 8) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega] at h2
  rw [show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl] at h1
  conv_lhs => rw [show (32 : Nat) = 16 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem bupd_sep_pair {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _)) (Entails.of_eq (AtomSep.bupd_trans _))))

private theorem reclaim_ab0_ok (p : BitVec 64) (bs16 : List (BitVec 8)) (h16 : bs16.length = 16)
    (a b c d : BitVec 64) :
    (ptsTo p .full bs16 ∗ ptsToU64 (p + 16#64) .full a ∗
      ptsToU64 (p + 24#64) .full b ∗ ptsToU64 (p + 32#64) .full c ∗
      ptsToU64 (p + 40#64) .full d) ⊢ |==> ptsToUninit p 48 := by
  have h0 : ptsTo p .full bs16 ⊢ |==> ptsToUninit p 16 := h16 ▸ ptsTo_bupd_uninit p bs16
  have ha : ptsToU64 (p + 16#64) .full a ⊢ |==> ptsToUninit (p + 16#64) 8 := ptsTo_bupd_uninit _ _
  have hb : ptsToU64 (p + 24#64) .full b ⊢ |==> ptsToUninit (p + 24#64) 8 := ptsTo_bupd_uninit _ _
  have hc : ptsToU64 (p + 32#64) .full c ⊢ |==> ptsToUninit (p + 32#64) 8 := ptsTo_bupd_uninit _ _
  have hd : ptsToU64 (p + 40#64) .full d ⊢ |==> ptsToUninit (p + 40#64) 8 := ptsTo_bupd_uninit _ _
  refine Entails.trans (bupd_sep_pair h0 (bupd_sep_pair ha (bupd_sep_pair hb (bupd_sep_pair hc hd))))
    (AtomSep.bupd_mono ?_)
  have hm1 := ptsToUninit_split24 (p + 24#64)
  rw [show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
    show (p + 24#64) + 16#64 = p + 40#64 by bv_omega] at hm1
  have hm2 := ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide)
  rw [show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl] at hm2
  have hm3 := ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)
  rw [show (BitVec.ofNat 64 24 : BitVec 64) = 24#64 from rfl] at hm3
  rw [← hm1, ← sepConj_assoc, ← hm2, ← hm3]
  exact Entails.rfl

private theorem reclaim_ab0_err (p : BitVec 64) (a b c d : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToUninit (p + 8#64) 16 ∗
      ptsToU64 (p + 24#64) .full b ∗ ptsToU64 (p + 32#64) .full c ∗
      ptsToU64 (p + 40#64) .full d) ⊢ |==> ptsToUninit p 48 := by
  have ha : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 := ptsTo_bupd_uninit _ _
  have hmid : ptsToUninit (p + 8#64) 16 ⊢ |==> ptsToUninit (p + 8#64) 16 := AtomSep.bupd_intro _
  have hb : ptsToU64 (p + 24#64) .full b ⊢ |==> ptsToUninit (p + 24#64) 8 := ptsTo_bupd_uninit _ _
  have hc : ptsToU64 (p + 32#64) .full c ⊢ |==> ptsToUninit (p + 32#64) 8 := ptsTo_bupd_uninit _ _
  have hd : ptsToU64 (p + 40#64) .full d ⊢ |==> ptsToUninit (p + 40#64) 8 := ptsTo_bupd_uninit _ _
  refine Entails.trans (bupd_sep_pair ha (bupd_sep_pair hmid (bupd_sep_pair hb (bupd_sep_pair hc hd))))
    (AtomSep.bupd_mono ?_)
  have hm1 := ptsToUninit_split24 (p + 24#64)
  rw [show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
    show (p + 24#64) + 16#64 = p + 40#64 by bv_omega] at hm1
  have hm2 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl] at hm2
  have hm3 := ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)
  rw [show (BitVec.ofNat 64 24 : BitVec 64) = 24#64 from rfl] at hm3
  rw [← hm1, ← sepConj_assoc, ← hm2, ← hm3]
  exact Entails.rfl

/-- Ok-result return path at `B22`: packs `Ok(Vec<u8>)` into `sretPtr`, reclaims `ab 0`, and frees
`effPath` via `B26` when `effCap ≠ 0`. -/
private theorem dirGet_finish_ok_at_22 (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr effPtr rPtr : BitVec 64) (effCap rCap pa sa : Nat)
    (eff resBs pad16 : List (BitVec 8)) (F : SepProp)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad : pad16.length = 16)
    (heffLe : eff.length ≤ effCap) (heff63 : effCap < 2 ^ 63) (heffNe : effPtr ≠ 0#64)
    (hrLe : resBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hrBnd : rPtr.toNat + rCap ≤ 2 ^ 64)
    (hPost : (|==> (ptsToUninit (ab 0) 48 ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some resBs) ∗
      m.Heap pa sa ∗ F)) ⊢ post []) :
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 8#64) .full rPtr ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 resBs.length) ∗
      ptsTo rPtr .full resBs ∗ VecU8Tail m.Block rCap rPtr .full resBs ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
      ptsToU64 (ab 0 + 32#64) .full effPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 eff.length) ∗
      ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
      m.Heap pa sa ∗ F) ⊢
      dirGetWpBlk pl m ab post 22 [.int .w64 sretPtr, .int .w64 effPtr] := by
  rw [ptsToUninit_split32_ok sretPtr]
  have hPair := ptsToU64_pair_w128 (ab 0) (BitVec.ofNat 64 rCap) rPtr
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 8#64) .full rPtr) ∗ _) ?_
  rw [hPair]
  prog_steps_block
  have hSretPair : ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w128 (.v128 (rPtr ++ BitVec.ofNat 64 rCap))) =
      (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (sretPtr + 16#64) .full rPtr) := by
    rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]
    exact (ptsToU64_pair_w128 (sretPtr + 8#64) (BitVec.ofNat 64 rCap) rPtr).symm
  have hPack := pack_ok_vec_sret m.Block hsret48 hpad hrLe hr63 hrNe hrBnd
  have hRecl := reclaim_ab0_ok (ab 0) (Val.encodeLE .w128 (.v128 (rPtr ++ BitVec.ofNat 64 rCap)))
    (by simp [Val.encodeLE, Arm64.leBytes128]) (BitVec.ofNat 64 resBs.length)
    (BitVec.ofNat 64 effCap) effPtr (BitVec.ofNat 64 eff.length)
  by_cases hc0 : effCap = 0
  · subst hc0
    have hEq0 : ¬ ((BitVec.ofNat 64 0 != 0#64) = true) := by decide
    refine entails_ite_false hEq0 ?_
    prog_steps_block
    prog_steps_block
    have hEffNil : eff = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero heffLe)
    subst hEffNil
    have hEffTail : VecU8Tail m.Block 0 effPtr .full [] = emp := rfl
    rw [hEffTail, ptsTo_nil, emp_sepConj]
    simp only [List.length_nil] at hRecl ⊢
    rw [hSretPair]
    refine Entails.trans ?_ hPost
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 resBs.length) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (ab 0 + 32#64) .full effPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 0)) ∗
      ((ptsToU64 sretPtr .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
        ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (sretPtr + 16#64) .full rPtr ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 resBs.length) ∗
        ptsTo rPtr .full resBs ∗ VecU8Tail m.Block rCap rPtr .full resBs ∗
        ptsTo (sretPtr + 32#64) .full pad16) ∗
      (m.Heap pa sa ∗ F))) ?_
    refine Entails.trans (sepConj_mono hRecl (sepConj_mono_left _ hPack)) ?_
    exact AtomSep.bupd_frame_r _ _
  · have hNe0 : (BitVec.ofNat 64 effCap != 0#64) = true := by
      rw [bne_iff_ne]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact hc0 this
    refine entails_ite_true hNe0 ?_
    rw [hSretPair]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 resBs.length) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
        ptsToU64 (ab 0 + 32#64) .full effPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 eff.length)) ∗
      ((ptsToU64 sretPtr .full LibsignalBinary.Proofs.Protocol.DefsLayout.resultOkNeg2Word ∗
        ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (sretPtr + 16#64) .full rPtr ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 resBs.length) ∗
        ptsTo rPtr .full resBs ∗ VecU8Tail m.Block rCap rPtr .full resBs ∗
        ptsTo (sretPtr + 32#64) .full pad16) ∗
      (ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗ m.Heap pa sa ∗ F))) ?_
    refine Entails.trans (sepConj_mono hRecl (sepConj_mono_left _ hPack)) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono (P := _) (Q := dirGetWpBlk pl m ab post 26 _) ?_)
      (dirGetWpBlk_bupd (by decide +kernel))
    refine Entails.trans (by sep_perm)
      (dirGet_free_eff_at_26 ab post effCap effPtr eff pa sa
        (ptsToUninit (ab 0) 48 ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some resBs) ∗ F)
        hc0 heffLe heff63 heffNe ?_)
    exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.bupd_intro _) hPost)

/-- Error-result return path at `B24`/`B25`: allocates 22-byte message copy, packs `Err(SPE)` into
`sretPtr`, reclaims `ab 0`, and frees `effPath` via `B26` when `effCap ≠ 0`. -/
private theorem dirGet_finish_err_at_24 (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr effPtr : BitVec 64) (effCap pa sa : Nat)
    (eff pad16 : List (BitVec 8)) (F : SepProp)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad : pad16.length = 16)
    (heffLe : eff.length ≤ effCap) (heff63 : effCap < 2 ^ 63) (heffNe : effPtr ≠ 0#64)
    (hpa22 : mallocPhysCost 22 ≤ pa) (hsa22 : mallocSlotsCost 22 ≤ sa)
    (hPost : (|==> (ptsToUninit (ab 0) 48 ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full none ∗
      m.Heap (pa - mallocPhysCost 22) (sa - mallocSlotsCost 22) ∗ F)) ⊢ post []) :
    (ptsToU64 (ab 0) .full (-1#64) ∗
      ptsToUninit (ab 0 + 8#64) 16 ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
      ptsToU64 (ab 0 + 32#64) .full effPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 eff.length) ∗
      ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
      ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
      ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
      m.Heap pa sa ∗ F) ⊢
      dirGetWpBlk pl m ab post 24 [.int .w64 sretPtr, .int .w64 effPtr] := by
  have hPadUninit : ptsTo (sretPtr + 32#64) .full pad16 ⊢
      |==> (ptsToUninit (sretPtr + 32#64) 8 ∗ ptsToUninit (sretPtr + 40#64) 8) := by
    have h1 : ptsTo (sretPtr + 32#64) .full pad16 ⊢ |==> ptsToUninit (sretPtr + 32#64) 16 :=
      hpad ▸ ptsTo_bupd_uninit (sretPtr + 32#64) pad16
    have h2 := ptsToUninit_add (addr := sretPtr + 32#64) (m := 8) (n := 8) (by decide)
    rw [show (sretPtr + 32#64) + BitVec.ofNat 64 8 = sretPtr + 40#64 by bv_omega] at h2
    rw [show (16 : Nat) = 8 + 8 from rfl, h2] at h1
    exact h1
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (sretPtr + 32#64) .full pad16 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPadUninit) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (P := _) (Q := dirGetWpBlk pl m ab post 24 _) ?_)
    (dirGetWpBlk_bupd (by decide +kernel))
  prog_steps_block
  prog_ext_call! (dirGetExt_noAlloc (pl := pl) (m := m))
  refine elim_v4_ret0 ?_
  dsimp only [abiToV4Gpr, mkV4GprSpec, matchGprList, rustNoAllocShimSpec, regsOfGprList,
    List.reverse_nil, List.nil_append]
  prog_steps_block
  prog_ext_call! (dirGetExt_alloc (pl := pl) (m := m) pa sa) => msgBuf
  · dsimp only [abiToV4Gpr, regsOfGprList, rdlAllocSpec]
    simp only [show (22#64 : BitVec 64).toNat = 22 from rfl]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hmsgNe, _, _, hmsgBnd⟩
    prog_steps_block
    have hMsgNeBool : ¬ ((msgBuf == 0#64) = true) := by rw [beq_iff_eq]; exact hmsgNe
    refine entails_ite_false hMsgNeBool ?_
    have herrDup : ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ⊢
        ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded (errReadMsgAtom.bytes.take 16) ∗
        ptsTo (pl.atomAddr errReadMsgAtom.id + 14#64) .discarded (errReadMsgAtom.bytes.drop 14) := by
      have h16 : errReadMsgAtom.bytes = errReadMsgAtom.bytes.take 16 ++ errReadMsgAtom.bytes.drop 16 :=
        (List.take_append_drop 16 _).symm
      have h14 : errReadMsgAtom.bytes = errReadMsgAtom.bytes.take 14 ++ errReadMsgAtom.bytes.drop 14 :=
        (List.take_append_drop 14 _).symm
      have h14len : (errReadMsgAtom.bytes.take 14).length = 14 := by decide +kernel
      conv_lhs => rw [pers_dup (ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes)]
      refine sepConj_mono ?_ ?_
      · conv_lhs => rw [h16]
        rw [ptsTo_append (h := by decide +kernel)]; sep_cancel
      · conv_lhs => rw [h14]
        rw [ptsTo_append (h := by decide +kernel), h14len, show BitVec.ofNat 64 14 = 14#64 from rfl]; sep_cancel
    have hMsgSplit : ptsToUninit msgBuf 22 = (ptsToUninit msgBuf 16 ∗ ptsToUninit (msgBuf + 16#64) 6) := by
      have h := ptsToUninit_add (addr := msgBuf) (m := 16) (n := 6) (by decide)
      rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h; exact h
    rw [hMsgSplit, ptsToUninit_split32_err sretPtr]
    sep_rw [herrDup]
    prog_steps_block
    rw [dirGet_symAddr_7, dirGet_symAddr_8]
    prog_steps_block
    rw [dirGet_symAddr_8, bv64_page_add]
    prog_steps_block
    have hOverlap : (ptsTo msgBuf .full (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0))) ∗
        ptsToUninit (msgBuf + 16#64) 6) ⊢
        |==> (ptsTo msgBuf .full (errReadMsgAtom.bytes.take 14) ∗ ptsToUninit (msgBuf + 14#64) 8) := by
      have hEq16 : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0)) =
          errReadMsgAtom.bytes.take 14 ++ (errReadMsgAtom.bytes.take 16).drop 14 := by decide +kernel
      rw [hEq16, ptsTo_append (h := by decide +kernel), show (errReadMsgAtom.bytes.take 14).length = 14 by decide +kernel,
        show BitVec.ofNat 64 14 = 14#64 from rfl, sepConj_assoc]
      refine Entails.trans (sepConj_mono_right _
        (sepConj_mono_left _ (ptsTo_bupd_uninit (msgBuf + 14#64) ((errReadMsgAtom.bytes.take 16).drop 14)))) ?_
      rw [show ((errReadMsgAtom.bytes.take 16).drop 14).length = 2 by decide +kernel]
      refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) ?_
      refine Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_)
      have hAdd8 := ptsToUninit_add (addr := msgBuf + 14#64) (m := 2) (n := 6) (by decide)
      rw [show (msgBuf + 14#64) + BitVec.ofNat 64 2 = msgBuf + 16#64 by rw [BitVec.add_assoc]; rfl] at hAdd8
      rw [← hAdd8]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo msgBuf .full (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE (errReadMsgAtom.bytes.take 16) 0))) ∗
        ptsToUninit (msgBuf + 16#64) 6) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hOverlap) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono ?_) (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore ..).elim_bupd
    prog_steps_block
    rw [dirGet_symAddr_9]
    have hMsgJoin : (ptsTo msgBuf .full (errReadMsgAtom.bytes.take 14) ∗
        ptsTo (msgBuf + 14#64) .full (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE (errReadMsgAtom.bytes.drop 14) 0)))) =
        ptsTo msgBuf .full errReadMsgAtom.bytes := by
      have h8 : Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE (errReadMsgAtom.bytes.drop 14) 0)) =
          errReadMsgAtom.bytes.drop 14 := by decide +kernel
      have hApp := ptsTo_append (addr := msgBuf) (dq := .full)
        (bs1 := errReadMsgAtom.bytes.take 14) (bs2 := errReadMsgAtom.bytes.drop 14) (h := by decide +kernel)
      rw [List.take_append_drop, show (errReadMsgAtom.bytes.take 14).length = 14 by decide +kernel,
        show BitVec.ofNat 64 14 = 14#64 from rfl] at hApp
      rw [h8]; exact hApp.symm
    have hSret0 : Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE cst16_off10Atom.bytes 0)) =
        leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 22#64 := cst16_bytes_eq
    have hSret16 : (ptsToU64 (sretPtr + 16#64) .full msgBuf ∗ ptsToU64 (sretPtr + 24#64) .full 22#64) =
        ptsTo (sretPtr + 16#64) .full (leBytes64 msgBuf ++ leBytes64 22#64) := by
      rw [show sretPtr + 24#64 = (sretPtr + 16#64) + 8#64 by bv_omega]
      exact ptsToU64_pair_eq (sretPtr + 16#64) msgBuf 22#64
    have hSret32 : (ptsToU64 (sretPtr + 32#64) .full (pl.atomAddr cst4_offcAtom.id) ∗
        ptsToU64 (sretPtr + 40#64) .full 4#64) =
        ptsTo (sretPtr + 32#64) .full (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64) := by
      rw [show sretPtr + 40#64 = (sretPtr + 32#64) + 8#64 by bv_omega]
      exact ptsToU64_pair_eq (sretPtr + 32#64) (pl.atomAddr cst4_offcAtom.id) 4#64
    have hPack := pack_err_read_sret m.Block pl hsret48 hmsgNe hmsgBnd
    have hRecl := reclaim_ab0_err (ab 0) (-1#64) (BitVec.ofNat 64 effCap) effPtr (BitVec.ofNat 64 eff.length)
    by_cases hc0 : effCap = 0
    · subst hc0
      have hEq0 : (BitVec.ofNat 64 0 == 0#64) = true := by decide
      refine entails_ite_true hEq0 ?_
      prog_steps_block
      have hEffNil : eff = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero heffLe)
      subst hEffNil
      have hEffTail : VecU8Tail m.Block 0 effPtr .full [] = emp := rfl
      rw [hEffTail, ptsTo_nil, emp_sepConj]
      simp only [List.length_nil] at hRecl ⊢
      refine Entails.trans ?_ hPost
      refine Entails.trans (by sep_cancel : _ ⊢
        (ptsToU64 (ab 0) .full (-1#64) ∗ ptsToUninit (ab 0 + 8#64) 16 ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 0) ∗
          ptsToU64 (ab 0 + 32#64) .full effPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 0)) ∗
        ((ptsTo sretPtr .full (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE cst16_off10Atom.bytes 0))) ∗
          (ptsToU64 (sretPtr + 16#64) .full msgBuf ∗ ptsToU64 (sretPtr + 24#64) .full 22#64) ∗
          (ptsToU64 (sretPtr + 32#64) .full (pl.atomAddr cst4_offcAtom.id) ∗ ptsToU64 (sretPtr + 40#64) .full 4#64) ∗
          (ptsTo msgBuf .full (errReadMsgAtom.bytes.take 14) ∗
            ptsTo (msgBuf + 14#64) .full (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE (errReadMsgAtom.bytes.drop 14) 0)))) ∗
          m.Block msgBuf 22) ∗
        (m.Heap (pa - mallocPhysCost 22) (sa - mallocSlotsCost 22) ∗ F))) ?_
      rw [hSret0, hSret16, hSret32, hMsgJoin]
      refine Entails.trans (sepConj_mono hRecl (sepConj_mono_left _ hPack)) ?_
      exact AtomSep.bupd_frame_r _ _
    · have hNe0 : ¬ ((BitVec.ofNat 64 effCap == 0#64) = true) := by
        rw [beq_iff_eq]; intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact hc0 this
      refine entails_ite_false hNe0 ?_
      refine Entails.trans (by sep_cancel : _ ⊢
        (ptsToU64 (ab 0) .full (-1#64) ∗ ptsToUninit (ab 0 + 8#64) 16 ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
          ptsToU64 (ab 0 + 32#64) .full effPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 eff.length)) ∗
        ((ptsTo sretPtr .full (Val.encodeLE .w128 (.v128 (Arm64.word128OfBytesLE cst16_off10Atom.bytes 0))) ∗
          (ptsToU64 (sretPtr + 16#64) .full msgBuf ∗ ptsToU64 (sretPtr + 24#64) .full 22#64) ∗
          (ptsToU64 (sretPtr + 32#64) .full (pl.atomAddr cst4_offcAtom.id) ∗ ptsToU64 (sretPtr + 40#64) .full 4#64) ∗
          (ptsTo msgBuf .full (errReadMsgAtom.bytes.take 14) ∗
            ptsTo (msgBuf + 14#64) .full (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE (errReadMsgAtom.bytes.drop 14) 0)))) ∗
          m.Block msgBuf 22) ∗
        (ptsTo effPtr .full eff ∗ VecU8Tail m.Block effCap effPtr .full eff ∗
          m.Heap (pa - mallocPhysCost 22) (sa - mallocSlotsCost 22) ∗ F))) ?_
      rw [hSret0, hSret16, hSret32, hMsgJoin]
      refine Entails.trans (sepConj_mono hRecl (sepConj_mono_left _ hPack)) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
      refine Entails.trans (AtomSep.bupd_mono (P := _) (Q := dirGetWpBlk pl m ab post 26 _) ?_)
        (dirGetWpBlk_bupd (by decide +kernel))
      refine Entails.trans (by sep_perm)
        (dirGet_free_eff_at_26 ab post effCap effPtr eff
          (pa - mallocPhysCost 22) (sa - mallocSlotsCost 22)
          (ptsToUninit (ab 0) 48 ∗
            ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full none ∗ F)
          hc0 heffLe heff63 heffNe ?_)
      exact Entails.trans (by sep_perm) (Entails.trans (AtomSep.bupd_intro _) hPost)

/-- Disk read dispatch at `B21`: calls `read_file` on `eff`, then dispatches missing (`Ok []`),
bounded existing file (`Ok content`), or over-cap existing file (`Err(SPE)`). -/
private theorem dirGet_read_file_at_21 (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr effPtr : BitVec 64) (dqFs : Dfrac) (tree : FsTree)
    (dirBytes : List (BitVec 8)) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes pad16 : List (BitVec 8)) (effCap physAvail slotsAvail : Nat) (F : SepProp)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpad : pad16.length = 16)
    (habNe : ab 0 ≠ 0#64) (habAl8 : (ab 0).toNat % 8 = 0) (hab48 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none)
    (hvalid : DirValidRead tree dirBytes changed nameBytes)
    (hpAvail : DIR_GET_PHYS ≤ physAvail) (hsAvail : DIR_GET_SLOTS ≤ slotsAvail)
    (heffLe : (dirEffectivePath dirBytes nameBytes).length ≤ effCap) (heff63 : effCap < 2 ^ 63)
    (heffNe : effPtr ≠ 0#64) (heffBnd : effPtr.toNat + (dirEffectivePath dirBytes nameBytes).length ≤ 2 ^ 64)
    (hPost : (|==> (ptsToUninit (ab 0) 48 ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
        (dirGetOpt tree.entries dirBytes changed nameBytes) ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) ∗ F)) ⊢ post []) :
    (ptsToUninit (ab 0) 24 ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
      ptsToU64 (ab 0 + 32#64) .full effPtr ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length) ∗
      ptsTo effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
      VecU8Tail m.Block effCap effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
      ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
      ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
      m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) ∗ F) ⊢
      dirGetWpBlk pl m ab post 21 [.int .w64 sretPtr,
        .int .w64 (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length),
        .int .w64 effPtr] := by
  unfold DirValidRead at hvalid
  rw [hlook] at hvalid
  rcases hvalid with ⟨_, heff4096, heffNul, heffRel, hEntry⟩
  have hab24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
  have hPa1 : IO_CALL_PHYS ≤ physAvail - DIR_PATH_PHYS := by
    rw [show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl] at hpAvail
    rw [show DIR_PATH_PHYS = 1100000 from rfl]
    generalize IO_CALL_PHYS = c at *; omega
  have hSa1 : IO_CALL_SLOTS ≤ slotsAvail - PATH_SLOTS := by
    unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at hsAvail
    unfold PATH_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS; omega
  cases hent : tree.entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes))) with
  | none =>
    rw [hent] at hEntry
    have hopt : dirGetOpt tree.entries dirBytes changed nameBytes = some [] := by
      unfold dirGetOpt; rw [hlook, hent]
    rw [hopt] at hPost
    have hSplitErr := m.split_errno (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)
    have hJoinErr := m.join_errno (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplitErr) ?_
    prog_steps_block
    prog_ext_call (dirGetExt_readMissing (pl := pl) (m := m) (ab 0) effPtr dqFs .full tree
      (dirEffectivePath dirBytes nameBytes)) with
      (m.HeapCore (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
        ptsToU64 (ab 0 + 32#64) .full effPtr ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length) ∗
        VecU8Tail m.Block effCap effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
        ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
        ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
        ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗ F)
    · dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse,
        List.reverseAux, readFileMissingSpec]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, habNe, habAl8, hab24, heff4096, heffNul, heffBnd, heffRel, hent, hEntry⟩
        (by sep_perm)
    · refine elim_v4_sret_ret0 ?_
      dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse,
        List.reverseAux, readFileMissingSpec, List.reverse_nil, List.nil_append]
      prog_steps_block
      have hHeapMono : m.Heap (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS) ⊢
          m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) :=
        m.Heap_mono (dir_get_pa2_le (by omega)) (dir_get_sa2_le (by omega))
      sep_rw [hJoinErr]
      sep_rw [hHeapMono]
      refine Entails.trans (by simp only [ptsTo_nil, show VecU8Tail m.Block 0 1#64 .full [] = emp from rfl]; sep_cancel)
        (dirGet_finish_ok_at_22 ab post sretPtr effPtr 1#64 effCap 0
          (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
          (dirEffectivePath dirBytes nameBytes) [] pad16
          (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hsret48 hpad heffLe heff63 heffNe (Nat.le_refl 0) (by decide) (by decide) (by decide) ?_)
      refine Entails.trans (AtomSep.bupd_mono (by sep_perm)) hPost
  | some ent =>
    cases ent with
    | file content =>
      rw [hent] at hEntry
      rcases hEntry with ⟨hRes, hMode⟩
      prog_steps_block
      prog_ext_call (dirGetExt_readExisting (pl := pl) (m := m) (ab 0) effPtr dqFs .full tree
        (dirEffectivePath dirBytes nameBytes) content (physAvail - DIR_PATH_PHYS) (slotsAvail - PATH_SLOTS)) with
        (ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 effCap) ∗
          ptsToU64 (ab 0 + 32#64) .full effPtr ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 (dirEffectivePath dirBytes nameBytes).length) ∗
          VecU8Tail m.Block effCap effPtr .full (dirEffectivePath dirBytes nameBytes) ∗
          ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
          ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗ F)
      · dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse,
          List.reverseAux, readFileExistingSpec]
        rw [sepConj_assoc]
        exact pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, habNe, habAl8, hab24, heff4096, heffNul, heffBnd, heffRel, hent, hRes, hMode, hPa1, hSa1⟩
          (by sep_perm)
      · refine elim_v4_sret_ret0 ?_
        dsimp only [abiToV4Sret2, mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse,
          List.reverseAux, readFileExistingSpec, List.reverse_nil, List.nil_append]
        by_cases hcap_ok : content.length ≤ FILE_CAP
        · have hopt : dirGetOpt tree.entries dirBytes changed nameBytes = some content := by
            unfold dirGetOpt; rw [hlook, hent]; simp [hcap_ok]
          rw [hopt] at hPost
          simp only [hcap_ok, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ (cap : Nat) (ptr : BitVec 64) (physAfter slotsAfter : Nat),
              ⌜cap ≤ FILE_CAP ∧ physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ physAfter ∧
                slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
              ptsToU64 (ab 0) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (ab 0 + 8#64) .full ptr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
              RustVecU8Buf m.Block cap ptr content ∗
              m.Heap physAfter slotsAfter) ∗ _) ?_
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rCap
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rPtr
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa2
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa2
          rw [sepConj_assoc]; apply pure_sepConj_elim_left
          rintro ⟨hrCap, hpa2, hsa2⟩
          refine Entails.trans (by sep_perm : _ ⊢ RustVecU8Buf m.Block rCap rPtr content ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (rustVecU8Buf_to_tail m.Block rCap rPtr content)) ?_
          rw [sepConj_assoc]; apply pure_sepConj_elim_left
          rintro ⟨hrLe, hr63, hrNe, hrBnd⟩
          prog_steps_block
          have hNotNeg1 : ¬ ((BitVec.ofNat 64 rCap + 1#64 == 0#64) = true) := by
            rw [beq_iff_eq]; intro h
            have ht := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              Nat.mod_eq_of_lt (by unfold FILE_CAP at hrCap; omega),
              Nat.mod_eq_of_lt (by unfold FILE_CAP at hrCap; omega)] at ht
            omega
          refine entails_ite_false hNotNeg1 ?_
          have hHeapMono : m.Heap pa2 sa2 ⊢ m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) :=
            m.Heap_mono (dir_get_pa2_le hpa2) (dir_get_sa2_le hsa2)
          refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hHeapMono) ?_
          refine Entails.trans (by sep_cancel)
            (dirGet_finish_ok_at_22 ab post sretPtr effPtr rPtr effCap rCap
              (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)
              (dirEffectivePath dirBytes nameBytes) content pad16
              (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
              hsret48 hpad heffLe heff63 heffNe hrLe hr63 hrNe hrBnd ?_)
          refine Entails.trans (AtomSep.bupd_mono (by sep_perm)) hPost
        · have hopt : dirGetOpt tree.entries dirBytes changed nameBytes = none := by
            unfold dirGetOpt; rw [hlook, hent]; simp [hcap_ok]
          rw [hopt] at hPost
          simp only [hcap_ok, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ (physAfter slotsAfter : Nat),
              ⌜physAvail - DIR_PATH_PHYS - IO_CALL_PHYS ≤ physAfter ∧
                slotsAvail - PATH_SLOTS - IO_CALL_SLOTS ≤ slotsAfter⌝ ∗
              ptsToU64 (ab 0) .full (-1#64) ∗
              ptsToUninit (ab 0 + 8#64) 16 ∗
              m.Heap physAfter slotsAfter) ∗ _) ?_
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa2
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa2
          rw [sepConj_assoc]; apply pure_sepConj_elim_left
          rintro ⟨hpa2, hsa2⟩
          prog_steps_block
          have hIsNeg1 : ((-1#64 : BitVec 64) + 1#64 == 0#64) = true := by decide
          refine entails_ite_true hIsNeg1 ?_
          obtain ⟨hp22, hp_m⟩ := dir_get_err_pa2 hpAvail hpa2
          obtain ⟨hs22, hs_m⟩ := dir_get_err_sa2 hsAvail hsa2
          refine Entails.trans (by sep_perm)
            (dirGet_finish_err_at_24 ab post sretPtr effPtr effCap pa2 sa2
              (dirEffectivePath dirBytes nameBytes) pad16
              (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
              hsret48 hpad heffLe heff63 heffNe hp22 hs22 ?_)
          have hHeapMono : m.Heap (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) ⊢
              m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS) :=
            m.Heap_mono hp_m hs_m
          refine Entails.trans (AtomSep.bupd_mono ?_) hPost
          refine Entails.trans (by sep_perm : _ ⊢
            m.Heap (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) ∗ _) ?_
          exact Entails.trans (sepConj_mono_left _ hHeapMono) (by sep_perm)
    | dir => rw [hent] at hEntry; exact False.elim hEntry
    | opaqueFile _ => rw [hent] at hEntry; exact False.elim hEntry
    | symlink _ => rw [hent] at hEntry; exact False.elim hEntry
    | opaqueSymlink _ => rw [hent] at hEntry; exact False.elim hEntry

/-! ## 4. Public `Dir::get` & `CliStoresIntraDeps` Theorems -/

theorem dir_get_atom_ok
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (_hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
      (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs tree dirBytes changed nameBytes physAvail slotsAvail) := by
  cases hlook : dirLookup changed nameBytes with
  | some valBytes =>
    have hhit := (dir_get_hit_atom_ok sretPtr dirPtr pathPtr namePtr dirBytes.length dqDir dqName changed nameBytes valBytes physAvail slotsAvail hpl hctx hext).frame
      (⌜valBytes.length ≤ FILE_CAP⌝ ∗ ptsTo pathPtr dqPath dirBytes ∗ openatCap ∗ fsTreeOwn dqFs tree)
    refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hhit
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec]; unfold Nat.max
      have := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 (max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed))); omega
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec]; apply pure_sepConj_elim_left
      intro ⟨h1, h2, h3, h4, h5, _, h7, hvalid, hp, hs⟩
      unfold DirValidRead at hvalid; rw [hlook] at hvalid
      have hvMax := Nat.le_trans hvalid file_cap_le_max_malloc_req
      have hp' : optAllocPhysCost valBytes.length ≤ physAvail := by
        unfold optAllocPhysCost; split
        · omega
        · have := mallocPhysCost_le_io_step hvalid; unfold DIR_GET_PHYS IO_CALL_PHYS IoDefs.IO_STEP_PHYS at *; omega
      have hs' : optAllocSlotsCost valBytes.length ≤ slotsAvail := by
        unfold optAllocSlotsCost; split
        · omega
        · have := mallocSlotsCost_le_io_step valBytes.length; unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega
      simp only [sepConj_assoc]
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h7, hlook, hvMax, hp', hs'⟩ ?_
      refine Entails.trans ?_ (by sep_perm :
        (⌜valBytes.length ≤ FILE_CAP⌝ ∗ (ptsToUninit sretPtr 48 ∗ DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail)) ⊢ _)
      exact pure_sepConj_intro_left hvalid Entails.rfl
    · dsimp only [AbiSpec.frame, dirGetSpec, dirGetHitSpec, dirGetOpt]; rw [hlook]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜valBytes.length ≤ FILE_CAP⌝ ∗
        (ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some valBytes) ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length))) ?_
      apply pure_sepConj_elim_left; intro hvalid
      have hp_m : physAvail - DIR_GET_PHYS ≤ physAvail - optAllocPhysCost valBytes.length := by
        unfold optAllocPhysCost; split
        · omega
        · have := mallocPhysCost_le_io_step hvalid; unfold DIR_GET_PHYS IO_CALL_PHYS IoDefs.IO_STEP_PHYS at *; omega
      have hs_m : slotsAvail - DIR_GET_SLOTS ≤ slotsAvail - optAllocSlotsCost valBytes.length := by
        unfold optAllocSlotsCost; split <;> (have := mallocSlotsCost_le_io_step valBytes.length; unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at *; omega)
      sep_rw [m.Heap_mono hp_m hs_m]; sep_cancel
  | none =>
    have hStack99 : dirGetStackOf m 99 = 112 + dirGetMaxCalleeStack m := rfl
    have hStackLe : dirGetStackOf m 99 ≤
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs tree dirBytes changed nameBytes physAvail slotsAvail).stackNeed := by
      rw [hStack99]
      dsimp only [dirGetMaxCalleeStack, dirGetSpec]
      omega
    by_cases hMax : 112 + dirGetMaxCalleeStack m ≤ 0xfffffffffffffff0
    · have herr_ro : ctx ⊢ ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes :=
        Entails.trans hctx (Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
          (Entails.trans (rodata_dir_ptsTo errReadMsgAtom pl errReadMsgAtom.bytes) (by sep_cancel)))
      have hcst16_ro : ctx ⊢ ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes :=
        Entails.trans hctx (Entails.trans (by unfold CliStoresLoadedCtx CliStoresDataCtxPart1; sep_cancel)
          (Entails.trans (roDataAtomLoaded_cst16_off10 hpl.shf_cst16_off10)
            (Entails.trans (rodata_dir_ptsTo cst16_off10Atom pl cst16_off10Atom.bytes) (by sep_cancel))))
      have hLinked := dirGet_linked hpl hctx hext
      have hCc0 : (dirGetExt pl m).callConvs.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by
        dsimp only [dirGetExt]; decide
      change AbiCallOk onExit ((dirGetExt pl m).symAddr 99) ctx _
      refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 99) (ccId := 0) (nArgs := 4) (nRets := 0)
        hLinked hCc0 hStackLe
        (preFn := fun xs =>
          ⌜xs = [sretPtr, dirPtr, namePtr, BitVec.ofNat 64 nameBytes.length] ∧
            sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
            pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
            DirValidRead tree dirBytes changed nameBytes ∧
            DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 48 ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail)
        (postFn := fun _ _ =>
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
            (dirGetOpt tree.entries dirBytes changed nameBytes) ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS))
        (fun rb => by
          dsimp only [dirGetSpec, aapcs64GprVals]
          apply pure_sepConj_elim_left
          rintro ⟨h0, h1, h2, h3, hs48, hpB, hnB, hv, hpa, hsa⟩
          refine pure_sepConj_intro_left ⟨?_, hs48, hpB, hnB, hv, hpa, hsa⟩ Entails.rfl
          simp [h0, h1, h2, h3])
        (fun _ _ => Entails.rfl)
        (fun xs _ => ?_)
      have hCtxRo : ctx ⊢ ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes := by
        conv_lhs => rw [pers_dup ctx]
        exact sepConj_mono herr_ro hcst16_ro
      refine Entails.trans (sepConj_mono_left _ hCtxRo) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜xs = [sretPtr, dirPtr, namePtr, BitVec.ofNat 64 nameBytes.length] ∧
          sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree dirBytes changed nameBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        (ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
          ptsToUninit sretPtr 48 ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail)) ?_
      apply pure_sepConj_elim_left
      rintro ⟨hxs, hsret48, hpBnd, hnBnd, hvalid, hpAvail, hsAvail⟩
      subst hxs
      have hValidCopy := hvalid
      unfold DirValidRead at hValidCopy; rw [hlook] at hValidCopy
      rcases hValidCopy with ⟨hsum8192, heff4096, _, _, _⟩
      have hname63 : nameBytes.length < 2 ^ 63 := by omega
      have hPaPath : DIR_PATH_PHYS ≤ physAvail := by
        rw [show DIR_GET_PHYS = IO_CALL_PHYS + 1250000 from rfl] at hpAvail
        rw [show DIR_PATH_PHYS = 1100000 from rfl]
        generalize IO_CALL_PHYS = c at *; omega
      have hSaPath : PATH_SLOTS ≤ slotsAvail := by
        unfold DIR_GET_SLOTS IO_CALL_SLOTS IoDefs.IO_STEP_SLOTS at hsAvail
        unfold PATH_SLOTS IoDefs.IO_STEP_SLOTS; omega
      have hSretSplit : ptsToUninit sretPtr 48 = (ptsToUninit sretPtr 32 ∗ ptsToUninit (sretPtr + 32#64) 16) := by
        have h := ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide)
        rw [show BitVec.ofNat 64 32 = 32#64 from rfl] at h; exact h
      rw [hSretSplit]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 32#64) 16 ∗
        (ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
          ptsToUninit sretPtr 32 ∗
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail)) ?_
      refine (ProofLib.Arm64.V5.instElimUninitArm64WpProgCall ..).elim_uninit (sretPtr + 32#64) 16 _ fun pad16 hpad => ?_
      change (ptsTo (sretPtr + 32#64) .full pad16 ∗ _) ⊢ _
      prog_inline
      intro ab hAb
      have hPosCallee : 0 < dirGetMaxCalleeStack m := by
        dsimp only [dirGetMaxCalleeStack]; omega
      obtain ⟨habNe, habAl8, hab48⟩ := ab0_layout_props hAb hPosCallee hMax
      have hMidAlloca : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliDirGet_l2.allocas ab =
          ptsToUninit (ab 0) 48 := by
        have hAlloc : cliDirGet_l2.allocas = [{ size := 48, align := 16 }] := by decide +kernel
        rw [hAlloc]
        dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux,
          AtomSep.IPM.instIpmLogicAtomSep]
        rw [AtomSep.sepConj_emp]
        exact AtomSep.Entails.antisymm (pure_sepConj_elim_left fun _ => Entails.rfl)
          (pure_sepConj_intro_left hab48 Entails.rfl)
      rw [hMidAlloca]
      have hAbSplit : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24) := by
        have h := ptsToUninit_add (addr := ab 0) (m := 24) (n := 24) (by decide)
        rw [show BitVec.ofNat 64 24 = 24#64 from rfl] at h; exact h
      conv_lhs => rw [hAbSplit]
      refine Entails.trans (by sep_perm : _ ⊢ DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
        (ptsTo (sretPtr + 32#64) .full pad16 ∗
          ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
          ptsToUninit sretPtr 32 ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail ∗
          ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24)) ?_
      refine open_dirOwn fun dirCap dirBuf hDir40 hChLe hCap63 hCap48 hBufNe hBufAl8 hBufBnd => ?_
      have hCloseDir : (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 dirCap) ∗
          ptsToU64 (dirPtr + 8#64) dqDir dirBuf ∗
          ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗
          ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
          ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
          (if dirCap = 0 then emp else DirEntrySliceOwn m.Block dirBuf dqDir changed ∗
            (if dqDir = .full then
              ptsToUninit (dirBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (dirCap - changed.length)) ∗
              m.Block dirBuf (48 * dirCap) else emp))) ⊢
          DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed := by
        unfold DirOwn
        refine Entails.trans ?_ (sepExists_intro _ dirCap)
        refine Entails.trans ?_ (sepExists_intro _ dirBuf)
        exact pure_sepConj_intro_left ⟨hDir40, hChLe, hCap63, hCap48, hBufNe, hBufAl8, hBufBnd⟩ Entails.rfl
      have hAtB8 : (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 dirCap) ∗
          ptsToU64 (dirPtr + 8#64) dqDir dirBuf ∗
          ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗
          ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
          ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
          (if dirCap = 0 then emp else DirEntrySliceOwn m.Block dirBuf dqDir changed ∗
            (if dqDir = .full then
              ptsToUninit (dirBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (dirCap - changed.length)) ∗
              m.Block dirBuf (48 * dirCap) else emp)) ∗
          ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 24 ∗
          ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
          ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes ∗
          m.Heap physAvail slotsAvail) ⊢
          dirGetWpBlk pl m ab
            (fun rets => |==> (ptsToUninit (ab 0) 48 ∗ matchGprList 0 rets
              (fun _ => ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
                  (dirGetOpt tree.entries dirBytes changed nameBytes) ∗
                DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
                ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
                openatCap ∗ fsTreeOwn dqFs tree ∗
                m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS))))
            8 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
              .int .w64 dirPtr, .int .w64 namePtr] := by
        refine Entails.trans (by sep_perm)
          (dirGet_build_eff_at_8 ab _ sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName
            dirBytes nameBytes physAvail slotsAvail
            (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 dirCap) ∗
              ptsToU64 (dirPtr + 8#64) dqDir dirBuf ∗
              ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗
              (if dirCap = 0 then emp else DirEntrySliceOwn m.Block dirBuf dqDir changed ∗
                (if dqDir = .full then
                  ptsToUninit (dirBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (dirCap - changed.length)) ∗
                  m.Block dirBuf (48 * dirCap) else emp)) ∗
              ptsToUninit (ab 0) 24 ∗ ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full pad16 ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗
              ptsTo (pl.atomAddr errReadMsgAtom.id) .discarded errReadMsgAtom.bytes ∗
              ptsTo (pl.atomAddr cst16_off10Atom.id) .discarded cst16_off10Atom.bytes)
            hsum8192 heff4096 hpBnd hnBnd hab48 hPaPath hSaPath
            fun effCap effPtr heffLe heff63 heffNe _ heffBnd => ?_)
        refine Entails.trans (by sep_perm)
          (dirGet_read_file_at_21 ab _ sretPtr effPtr dqFs tree dirBytes changed nameBytes pad16
            effCap physAvail slotsAvail
            (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 dirCap) ∗
              ptsToU64 (dirPtr + 8#64) dqDir dirBuf ∗
              ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗
              ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
              ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
              (if dirCap = 0 then emp else DirEntrySliceOwn m.Block dirBuf dqDir changed ∗
                (if dqDir = .full then
                  ptsToUninit (dirBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (dirCap - changed.length)) ∗
                  m.Block dirBuf (48 * dirCap) else emp)) ∗
              ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes)
            hsret48 hpad habNe habAl8 hab48 hlook hvalid hpAvail hsAvail
            heffLe heff63 heffNe heffBnd ?_)
        refine Entails.trans (AtomSep.bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
        dsimp only [matchGprList]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 dirPtr dqDir (BitVec.ofNat 64 dirCap) ∗
            ptsToU64 (dirPtr + 8#64) dqDir dirBuf ∗
            ptsToU64 (dirPtr + 16#64) dqDir (BitVec.ofNat 64 changed.length) ∗
            ptsToU64 (dirPtr + 24#64) dqDir pathPtr ∗
            ptsToU64 (dirPtr + 32#64) dqDir (BitVec.ofNat 64 dirBytes.length) ∗
            (if dirCap = 0 then emp else DirEntrySliceOwn m.Block dirBuf dqDir changed ∗
              (if dqDir = .full then
                ptsToUninit (dirBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (dirCap - changed.length)) ∗
                m.Block dirBuf (48 * dirCap) else emp))) ∗ _) ?_
        exact Entails.trans (sepConj_mono_left _ hCloseDir) (Entails.trans (by sep_perm) (AtomSep.bupd_intro _))
      prog_steps_block
      cases changed with
      | nil =>
        have hCh0 : (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length == 0#64) = true := by decide
        refine entails_ite_true hCh0 ?_
        exact Entails.trans (by sep_perm) hAtB8
      | cons kv rest =>
        have hChLt : (kv :: rest).length < 2 ^ 63 := Nat.lt_of_le_of_lt hChLe hCap63
        have hChNe : ¬ ((BitVec.ofNat 64 (kv :: rest).length == 0#64) = true) := by
          rw [beq_iff_eq]; intro h
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change (kv :: rest).length = 0 at ht; simp at ht
        refine entails_ite_false hChNe ?_
        have hDirCapNe : dirCap ≠ 0 := by simp only [List.length_cons] at hChLe; omega
        simp only [hDirCapNe, ↓reduceIte] at hAtB8 ⊢
        prog_steps_block
        have h48Ch : 48 * (kv :: rest).length < 2 ^ 63 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 48 hChLe) hCap48
        have hMul := mul48_shift_simple (n := (kv :: rest).length) (by omega)
        have hBndCh : dirBuf.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 48 hChLe) _) hBufBnd
        refine dirGetWpBlk_cast (args2 := [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 nameBytes.length),
            .int .w64 dirPtr, .int .w64 namePtr, .int .w64 (dirBuf + 40#64),
            .int .w64 (BitVec.ofNat 64 (48 * (kv :: rest).length))])
          (by simp only [hMul]) ?_
        refine Entails.trans (by sep_perm)
          (dirGet_scan_miss ab _ sretPtr dirPtr namePtr dqDir dqName nameBytes hname63 hnBnd
            (kv :: rest) dirBuf _ (List.cons_ne_nil _ _) hlook hBndCh h48Ch ?_)
        exact Entails.trans (by sep_perm) hAtB8
    · exact abiCallOk_of_stackNeed_gt (by rw [hStack99] at hStackLe; omega)

theorem dir_get_ok
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hpath : ∀ sretP dirP nameP dqD dqN d n pa sa,
      AbiCallOk onExit (pl.atomAddr pathAtom.id) ctx (pathSpec m sretP dirP nameP dqD dqN d n pa sa)) :
    ∀ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa,
      AbiCallOk onExit (pl.atomAddr dirGetAtom.id) ctx
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa) :=
  fun sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa =>
    dir_get_atom_ok sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa hpl hctx hext hpath

/-- Assemble `CliStoresIntraDeps` from the four `Parse` contracts (`decimal_ok`, `path_ok`,
`address_text_ok`, `decode_kyber_pre_key_ok`) plus `dir_get_ok`, `dir_put_string_ok`, `dir_put_str_ok`. -/
theorem cliStoresIntraDeps_of_parse (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hdirPut : ctx ⊢ CliStoresDirPutCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hdec : ∀ s id pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id) ctx (decimalSpec m s id pa sa))
    (hpath : ∀ s dP nP dqD dqN d n pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx (pathSpec m s dP nP dqD dqN d n pa sa))
    (haddr : ∀ s aP dq nm dev pa sa, AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id) ctx (addressTextSpec m s aP dq nm dev pa sa))
    (hkpk : ∀ s sP dq bs pa sa, bs ≠ [] → AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx (decodeKyberPreKeySpec m s sP dq bs pa sa)) :
    CliStoresIntraDeps onExit pl ctx m :=
  ⟨hdec, hpath, haddr, hkpk, dir_get_ok hpl hctx hext hpath,
    fun _ => dir_put_string_ok hpl hctx hdirPut hext,
    fun _ => dir_put_str_ok hpl hctx hdirPut hext⟩

end
end LibsignalBinary.Proofs.Cli.StoresDir
