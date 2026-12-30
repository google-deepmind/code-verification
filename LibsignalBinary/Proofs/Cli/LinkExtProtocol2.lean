/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.ProtocolAtoms
import GeneratedLean.RuntimeAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ErrorFmt
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.LinkPanicHookBase
import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2c
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3d
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5CoreFmt1Decomp
import GeneratedLean.VDec.ProtoV5CoreFmt4Decomp

/-!
# `format_inner` & Bounded `ProtocolAddress::fmt` Wrappers (`Cli.LinkExtProtocol2`)

Proves unaligned `<String as Display>::fmt` and `"{}.{}"` helpers together with
`cli_alloc_format_inner_str_ok`, bounded `cli_alloc_format_inner_err_bounded_ok`, and bounded
`cli_protocol_addr_fmt_bounded_ok` over `LinkExtProtocol2c` and `LinkExtProtocol3d` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved CodeAtomLoaded Dfrac Entails GName MachineRegs
  RODataAtomLoaded Reaches SepPersistent SepProp StackBelow
  bupd_frame_l bupd_frame_r bupd_intro emp length_leBytes64 pers_dup
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append ptsTo_nil
  ptsTo_uninit_of_full pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left
  regsOwn roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp
  sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (
  defaultFmtFlags formatterBytes formatterBytes_length rNvNtCs2kXltWtc1W_4core3fmt5writeAtom
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_double rawVecGrowCap_ge_eight rawVecGrowCap_ge_req
  rawVecGrowCap_le_of_bounds
)
open CryptoVerification.LibsignalSpqrV1 (Error)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Generated.Protocol (str1_1_off10eAtom)
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom lanon_f338034f43cf1bed19add95adef97012_115Atom
  str1_1_off2faAtom str1_1_off3d5Atom str1_1_off567Atom str1_1_off89Atom
)
open LibsignalBinary.Generated.Spqr (str1_1_offba0Atom)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliFullPlacement
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk4 PanicHookLoadedCtx PanicHookPlacement
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.Placement2 (
  ProtocolFmtAndErrRoCtx ProtocolFmtPrimaryRoCtx coreFmtWriteSym coreStringFmtAtom
  deviceIdFmtSym displayStrSym protocolAddressFmtAtom protocolFmtAndErrRoCtx_of_primary_ext
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolFullLoadedCtx_to_fmtAndErr)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtocolAddressOwn RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrErrorOwn spqrErrorFmtSym)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx fmtTemplate1Bytes litInvalidParams
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmFmtHelpersCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (allocFormatInnerSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec protocolAddressFmtSym)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_fmtHelpers cliAllLoadedCtx_to_spqrSend)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx ratchetStringWriteStrAtom)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (reaches_drop_discarded)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre step_atom_call_blr
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (CalleeSlots5)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (rodata_slot_both)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement mainCtx_to_loaded mainCtx_to_mCtx
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded LibsignalCliCoreNoMlKemNoMainLoaded
  cliStartupPlacement_of_full noMlKem_to_cliAll noMlKem_to_core
  noMlKem_to_panicHook noMlKem_to_panicHookExtra noMlKem_to_protocolExtRo
  noMlKem_to_spqrFull nonProtocol_to_noMlKem panicHookExtraPlacement_of_full
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (allocCliStringVtableAtom formatInnerAtom)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  BoundedFmtVtable StringDoubleOwn allocCliStringVtable_props bfmtArgSpec bfmtWriteStrSpec
  stringDoubleOwn_mono
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (
  fmtStepArgSpec fmtStepWsSpec fmtWriteTpl1CustomSpec fmt_write_tpl1_custom_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  StringBufAt handshakeStringWriteStrAtom reaches_pure_4th runtimeStringWriteStrAtom
  stringBufAt_to_rustVecU8Own stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (
  handshake_string_write_str_ok ratchet_string_write_str_ok runtime_string_write_str_ok
  stringWriteStrSpec
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  StringRecvAt directFmtArgSpec directFmtArgSpec_frameX16 directFmtArgSpec_frameX30
  directStrDisplaySpec directWriteStrSpec directWriteStrSpec_frameX16 directWriteStrSpec_frameX30
  direct_handshake_ref_str_display_ok direct_ratchet_ref_str_display_ok direct_str_display_ok
  handshakeRefStrDisplayAtom ratchetRefStrDisplayAtom runtimeFormatterPadAtom
  runtimeStrDisplayAtom stringRecvAt_alloc_intro stringRecvAt_empty_intro
  stringRecvAt_to_rustVecU8Own stringRecvAt_weaken_budget string_write_str_to_direct
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b (
  direct_device_id_display_ok formatDecimalNat_u8_len runtimeU8DisplayAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2c (
  direct_fmt_lit_at_74 direct_fmt_arg_at_74 direct_fmt_step_68 direct_fmt_end_68 direct_fmt_entry
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3b (
  bfmt_spqr_error_non_param_ok direct_spqr_error_invalid_params_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3d (
  mallocPhysCost_le_2120500 reallocPhysCost_le_2120500 mallocSlotsCost_le_32 reallocSlotsCost_le_36
  nat_max_eq mkRuntimeDoubleVtable stringRecvAt_to_doubleOwn doubleOwn_to_stringRecvAt
  formatInnerTpl1Spec format_inner_tpl1_ok
)

attribute [local simp]
  directWriteStrSpec_frameX16 directWriteStrSpec_frameX30
  directFmtArgSpec_frameX16 directFmtArgSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30

/-! ## 1. Shared Separation Helper & Unaligned `<String as Display>::fmt` -/

private theorem reaches_forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs Tail Rest : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    (hperm : Tail ⊢ ptsTo addr .full bs ∗ Rest) (hlen : bs.length = len)
    (hk : Reaches onExit pc (C ∗ Regs ∗ (ptsToUninit addr len ∗ Rest)) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post := by
  subst hlen
  refine Reaches.bupd_left ?_ hk
  refine Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs
    (Entails.trans hperm (Entails.trans
      (sepConj_mono_left Rest (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))))) ?_
  exact Entails.trans (sepConj_mono_right C (bupd_frame_l Regs _)) (bupd_frame_l C _)


private theorem ptsToU64_pair_dq (addr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    (ptsToU64 addr dq v0 ∗ ptsToU64 (addr + 8#64) dq v1) = ptsTo addr dq (leBytes64 v0 ++ leBytes64 v1) := by
  have hp := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by simp)
  rw [length_leBytes64] at hp; exact hp.symm

private theorem rustVecU8_expose_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr dq bs ∗
        (if cap = 0 then emp else if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ => ?_
  have h16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, by omega⟩ ?_
  rw [← ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length), h16]
  by_cases hc : cap = 0
  · subst hc; rcases (List.eq_nil_of_length_eq_zero (by omega) : bs = []) with rfl
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem rustVecU8_repack_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hbsCap : bs.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64) (hbufCap : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsTo (hdrPtr + 8#64) dq (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr dq bs ∗
      (if cap = 0 then emp else if dq = .full then
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢
    RustVecU8Own block hdrPtr dq bs := by
  unfold RustVecU8Own
  have h16 : (hdrPtr + 8#64) + 8#64 = hdrPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap⟩ ?_
  rw [← ptsToU64_pair_dq (hdrPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length), h16]
  by_cases hc : cap = 0
  · subst hc; rcases (List.eq_nil_of_length_eq_zero (by omega) : bs = []) with rfl
    simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem direct_core_string_display_unaligned_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : ProtocolPlacementCore pl) (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" = pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : ∀ strPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr dq bs)) :
    AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed) (RustVecU8Own block selfPtr dq bs)
        preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.ProtoV5CoreFmt1Decomp
    (protoCoreFmt1_ccTable protoCoreFmt1_hints protoCoreFmt1_l2 protoCoreFmt1_lowerSoundWith) in
  have hcode : ctx ⊢ CodeAtomLoaded coreStringFmtAtom pl := Entails.trans hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded coreStringFmtAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers coreStringFmtAtom.id))
  let sn := Nat.max 80 wsStackNeed
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr displayStrSym
    | _ => pl.atomAddr coreStringFmtAtom.id
  let stackOf : SymId → Nat := fun _ => sn
  let sdPre : BitVec 64 → List (BitVec 64) → SepProp := fun bufPtr xs => match xs with
    | [a0, a1, a2] =>
      ⌜a0 = bufPtr ∧ a1 = BitVec.ofNat 64 bs.length ∧ a2 = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo bufPtr dq bs ∗ preRecv
    | _ => ⌜False⌝
  let sdPost : BitVec 64 → List (BitVec 64) → List (BitVec 64) → SepProp := fun bufPtr _ rs => match rs with
    | [r0] =>
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo bufPtr dq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
    | _ => ⌜False⌝
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr protoCoreFmt1_ccTable).withCallFam 0 1
    (fun bufPtr => mkV4GprSpec 1 3 1 (sdPre bufPtr) (sdPost bufPtr))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty symAddr protoCoreFmt1_ccTable stackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun bufPtr => direct_str_display_ok wsStackNeed preRecv postRecv bufPtr dq bs fmtPtr dataPtr vtablePtr
        writeStrFn hpl.no_veneers hsym_pad hsym_str hcode_pad hcode_str hvt_align hvt_slot (hws bufPtr))
  let P := MidProg.add MidProg.empty 1 { fn := protoCoreFmt1_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hLs := protoCoreFmt1_lowerSoundWith onExit pl ctx envCtx sn (fun _ => sn)
      hcode hven (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [protoCoreFmt1_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hc := hCalls 0 1 calleeCc sig spec hLk hSig hCall
        simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, displayStrSym,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using hc)
    rw [show protoCoreFmt1_hints.frameSize + sn = sn from Nat.zero_add _] at hLs
    exact arm64NoTpidr_to_with hLs.forget
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = selfPtr ∧ a1 = fmtPtr⌝ ∗ RustVecU8Own block selfPtr dq bs ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        RustVecU8Own block selfPtr dq bs ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  sep_rw [rustVecU8_expose_slice block selfPtr dq bs]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hhdr24, hbsCap, hcap63, hbufNe, hbufCap, hbufBs⟩ => ?_
  have hpair := ptsToU64_pair_dq (selfPtr + 8#64) dq bufPtr (BitVec.ofNat 64 bs.length)
  simp only [BitVec.add_assoc] at hpair
  rw [← hpair]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  have hCall : ext.calls 0 1 (mkV4GprSpec 1 3 1 (sdPre bufPtr) (sdPost bufPtr)) :=
    Or.inl ⟨rfl, rfl, ⟨bufPtr, rfl⟩⟩
  have _hPure : bufPtr = bufPtr ∧ BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length ∧
      fmtPtr = fmtPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 := ⟨rfl, rfl, rfl, hfmt_align, hfmt_bnd, hbufBs⟩
  prog_ext_call! hCall => r0
  dsimp only [matchGprList]
  rw [hpair]
  sep_rw [rustVecU8_repack_slice block selfPtr bufPtr dq cap bs hhdr24 hbsCap hcap63 hbufNe hbufCap]
  sep_cancel

private theorem sep_pull2 (a b r : SepProp) : a ∗ b ∗ r = b ∗ (a ∗ r) := by
  rw [← sepConj_assoc, sepConj_comm a b, sepConj_assoc]
private theorem sep4_pull3 (a b c d : SepProp) : a ∗ b ∗ c ∗ d = c ∗ (a ∗ b ∗ d) := by
  rw [sep_pull2 b c d, ← sepConj_assoc a c (b ∗ d), sepConj_comm a c, sepConj_assoc c a (b ∗ d)]
private theorem sep4_pull4 (a b c d : SepProp) : a ∗ b ∗ c ∗ d = d ∗ (a ∗ b ∗ c) := by
  rw [sepConj_comm c d, sep4_pull3 a b d c]

private def directFmtWriteProtoAddrSpec (wsStackNeed : Nat)
    (argRes0 argRes1 preRecv postRecv : SepProp)
    (dataPtr vtablePtr tplPtr argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64) : AbiSpec where
  stackNeed := 112 + Nat.max (Nat.max (Nat.max 80 wsStackNeed) (208 + Nat.max 160 wsStackNeed)) wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = tplPtr ∧ rb.x3 = argsPtr ∧ argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0) ∗
    ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1) ∗ argRes0 ∗ argRes1 ∗ preRecv
  post := fun _ rb' =>
    ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0) ∗
    ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1) ∗
    argRes0 ∗ argRes1 ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

private #derive_abi_frames directFmtWriteProtoAddrSpec

private theorem str10e_slices {pl : LinkPlacement} :
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ptsTo (pl.atomAddr str1_1_off10eAtom.id) .discarded [0xc0#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ptsTo (pl.atomAddr str1_1_off10eAtom.id + 1#64) .discarded [0x01#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ptsTo (pl.atomAddr str1_1_off10eAtom.id + 2#64) .discarded [0x2e#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ptsTo (pl.atomAddr str1_1_off10eAtom.id + 3#64) .discarded [0xc0#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ptsTo (pl.atomAddr str1_1_off10eAtom.id + 4#64) .discarded [0x00#8]) ∧
    (RODataAtomLoaded str1_1_off10eAtom pl ⊢ ⌜((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64).toNat + 1 ≤ 2 ^ 64⌝) := by
  refine ⟨?_,
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl) (off := 1) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl) (off := 2) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl) (off := 3) (len := 1) (by decide) rfl (by decide),
    roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl) (off := 4) (len := 1) (by decide) rfl (by decide), ?_⟩
  · have hs := roDataAtomLoaded_extract_slice (atom := str1_1_off10eAtom) (pl := pl) (off := 0) (len := 1) (by decide) rfl (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs
  · refine Entails.trans (roDataAtomLoaded_bounds str1_1_off10eAtom pl) (pure_elim fun ⟨_, hb⟩ => pure_intro ?_)
    have hb' : (pl.atomAddr str1_1_off10eAtom.id).toNat + 5 ≤ 2 ^ 48 := hb; bv_omega

private theorem direct_fmt_write_proto_addr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat)
    (argRes0 argRes1 preRecv midRecv1 midRecv2 postRecv : SepProp)
    (dataPtr vtablePtr writeStrFn argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1 : BitVec 64)
    (hvt_al : (vtablePtr + 24#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn))
    (hro : ctx ⊢ RODataAtomLoaded str1_1_off10eAtom pl)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hfn0 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn0 ctx (directFmtArgSpec (Nat.max 80 wsStackNeed) argRes0 preRecv midRecv1 valPtr0 fmtPtr dataPtr vtablePtr))
    (hws_dot : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed midRecv1 midRecv2 dataPtr ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8]))
    (hfn1 : ∀ fmtPtr : BitVec 64, fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn1 ctx (directFmtArgSpec (208 + Nat.max 160 wsStackNeed) argRes1 midRecv2 postRecv valPtr1 fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit (pl.symAddr coreFmtWriteSym) ctx
      (directFmtWriteProtoAddrSpec wsStackNeed argRes0 argRes1 preRecv postRecv
        dataPtr vtablePtr (pl.atomAddr str1_1_off10eAtom.id) argsPtr valPtr0 fmtFn0 valPtr1 fmtFn1) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx _
  rw [hplPh.sym_fmt_write]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hbnd_dot⟩ := str10e_slices (pl := pl)
  let cap := 112 + Nat.max (Nat.max (Nat.max 80 wsStackNeed) (208 + Nat.max 160 wsStackNeed)) wsStackNeed
  let s0 := ptsTo argsPtr .full (leBytes64 valPtr0 ++ leBytes64 fmtFn0)
  let s1 := ptsTo (argsPtr + 16#64) .full (leBytes64 valPtr1 ++ leBytes64 fmtFn1)
  let invRes := s0 ∗ s1 ∗ argRes0 ∗ argRes1
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [directFmtWriteProtoAddrSpec]
  have hdup_dot : ctx ⊢ ⌜((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64).toNat + 1 ≤ 2 ^ 64⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ (Entails.trans hro hbnd_dot))
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup_dot) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun hlit_bnd => ?_)
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hargs_al⟩ => ?_
  have hcap112 : 112 ≤ cap := by omega
  have hcap_a0 : Nat.max 80 wsStackNeed ≤ cap - 112 := by dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hcap_ws : wsStackNeed ≤ cap - 112 := by dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hcap_a1 : 208 + Nat.max 160 wsStackNeed ≤ cap - 112 := by dsimp [cap]; simp only [Nat.max_def]; repeat (split <;> try omega)
  have hal0 : (argsPtr + BitVec.ofNat 64 (16 * 0)).toNat % 8 = 0 := by rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]; exact hargs_al
  have hal1 : (argsPtr + BitVec.ofNat 64 (16 * 1)).toNat % 8 = 0 := by change (argsPtr + 16#64).toNat % 8 = 0; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Reaches.mono_pre (by dsimp only [invRes, s0, s1]; sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ invRes ∗ preRecv) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only [invRes, s0, s1]; sep_perm))
    (direct_fmt_entry (onExit := onExit) vtablePtr writeStrFn rb cap invRes preRecv postRecv
      dataPtr (pl.atomAddr str1_1_off10eAtom.id) argsPtr 0xc0#8 hsp hcap112 hargs_al (by decide)
      hvt_al hvt_slot hx0 hx1 hx2 hx3 hcode (Entails.trans hro hb0) ?_)
  intro rb1 hsp_b hx2_1 hx8_1 hregs1
  refine direct_fmt_arg_at_74 vtablePtr writeStrFn rb rb1 cap (Nat.max 80 wsStackNeed)
    invRes argRes0 (s0 ∗ s1 ∗ argRes1) (s1 ∗ argRes0 ∗ argRes1) preRecv midRecv1 postRecv
    dataPtr argsPtr (pl.atomAddr str1_1_off10eAtom.id) valPtr0 fmtFn0 .full 0
    hsp hsp_b hcap112 hcap_a0 (by decide) hal0
    (by dsimp [invRes, s0]; rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero])
    (sep4_pull3 s0 s1 argRes0 argRes1) hcode hfn0 hx2_1 hx8_1 hregs1 ?_
  intro rb2 hx22_2 hregs2
  refine direct_fmt_step_68 vtablePtr writeStrFn rb rb2 cap invRes midRecv1 postRecv
    dataPtr argsPtr str1_1_off10eAtom 1 1 0x01#8 (by decide) hcode (Entails.trans hro hb1) hx22_2 hregs2 ?_
  intro rb3 hx2_3 hx8_3 hregs3
  have hlit_dot : ctx ⊢ ptsTo ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] := by
    rw [show (pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64 = pl.atomAddr str1_1_off10eAtom.id + 2#64 by bv_omega]
    exact Entails.trans hro hb2
  refine direct_fmt_lit_at_74 vtablePtr writeStrFn rb rb3 cap wsStackNeed
    invRes midRecv1 midRecv2 postRecv dataPtr argsPtr (pl.atomAddr str1_1_off10eAtom.id + 1#64) [0x2e#8] 1
    hsp hsp_b hcap112 hcap_ws (by decide) hlit_bnd hcode hlit_dot hws_dot hx2_3 hx8_3 hregs3 ?_
  intro rb4 hx22_4 hregs4
  have hx22_4' : rb4.x22 = pl.atomAddr str1_1_off10eAtom.id + 3#64 := by rw [hx22_4]; dsimp only [List.length_cons, List.length_nil]; bv_omega
  refine direct_fmt_step_68 vtablePtr writeStrFn rb rb4 cap invRes midRecv2 postRecv
    dataPtr argsPtr str1_1_off10eAtom 3 1 0xc0#8 (by decide) hcode (Entails.trans hro hb3) hx22_4' hregs4 ?_
  intro rb5 hx2_5 hx8_5 hregs5
  refine direct_fmt_arg_at_74 vtablePtr writeStrFn rb rb5 cap (208 + Nat.max 160 wsStackNeed)
    invRes argRes1 (s0 ∗ s1 ∗ argRes0) (s0 ∗ argRes0 ∗ argRes1) midRecv2 postRecv postRecv
    dataPtr argsPtr (pl.atomAddr str1_1_off10eAtom.id + 3#64) valPtr1 fmtFn1 .full 1
    hsp hsp_b hcap112 hcap_a1 (by decide) hal1 (sep_pull2 s0 s1 (argRes0 ∗ argRes1))
    (sep4_pull4 s0 s1 argRes0 argRes1) hcode hfn1 hx2_5 hx8_5 hregs5 ?_
  intro rb6 hx22_6 hregs6
  exact direct_fmt_end_68 vtablePtr writeStrFn rb rb6 cap invRes postRecv
    dataPtr argsPtr str1_1_off10eAtom 4 2 hsp hsp_b hcap112 hcode
    (Entails.trans hro hb4) (by rw [hx22_6]; bv_omega) hregs6

private theorem protoAddr_three_writes_bounds {N D : Nat} (hN : N ≤ 1048576) (hD1 : 1 ≤ D) (hD3 : D ≤ 3) :
    let c1 := stringWriteNewCap 0 0 N; let c2 := stringWriteNewCap c1 N 1
    let c3 := stringWriteNewCap c2 (N + 1) D
    let p1 := stringWritePhysNeed 0 0 N; let p2 := stringWritePhysNeed c1 N 1
    let p3 := stringWritePhysNeed c2 (N + 1) D
    let s1 := stringWriteSlotsNeed 0 0 N; let s2 := stringWriteSlotsNeed c1 N 1
    let s3 := stringWriteSlotsNeed c2 (N + 1) D
    c1 ≤ MAX_MALLOC_REQ ∧ c2 ≤ MAX_MALLOC_REQ ∧ c3 ≤ MAX_MALLOC_REQ ∧
    p1 + p2 + p3 ≤ 4241000 ∧ s1 + s2 + s3 ≤ 68 := by
  dsimp only
  by_cases hN0 : N = 0
  · subst hN0
    have hc1 : stringWriteNewCap 0 0 0 = 0 := by decide
    have hp1 : stringWritePhysNeed 0 0 0 = 0 := by decide
    have hs1 : stringWriteSlotsNeed 0 0 0 = 0 := by decide
    have hc2 : stringWriteNewCap 0 0 1 = 8 := by decide
    have hp2 : stringWritePhysNeed 0 0 1 ≤ 2120500 := by change mallocPhysCost 8 ≤ 2120500; exact mallocPhysCost_le_2120500 (by decide)
    have hs2 : stringWriteSlotsNeed 0 0 1 ≤ 32 := mallocSlotsCost_le_32 8
    have hfit3 : D ≤ 8 - (0 + 1) := by omega
    have hc3 : stringWriteNewCap 8 (0 + 1) D = 8 := by simp [stringWriteNewCap, hfit3]
    have hp3 : stringWritePhysNeed 8 (0 + 1) D = 0 := by simp [stringWritePhysNeed, hfit3]
    have hs3 : stringWriteSlotsNeed 8 (0 + 1) D = 0 := by simp [stringWriteSlotsNeed, hfit3]
    rw [hc1, hp1, hs1, hc2, hc3, hp3, hs3]
    exact ⟨by decide, by dsimp [MAX_MALLOC_REQ]; decide, by dsimp [MAX_MALLOC_REQ]; decide, by omega, by omega⟩
  · by_cases hN7 : N ≤ 7
    · have hnf1 : ¬ (N ≤ 0 - 0) := by omega
      have hge8 := rawVecGrowCap_ge_eight (oldCap := 0) (reqCap := N)
      have hle8 := rawVecGrowCap_le_of_bounds (oldCap := 0) (reqCap := N) (bound := 8) (by omega) (by decide) (by decide)
      have hrg1 : rawVecGrowCap 0 N = 8 := by omega
      have hc1 : stringWriteNewCap 0 0 N = 8 := by simp only [stringWriteNewCap, hnf1, ↓reduceIte, Nat.zero_add, hrg1]
      have hp1 : stringWritePhysNeed 0 0 N ≤ 2120500 := by simp only [stringWritePhysNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocPhysCost_le_2120500 (by decide)
      have hs1 : stringWriteSlotsNeed 0 0 N ≤ 32 := by simp only [stringWriteSlotsNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocSlotsCost_le_32 8
      rw [hc1]
      have hfit2 : 1 ≤ 8 - N := by omega
      have hc2 : stringWriteNewCap 8 N 1 = 8 := by simp [stringWriteNewCap, hfit2]
      have hp2 : stringWritePhysNeed 8 N 1 = 0 := by simp [stringWritePhysNeed, hfit2]
      have hs2 : stringWriteSlotsNeed 8 N 1 = 0 := by simp [stringWriteSlotsNeed, hfit2]
      rw [hc2, hp2, hs2]
      have hc3_16 : stringWriteNewCap 8 (N + 1) D ≤ 16 := by
        by_cases hf : D ≤ 8 - (N + 1)
        · simp only [stringWriteNewCap, hf, ↓reduceIte]; decide
        · simp only [stringWriteNewCap, hf, ↓reduceIte]; exact rawVecGrowCap_le_of_bounds (by omega) (by decide) (by decide)
      have hp3 : stringWritePhysNeed 8 (N + 1) D ≤ 2120500 := by
        by_cases hf : D ≤ 8 - (N + 1)
        · simp only [stringWritePhysNeed, hf, ↓reduceIte]; decide
        · have hg : rawVecGrowCap 8 ((N + 1) + D) ≤ 16 := by simpa only [stringWriteNewCap, hf, ↓reduceIte] using hc3_16
          simp only [stringWritePhysNeed, hf, (by decide : (8 : Nat) ≠ 0), ↓reduceIte]
          exact reallocPhysCost_le_2120500 (Nat.le_trans hg (by decide))
      have hs3 : stringWriteSlotsNeed 8 (N + 1) D ≤ 36 := by
        by_cases hf : D ≤ 8 - (N + 1)
        · simp only [stringWriteSlotsNeed, hf, ↓reduceIte]; decide
        · simp only [stringWriteSlotsNeed, hf, (by decide : (8 : Nat) ≠ 0), ↓reduceIte]; exact reallocSlotsCost_le_36 _
      exact ⟨by dsimp [MAX_MALLOC_REQ]; decide, by dsimp [MAX_MALLOC_REQ]; decide,
        Nat.le_trans hc3_16 (by dsimp [MAX_MALLOC_REQ]; decide), by omega, by omega⟩
    · have hnf1 : ¬ (N ≤ 0 - 0) := by omega
      have hgeN := rawVecGrowCap_ge_req 0 N
      have hleN := rawVecGrowCap_le_of_bounds (oldCap := 0) (reqCap := N) (bound := N) (by omega) (by omega) (by omega)
      have hrg1 : rawVecGrowCap 0 N = N := by omega
      have hc1 : stringWriteNewCap 0 0 N = N := by simp only [stringWriteNewCap, hnf1, ↓reduceIte, Nat.zero_add, hrg1]
      have hp1 : stringWritePhysNeed 0 0 N ≤ 2120500 := by simp only [stringWritePhysNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocPhysCost_le_2120500 (by omega)
      have hs1 : stringWriteSlotsNeed 0 0 N ≤ 32 := by simp only [stringWriteSlotsNeed, hnf1, ↓reduceIte, Nat.zero_add, hrg1]; exact mallocSlotsCost_le_32 N
      rw [hc1]
      have hnf2 : ¬ (1 ≤ N - N) := by omega
      have hnz : N ≠ 0 := by omega
      have hge2N := rawVecGrowCap_ge_double N (N + 1)
      have hle2N := rawVecGrowCap_le_of_bounds (oldCap := N) (reqCap := N + 1) (bound := 2 * N) (by omega) (by omega) (by omega)
      have hrg2 : rawVecGrowCap N (N + 1) = 2 * N := by omega
      have hc2 : stringWriteNewCap N N 1 = 2 * N := by simp only [stringWriteNewCap, hnf2, ↓reduceIte, hrg2]
      have hp2 : stringWritePhysNeed N N 1 ≤ 2120500 := by simp only [stringWritePhysNeed, hnf2, hnz, ↓reduceIte, hrg2]; exact reallocPhysCost_le_2120500 (by omega)
      have hs2 : stringWriteSlotsNeed N N 1 ≤ 36 := by simp only [stringWriteSlotsNeed, hnf2, hnz, ↓reduceIte]; exact reallocSlotsCost_le_36 _
      rw [hc2]
      have hfit3 : D ≤ 2 * N - (N + 1) := by omega
      have hc3 : stringWriteNewCap (2 * N) (N + 1) D = 2 * N := by simp only [stringWriteNewCap, hfit3, ↓reduceIte]
      have hp3 : stringWritePhysNeed (2 * N) (N + 1) D = 0 := by simp only [stringWritePhysNeed, hfit3, ↓reduceIte]
      have hs3 : stringWriteSlotsNeed (2 * N) (N + 1) D = 0 := by simp only [stringWriteSlotsNeed, hfit3, ↓reduceIte]
      rw [hc3, hp3, hs3]
      exact ⟨by dsimp [MAX_MALLOC_REQ]; omega, by dsimp [MAX_MALLOC_REQ]; omega, by dsimp [MAX_MALLOC_REQ]; omega, by omega, by omega⟩

private theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp

private theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp

private theorem merge_formatter_u64s (fmtPtr strPtr vtPtr : BitVec 64) :
    (ptsToU64 fmtPtr .full strPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗ ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64) =
    ptsTo fmtPtr .full (formatterBytes strPtr vtPtr defaultFmtFlags 0#16 0#16) := by
  dsimp only [ptsToU64]
  have h2 := ptsTo_append (addr := fmtPtr + 8#64) (dq := .full) (bs1 := leBytes64 vtPtr) (bs2 := leBytes64 0x60000020#64) (by simp)
  rw [length_leBytes64, show (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 by bv_omega] at h2
  have h1 := ptsTo_append (addr := fmtPtr) (dq := .full) (bs1 := leBytes64 strPtr) (bs2 := leBytes64 vtPtr ++ leBytes64 0x60000020#64) (by simp)
  rw [length_leBytes64] at h1; rw [← h2, ← h1]; rfl

private theorem ptsToU32_split_head (ptr : BitVec 64) (dq : Dfrac) (w : BitVec 32) (_hbnd : ptr.toNat + 4 ≤ 2 ^ 64) :
    ptsToU32 ptr dq w = (ptsToU8 ptr dq (w.truncate 8) ∗ ptsTo (ptr + 1#64) dq (leBytes32 w).tail) := by
  have hcons : leBytes32 w = [w.truncate 8] ++ (leBytes32 w).tail := rfl
  dsimp only [ptsToU32, ptsToU8]
  conv_lhs => rw [hcons]
  exact ptsTo_append (by simp)

private theorem protocolAddressOwn_expose (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32) :
    ProtocolAddressOwn block ptr dq nameBytes deviceId ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 ∧
          (ptr + 24#64).toNat + 1 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
        (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad) := by
  dsimp only [ProtocolAddressOwn]
  refine sepExists_mono fun pad => pure_sepConj_elim_left fun ⟨hp32, hpad4⟩ => ?_
  have hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  rw [ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4]; simp only [BitVec.add_assoc]
  exact pure_sepConj_intro_left ⟨hp32, hp24_4, by omega, hpad4⟩ (by sep_perm)

private theorem protocolAddressOwn_repack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (deviceId : BitVec 32)
    (pad : List (BitVec 8)) (hp32 : ptr.toNat + 32 ≤ 2 ^ 64)
    (hp24_4 : (ptr + 24#64).toNat + 4 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (RustVecU8Own block ptr dq nameBytes ∗ ptsToU8 (ptr + 24#64) dq (deviceId.truncate 8) ∗
      (ptsTo (ptr + 25#64) dq (leBytes32 deviceId).tail ∗ ptsTo (ptr + 28#64) dq pad)) ⊢
      ProtocolAddressOwn block ptr dq nameBytes deviceId := by
  have hsp := ptsToU32_split_head (ptr + 24#64) dq deviceId hp24_4
  simp only [BitVec.add_assoc] at hsp; dsimp only [ProtocolAddressOwn]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hp32, hpad4⟩ ?_; rw [hsp]; sep_perm

/-! ## 5. Top-Level `format_inner` & Bounded `ProtocolAddress::fmt` Theorems -/

private abbrev lit89 : List (BitVec 8) := (str1_1_off89Atom.bytes.drop 1).take 19
private abbrev lit2fa : List (BitVec 8) := (str1_1_off2faAtom.bytes.drop 1).take 28
private abbrev lit3d5 : List (BitVec 8) := (str1_1_off3d5Atom.bytes.drop 1).take 56
private abbrev lit567 : List (BitVec 8) := (str1_1_off567Atom.bytes.drop 1).take 33

section CliFmtMainCtxNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
  {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
  [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
  {i : Inputs} {phnum : Nat} {γ : GName}
  {lseFlag : BitVec 8} {featWord : BitVec 64}
  (hpl : LibsignalCliFullPlacement pl entryAddr)
  (hplFmt : CliRuntimeFmtPlacement pl)
  (hrt : RuntimeSatisfiesModule pl)
  (hload : LoadedCtx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
include hplFmt hrt hload hfmt_load

set_option hygiene false in
local macro "cli_fmt_ctx_nm" body:term : term =>
  `(let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hpl) sp0 i phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    $body)

set_option hygiene false in
local macro "cli_fmt_intro_nm" : tactic =>
  `(tactic| (
    intro m mainCtx
    have hstatic := mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx) (sp0 := sp0) (i := i)
      (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
    have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
      Entails.trans (noMlKem_to_core hstatic) (by unfold LibsignalCliCoreNoMlKemNoMainLoaded; sep_cancel)
    have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
    have hfmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx pl :=
      mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx) (sp0 := sp0) (i := i)
        (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hfmt_load
    have hph_ctx : mainCtx ⊢ PanicHookLoadedCtx pl := noMlKem_to_panicHook hstatic
    have hex_ctx : mainCtx ⊢ PanicHookExtraCtx pl := noMlKem_to_panicHookExtra hstatic
    have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := noMlKem_to_cliAll hstatic
    have hfmtH : mainCtx ⊢ CliHrmFmtHelpersCtx pl := cliAllLoadedCtx_to_fmtHelpers hcli_ctx
    have hcode_pad : mainCtx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl := Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
    have hcode_str : mainCtx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl := Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
    have h64 : 64 ≤ m.reallocStackNeed := by
      dsimp [m, cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame, mkMallocngIfaceGib2]; decide
    have hms : m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 := by
      dsimp [m, cliMkMallocngGib2OnExit, cliMkMallocngGib2RawOnExit, mallocngWithFrame, mkMallocngIfaceGib2]; decide))

/-- `onExit`-polymorphic `CliExtProtocol.alloc_format_inner_str_ok` (`str1_1_off89Atom`,
`strBs.length ≤ 64`) over `CliNonProtocolNoMlKemLoaded` (`0` `sorry`). -/
theorem cli_alloc_format_inner_str_of_nonProtocolNoMlKem
    (piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr : BitVec 64)
    (dqVal dqStr : Dfrac) (strBs : List (BitVec 8))
    (pa sa : Nat) (hpcs : piecesPtr = pl.atomAddr str1_1_off89Atom.id) :
    cli_fmt_ctx_nm (AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr
        sretPtr dqVal dqStr strBs pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) := by
  subst hpcs; cli_fmt_intro_nm
  have hro89 : mainCtx ⊢ RODataAtomLoaded str1_1_off89Atom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hcode_hs : mainCtx ⊢ CodeAtomLoaded handshakeRefStrDisplayAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hcode_rt : mainCtx ⊢ CodeAtomLoaded ratchetRefStrDisplayAtom pl :=
    Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
  have hvt_props := Entails.trans (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)) allocCliStringVtable_props
  have hvt_slot : mainCtx ⊢ ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
      (leBytes64 (pl.atomAddr runtimeStringWriteStrAtom.id)) := Entails.trans hvt_props (sepConj_elim_right _ _)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [allocFmtFormatInnerStrSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, ha_al, ha_bd, hv_al, hv_bd, _, hs_bd, hs64,
    hsr_al, hsr_bd, hfn_or, hpa, hsa⟩ => ?_
  have hvt_al_p : mainCtx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0⌝ :=
    Entails.trans hvt_props (Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hal, hb⟩ => pure_intro (by bv_omega)))
  have hdup_al : mainCtx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0⌝ ∗ mainCtx :=
    Entails.trans (Entails.of_eq (pers_dup mainCtx)) (sepConj_mono_left _ hvt_al_p)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup_al) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun hvt_al24 => ?_)
  have hfi := format_inner_tpl1_ok m (Nat.max 80 (144 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    (ptsTo valPtr dqVal (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 strBs.length)) ∗ ptsTo strPtr dqStr strBs)
    str1_1_off89Atom lit89 argsPtr valPtr fmtFnPtr sretPtr pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    (by decide) (by decide) rfl rfl (by decide) hro89 hrt hplFmt hrt_ctx hm_ctx hfmt_ctx
    (by rw [hms.1]; dsimp [cliProtocolOps]; decide)
    (by rw [hms.1, hms.2]; dsimp [cliProtocolOps]; decide)
    (by change mallocPhysCost 38 ≤ 5500000; exact Nat.le_trans (mallocPhysCost_le_2120500 (by decide)) (by decide))
    (by exact Nat.le_trans (mallocSlotsCost_le_32 _) (by dsimp [cliProtocolOps]; decide))
    (fun dataPtr _ _ => by
      let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
      let pa1 := pa - mallocPhysCost 38; let sa1 := sa - mallocSlotsCost 38
      have hlit89_len : lit89.length = 19 := by decide
      have hws1 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (fmtStepWsSpec wsSn (StringRecvAt m dataPtr 38 [] pa1 sa1) (StringRecvAt m dataPtr 38 lit89 pa1 sa1)
            dataPtr (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89) := by
        have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
          dataPtr 38 [] (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89 pa1 sa1
          (by rw [List.length_nil, hlit89_len]; dsimp [stringWriteNewCap, MAX_MALLOC_REQ]; decide)
          (by rw [List.length_nil, hlit89_len]; change 0 ≤ pa1; omega)
          (by rw [List.length_nil, hlit89_len]; change 0 ≤ sa1; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp 38 []
            (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89 p0 s0
            hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        rw [List.length_nil, hlit89_len, List.nil_append, (by decide : stringWriteNewCap 38 0 19 = 38),
            (by decide : stringWritePhysNeed 38 0 19 = 0), (by decide : stringWriteSlotsNeed 38 0 19 = 0),
            Nat.sub_zero, Nat.sub_zero] at h; exact h
      have hgrow_le : stringWriteNewCap 38 19 strBs.length ≤ 102 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWriteNewCap, hf, ↓reduceIte]; decide
        · simp only [stringWriteNewCap, hf, ↓reduceIte]; exact rawVecGrowCap_le_of_bounds (by omega) (by decide) (by decide)
      have hphys2 : stringWritePhysNeed 38 19 strBs.length ≤ 2120500 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWritePhysNeed, hf, ↓reduceIte]; decide
        · have hg : rawVecGrowCap 38 (19 + strBs.length) ≤ 102 := by simpa only [stringWriteNewCap, hf, ↓reduceIte] using hgrow_le
          simp only [stringWritePhysNeed, hf, (by decide : (38 : Nat) ≠ 0), ↓reduceIte]
          exact reallocPhysCost_le_2120500 (Nat.le_trans hg (by decide))
      have hslots2 : stringWriteSlotsNeed 38 19 strBs.length ≤ 36 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWriteSlotsNeed, hf, ↓reduceIte]; decide
        · simp only [stringWriteSlotsNeed, hf, (by decide : (38 : Nat) ≠ 0), ↓reduceIte]; exact reallocSlotsCost_le_36 _
      have h38_p : mallocPhysCost 38 ≤ 2120500 := mallocPhysCost_le_2120500 (by decide)
      have h38_s : mallocSlotsCost 38 ≤ 32 := mallocSlotsCost_le_32 38
      have hws2 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (directWriteStrSpec wsSn (StringRecvAt m dataPtr 38 lit89 pa1 sa1)
            (StringRecvAt m dataPtr (stringWriteNewCap 38 19 strBs.length) (lit89 ++ strBs)
              (pa1 - stringWritePhysNeed 38 19 strBs.length) (sa1 - stringWriteSlotsNeed 38 19 strBs.length))
            dataPtr strPtr dqStr strBs) := by
        have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
          dataPtr 38 lit89 strPtr dqStr strBs pa1 sa1
          (by rw [hlit89_len]; exact Nat.le_trans hgrow_le (by dsimp [MAX_MALLOC_REQ]; decide))
          (by rw [hlit89_len]; dsimp only [pa1]; dsimp [cliProtocolOps] at hpa; omega)
          (by rw [hlit89_len]; dsimp only [sa1]; dsimp [cliProtocolOps] at hsa; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp 38 lit89 strPtr dqStr strBs p0 s0
            hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        rwa [hlit89_len] at h
      let midRecv := StringRecvAt m dataPtr (stringWriteNewCap 38 19 strBs.length) (lit89 ++ strBs)
        (pa1 - stringWritePhysNeed 38 19 strBs.length) (sa1 - stringWriteSlotsNeed 38 19 strBs.length)
      let finRecv := ∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
        StringRecvAt m dataPtr capF bsF (pa - cliProtocolOps.callPhys) (sa - cliProtocolOps.callSlots)
      have hwk : midRecv ⊢ finRecv := by
        refine Entails.trans (stringRecvAt_weaken_budget m dataPtr _ _
          (paMin' := pa - cliProtocolOps.callPhys) (saMin' := sa - cliProtocolOps.callSlots)
          (by dsimp only [pa1]; dsimp [cliProtocolOps] at hpa ⊢; omega)
          (by dsimp only [sa1]; dsimp [cliProtocolOps] at hsa ⊢; omega)) ?_
        exact Entails.trans
          (sepExists_intro (fun bsF => StringRecvAt m dataPtr (stringWriteNewCap 38 19 strBs.length) bsF
            (pa - cliProtocolOps.callPhys) (sa - cliProtocolOps.callSlots)) (lit89 ++ strBs))
          (sepExists_intro (fun capF => ∃ₛ bsF, StringRecvAt m dataPtr capF bsF
            (pa - cliProtocolOps.callPhys) (sa - cliProtocolOps.callSlots)) (stringWriteNewCap 38 19 strBs.length))
      rw [hlit89_len]
      refine fmt_write_tpl1_custom_ok wsSn (Nat.max 80 wsSn) _
        (StringRecvAt m dataPtr 38 [] pa1 sa1) (StringRecvAt m dataPtr 38 lit89 pa1 sa1) finRecv
        str1_1_off89Atom lit89 dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
        argsPtr valPtr fmtFnPtr .full rfl rfl (by decide) hvt_al24 hvt_slot hro89
        hpl.panicHook hph_ctx hws1 (fun fmtPtr hfAl hfBd => ?_)
      rcases hfn_or with rfl | rfl
      · exact AbiCallOk.conseq (spec := directFmtArgSpec (Nat.max 80 wsSn) _ (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
          valPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
          (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
          (direct_handshake_ref_str_display_ok wsSn (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv valPtr strPtr fmtPtr dataPtr
            (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id) dqVal dqStr strBs
            hv_al hv_bd hfAl hfBd hs_bd hplFmt.no_veneers hpl.extra.sym_fmt_pad hpl.extra.sym_str_display
            hcode_hs hcode_pad hcode_str hvt_al24 hvt_slot hws2)
      · exact AbiCallOk.conseq (spec := directFmtArgSpec (Nat.max 80 wsSn) _ (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
          valPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
          (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
          (direct_ratchet_ref_str_display_ok wsSn (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv valPtr strPtr fmtPtr dataPtr
            (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id) dqVal dqStr strBs
            hv_al hv_bd hfAl hfBd hs_bd hplFmt.no_veneers hpl.extra.sym_fmt_pad hpl.extra.sym_str_display
            hcode_rt hcode_pad hcode_str hvt_al24 hvt_slot hws2))
  refine Reaches.conseq ?_ (fun _ => ?_) (hfi rb cliProtocolOps.callStack hsp (Nat.le_refl _))
  · dsimp only [formatInnerTpl1Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ (by sep_perm)
  · dsimp only [formatInnerTpl1Spec]
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => by sep_perm

private theorem format_inner_spqr_err_atom_ok
    (tplAtom : ObjDataAtom) (lit0 : List (BitVec 8))
    (h28 : 28 ≤ lit0.length) (h56 : lit0.length ≤ 56)
    (hrel : tplAtom.relocs = []) (hsz : tplAtom.bytes.length = tplAtom.size)
    (htpl : tplAtom.bytes = fmtTemplate1Bytes lit0)
    (hro : CliAllLoadedCtx pl ⊢ RODataAtomLoaded tplAtom pl)
    (argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (herr_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hpn : 4250000 ≤ physNeed) (hsln : 68 ≤ slotsNeed) (hsn : 6000 ≤ stackNeed) :
    cli_fmt_ctx_nm (AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr tplAtom.id) argsPtr errPtr sretPtr
        dqErr err pa sa physNeed slotsNeed stackNeed)) := by
  cli_fmt_intro_nm
  have hspqr_ctx : mainCtx ⊢ SpqrErrorFmtCodeCtx pl :=
    Entails.trans (noMlKem_to_spqrFull hstatic) (by unfold SpqrFullLoadedCtx; sep_cancel)
  have hro_tpl : mainCtx ⊢ RODataAtomLoaded tplAtom pl := Entails.trans hcli_ctx hro
  have hvt_props := Entails.trans (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)) allocCliStringVtable_props
  have hvt_slot : mainCtx ⊢ ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
      (leBytes64 (pl.atomAddr runtimeStringWriteStrAtom.id)) := Entails.trans hvt_props (sepConj_elim_right _ _)
  have hplEx := panicHookExtraPlacement_of_full hpl
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [allocFmtFormatInnerErrSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ => ?_
  have hvt_al_p : mainCtx ⊢
      ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗ mainCtx :=
    Entails.trans (Entails.of_eq (pers_dup mainCtx)) (sepConj_mono_left _ (Entails.trans hvt_props (sepConj_elim_left _ _)))
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hvt_al_p) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun ⟨hvt_al, hvt_bnd⟩ => ?_)
  have hvt_al24 : (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0 := by bv_omega
  let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  let cap0 := 2 * lit0.length
  let pa1 := pa - mallocPhysCost cap0; let sa1 := sa - mallocSlotsCost cap0
  have hinit_p : mallocPhysCost cap0 ≤ 2120500 := mallocPhysCost_le_2120500 (by dsimp [cap0]; omega)
  have hinit_s : mallocSlotsCost cap0 ≤ 32 := mallocSlotsCost_le_32 cap0
  have hfi := format_inner_tpl1_ok m (448 + wsSn) (SpqrErrorOwn errPtr dqErr err)
    tplAtom lit0 argsPtr errPtr (pl.symAddr spqrErrorFmtSym) sretPtr pa sa
    physNeed slotsNeed stackNeed (by omega) (by omega) hrel hsz htpl hro_tpl
    hrt hplFmt hrt_ctx hm_ctx hfmt_ctx
    (by rw [hms.1]; omega)
    (by dsimp [wsSn]; rw [hms.1, hms.2]; simp only [nat_max_eq]; omega)
    (by dsimp [cap0] at hinit_p; omega) (by dsimp [cap0] at hinit_s; omega)
    (fun dataPtr _ _ => by
      have hfit0 : lit0.length ≤ cap0 := by dsimp [cap0]; omega
      have hc0 : stringWriteNewCap cap0 0 lit0.length = cap0 := by simp [stringWriteNewCap, hfit0]
      have hp0 : stringWritePhysNeed cap0 0 lit0.length = 0 := by simp [stringWritePhysNeed, hfit0]
      have hs0 : stringWriteSlotsNeed cap0 0 lit0.length = 0 := by simp [stringWriteSlotsNeed, hfit0]
      have hws0 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1) (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
            dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0) := by
        have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
          dataPtr cap0 [] (pl.atomAddr tplAtom.id + 1#64) .discarded lit0 pa1 sa1
          (by rw [List.length_nil, hc0]; dsimp [cap0, MAX_MALLOC_REQ]; omega)
          (by rw [List.length_nil, hp0]; omega) (by rw [List.length_nil, hs0]; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 []
            (pl.atomAddr tplAtom.id + 1#64) .discarded lit0 p0 s0
            hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        rw [List.length_nil, List.nil_append, hc0, hp0, hs0, Nat.sub_zero, Nat.sub_zero] at h; exact h
      let finRecv := ∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
        StringRecvAt m dataPtr capF bsF (pa - physNeed) (sa - slotsNeed)
      by_cases hip : ∃ msg, err = .invalidParams msg
      · rcases hip with ⟨msg, rfl⟩
        let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        have hmsg_le : msgBytes.length ≤ 1048576 := by dsimp [msgBytes]; rw [List.length_map]; exact herr_bnd
        have hlen_ip : litInvalidParams.length = 16 := rfl
        have hfit_ip : 16 ≤ cap0 - lit0.length := by dsimp [cap0]; omega
        have hc_ip : stringWriteNewCap cap0 lit0.length litInvalidParams.length = cap0 := by rw [hlen_ip]; simp only [stringWriteNewCap, hfit_ip, ↓reduceIte]
        have hp_ip : stringWritePhysNeed cap0 lit0.length litInvalidParams.length = 0 := by rw [hlen_ip]; simp only [stringWritePhysNeed, hfit_ip, ↓reduceIte]
        have hs_ip : stringWriteSlotsNeed cap0 lit0.length litInvalidParams.length = 0 := by rw [hlen_ip]; simp only [stringWriteSlotsNeed, hfit_ip, ↓reduceIte]
        have hws_ip : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
            (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
              (StringRecvAt m dataPtr cap0 (lit0 ++ litInvalidParams) pa1 sa1)
              dataPtr (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams) := by
          have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
            dataPtr cap0 lit0 (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams pa1 sa1
            (by rw [hc_ip]; dsimp [cap0, MAX_MALLOC_REQ]; omega) (by rw [hp_ip]; omega) (by rw [hs_ip]; omega)
            (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 lit0
              (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams p0 s0
              hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
          rw [hc_ip, hp_ip, hs_ip, Nat.sub_zero, Nat.sub_zero] at h; exact h
        have hlen_mid : (lit0 ++ litInvalidParams).length = lit0.length + 16 := by rw [List.length_append]; rfl
        have hcap_nz : cap0 ≠ 0 := by dsimp [cap0]; omega
        have hgrow_msg : stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤ 2100000 := by
          rw [hlen_mid]; by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWriteNewCap, hf, ↓reduceIte]; dsimp [cap0]; omega
          · simp only [stringWriteNewCap, hf, ↓reduceIte]; exact rawVecGrowCap_le_of_bounds (by omega) (by omega) (by decide)
        have hphys_msg : stringWritePhysNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤ 2120500 := by
          rw [hlen_mid]; by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWritePhysNeed, hf, ↓reduceIte]; decide
          · have hg : rawVecGrowCap cap0 ((lit0.length + 16) + msgBytes.length) ≤ 2100000 := by
              rw [hlen_mid] at hgrow_msg; simpa only [stringWriteNewCap, hf, ↓reduceIte] using hgrow_msg
            simp only [stringWritePhysNeed, hf, hcap_nz, ↓reduceIte]; exact reallocPhysCost_le_2120500 hg
        have hslots_msg : stringWriteSlotsNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤ 36 := by
          rw [hlen_mid]; by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWriteSlotsNeed, hf, ↓reduceIte]; decide
          · simp only [stringWriteSlotsNeed, hf, hcap_nz, ↓reduceIte]; exact reallocSlotsCost_le_36 _
        have hws_msg := fun sPtr => string_write_str_to_direct m
          (pl.atomAddr runtimeStringWriteStrAtom.id) dataPtr cap0 (lit0 ++ litInvalidParams)
          sPtr .discarded msgBytes pa1 sa1
          (Nat.le_trans hgrow_msg (by dsimp [MAX_MALLOC_REQ]; decide)) (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 (lit0 ++ litInvalidParams)
            sPtr .discarded msgBytes p0 s0 hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        let midMsg := StringRecvAt m dataPtr (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
          ((lit0 ++ litInvalidParams) ++ msgBytes)
          (pa1 - stringWritePhysNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
          (sa1 - stringWriteSlotsNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
        have hwk : midMsg ⊢ finRecv := by
          refine Entails.trans (stringRecvAt_weaken_budget m dataPtr _ _
            (paMin' := pa - physNeed) (saMin' := sa - slotsNeed) (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega)) ?_
          exact Entails.trans
            (sepExists_intro (fun bsF => StringRecvAt m dataPtr
              (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length) bsF
              (pa - physNeed) (sa - slotsNeed)) ((lit0 ++ litInvalidParams) ++ msgBytes))
            (sepExists_intro (fun capF => ∃ₛ bsF, StringRecvAt m dataPtr capF bsF
              (pa - physNeed) (sa - slotsNeed)) (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length))
        exact fmt_write_tpl1_custom_ok wsSn (448 + wsSn) (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
          (StringRecvAt m dataPtr cap0 [] pa1 sa1) (StringRecvAt m dataPtr cap0 lit0 pa1 sa1) finRecv
          tplAtom lit0 dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
          argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full hrel hsz htpl hvt_al24 hvt_slot hro_tpl
          hpl.panicHook hph_ctx hws0
          (fun fmtPtr _ _ => AbiCallOk.conseq
            (spec := fmtStepArgSpec (272 + wsSn) (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
              (StringRecvAt m dataPtr cap0 lit0 pa1 sa1) midMsg
              errPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
            (by dsimp only [fmtStepArgSpec]; omega) (fun _ => Entails.rfl)
            (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
            (direct_spqr_error_invalid_params_ok wsSn (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
              (StringRecvAt m dataPtr cap0 (lit0 ++ litInvalidParams) pa1 sa1) midMsg
              errPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
              dqErr msg hpl.spqrFull.errorFmt hpl.panicHook hplFmt.no_veneers
              hpl.extra.sym_fmt_pad hpl.extra.sym_str_display hspqr_ctx hph_ctx hcode_pad hcode_str
              hvt_al24 hvt_slot hws_ip hws_msg))
      · let vt := mkRuntimeDoubleVtable m dataPtr (pa - physNeed) (sa - slotsNeed)
          hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64 hvt_al hvt_bnd
        have hdbl_in : StringRecvAt m dataPtr cap0 lit0 pa1 sa1 ⊢
            StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71 :=
          stringRecvAt_to_doubleOwn m dataPtr cap0 lit0 pa1 sa1 (pa - physNeed) (sa - slotsNeed) 71
            (by dsimp [cap0]; omega) (by dsimp [cap0, MAX_MALLOC_REQ]; omega) (by dsimp [cap0]; omega)
            (by have := reallocPhysCost_le_2120500 (req := 2 * cap0) (by dsimp [cap0]; omega); dsimp only [pa1]; omega)
            (by have := reallocSlotsCost_le_36 (2 * cap0); dsimp only [sa1]; omega)
        have hws0_dbl : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
            (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1)
              (StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71)
              dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0) :=
          AbiCallOk.conseq
            (spec := fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1)
              (StringRecvAt m dataPtr cap0 lit0 pa1 sa1) dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0)
            (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ hdbl_in)) hws0
        have hdbl_out := doubleOwn_to_stringRecvAt m dataPtr (pa - physNeed) (sa - slotsNeed) 0
        exact fmt_write_tpl1_custom_ok wsSn (448 + wsSn) (SpqrErrorOwn errPtr dqErr err)
          (StringRecvAt m dataPtr cap0 [] pa1 sa1)
          (StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71) finRecv
          tplAtom lit0 dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
          argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full hrel hsz htpl hvt_al24 hvt_slot hro_tpl
          hpl.panicHook hph_ctx hws0_dbl
          (fun fmtPtr hfAl hfBd => AbiCallOk.conseq
            (spec := bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn errPtr dqErr err) errPtr fmtPtr dataPtr 71)
            (Nat.le_refl _)
            (fun _ => by dsimp only [bfmtArgSpec, fmtStepArgSpec, vt, mkRuntimeDoubleVtable]; exact Entails.rfl)
            (fun _ _ => by
              dsimp only [bfmtArgSpec, fmtStepArgSpec, vt, mkRuntimeDoubleVtable, Nat.sub_self, finRecv]
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hdbl_out)))
            (bfmt_spqr_error_non_param_ok vt errPtr fmtPtr dataPtr dqErr err 71
              (by cases err with | invalidParams msg => exact False.elim (hip ⟨msg, rfl⟩) | _ => trivial)
              (Nat.le_refl _) hfAl hfBd hpl.spqrFull.errorFmt hpl.panicHook hplEx hspqr_ctx hph_ctx hex_ctx)))
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hfi rb stackNeed hsp (Nat.le_refl _))
  dsimp only [formatInnerTpl1Spec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ Entails.rfl

/-- `onExit`-polymorphic bounded `alloc_format_inner_err_ok` over `CliNonProtocolNoMlKemLoaded`
(`0` `sorry`). -/
theorem cli_alloc_format_inner_err_bounded_of_nonProtocolNoMlKem
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hpcs : piecesPtr = pl.atomAddr str1_1_off3d5Atom.id ∨
            piecesPtr = pl.atomAddr str1_1_off2faAtom.id ∨
            piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hpn : 4250000 ≤ physNeed) (hsln : 68 ≤ slotsNeed) (hsn : 6000 ≤ stackNeed) :
    cli_fmt_ctx_nm (AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa physNeed slotsNeed stackNeed)) := by
  rcases hpcs with rfl | rfl | rfl
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off3d5Atom lit3d5
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_fmtHelpers Entails.rfl) (by unfold CliHrmFmtHelpersCtx; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off2faAtom lit2fa
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_fmtHelpers Entails.rfl) (by unfold CliHrmFmtHelpersCtx; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off567Atom lit567
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_spqrSend Entails.rfl) (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn

attribute [local simp]
  directFmtWriteProtoAddrSpec_frameX16 directFmtWriteProtoAddrSpec_frameX30
  formatterBytes_read0 formatterBytes_read8

/-- `onExit`-polymorphic bounded `<ProtocolAddress as core::fmt::Display>::fmt`
(`nameBytes.length ≤ 1048576`) over `CliNonProtocolNoMlKemLoaded` (`0` `sorry`). -/
theorem cli_protocol_addr_fmt_bounded_of_nonProtocolNoMlKem
    (hfmtP : LoadedCtx ⊢ ProtocolFmtPrimaryRoCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat)
    (hname_bnd : nameBytes.length ≤ 1048576) :
    cli_fmt_ctx_nm (AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) := by
  cli_fmt_intro_nm
  change AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Protocol.Placement2.protocolAddressFmtSym) mainCtx _
  rw [hpl.protocolFull.ext.sym_proto_addr_fmt]
  have hpfmt : mainCtx ⊢ ProtocolFmtAndErrRoCtx pl :=
    protocolFmtAndErrRoCtx_of_primary_ext
      (mainCtx_to_loaded (onExit := onExit) (m := m) (ExtraCtx := ExtraCtx) (sp0 := sp0) (i := i)
        (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
        (lseFlag := lseFlag) (featWord := featWord) hfmtP)
      (noMlKem_to_protocolExtRo hstatic)
  have hcode : mainCtx ⊢ CodeAtomLoaded protocolAddressFmtAtom pl := Entails.trans hpfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hro10e : mainCtx ⊢ RODataAtomLoaded str1_1_off10eAtom pl := Entails.trans hpfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hcode_u8 : mainCtx ⊢ CodeAtomLoaded runtimeU8DisplayAtom pl := Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel)
  have _hven := hpl.protocolFull.core.no_veneers protocolAddressFmtAtom.id 0x38
  let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  have hws_vt : ∀ (vt : BitVec 64),
      (vt = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
        vt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) →
      ∃ writeStrFn : BitVec 64,
        (mainCtx ⊢ ⌜(vt + 0x18#64).toNat % 8 = 0⌝ ∗ ptsTo (vt + 0x18#64) .discarded (leBytes64 writeStrFn)) ∧
        (∀ hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0,
          AbiCallOk onExit writeStrFn mainCtx
            (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0 m.mallocStackNeed m.reallocStackNeed)) := by
    intro vt hvt_or; rcases hvt_or with rfl | rfl
    · refine ⟨pl.atomAddr ratchetStringWriteStrAtom.id, ?_, fun hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0 =>
        ratchet_string_write_str_ok m hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0
          hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hcli_ctx h64⟩
      have hro161 : mainCtx ⊢ RODataAtomLoaded lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom pl :=
        Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
      simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using
        Entails.trans hro161 (rodata_slot_both (atom := lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom)
          (pl := pl) (off := 24) (tgt := .atom ratchetStringWriteStrAtom.id 0))
    · refine ⟨pl.atomAddr handshakeStringWriteStrAtom.id, ?_, fun hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0 =>
        handshake_string_write_str_ok m hdrPtr bufPtr oldCap curBs srcPtr sdq bs p0 s0
          hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hcli_ctx hfmt_ctx h64⟩
      have hro115 : mainCtx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_115Atom pl :=
        Entails.trans hfmtH (by unfold CliHrmFmtHelpersCtx; sep_cancel)
      simpa [ptsToU64, AtomSep.ObjLink.LinkPlacement.targetBase] using
        Entails.trans hro115 (rodata_slot_both (atom := lanon_f338034f43cf1bed19add95adef97012_115Atom)
          (pl := pl) (off := 24) (tgt := .atom handshakeStringWriteStrAtom.id 0))
  by_cases hvt_or :
      vtPtr = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      vtPtr = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id
  swap
  · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [protocolAddressFmtSpec]
    exact reaches_pure_4th fun ⟨_, _, _, _, _, _, hv, _, _, _⟩ => False.elim (hvt_or hv)
  obtain ⟨writeStrFn, hvt_ctx, hws_raw⟩ := hws_vt vtPtr hvt_or
  have hdup_vt : mainCtx ⊢ ⌜(vtPtr + 0x18#64).toNat % 8 = 0⌝ ∗ mainCtx :=
    Entails.trans (Entails.of_eq (pers_dup mainCtx)) (sepConj_mono_left _ (Entails.trans hvt_ctx (sepConj_elim_left _ _)))
  have hvt_slot : mainCtx ⊢ ptsTo (vtPtr + 0x18#64) .discarded (leBytes64 writeStrFn) := Entails.trans hvt_ctx (sepConj_elim_right _ _)
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 in
  open GeneratedLean.VDec.ProtoV5CoreFmt4Decomp
    (protoCoreFmt4_ccTable protoCoreFmt4_hints protoCoreFmt4_l2 protoCoreFmt4_lowerSoundWith) in
  let decBs := formatDecimalNat (dev32.truncate 8).toNat
  obtain ⟨hD1, hD3⟩ := formatDecimalNat_u8_len (dev32.truncate 8)
  obtain ⟨hc1_m, hc2_m, hc3_m, hp_sum, hs_sum⟩ := protoAddr_three_writes_bounds hname_bnd hD1 hD3
  let c1 := stringWriteNewCap 0 0 nameBytes.length; let c2 := stringWriteNewCap c1 nameBytes.length 1
  let c3 := stringWriteNewCap c2 (nameBytes.length + 1) decBs.length
  let p1 := stringWritePhysNeed 0 0 nameBytes.length; let p2 := stringWritePhysNeed c1 nameBytes.length 1
  let p3 := stringWritePhysNeed c2 (nameBytes.length + 1) decBs.length
  let s1 := stringWriteSlotsNeed 0 0 nameBytes.length; let s2 := stringWriteSlotsNeed c1 nameBytes.length 1
  let s3 := stringWriteSlotsNeed c2 (nameBytes.length + 1) decBs.length
  let recv0 := StringRecvAt m strPtr 0 [] pa sa
  let recv1 := StringRecvAt m strPtr c1 nameBytes (pa - p1) (sa - s1)
  let recv2 := StringRecvAt m strPtr c2 (nameBytes ++ [0x2e#8]) (pa - p1 - p2) (sa - s1 - s2)
  let recv3 := StringRecvAt m strPtr c3 ((nameBytes ++ [0x2e#8]) ++ decBs) (pa - p1 - p2 - p3) (sa - s1 - s2 - s3)
  let fwStack := 112 + Nat.max (Nat.max (Nat.max 80 wsSn) (208 + Nat.max 160 wsSn)) wsSn
  let FwIdx := { d : BitVec 64 // (vtPtr + 0x18#64).toNat % 8 = 0 ∧
    (addrPtr + 24#64).toNat + 1 ≤ 2 ^ 64 ∧
    cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa }
  have hfw_of : ∀ idx : FwIdx,
      AbiCallOk onExit (pl.symAddr coreFmtWriteSym) mainCtx
        (directFmtWriteProtoAddrSpec wsSn
          (RustVecU8Own m.Block addrPtr dqAddr nameBytes)
          (ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8))
          recv0 recv3 strPtr vtPtr (pl.atomAddr str1_1_off10eAtom.id) idx.1
          addrPtr (pl.atomAddr coreStringFmtAtom.id) (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym)) := by
    intro ⟨ap, hvt_al24, hp24_1, hpa, hsa⟩
    have hpa_ok : p1 ≤ pa ∧ p2 ≤ pa - p1 ∧ p3 ≤ pa - p1 - p2 ∧ pa - cliProtocolOps.callPhys ≤ pa - p1 - p2 - p3 := by
      dsimp only [p1, p2, p3, c1, c2, decBs, cliProtocolOps] at hpa ⊢; omega
    have hsa_ok : s1 ≤ sa ∧ s2 ≤ sa - s1 ∧ s3 ≤ sa - s1 - s2 ∧ sa - cliProtocolOps.callSlots ≤ sa - s1 - s2 - s3 := by
      dsimp only [s1, s2, s3, c1, c2, decBs, cliProtocolOps] at hsa ⊢; omega
    have hcb0 : ∀ fp : BitVec 64, fp.toNat % 8 = 0 → fp.toNat + 24 ≤ 2 ^ 64 →
        AbiCallOk onExit (pl.atomAddr coreStringFmtAtom.id) mainCtx
          (directFmtArgSpec (Nat.max 80 wsSn) (RustVecU8Own m.Block addrPtr dqAddr nameBytes) recv0 recv1 addrPtr fp strPtr vtPtr) := fun fp hfAl hfBd =>
      direct_core_string_display_unaligned_ok m.Block wsSn recv0 recv1 addrPtr fp strPtr vtPtr
        writeStrFn dqAddr nameBytes hfAl hfBd hpl.protocolFull.core hpfmt
        hpl.extra.sym_fmt_pad hpl.extra.sym_str_display hcode_pad hcode_str hvt_al24 hvt_slot
        (fun sPtr => string_write_str_to_direct m writeStrFn strPtr 0 [] sPtr dqAddr nameBytes pa sa
          hc1_m hpa_ok.1 hsa_ok.1 (fun bp p0 s0 => hws_raw strPtr bp 0 [] sPtr dqAddr nameBytes p0 s0))
    have hws_dot : AbiCallOk onExit writeStrFn mainCtx
        (directWriteStrSpec wsSn recv1 recv2 strPtr ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8]) :=
      string_write_str_to_direct m writeStrFn strPtr c1 nameBytes
        ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] (pa - p1) (sa - s1)
        hc2_m hpa_ok.2.1 hsa_ok.2.1
        (fun bp p0 s0 => hws_raw strPtr bp c1 nameBytes ((pl.atomAddr str1_1_off10eAtom.id + 1#64) + 1#64) .discarded [0x2e#8] p0 s0)
    have hcb1 : ∀ fp : BitVec 64, fp.toNat % 8 = 0 → fp.toNat + 24 ≤ 2 ^ 64 →
        AbiCallOk onExit (pl.symAddr deviceIdFmtSym) mainCtx
          (directFmtArgSpec (208 + Nat.max 160 wsSn) (ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8))
            recv2 recv3 (addrPtr + 24#64) fp strPtr vtPtr) := fun fp hfAl hfBd =>
      direct_device_id_display_ok wsSn recv2 recv3 (addrPtr + 24#64) fp strPtr vtPtr writeStrFn
        dqAddr (dev32.truncate 8) hp24_1 hfAl hfBd hpl.protocolFull.core hpl.protocolFull.ext
        hpfmt hpl.panicHook hph_ctx hplFmt.sym_display_u8 hpl.extra.alias_lanon_203
        hcode_u8 hvt_al24 hvt_slot
        (fun dPtr => by
          have hlen2 : (nameBytes ++ [0x2e#8]).length = nameBytes.length + 1 := by simp
          have h := string_write_str_to_direct m writeStrFn strPtr c2 (nameBytes ++ [0x2e#8])
            dPtr .full decBs (pa - p1 - p2) (sa - s1 - s2)
            (by rw [hlen2]; exact hc3_m) (by rw [hlen2]; exact hpa_ok.2.2.1) (by rw [hlen2]; exact hsa_ok.2.2.1)
            (fun bp p0 s0 => hws_raw strPtr bp c2 (nameBytes ++ [0x2e#8]) dPtr .full decBs p0 s0)
          rwa [hlen2] at h)
    exact direct_fmt_write_proto_addr_ok wsSn
      (RustVecU8Own m.Block addrPtr dqAddr nameBytes) (ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8))
      recv0 recv1 recv2 recv3 strPtr vtPtr writeStrFn ap addrPtr (pl.atomAddr coreStringFmtAtom.id)
      (addrPtr + 24#64) (pl.symAddr deviceIdFmtSym) hvt_al24 hvt_slot hro10e hpl.panicHook hph_ctx hcb0 hws_dot hcb1
  let symAddr : SymId → BitVec 64
    | 0 => pl.atomAddr coreStringFmtAtom.id
    | 1 => pl.symAddr deviceIdFmtSym
    | 2 => pl.atomAddr str1_1_off10eAtom.id
    | 3 => pl.symAddr coreFmtWriteSym
    | _ => pl.atomAddr protocolAddressFmtAtom.id
  let stackOf : SymId → Nat
    | 3 => fwStack
    | _ => 48 + fwStack
  let fwPre : FwIdx → List (BitVec 64) → SepProp := fun idx xs => match xs with
    | [x0, x1, x2, x3] =>
      ⌜x0 = strPtr ∧ x1 = vtPtr ∧ x2 = pl.atomAddr str1_1_off10eAtom.id ∧ x3 = idx.1 ∧ idx.1.toNat % 8 = 0⌝ ∗
      ptsTo idx.1 .full (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id)) ∗
      ptsTo (idx.1 + 16#64) .full (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym)) ∗
      RustVecU8Own m.Block addrPtr dqAddr nameBytes ∗
      ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8) ∗ recv0
    | _ => ⌜False⌝
  let fwPost : FwIdx → List (BitVec 64) → List (BitVec 64) → SepProp := fun idx _ rs => match rs with
    | [r0] =>
      ptsTo idx.1 .full (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id)) ∗
      ptsTo (idx.1 + 16#64) .full (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym)) ∗
      RustVecU8Own m.Block addrPtr dqAddr nameBytes ∗
      ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8) ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ recv3
    | _ => ⌜False⌝
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr protoCoreFmt4_ccTable).withCallFam 3 1
    (fun idx => mkV4GprSpec 1 4 1 (fwPre idx) (fwPost idx))
  have hExt : Arm64ExtSound onExit mainCtx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty symAddr protoCoreFmt4_ccTable stackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hfw_of
  let abPred := FrameChunksAbLayout protoCoreFmt4_hints.frameSize protoCoreFmt4_hints.chunks
  let P := MidProg.add MidProg.empty 4 { fn := protoCoreFmt4_l2, cc := 0, abPred := abPred }
  have hven : mainCtx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded protocolAddressFmtAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.protocolFull.core.no_veneers protocolAddressFmtAtom.id))
  have hLinked : Arm64ProgLinked onExit mainCtx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => ?_
    exact protoCoreFmt4_lowerSoundWith onExit pl mainCtx envCtx fwStack (fun _ => fwStack)
      hcode hven (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        simp only [protoCoreFmt4_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨rfl, ?_⟩
        have hc := hCalls 3 1 calleeCc sig spec hLk hSig hCall
        simpa [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, coreFmtWriteSym,
          AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] using hc)
      (fun desc hMem => by
        simp only [protoCoreFmt4_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · rw [hSym]
          dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          simp only [BitVec.ofInt_ofNat, BitVec.add_zero]; rfl
        · rw [hSym]; simp [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr, deviceIdFmtSym,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        · rw [hSym]
          dsimp only [ext, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty, symAddr,
            AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          simp only [BitVec.ofInt_ofNat, BitVec.add_zero]; rfl)
  have hStackLe : stackOf 4 ≤ cliProtocolOps.callStack := by
    change 48 + fwStack ≤ cliProtocolOps.callStack
    dsimp only [fwStack, wsSn, cliProtocolOps]; rw [hms.1, hms.2]
    simp only [Nat.max_def]; repeat (split <;> try omega)
  refine abiCallOk_of_wpProgCall_gpr (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl hStackLe
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = addrPtr ∧ x1 = fmtPtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 24 ≤ 2 ^ 64 ∧
          (vtPtr = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
            vtPtr = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) ∧
          nameBytes.length ≤ 1048576 ∧
          cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa⌝ ∗
        ProtocolAddressOwn m.Block addrPtr dqAddr nameBytes dev32 ∗
        ptsToU64 fmtPtr .full strPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗
        ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64 ∗
        ptsToU64 strPtr .full 0#64 ∗ ptsToU64 (strPtr + 8#64) .full 1#64 ∗
        ptsToU64 (strPtr + 16#64) .full 0#64 ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ∃ₛ (pa' sa' : Nat) (fmtBytes : List (BitVec 8)),
          ⌜r0.truncate 32 = 0#32 ∧
            pa - cliProtocolOps.callPhys ≤ pa' ∧ sa - cliProtocolOps.callSlots ≤ sa'⌝ ∗
          ProtocolAddressOwn m.Block addrPtr dqAddr nameBytes dev32 ∗
          ptsToUninit fmtPtr 24 ∗ RustVecU8Own m.Block strPtr .full fmtBytes ∗ m.Heap pa' sa'
      | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (sepConj_mono_left _ hdup_vt) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(vtPtr + 0x18#64).toNat % 8 = 0⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hvt_al24 => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = addrPtr ∧ x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      strPtr.toNat % 8 = 0 ∧ strPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (vtPtr = pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
        vtPtr = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_115Atom.id) ∧
      nameBytes.length ≤ 1048576 ∧
      cliProtocolOps.callPhys ≤ pa ∧ cliProtocolOps.callSlots ≤ sa⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfmt_al, hfmt_bd, hstr_al, hstr_bd, _, _, hpa, hsa⟩ => ?_
  subst x0 x1
  have hpa_ok : p1 ≤ pa ∧ p2 ≤ pa - p1 ∧ p3 ≤ pa - p1 - p2 ∧ pa - cliProtocolOps.callPhys ≤ pa - p1 - p2 - p3 := by
    dsimp only [p1, p2, p3, c1, c2, decBs, cliProtocolOps] at hpa ⊢; omega
  have hsa_ok : s1 ≤ sa ∧ s2 ≤ sa - s1 ∧ s3 ≤ sa - s1 - s2 ∧ sa - cliProtocolOps.callSlots ≤ sa - s1 - s2 - s3 := by
    dsimp only [s1, s2, s3, c1, c2, decBs, cliProtocolOps] at hsa ⊢; omega
  sep_rw [protocolAddressOwn_expose m.Block addrPtr dqAddr nameBytes dev32]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜addrPtr.toNat + 32 ≤ 2 ^ 64 ∧ (addrPtr + 24#64).toNat + 4 ≤ 2 ^ 64 ∧
      (addrPtr + 24#64).toNat + 1 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hp32, hp24_4, hp24_1, hpad4⟩ => ?_
  have hrecv0 := stringRecvAt_empty_intro m strPtr pa sa hstr_al hstr_bd
  have hfmt_eq := merge_formatter_u64s fmtPtr strPtr vtPtr
  prog_inline; intro ab hAb
  have habAl : (ab 0).toNat % 8 = 0 := by
    rcases hAb with ⟨sp0, hsp0, rfl⟩
    have hval : ProofLib.V4.L1.intToBv64
        ((frameChunkAllocaOffAux (-↑protoCoreFmt4_hints.frameSize) 0 protoCoreFmt4_hints.chunks).getD
          (-↑protoCoreFmt4_hints.frameSize)) = BitVec.ofNat 64 (2 ^ 64 - 48) := by decide
    dsimp only [frameChunksAb]; rw [hval, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have halloc : protoCoreFmt4_l2.allocas = [{ size := 32, align := 16 }] := rfl
  conv_lhs => rw [halloc, ProofLib.Core.V5.midAllocaRes_singleton]
  dsimp only [List.map]; prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hab32 => ?_
  have hab_sp : ptsToUninit (ab 0) 32 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
    have h1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 16) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 8) (by decide)
    have ha1 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
    have ha2 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
    rw [ha1] at h2; rw [ha2] at h3; rw [h1, h2, h3]
  rw [hab_sp]
  prog_steps_block
  have h16_8 : ab 0 + 16#64 + 8#64 = ab 0 + 24#64 := by bv_omega
  have hargs0 : (ptsTo (ab 0) .full (Val.encodeLE .w64 (Val.int .w64 addrPtr)) ∗
      ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr coreStringFmtAtom.id)))) =
      ptsTo (ab 0) .full (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id)) := by
    dsimp only [Val.encodeLE]
    have hp := ptsTo_append (addr := ab 0) (dq := .full)
      (bs1 := leBytes64 addrPtr) (bs2 := leBytes64 (pl.atomAddr coreStringFmtAtom.id)) (by simp)
    rw [length_leBytes64] at hp; exact hp.symm
  have hargs1 : (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (Val.int .w64 (addrPtr + 24#64))) ∗
      ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.symAddr deviceIdFmtSym)))) =
      ptsTo (ab 0 + 16#64) .full (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym)) := by
    dsimp only [Val.encodeLE]
    have hp := ptsTo_append (addr := ab 0 + 16#64) (dq := .full)
      (bs1 := leBytes64 (addrPtr + 24#64)) (bs2 := leBytes64 (pl.symAddr deviceIdFmtSym)) (by simp)
    rw [length_leBytes64, h16_8] at hp; exact hp.symm
  have hsym0 : (progArch arm64V4Arch .erased P ext { } fun o _ => onExit o).symAddr ext 0 =
      pl.atomAddr coreStringFmtAtom.id := rfl
  have hsym1 : (progArch arm64V4Arch .erased P ext { } fun o _ => onExit o).symAddr ext 1 =
      pl.symAddr deviceIdFmtSym := rfl
  have hsym2 : (progArch arm64V4Arch .erased P ext { } fun o _ => onExit o).symAddr ext 2 =
      pl.atomAddr str1_1_off10eAtom.id := rfl
  rw [hsym0, hsym1, hsym2]
  let idx : FwIdx := ⟨ab 0, hvt_al24, hp24_1, hpa, hsa⟩
  have hFwCall : ext.calls 3 1 (mkV4GprSpec 1 4 1 (fwPre idx) (fwPost idx)) :=
    Or.inl ⟨rfl, rfl, ⟨idx, rfl⟩⟩
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0) .full (Val.encodeLE .w64 (Val.int .w64 addrPtr)) ∗
      ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.atomAddr coreStringFmtAtom.id)))) ∗
    (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (Val.int .w64 (addrPtr + 24#64))) ∗
      ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (Val.int .w64 (pl.symAddr deviceIdFmtSym)))) ∗
    (ptsToU64 strPtr .full 0#64 ∗ ptsToU64 (strPtr + 8#64) .full 1#64 ∗
      ptsToU64 (strPtr + 16#64) .full 0#64 ∗ m.Heap pa sa) ∗ _) ?_
  rw [hargs0, hargs1]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hrecv0))) ?_
  have _hfw_pure : strPtr = strPtr ∧ vtPtr = vtPtr ∧ pl.atomAddr str1_1_off10eAtom.id = pl.atomAddr str1_1_off10eAtom.id ∧
      idx.1 = idx.1 ∧ idx.1.toNat % 8 = 0 := ⟨rfl, rfl, rfl, rfl, habAl⟩
  prog_ext_call! hFwCall => fwRet
  refine Entails.trans (by sep_perm : _ ⊢ ⌜fwRet.truncate 32 = 0#32⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hw0_zero => ?_
  prog_steps_block
  dsimp only [matchGprList]
  have hwk_recv : recv3 ⊢ ∃ₛ (pa' sa' : Nat) (fmtBytes : List (BitVec 8)),
      ⌜pa - cliProtocolOps.callPhys ≤ pa' ∧ sa - cliProtocolOps.callSlots ≤ sa'⌝ ∗
      RustVecU8Own m.Block strPtr .full fmtBytes ∗ m.Heap pa' sa' :=
    Entails.trans (stringRecvAt_weaken_budget m strPtr _ _
        (paMin' := pa - cliProtocolOps.callPhys) (saMin' := sa - cliProtocolOps.callSlots) hpa_ok.2.2.2 hsa_ok.2.2.2)
      (stringRecvAt_to_rustVecU8Own m strPtr _ _ _ _)
  have hab_reclaim :
      (ptsTo (ab 0) .full (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id)) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym))) ⊢
      |==> ptsToUninit (ab 0) 32 := by
    have h1 := ptsTo_uninit_of_full (ab 0) (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id))
    have h2 := ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym))
    simp only [List.length_append, length_leBytes64] at h1 h2
    refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine Entails.trans (AtomSep.bupd_mono (bupd_frame_l _ _)) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.bupd_trans _)) ?_
    refine AtomSep.bupd_mono ?_
    rw [← ptsToUninit_add (addr := ab 0) (m := 16) (n := 16) (by decide)]; exact Entails.rfl
  have hfmt_reclaim :
      (ptsToU64 fmtPtr .full strPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗
        ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64) ⊢ |==> ptsToUninit fmtPtr 24 := by
    rw [hfmt_eq]
    have hf := ptsTo_uninit_of_full fmtPtr (formatterBytes strPtr vtPtr defaultFmtFlags 0#16 0#16)
    simpa [formatterBytes, leBytes64, leBytes32, leBytes16] using hf
  have hrepack := protocolAddressOwn_repack m.Block addrPtr dqAddr nameBytes dev32 pad hp32 hp24_4 hpad4
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0) .full (leBytes64 addrPtr ++ leBytes64 (pl.atomAddr coreStringFmtAtom.id)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (addrPtr + 24#64) ++ leBytes64 (pl.symAddr deviceIdFmtSym))) ∗
    (ptsToU64 fmtPtr .full strPtr ∗ ptsToU64 (fmtPtr + 8#64) .full vtPtr ∗
      ptsToU64 (fmtPtr + 16#64) .full 0x60000020#64) ∗
    (RustVecU8Own m.Block addrPtr dqAddr nameBytes ∗
      ptsToU8 (addrPtr + 24#64) dqAddr (dev32.truncate 8) ∗
      ptsTo (addrPtr + 25#64) dqAddr (leBytes32 dev32).tail ∗
      ptsTo (addrPtr + 28#64) dqAddr pad) ∗
    recv3 ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_mono hab_reclaim (AtomSep.sepConj_mono hfmt_reclaim
    (AtomSep.sepConj_mono hrepack (AtomSep.sepConj_mono hwk_recv Entails.rfl)))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono (sepConj_mono_right _ (bupd_frame_r _ _))) ?_
  refine Entails.trans (AtomSep.bupd_mono (bupd_frame_l _ _)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.bupd_trans _)) ?_
  refine AtomSep.bupd_mono ?_
  rw [halloc, ProofLib.Core.V5.midAllocaRes_singleton]
  refine AtomSep.sepConj_mono (pure_sepConj_intro_left hab32 (by
    change ptsToUninit (ab 0) 32 ⊢ ptsToUninit (ab 0) 32 ∗ emp; sep_perm)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (pa' sa' : Nat) (fmtBytes : List (BitVec 8)),
      ⌜pa - cliProtocolOps.callPhys ≤ pa' ∧ sa - cliProtocolOps.callSlots ≤ sa'⌝ ∗
      RustVecU8Own m.Block strPtr .full fmtBytes ∗ m.Heap pa' sa') ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun fmtBytes => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜pa - cliProtocolOps.callPhys ≤ pa' ∧ sa - cliProtocolOps.callSlots ≤ sa'⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa')
  refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ fmtBytes)
  exact pure_sepConj_intro_left ⟨hw0_zero, hpa', hsa'⟩ (by sep_cancel)

end CliFmtMainCtxNoMlKem

section CliFmtMainCtx
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
  {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx : SepProp}
  [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
  {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
  {lseFlag : BitVec 8} {featWord : BitVec 64}
  (hpl : LibsignalCliFullPlacement pl entryAddr)
  (hplFmt : CliRuntimeFmtPlacement pl)
  (hrt : RuntimeSatisfiesModule pl)
  (hload : LoadedCtx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
include hplFmt hrt hload hfmt_load

set_option hygiene false in
local macro "cli_fmt_ctx" body:term : term =>
  `(let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hpl) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    $body)

/-- Discharges `CliExtProtocol.alloc_format_inner_str_ok` (`str1_1_off89Atom`, `strBs.length ≤ 64`)
from `CliRuntimeFmtCtx` + placement equalities (`0` `sorry`). -/
theorem cli_alloc_format_inner_str_ok
    (piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr : BitVec 64)
    (dqVal dqStr : Dfrac) (strBs : List (BitVec 8))
    (pa sa : Nat) (hpcs : piecesPtr = pl.atomAddr str1_1_off89Atom.id) :
    cli_fmt_ctx (AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr
        sretPtr dqVal dqStr strBs pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) :=
  cli_alloc_format_inner_str_of_nonProtocolNoMlKem hpl hplFmt hrt (nonProtocol_to_noMlKem hload)
    hfmt_load piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr dqVal dqStr strBs pa sa hpcs

/-- Discharges bounded `alloc_format_inner_err_ok` across all three CLI error templates
(`str1_1_off3d5Atom`, `str1_1_off2faAtom`, `str1_1_off567Atom`) whenever
`(match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)`
(`0` `sorry`). -/
theorem cli_alloc_format_inner_err_bounded_ok
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hpcs : piecesPtr = pl.atomAddr str1_1_off3d5Atom.id ∨
            piecesPtr = pl.atomAddr str1_1_off2faAtom.id ∨
            piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hpn : 4250000 ≤ physNeed) (hsln : 68 ≤ slotsNeed) (hsn : 6000 ≤ stackNeed) :
    cli_fmt_ctx (AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa physNeed slotsNeed stackNeed)) :=
  cli_alloc_format_inner_err_bounded_of_nonProtocolNoMlKem hpl hplFmt hrt
    (nonProtocol_to_noMlKem hload) hfmt_load piecesPtr argsPtr errPtr sretPtr dqErr err
    pa sa physNeed slotsNeed stackNeed hpcs herr_bnd hpn hsln hsn

/-- Bounded `<ProtocolAddress as core::fmt::Display>::fmt` (`nameBytes.length ≤ 1048576`) on
both `Cli` `<String as fmt::Write>` vtables (`lanon_..._161Atom` and `lanon_..._115Atom`),
without requiring 8-byte alignment on `addrPtr` (`0` `sorry`). -/
theorem cli_protocol_addr_fmt_bounded_ok
    (hfmtP : LoadedCtx ⊢ ProtocolFmtPrimaryRoCtx pl)
    (addrPtr fmtPtr strPtr vtPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (dev32 : BitVec 32) (pa sa : Nat)
    (hname_bnd : nameBytes.length ≤ 1048576) :
    cli_fmt_ctx (AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) mainCtx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack)) :=
  cli_protocol_addr_fmt_bounded_of_nonProtocolNoMlKem hpl hplFmt hrt (nonProtocol_to_noMlKem hload)
    hfmt_load hfmtP addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa hname_bnd

end CliFmtMainCtx

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2
