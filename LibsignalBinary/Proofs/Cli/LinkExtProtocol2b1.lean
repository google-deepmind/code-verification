/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Generated.Fmt.StrDisplayV4
import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplayV4
import GeneratedLean.VDec.PhV5StrDisplayDecomp
import GeneratedLean.VDec.CliV5HsRefStrDisplayDecomp
import GeneratedLean.VDec.CliV5RtRefStrDisplayDecomp
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.LinkPanicHookPayload

/-!
# Direct `String` Receiver & String `Display::fmt` Proofs (`Cli.LinkExtProtocol2b1`)

Defines the bounded `StringRecvAt` receiver state, non-failing `directWriteStrSpec` and
`directFmtArgSpec` callback contracts, and proves `Formatter::pad`, `<str as Display>::fmt`,
`Cli`'s two `<&str as Display>::fmt` shims, and `Protocol`'s `<String as Display>::fmt` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append sepConj_assoc sepConj_comm
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (defaultFmtFlags formatterBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.Placement2 (displayStrSym)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (fmtOneCbArgSpec)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (
  reaches_pull_exists_raw reaches_pull_pure_after_regs
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  StringBufAt stringBufAt_empty_intro stringBufAt_alloc_intro stringBufAt_to_rustVecU8Own
  stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed reaches_pure_4th
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (SymId V4CallSpec Val BlockId VarId CallConvId envGet envGetList wpTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  abiCallOk_of_wpProgCall_gpr arm64NoTpidr_to_with arm64NoTpidrWith_mono_stackNeed
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty fnSpecAt_of_abiCallOk_gpr
)
open VerifiedLibraries.RustStd (
  cc3_1 ccId_gpr rustStdCallConvTable formatterPad_l2 formatterPad_lower_l2
)
open GeneratedLean.VDec.PhV5StrDisplayDecomp (
  phStrDisplay_ccTable phStrDisplay_hints phStrDisplay_l2 phStrDisplay_lowerSoundWith
)
open GeneratedLean.VDec.CliV5HsRefStrDisplayDecomp (
  cliHsRefStrDisplay_ccTable cliHsRefStrDisplay_hints cliHsRefStrDisplay_l2
  cliHsRefStrDisplay_lowerSoundWith
)
open GeneratedLean.VDec.CliV5RtRefStrDisplayDecomp (
  cliRtRefStrDisplay_ccTable cliRtRefStrDisplay_hints cliRtRefStrDisplay_l2
  cliRtRefStrDisplay_lowerSoundWith
)

abbrev handshakeRefStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev ratchetRefStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom

abbrev runtimeFormatterPadAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom

abbrev runtimeStrDisplayAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom

/-! ## 1. Bounded `StringRecvAt` & Direct Non-Failing Callback Contracts -/

/-- Existentially-buffered `String` state with deterministic capacity `cap`, accumulated bytes `bs`,
and lower bounds `(paMin, saMin)` on remaining `m.Heap` budget. -/
@[expose] def StringRecvAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8)) (paMin saMin : Nat) : SepProp :=
  ∃ₛ (bufPtr : BitVec 64) (pa sa : Nat),
    ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
    StringBufAt m.Block hdrPtr cap bufPtr bs ∗
    m.Heap pa sa

theorem stringRecvAt_empty_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (pa sa : Nat)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ m.Heap pa sa) ⊢
    StringRecvAt m hdrPtr 0 [] pa sa := by
  unfold StringRecvAt
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
  have hemp := stringBufAt_empty_intro m.Block hdrPtr halign hbnd
  refine Entails.trans ?_ (sepConj_mono_left (m.Heap pa sa) hemp)
  sep_perm

theorem stringRecvAt_alloc_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr bufPtr : BitVec 64) (cap pa sa : Nat)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 1 ≤ cap) (hmax : cap ≤ MAX_MALLOC_REQ)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗
      m.Heap pa sa) ⊢
    StringRecvAt m hdrPtr cap [] pa sa := by
  unfold StringRecvAt
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
  have halloc := stringBufAt_alloc_intro m.Block hdrPtr bufPtr cap halign hbnd hpos hmax hbuf_nz hbuf_bnd
  refine Entails.trans ?_ (sepConj_mono_left (m.Heap pa sa) halloc)
  sep_perm

theorem stringRecvAt_weaken_budget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {paMin saMin paMin' saMin' : Nat} (hpa : paMin' ≤ paMin) (hsa : saMin' ≤ saMin) :
    StringRecvAt m hdrPtr cap bs paMin saMin ⊢
    StringRecvAt m hdrPtr cap bs paMin' saMin' := by
  unfold StringRecvAt
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hp0, hs0⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨Nat.le_trans hpa hp0, Nat.le_trans hsa hs0⟩ Entails.rfl

theorem stringRecvAt_to_rustVecU8Own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hdrPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (paMin saMin : Nat) :
    StringRecvAt m hdrPtr cap bs paMin saMin ⊢
    ∃ₛ (pa sa : Nat) (fmtBytes : List (BitVec 8)),
      ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
      RustVecU8Own m.Block hdrPtr .full fmtBytes ∗
      m.Heap pa sa := by
  unfold StringRecvAt
  refine sepExists_elim fun bufPtr => sepExists_elim fun pa => sepExists_elim fun sa => ?_
  refine pure_sepConj_elim_left fun ⟨hp, hs⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left ⟨hp, hs⟩ ?_
  exact sepConj_mono_left (m.Heap pa sa) (stringBufAt_to_rustVecU8Own m.Block hdrPtr bufPtr cap bs)

/-- `<String as core::fmt::Write>::write_str(hdrPtr @ x0, srcPtr @ x1, bs.length @ x2)`. -/
@[expose] def stringWriteStrSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 144 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    let newCap := stringWriteNewCap oldCap curBs.length bs.length
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      stringWritePhysNeed oldCap curBs.length bs.length ≤ physAvail ∧
      stringWriteSlotsNeed oldCap curBs.length bs.length ≤ slotsAvail⌝ ∗
    StringBufAt block hdrPtr oldCap bufPtr curBs ∗
    ptsTo srcPtr sdq bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    let newCap := stringWriteNewCap oldCap curBs.length bs.length
    ∃ₛ bufPtr' : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜rb'.x0 = 0#64 ∧
        physAvail - stringWritePhysNeed oldCap curBs.length bs.length ≤ pa' ∧
        slotsAvail - stringWriteSlotsNeed oldCap curBs.length bs.length ≤ sa'⌝ ∗
      StringBufAt block hdrPtr newCap bufPtr' (curBs ++ bs) ∗
      ptsTo srcPtr sdq bs ∗
      heap pa' sa'

#derive_abi_frames stringWriteStrSpec

/-- Non-failing single-shot `fmt::Write::write_str` contract (`w0 = 0#32`). -/
@[expose] def directWriteStrSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (dataPtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directWriteStrSpec

/-- Lifts `stringWriteStrSpec` into `directWriteStrSpec` on `StringRecvAt`. -/
theorem string_write_str_to_direct {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (wsFn hdrPtr : BitVec 64) (oldCap : Nat) (curBs : List (BitVec 8))
    (srcPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) (paMin saMin : Nat)
    (hnewMax : stringWriteNewCap oldCap curBs.length bs.length ≤ MAX_MALLOC_REQ)
    (hphys : stringWritePhysNeed oldCap curBs.length bs.length ≤ paMin)
    (hslots : stringWriteSlotsNeed oldCap curBs.length bs.length ≤ saMin)
    (hws : ∀ bufPtr pa sa,
      AbiCallOk onExit wsFn ctx
        (stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
          pa sa m.mallocStackNeed m.reallocStackNeed)) :
    AbiCallOk onExit wsFn ctx
      (directWriteStrSpec (144 + Nat.max m.mallocStackNeed m.reallocStackNeed)
        (StringRecvAt m hdrPtr oldCap curBs paMin saMin)
        (StringRecvAt m hdrPtr (stringWriteNewCap oldCap curBs.length bs.length) (curBs ++ bs)
          (paMin - stringWritePhysNeed oldCap curBs.length bs.length)
          (saMin - stringWriteSlotsNeed oldCap curBs.length bs.length))
        hdrPtr srcPtr sdq bs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [directWriteStrSpec, StringRecvAt]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsrc_bnd⟩ => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun bufPtr => ?_
  refine reaches_pull_exists_raw Nat (by sep_cancel; exact Entails.rfl) fun pa => ?_
  refine reaches_pull_exists_raw Nat (by sep_cancel; exact Entails.rfl) fun sa => ?_
  refine reaches_pull_pure_after_regs fun ⟨hpa, hsa⟩ => ?_
  refine exec_abi_tail_jump (rb0 := rb) (R := emp)
    (spec := stringWriteStrSpec m.Heap m.Block hdrPtr bufPtr oldCap curBs srcPtr sdq bs
      pa sa m.mallocStackNeed m.reallocStackNeed)
    ?_ ?_ hsp (Nat.le_refl _) (hws bufPtr pa sa) rfl rfl {}
  · dsimp only [stringWriteStrSpec]
    exact intro_pure_in_tail_pre
      ⟨hx0, hx1, hx2, hsrc_bnd, hnewMax, Nat.le_trans hphys hpa, Nat.le_trans hslots hsa⟩
      (by sep_perm)
  · intro rb' _
    dsimp only [stringWriteStrSpec]
    rw [sepConj_emp]
    refine sepConj_mono_right _ ?_
    refine sepExists_elim fun bufPtr' => sepExists_elim fun pa' => sepExists_elim fun sa' => ?_
    refine pure_sepConj_elim_left fun ⟨hx0', hpa', hsa'⟩ => ?_
    have hw0 : rb'.x0.truncate 32 = 0#32 := by rw [hx0']; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo srcPtr sdq bs ∗
        (StringBufAt m.Block hdrPtr (stringWriteNewCap oldCap curBs.length bs.length) bufPtr'
          (curBs ++ bs) ∗ m.Heap pa' sa')) ?_
    refine sepConj_mono_right _ ?_
    refine pure_sepConj_intro_left hw0 ?_
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

/-- Non-failing `Display::fmt` argument callback contract on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directFmtArgSpec (argStackNeed : Nat) (argRes preRecv postRecv : SepProp)
    (valPtr fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directFmtArgSpec

/-- Bridges `directFmtArgSpec` into `LinkPanicHookFmt3.fmtOneCbArgSpec` (`failed = false`). -/
theorem directFmtArg_to_oneCb {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {fn valPtr fmtPtr dataPtr vtablePtr : BitVec 64} {argStackNeed : Nat}
    {argRes preRecv postRecv : SepProp}
    (hok : AbiCallOk onExit fn ctx
      (directFmtArgSpec argStackNeed argRes preRecv postRecv valPtr fmtPtr dataPtr vtablePtr)) :
    AbiCallOk onExit fn ctx
      (fmtOneCbArgSpec argStackNeed argRes preRecv (fun failed => ⌜failed = false⌝ ∗ postRecv)
        valPtr fmtPtr dataPtr vtablePtr) := by
  refine AbiCallOk.conseq
    (spec := directFmtArgSpec argStackNeed argRes preRecv postRecv valPtr fmtPtr dataPtr vtablePtr)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ rb' => ?_) hok
  dsimp only [directFmtArgSpec, fmtOneCbArgSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine pure_sepConj_elim_left fun hw0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ false)
  exact pure_sepConj_intro_left hw0 (pure_sepConj_intro_left rfl Entails.rfl)

/-! ## 2. `Formatter::pad`, `<str>`, `<&str>`, & `<String>` `Display::fmt` (ProofLib V5) -/

private abbrev rustStdPadAtom : CodeAtom :=
  VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom

private theorem formatterBytes_split (fmtPtr dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr flags width prec) =
      (ptsTo fmtPtr .full (leBytes64 dataPtr) ∗
        ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
        ptsTo (fmtPtr + 16#64) .full (leBytes32 flags) ∗
        ptsTo (fmtPtr + 20#64) .full (leBytes16 width ++ leBytes16 prec)) := by
  dsimp only [formatterBytes]
  have h1 : (leBytes64 dataPtr).length = 8 := rfl
  have h2 : (leBytes64 vtablePtr).length = 8 := rfl
  have h3 : (leBytes32 flags).length = 4 := rfl
  have h4 : (leBytes16 width ++ leBytes16 prec).length = 4 := rfl
  rw [ptsTo_append (by simp [h1, h2, h3, h4]), h1,
      ptsTo_append (by simp [h2, h3, h4]), h2,
      ptsTo_append (by simp [h3, h4]), h3]
  have ha1 : (fmtPtr + 8#64) + 8#64 = fmtPtr + 16#64 := by bv_omega
  have ha2 : (fmtPtr + 16#64) + 4#64 = fmtPtr + 20#64 := by bv_omega
  rw [ha1, ha2]

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem matchGprList1_frame {P Q : BitVec 64 → SepProp} {F : SepProp} {rets : List Val}
    (h : ∀ r0, (P r0 ∗ F) ⊢ Q r0) :
    (matchGprList 1 rets (fun rs => match rs with | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢
      matchGprList 1 rets (fun rs => match rs with | [r0] => Q r0 | _ => ⌜False⌝) := by
  rcases rets with _ | ⟨v, _ | ⟨_, _⟩⟩
  · dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
  · cases v with
    | int w x =>
      cases w with
      | w64 => exact h x
      | _ => dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | _ => dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
  · cases v with
    | int w x =>
      cases w with
      | w64 => dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
      | _ => dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)
    | _ => dsimp only [matchGprList]; exact Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.pure_elim False.elim)

private theorem wpTerm_prog_tailCallInd_erased {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {onExit : ProcessOutcome → Prop} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hTgt : (envGet env tgtVar).as64 = tgt) (hCall : ext.callsInd tgt cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext
      blkId jump post tailPost (.tailCallInd tgtVar cc argVars) env :=
  ProofLib.V4.Tactics.wpTerm_tailCallInd_erased (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o))
    hTgt hCall hPre hPost

/-- Direct `Formatter::pad` contract on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directFormatterPadSpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := Nat.max 80 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directFormatterPadSpec

private theorem direct_formatter_pad_ruststd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (hcode_pad : ctx ⊢ CodeAtomLoaded rustStdPadAtom pl)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.atomAddr rustStdPadAtom.id) ctx
      (directFormatterPadSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr strPtr sdq bs) := by
  let wsV4 : V4CallSpec SepProp :=
    mkV4GprSpec (ccId_gpr 3 1) 3 1
      (fun xs => match xs with
        | [a0, a1, a2] =>
          ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
            strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr sdq bs ∗ preRecv
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [r0] => ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
        | _ => ⌜False⌝)
  let ext : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr rustStdPadAtom.id
      calls := fun _ _ _ => False
      callsInd := fun tgt cc sp => tgt = writeStrFn ∧ cc = ccId_gpr 3 1 ∧ sp = wsV4
      callConvs := rustStdCallConvTable }
  let stackOf : SymId → Nat := fun _ => Nat.max 80 wsStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => False.elim h
  let P := MidProg.add MidProg.empty 0 { fn := formatterPad_l2, cc := ccId_gpr 3 1, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ hInd _ _ => ?_
    have hL := formatterPad_lower_l2 (onExit := onExit) pl ctx envCtx wsStackNeed hcode_pad
      (fun sig fnPtr sp hSig hCallInd => by
        rw [hInd] at hCallInd; rcases hCallInd with ⟨rfl, _, rfl⟩
        have hSigEq : sig = AtomSep.ABI.V2.CallSig.c 3 1 wsStackNeed .sysv := Option.some.inj hSig.symm
        subst hSigEq
        exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _)
          (fun _ => by dsimp [directWriteStrSpec]; exact Entails.refl _)
          (fun _ _ => by dsimp [directWriteStrSpec]; exact Entails.refl _) hws)
    have hMono : 80 + (wsStackNeed - 80) ≤ Nat.max 80 wsStackNeed := by
      simp only [Nat.max_def]; split <;> omega
    exact arm64NoTpidrWith_mono_stackNeed hMono (arm64NoTpidr_to_with hL)
  refine abiCallOk_of_wpProgCall_gpr (sym := 0) (ccId := ccId_gpr 3 1) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = fmtPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFormatterPadSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFormatterPadSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (sepConj_mono_left _ hvt_slot) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x0 = fmtPtr ∧ x1 = strPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    (ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ preRecv)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hstr_bnd⟩ => ?_
  subst x0 x1 x2
  rw [formatterBytes_split]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_branch_true by decide
  prog_steps_block
  refine wpTerm_prog_tailCallInd_erased (tgt := writeStrFn) (spec := wsV4)
    (F := ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn) ∗
      ptsTo fmtPtr .full (leBytes64 dataPtr) ∗ ptsTo (fmtPtr + 8#64) .full (leBytes64 vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full (leBytes32 defaultFmtFlags) ∗
      ptsTo (fmtPtr + 20#64) .full (leBytes16 0#16 ++ leBytes16 0#16))
    rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [wsV4, mkV4GprSpec, matchGprList, envGetList, envGet]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hstr_bnd⟩ (Entails.refl _)))
  · intro rets
    dsimp only [wsV4, mkV4GprSpec, envGetList, envGet]
    exact matchGprList1_frame fun _ => by sep_cancel

private def padTwinRemap : PlRemap :=
  { atoms := [(rustStdPadAtom.id, .atom runtimeFormatterPadAtom.id 0)] }

theorem direct_formatter_pad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (fmtPtr dataPtr vtablePtr writeStrFn strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (_hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad") ctx
      (directFormatterPadSpec wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr strPtr sdq bs) := by
  rw [hsym_pad]
  exact abiCallOk_of_twin_entry (m := padTwinRemap) (aSrc := runtimeFormatterPadAtom)
    (aDst := rustStdPadAtom) (by rfl_kernel)
    (direct_formatter_pad_ruststd_ok (pl := padTwinRemap.apply pl) wsStackNeed preRecv postRecv
      fmtPtr dataPtr vtablePtr writeStrFn strPtr sdq bs
      (ctx_codeAtomLoaded_of_checkTwin hcode_pad (by rfl_kernel)) hvt_slot hws)

/-- Direct `<str as Display>::fmt` contract (`displayStrSym`) on `defaultFmtFlags`, `0#16`, `0#16`. -/
@[expose] def directStrDisplaySpec (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := Nat.max 80 wsStackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ preRecv
  post := fun _ rb' =>
    ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ptsTo strPtr sdq bs ∗ ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ postRecv

#derive_abi_frames directStrDisplaySpec

theorem direct_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (strPtr : BitVec 64) (sdq : Dfrac) (bs : List (BitVec 8))
    (fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.symAddr displayStrSym) ctx
      (directStrDisplaySpec wsStackNeed preRecv postRecv strPtr sdq bs fmtPtr dataPtr vtablePtr) := by
  have hpad := direct_formatter_pad_ok wsStackNeed preRecv postRecv fmtPtr dataPtr vtablePtr
    writeStrFn strPtr sdq bs hsym_pad hcode_pad hvt_align hvt_slot hws
  have hVen : ctx ⊢ AtomVeneersLoaded runtimeStrDisplayAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad"
    | _ => pl.atomAddr runtimeStrDisplayAtom.id
  let stackOf : SymId → Nat := fun _ => Nat.max 80 wsStackNeed
  let padPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [a0, a1, a2] =>
      ⌜a0 = fmtPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ preRecv
    | _ => ⌜False⌝
  let padPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
    | _ => ⌜False⌝
  let padV4 : V4CallSpec SepProp := mkV4GprSpec 1 3 1 padPre padPost
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr phStrDisplay_ccTable).withCall 0 1 padV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_empty symAddr phStrDisplay_ccTable stackOf)
      (hCc := rfl) (hStack := Nat.le_refl _)
      (hPre := fun _ => by dsimp [directFormatterPadSpec, padPre]; exact Entails.refl _)
      (hPost := fun _ _ => by dsimp [directFormatterPadSpec, padPost]; exact Entails.refl _)
      (hOk := hpad)
  let P := MidProg.add MidProg.empty 1 { fn := phStrDisplay_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hL := phStrDisplay_lowerSoundWith onExit pl ctx envCtx (Nat.max 80 wsStackNeed)
      (fun _ => Nat.max 80 wsStackNeed) hcode_str hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [phStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
    exact arm64NoTpidrWith_mono_stackNeed
      (by change 0 + Nat.max 80 wsStackNeed ≤ Nat.max 80 wsStackNeed; omega)
      (arm64NoTpidr_to_with hL.forget)
  rw [hsym_str]
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = strPtr ∧ a1 = BitVec.ofNat 64 bs.length ∧ a2 = fmtPtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ptsTo strPtr sdq bs ∗ preRecv
      | _ => ⌜False⌝)
    padPost
    (fun _ => by dsimp [directStrDisplaySpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directStrDisplaySpec, padPost]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hfmt_al, hfmt_bnd, hstr_bnd⟩ => ?_
  subst x0 x1 x2
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList, padPost]
  sep_cancel

theorem direct_handshake_ref_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (_href_align : refPtr.toNat % 8 = 0) (_href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded handshakeRefStrDisplayAtom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.atomAddr handshakeRefStrDisplayAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv strPtr sdq bs
    fmtPtr dataPtr vtablePtr writeStrFn hno_ven hsym_pad hsym_str hcode_pad hcode_str
    hvt_align hvt_slot hws
  have hVen : ctx ⊢ AtomVeneersLoaded handshakeRefStrDisplayAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr displayStrSym
    | _ => pl.atomAddr handshakeRefStrDisplayAtom.id
  let stackOf : SymId → Nat := fun _ => Nat.max 80 wsStackNeed
  let sdPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [a0, a1, a2] =>
      ⌜a0 = strPtr ∧ a1 = BitVec.ofNat 64 bs.length ∧ a2 = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ preRecv
    | _ => ⌜False⌝
  let sdPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
    | _ => ⌜False⌝
  let sdV4 : V4CallSpec SepProp := mkV4GprSpec 1 3 1 sdPre sdPost
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr cliHsRefStrDisplay_ccTable).withCall 0 1 sdV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_empty symAddr cliHsRefStrDisplay_ccTable stackOf)
      (hCc := rfl) (hStack := Nat.le_refl _)
      (hPre := fun _ => by dsimp [directStrDisplaySpec, sdPre]; exact Entails.refl _)
      (hPost := fun _ _ => by dsimp [directStrDisplaySpec, sdPost]; exact Entails.refl _)
      (hOk := hstr_disp)
  let P := MidProg.add MidProg.empty 1 { fn := cliHsRefStrDisplay_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hL := cliHsRefStrDisplay_lowerSoundWith onExit pl ctx envCtx (Nat.max 80 wsStackNeed)
      (fun _ => Nat.max 80 wsStackNeed) hcode_ref hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [cliHsRefStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
    exact arm64NoTpidrWith_mono_stackNeed
      (by change 0 + Nat.max 80 wsStackNeed ≤ Nat.max 80 wsStackNeed; omega)
      (arm64NoTpidr_to_with hL.forget)
  have hRefSplit : ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsTo refPtr rdq (leBytes64 strPtr) ∗
        ptsTo (refPtr + 8#64) rdq (leBytes64 (BitVec.ofNat 64 bs.length))) := by
    have hl : (leBytes64 strPtr).length = 8 := rfl
    rw [ptsTo_append (by simp [hl]), hl]
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  rw [hRefSplit]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_cancel

theorem direct_ratchet_ref_str_display_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (rdq sdq : Dfrac) (bs : List (BitVec 8))
    (_href_align : refPtr.toNat % 8 = 0) (_href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded ratchetRefStrDisplayAtom pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr sdq bs)) :
    AbiCallOk onExit (pl.atomAddr ratchetRefStrDisplayAtom.id) ctx
      (directFmtArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs)
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv strPtr sdq bs
    fmtPtr dataPtr vtablePtr writeStrFn hno_ven hsym_pad hsym_str hcode_pad hcode_str
    hvt_align hvt_slot hws
  have hVen : ctx ⊢ AtomVeneersLoaded ratchetRefStrDisplayAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr displayStrSym
    | _ => pl.atomAddr ratchetRefStrDisplayAtom.id
  let stackOf : SymId → Nat := fun _ => Nat.max 80 wsStackNeed
  let sdPre : List (BitVec 64) → SepProp := fun xs => match xs with
    | [a0, a1, a2] =>
      ⌜a0 = strPtr ∧ a1 = BitVec.ofNat 64 bs.length ∧ a2 = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ preRecv
    | _ => ⌜False⌝
  let sdPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ rs => match rs with
    | [r0] =>
      ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ptsTo strPtr sdq bs ∗ ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
    | _ => ⌜False⌝
  let sdV4 : V4CallSpec SepProp := mkV4GprSpec 1 3 1 sdPre sdPost
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr cliRtRefStrDisplay_ccTable).withCall 0 1 sdV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_empty symAddr cliRtRefStrDisplay_ccTable stackOf)
      (hCc := rfl) (hStack := Nat.le_refl _)
      (hPre := fun _ => by dsimp [directStrDisplaySpec, sdPre]; exact Entails.refl _)
      (hPost := fun _ _ => by dsimp [directStrDisplaySpec, sdPost]; exact Entails.refl _)
      (hOk := hstr_disp)
  let P := MidProg.add MidProg.empty 1 { fn := cliRtRefStrDisplay_l2, cc := 0, abPred := fun _ => True }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hCalls => ?_
    have hL := cliRtRefStrDisplay_lowerSoundWith onExit pl ctx envCtx (Nat.max 80 wsStackNeed)
      (fun _ => Nat.max 80 wsStackNeed) hcode_ref hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        simp only [cliRtRefStrDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; rw [resolveTarget_sym_zero]
        exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLk hSig hCall⟩)
    exact arm64NoTpidrWith_mono_stackNeed
      (by change 0 + Nat.max 80 wsStackNeed ≤ Nat.max 80 wsStackNeed; omega)
      (arm64NoTpidr_to_with hL.forget)
  have hRefSplit : ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsTo refPtr rdq (leBytes64 strPtr) ∗
        ptsTo (refPtr + 8#64) rdq (leBytes64 (BitVec.ofNat 64 bs.length))) := by
    have hl : (leBytes64 strPtr).length = 8 := rfl
    rw [ptsTo_append (by simp [hl]), hl]
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [a0, a1] =>
        ⌜a0 = refPtr ∧ a1 = fmtPtr⌝ ∗
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        (ptsTo refPtr rdq (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          ptsTo strPtr sdq bs) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗
        ⌜r0.truncate 32 = 0#32⌝ ∗ postRecv
      | _ => ⌜False⌝)
    (fun _ => by dsimp [directFmtArgSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp [directFmtArgSpec]; exact Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  dsimp only
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
  subst x0 x1
  rw [hRefSplit]
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  prog_ext_call! => r0
  dsimp only [matchGprList]
  sep_cancel

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
