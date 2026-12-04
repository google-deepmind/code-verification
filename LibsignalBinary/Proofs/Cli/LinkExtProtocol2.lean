/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.PanicHookSpec
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ErrorFmt
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.LinkPanicHookBase
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3d
import GeneratedLean.SpqrAtoms

/-!
# `alloc::fmt::format::format_inner` Proofs (`Cli.LinkExtProtocol2`)

Combines `LinkExtProtocol2a`, `LinkExtProtocol2b1`, `LinkExtProtocol3b`, and
`LinkExtProtocol3d` to discharge `alloc_format_inner_str_ok` (`str1_1_off89Atom`) and
bounded `alloc_format_inner_err_ok` (`str1_1_off3d5Atom`, `str1_1_off2faAtom`, `str1_1_off567Atom`
under `(match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)`)
from `CliRuntimeFmtCtx` + placement equalities for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CodeAtomLoaded Dfrac Entails GName RODataAtomLoaded Reaches
  SepPersistent SepProp pers_dup ptsTo pure_elim pure_intro
  pure_sepConj_intro_left sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_mono
)
open Carbon.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap_le_of_bounds)
open CryptoVerification.LibsignalSpqrV1 (Error)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cliAll libsignalCliStaticLoaded_to_core
  libsignalCliStaticLoaded_to_panicHook libsignalCliStaticLoaded_to_spqrFull
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrErrorOwn spqrErrorFmtSym)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx fmtTemplate1Bytes litInvalidParams
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHandshakeCodeCtx CliHandshakeDataCtx CliHandshakeDataCtxPart4
  CliHrmLoadedCtx CliRatchetCodeCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (allocFormatInnerSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  allocFmtFormatInnerErrSpec allocFmtFormatInnerStrSpec
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_spqrSend)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2Raw cliMkMallocngGib2)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement mainCtx_to_mCtx mainCtx_to_static
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  cliStartupPlacement_of_full panicHookExtraPlacement_of_full staticLoaded_to_panicHookExtra
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1 (allocCliStringVtableAtom)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  StringDoubleOwn allocCliStringVtable_props bfmtArgSpec
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (
  fmtStepArgSpec fmtStepWsSpec fmt_write_tpl1_custom_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (
  reaches_pure_4th runtimeStringWriteStrAtom
  stringWriteNewCap stringWritePhysNeed stringWriteSlotsNeed
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a (runtime_string_write_str_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  StringRecvAt directFmtArgSpec direct_handshake_ref_str_display_ok
  direct_ratchet_ref_str_display_ok handshakeRefStrDisplayAtom ratchetRefStrDisplayAtom
  runtimeFormatterPadAtom runtimeStrDisplayAtom stringRecvAt_weaken_budget
  string_write_str_to_direct
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3b (
  bfmt_spqr_error_non_param_ok direct_spqr_error_invalid_params_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3d (
  doubleOwn_to_stringRecvAt formatInnerTpl1Spec format_inner_tpl1_ok
  mallocPhysCost_le_2120500 mallocSlotsCost_le_32 mkRuntimeDoubleVtable nat_max_eq
  reallocPhysCost_le_2120500 reallocSlotsCost_le_36 stringRecvAt_to_doubleOwn
)
open LibsignalBinary.Generated.Cli (
  str1_1_off2faAtom str1_1_off3d5Atom str1_1_off567Atom str1_1_off89Atom
)
open LibsignalBinary.Generated.Spqr (str1_1_offba0Atom)

private abbrev lit89 : List (BitVec 8) := (str1_1_off89Atom.bytes.drop 1).take 19
private abbrev lit2fa : List (BitVec 8) := (str1_1_off2faAtom.bytes.drop 1).take 28
private abbrev lit3d5 : List (BitVec 8) := (str1_1_off3d5Atom.bytes.drop 1).take 56
private abbrev lit567 : List (BitVec 8) := (str1_1_off567Atom.bytes.drop 1).take 33

/-- Discharges `CliExtProtocol.alloc_format_inner_str_ok` (`str1_1_off89Atom`, `strBs.length ≤ 64`)
from `CliRuntimeFmtCtx` + placement equalities (`0` `sorry`). -/
theorem cli_alloc_format_inner_str_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (piecesPtr argsPtr valPtr strPtr fmtFnPtr sretPtr : BitVec 64)
    (dqVal dqStr : Dfrac) (strBs : List (BitVec 8))
    (pa sa : Nat) (hpcs : piecesPtr = pl.atomAddr str1_1_off89Atom.id) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hpl) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerStrSpec pl m.Heap m.Block piecesPtr argsPtr valPtr strPtr fmtFnPtr
        sretPtr dqVal dqStr strBs pa sa
        cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack) := by
  subst hpcs
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m) (sp0 := sp0) (i := i)
    (entryAddr := entryAddr) (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcore := libsignalCliStaticLoaded_to_core hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hcore (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hfmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx pl :=
    Entails.trans (by dsimp only [mainCtx]; unfold CliMainStartupCtx; sep_cancel : mainCtx ⊢ LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      (Entails.trans (sepConj_elim_left _ _) hfmt_load)
  have hph_ctx : mainCtx ⊢ PanicHookLoadedCtx pl :=
    libsignalCliStaticLoaded_to_panicHook hstatic
  have hex_ctx : mainCtx ⊢ PanicHookExtraCtx pl :=
    staticLoaded_to_panicHookExtra hstatic
  have hhrm : mainCtx ⊢ CliHrmLoadedCtx pl :=
    cliAllLoadedCtx_to_hrm (libsignalCliStaticLoaded_to_cliAll hstatic)
  have hro89 : mainCtx ⊢ RODataAtomLoaded str1_1_off89Atom pl :=
    Entails.trans hhrm (by unfold CliHrmLoadedCtx CliHandshakeDataCtx CliHandshakeDataCtxPart4; sep_cancel)
  have hcode_hs : mainCtx ⊢ CodeAtomLoaded handshakeRefStrDisplayAtom pl :=
    Entails.trans hhrm (by unfold CliHrmLoadedCtx CliHandshakeCodeCtx; sep_cancel)
  have hcode_rt : mainCtx ⊢ CodeAtomLoaded ratchetRefStrDisplayAtom pl :=
    Entails.trans hhrm (by unfold CliHrmLoadedCtx CliRatchetCodeCtx; sep_cancel)
  have hcode_pad : mainCtx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcode_str : mainCtx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have hvt_props := Entails.trans
    (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel))
    allocCliStringVtable_props
  have hvt_slot : mainCtx ⊢ ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
      (leBytes64 (pl.atomAddr runtimeStringWriteStrAtom.id)) :=
    Entails.trans hvt_props (sepConj_elim_right _ _)
  have h64 : 64 ≤ m.reallocStackNeed := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; decide
  have hms : m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; decide
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFmtFormatInnerStrSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, ha_al, ha_bd, hv_al, hv_bd, _, hs_bd, hs64,
    hsr_al, hsr_bd, hfn_or, hpa, hsa⟩ => ?_
  have hvt_al_p : mainCtx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0⌝ :=
    Entails.trans hvt_props (Entails.trans (sepConj_elim_left _ _)
      (pure_elim fun ⟨hal, hb⟩ => pure_intro (by bv_omega)))
  have hdup_al : mainCtx ⊢ ⌜(pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0⌝ ∗ mainCtx :=
    Entails.trans (Entails.of_eq (pers_dup mainCtx)) (sepConj_mono_left _ hvt_al_p)
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup_al) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun hvt_al24 => ?_)
  have hplEx := panicHookExtraPlacement_of_full hpl
  have hfi := format_inner_tpl1_ok m (Nat.max 80 (144 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    (ptsTo valPtr dqVal (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 strBs.length)) ∗
      ptsTo strPtr dqStr strBs)
    str1_1_off89Atom lit89 argsPtr valPtr fmtFnPtr sretPtr pa sa
    cliProtocolOps.callPhys cliProtocolOps.callSlots cliProtocolOps.callStack
    (by decide) (by decide) rfl rfl (by decide) hro89 hrt hplFmt hrt_ctx hm_ctx hfmt_ctx
    (by rw [hms.1]; dsimp [cliProtocolOps]; decide)
    (by rw [hms.1, hms.2]; dsimp [cliProtocolOps]; decide)
    (by change mallocPhysCost 38 ≤ 5500000; exact Nat.le_trans (mallocPhysCost_le_2120500 (by decide)) (by decide))
    (by exact Nat.le_trans (mallocSlotsCost_le_32 _) (by dsimp [cliProtocolOps]; decide))
    (fun dataPtr _ _ => by
      let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
      let pa1 := pa - mallocPhysCost 38
      let sa1 := sa - mallocSlotsCost 38
      have hlit89_len : lit89.length = 19 := by decide
      have hws1 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (fmtStepWsSpec wsSn (StringRecvAt m dataPtr 38 [] pa1 sa1)
            (StringRecvAt m dataPtr 38 lit89 pa1 sa1)
            dataPtr (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89) := by
        have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
          dataPtr 38 [] (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89 pa1 sa1
          (by rw [List.length_nil, hlit89_len]; dsimp [stringWriteNewCap, MAX_MALLOC_REQ]; decide)
          (by rw [List.length_nil, hlit89_len]; change 0 ≤ pa1; omega)
          (by rw [List.length_nil, hlit89_len]; change 0 ≤ sa1; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp 38 []
            (pl.atomAddr str1_1_off89Atom.id + 1#64) .discarded lit89 p0 s0
            hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        rw [List.length_nil, hlit89_len, List.nil_append] at h
        have hc : stringWriteNewCap 38 0 19 = 38 := by decide
        have hp : stringWritePhysNeed 38 0 19 = 0 := by decide
        have hs : stringWriteSlotsNeed 38 0 19 = 0 := by decide
        rw [hc, hp, hs, Nat.sub_zero, Nat.sub_zero] at h
        exact h
      have hgrow_le : stringWriteNewCap 38 19 strBs.length ≤ 102 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWriteNewCap, hf, ↓reduceIte]; decide
        · simp only [stringWriteNewCap, hf, ↓reduceIte]
          exact rawVecGrowCap_le_of_bounds (by omega) (by decide) (by decide)
      have hphys2 : stringWritePhysNeed 38 19 strBs.length ≤ 2120500 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWritePhysNeed, hf, ↓reduceIte]; decide
        · have hg : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 38 (19 + strBs.length) ≤ 102 := by
            simpa only [stringWriteNewCap, hf, ↓reduceIte] using hgrow_le
          have hnz : (38 : Nat) ≠ 0 := by decide
          simp only [stringWritePhysNeed, hf, hnz, ↓reduceIte]
          exact reallocPhysCost_le_2120500 (Nat.le_trans hg (by decide))
      have hslots2 : stringWriteSlotsNeed 38 19 strBs.length ≤ 36 := by
        by_cases hf : strBs.length ≤ 38 - 19
        · simp only [stringWriteSlotsNeed, hf, ↓reduceIte]; decide
        · have hnz : (38 : Nat) ≠ 0 := by decide
          simp only [stringWriteSlotsNeed, hf, hnz, ↓reduceIte]
          exact reallocSlotsCost_le_36 _
      have h38_p : mallocPhysCost 38 ≤ 2120500 := mallocPhysCost_le_2120500 (by decide)
      have h38_s : mallocSlotsCost 38 ≤ 32 := mallocSlotsCost_le_32 38
      have hws2 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (LinkExtProtocol2b1.directWriteStrSpec wsSn
            (StringRecvAt m dataPtr 38 lit89 pa1 sa1)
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
        refine Entails.trans
          (stringRecvAt_weaken_budget m dataPtr _ _
            (paMin' := pa - cliProtocolOps.callPhys) (saMin' := sa - cliProtocolOps.callSlots) ?_ ?_) ?_
        · dsimp only [pa1]; dsimp [cliProtocolOps] at hpa ⊢; omega
        · dsimp only [sa1]; dsimp [cliProtocolOps] at hsa ⊢; omega
        · exact Entails.trans
            (sepExists_intro (fun bsF => StringRecvAt m dataPtr (stringWriteNewCap 38 19 strBs.length) bsF
              (pa - cliProtocolOps.callPhys) (sa - cliProtocolOps.callSlots)) (lit89 ++ strBs))
            (sepExists_intro (fun capF => ∃ₛ bsF, StringRecvAt m dataPtr capF bsF
              (pa - cliProtocolOps.callPhys) (sa - cliProtocolOps.callSlots)) (stringWriteNewCap 38 19 strBs.length))
      rw [hlit89_len]
      refine fmt_write_tpl1_custom_ok wsSn (Nat.max 80 wsSn) _
        (StringRecvAt m dataPtr 38 [] pa1 sa1) (StringRecvAt m dataPtr 38 lit89 pa1 sa1) finRecv
        str1_1_off89Atom lit89
        dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
        argsPtr valPtr fmtFnPtr .full rfl rfl (by decide) hvt_al24 hvt_slot hro89
        hpl.panicHook hph_ctx hws1 (fun fmtPtr hfAl hfBd => ?_)
      rcases hfn_or with rfl | rfl
      · exact AbiCallOk.conseq (spec := directFmtArgSpec (Nat.max 80 wsSn) _
          (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
          valPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
          (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
          (direct_handshake_ref_str_display_ok wsSn (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
            valPtr strPtr fmtPtr dataPtr
            (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
            dqVal dqStr strBs hv_al hv_bd hfAl hfBd hs_bd hplFmt.no_veneers
            hpl.extra.sym_fmt_pad hpl.extra.sym_str_display hcode_hs hcode_pad hcode_str
            hvt_al24 hvt_slot hws2)
      · exact AbiCallOk.conseq (spec := directFmtArgSpec (Nat.max 80 wsSn) _
          (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
          valPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
          (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
          (direct_ratchet_ref_str_display_ok wsSn (StringRecvAt m dataPtr 38 lit89 pa1 sa1) midRecv
            valPtr strPtr fmtPtr dataPtr
            (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
            dqVal dqStr strBs hv_al hv_bd hfAl hfBd hs_bd hplFmt.no_veneers
            hpl.extra.sym_fmt_pad hpl.extra.sym_str_display hcode_rt hcode_pad hcode_str
            hvt_al24 hvt_slot hws2))
  refine Reaches.conseq ?_ (fun _ => ?_) (hfi rb cliProtocolOps.callStack hsp (Nat.le_refl _))
  · dsimp only [formatInnerTpl1Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ (by sep_perm)
  · dsimp only [formatInnerTpl1Spec]
    refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ => by sep_perm

private theorem format_inner_spqr_err_atom_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (tplAtom : ObjDataAtom) (lit0 : List (BitVec 8))
    (h28 : 28 ≤ lit0.length) (h56 : lit0.length ≤ 56)
    (hrel : tplAtom.relocs = []) (hsz : tplAtom.bytes.length = tplAtom.size)
    (htpl : tplAtom.bytes = fmtTemplate1Bytes lit0)
    (hro : CliAllLoadedCtx pl ⊢ RODataAtomLoaded tplAtom pl)
    (argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (herr_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hpn : 4250000 ≤ physNeed) (hsln : 68 ≤ slotsNeed) (hsn : 6000 ≤ stackNeed) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hpl) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block (pl.atomAddr tplAtom.id) argsPtr errPtr sretPtr
        dqErr err pa sa physNeed slotsNeed stackNeed) := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m) (sp0 := sp0) (i := i)
    (entryAddr := entryAddr) (tp := tp) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hload
  have hcore := libsignalCliStaticLoaded_to_core hstatic
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans hcore (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx
  have hfmt_ctx : mainCtx ⊢ CliRuntimeFmtCtx pl :=
    Entails.trans (by dsimp only [mainCtx]; unfold CliMainStartupCtx; sep_cancel : mainCtx ⊢ LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      (Entails.trans (sepConj_elim_left _ _) hfmt_load)
  have hph_ctx : mainCtx ⊢ PanicHookLoadedCtx pl :=
    libsignalCliStaticLoaded_to_panicHook hstatic
  have hex_ctx : mainCtx ⊢ PanicHookExtraCtx pl :=
    staticLoaded_to_panicHookExtra hstatic
  have hspqr_ctx : mainCtx ⊢ SpqrErrorFmtCodeCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_spqrFull hstatic)
      (by unfold SpqrFullLoadedCtx; sep_cancel)
  have hro_tpl : mainCtx ⊢ RODataAtomLoaded tplAtom pl :=
    Entails.trans (libsignalCliStaticLoaded_to_cliAll hstatic) hro
  have hcode_pad : mainCtx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have hcode_str : mainCtx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl :=
    Entails.trans hex_ctx (by unfold PanicHookExtraCtx; sep_cancel)
  have hvt_props := Entails.trans
    (Entails.trans hfmt_ctx (by unfold CliRuntimeFmtCtx; sep_cancel))
    allocCliStringVtable_props
  have hvt_slot : mainCtx ⊢ ptsTo (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64) .discarded
      (leBytes64 (pl.atomAddr runtimeStringWriteStrAtom.id)) :=
    Entails.trans hvt_props (sepConj_elim_right _ _)
  have h64 : 64 ≤ m.reallocStackNeed := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; decide
  have hms : m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2]; decide
  have hplEx := panicHookExtraPlacement_of_full hpl
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFmtFormatInnerErrSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ => ?_
  have hvt_al_p : mainCtx ⊢
      ⌜(pl.atomAddr allocCliStringVtableAtom.id).toNat % 8 = 0 ∧
        (pl.atomAddr allocCliStringVtableAtom.id).toNat + 0x20 ≤ 2 ^ 64⌝ ∗ mainCtx :=
    Entails.trans (Entails.of_eq (pers_dup mainCtx))
      (sepConj_mono_left _ (Entails.trans hvt_props (sepConj_elim_left _ _)))
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hvt_al_p) (Entails.of_eq (sepConj_assoc _ _ _)))
    (Reaches.pure_left fun ⟨hvt_al, hvt_bnd⟩ => ?_)
  have hvt_al24 : (pl.atomAddr allocCliStringVtableAtom.id + 0x18#64).toNat % 8 = 0 := by bv_omega
  let wsSn := 144 + Nat.max m.mallocStackNeed m.reallocStackNeed
  let cap0 := 2 * lit0.length
  let pa1 := pa - mallocPhysCost cap0
  let sa1 := sa - mallocSlotsCost cap0
  have hinit_p : mallocPhysCost cap0 ≤ 2120500 :=
    mallocPhysCost_le_2120500 (by dsimp [cap0]; omega)
  have hinit_s : mallocSlotsCost cap0 ≤ 32 := mallocSlotsCost_le_32 cap0
  have hfi := format_inner_tpl1_ok m (448 + wsSn) (SpqrErrorOwn errPtr dqErr err)
    tplAtom lit0 argsPtr errPtr (pl.symAddr spqrErrorFmtSym) sretPtr pa sa
    physNeed slotsNeed stackNeed (by omega) (by omega) hrel hsz htpl hro_tpl
    hrt hplFmt hrt_ctx hm_ctx hfmt_ctx
    (by rw [hms.1]; omega)
    (by dsimp [wsSn]; rw [hms.1, hms.2]; simp only [nat_max_eq]; omega)
    (by dsimp [cap0] at hinit_p; omega)
    (by dsimp [cap0] at hinit_s; omega)
    (fun dataPtr _ _ => by
      have hfit0 : lit0.length ≤ cap0 := by dsimp [cap0]; omega
      have hc0 : stringWriteNewCap cap0 0 lit0.length = cap0 := by simp [stringWriteNewCap, hfit0]
      have hp0 : stringWritePhysNeed cap0 0 lit0.length = 0 := by simp [stringWritePhysNeed, hfit0]
      have hs0 : stringWriteSlotsNeed cap0 0 lit0.length = 0 := by simp [stringWriteSlotsNeed, hfit0]
      have hws0 : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
          (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1)
            (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
            dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0) := by
        have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
          dataPtr cap0 [] (pl.atomAddr tplAtom.id + 1#64) .discarded lit0 pa1 sa1
          (by rw [List.length_nil, hc0]; dsimp [cap0, MAX_MALLOC_REQ]; omega)
          (by rw [List.length_nil, hp0]; omega)
          (by rw [List.length_nil, hs0]; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 []
            (pl.atomAddr tplAtom.id + 1#64) .discarded lit0 p0 s0
            hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
        rw [List.length_nil, List.nil_append, hc0, hp0, hs0, Nat.sub_zero, Nat.sub_zero] at h
        exact h
      let finRecv := ∃ₛ (capF : Nat) (bsF : List (BitVec 8)),
        StringRecvAt m dataPtr capF bsF (pa - physNeed) (sa - slotsNeed)
      by_cases hip : ∃ msg, err = .invalidParams msg
      · rcases hip with ⟨msg, rfl⟩
        let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        have hmsg_le : msgBytes.length ≤ 1048576 := by
          dsimp [msgBytes]; rw [List.length_map]; exact herr_bnd
        have hlen_ip : litInvalidParams.length = 16 := rfl
        have hfit_ip : 16 ≤ cap0 - lit0.length := by dsimp [cap0]; omega
        have hc_ip : stringWriteNewCap cap0 lit0.length litInvalidParams.length = cap0 := by
          rw [hlen_ip]; simp only [stringWriteNewCap, hfit_ip, ↓reduceIte]
        have hp_ip : stringWritePhysNeed cap0 lit0.length litInvalidParams.length = 0 := by
          rw [hlen_ip]; simp only [stringWritePhysNeed, hfit_ip, ↓reduceIte]
        have hs_ip : stringWriteSlotsNeed cap0 lit0.length litInvalidParams.length = 0 := by
          rw [hlen_ip]; simp only [stringWriteSlotsNeed, hfit_ip, ↓reduceIte]
        have hws_ip : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
            (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
              (StringRecvAt m dataPtr cap0 (lit0 ++ litInvalidParams) pa1 sa1)
              dataPtr (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams) := by
          have h := string_write_str_to_direct m (pl.atomAddr runtimeStringWriteStrAtom.id)
            dataPtr cap0 lit0 (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded
            litInvalidParams pa1 sa1
            (by rw [hc_ip]; dsimp [cap0, MAX_MALLOC_REQ]; omega)
            (by rw [hp_ip]; omega)
            (by rw [hs_ip]; omega)
            (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 lit0
              (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams p0 s0
              hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64)
          rw [hc_ip, hp_ip, hs_ip, Nat.sub_zero, Nat.sub_zero] at h
          exact h
        have hlen_mid : (lit0 ++ litInvalidParams).length = lit0.length + 16 := by
          rw [List.length_append]; rfl
        have hcap_nz : cap0 ≠ 0 := by dsimp [cap0]; omega
        have hgrow_msg : stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤
            2100000 := by
          rw [hlen_mid]
          by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWriteNewCap, hf, ↓reduceIte]; dsimp [cap0]; omega
          · simp only [stringWriteNewCap, hf, ↓reduceIte]
            exact rawVecGrowCap_le_of_bounds (by omega) (by omega) (by decide)
        have hphys_msg : stringWritePhysNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤
            2120500 := by
          rw [hlen_mid]
          by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWritePhysNeed, hf, ↓reduceIte]; decide
          · have hg : VerifiedLibraries.RustStd.Pure.rawVecGrowCap cap0 ((lit0.length + 16) + msgBytes.length) ≤ 2100000 := by
              rw [hlen_mid] at hgrow_msg; simpa only [stringWriteNewCap, hf, ↓reduceIte] using hgrow_msg
            simp only [stringWritePhysNeed, hf, hcap_nz, ↓reduceIte]
            exact reallocPhysCost_le_2120500 hg
        have hslots_msg : stringWriteSlotsNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length ≤
            36 := by
          rw [hlen_mid]
          by_cases hf : msgBytes.length ≤ cap0 - (lit0.length + 16)
          · simp only [stringWriteSlotsNeed, hf, ↓reduceIte]; decide
          · simp only [stringWriteSlotsNeed, hf, hcap_nz, ↓reduceIte]
            exact reallocSlotsCost_le_36 _
        have hws_msg := fun sPtr => string_write_str_to_direct m
          (pl.atomAddr runtimeStringWriteStrAtom.id) dataPtr cap0 (lit0 ++ litInvalidParams)
          sPtr .discarded msgBytes pa1 sa1
          (Nat.le_trans hgrow_msg (by dsimp [MAX_MALLOC_REQ]; decide))
          (by dsimp only [pa1]; omega)
          (by dsimp only [sa1]; omega)
          (fun bp p0 s0 => runtime_string_write_str_ok m dataPtr bp cap0 (lit0 ++ litInvalidParams)
            sPtr .discarded msgBytes p0 s0 hrt hplFmt.no_veneers hpl.runtime.sym_memcpy
            hrt_ctx hm_ctx hfmt_ctx h64)
        let midMsg := StringRecvAt m dataPtr
          (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
          ((lit0 ++ litInvalidParams) ++ msgBytes)
          (pa1 - stringWritePhysNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
          (sa1 - stringWriteSlotsNeed cap0 (lit0 ++ litInvalidParams).length msgBytes.length)
        have hwk : midMsg ⊢ finRecv := by
          refine Entails.trans (stringRecvAt_weaken_budget m dataPtr _ _
            (paMin' := pa - physNeed) (saMin' := sa - slotsNeed)
            (by dsimp only [pa1]; omega)
            (by dsimp only [sa1]; omega)) ?_
          exact Entails.trans
            (sepExists_intro (fun bsF => StringRecvAt m dataPtr
              (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length) bsF
              (pa - physNeed) (sa - slotsNeed)) ((lit0 ++ litInvalidParams) ++ msgBytes))
            (sepExists_intro (fun capF => ∃ₛ bsF, StringRecvAt m dataPtr capF bsF
              (pa - physNeed) (sa - slotsNeed))
              (stringWriteNewCap cap0 (lit0 ++ litInvalidParams).length msgBytes.length))
        exact fmt_write_tpl1_custom_ok wsSn (448 + wsSn)
          (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
          (StringRecvAt m dataPtr cap0 [] pa1 sa1) (StringRecvAt m dataPtr cap0 lit0 pa1 sa1) finRecv
          tplAtom lit0
          dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
          argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full hrel hsz htpl hvt_al24 hvt_slot hro_tpl
          hpl.panicHook hph_ctx hws0
          (fun fmtPtr _ _ => AbiCallOk.conseq
            (spec := fmtStepArgSpec (272 + wsSn) (SpqrErrorOwn errPtr dqErr (.invalidParams msg))
              (StringRecvAt m dataPtr cap0 lit0 pa1 sa1) midMsg
              errPtr fmtPtr dataPtr (pl.atomAddr allocCliStringVtableAtom.id))
            (by dsimp only [fmtStepArgSpec]; omega) (fun _ => Entails.rfl)
            (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hwk)))
            (direct_spqr_error_invalid_params_ok wsSn
              (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
              (StringRecvAt m dataPtr cap0 (lit0 ++ litInvalidParams) pa1 sa1) midMsg
              errPtr fmtPtr dataPtr
              (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
              dqErr msg hpl.spqrFull.errorFmt hpl.panicHook hplFmt.no_veneers
              hpl.extra.sym_fmt_pad hpl.extra.sym_str_display hspqr_ctx hph_ctx hcode_pad hcode_str
              hvt_al24 hvt_slot hws_ip hws_msg))
      · let vt := mkRuntimeDoubleVtable m dataPtr (pa - physNeed) (sa - slotsNeed)
          hrt hplFmt.no_veneers hpl.runtime.sym_memcpy hrt_ctx hm_ctx hfmt_ctx h64 hvt_al hvt_bnd
        have hdbl_in : StringRecvAt m dataPtr cap0 lit0 pa1 sa1 ⊢
            StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71 :=
          stringRecvAt_to_doubleOwn m dataPtr cap0 lit0 pa1 sa1 (pa - physNeed) (sa - slotsNeed) 71
            (by dsimp [cap0]; omega) (by dsimp [cap0, MAX_MALLOC_REQ]; omega)
            (by dsimp [cap0]; omega)
            (by have := reallocPhysCost_le_2120500 (req := 2 * cap0) (by dsimp [cap0]; omega)
                dsimp only [pa1]; omega)
            (by have := reallocSlotsCost_le_36 (2 * cap0); dsimp only [sa1]; omega)
        have hws0_dbl : AbiCallOk onExit (pl.atomAddr runtimeStringWriteStrAtom.id) mainCtx
            (fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1)
              (StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71)
              dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0) :=
          AbiCallOk.conseq
            (spec := fmtStepWsSpec wsSn (StringRecvAt m dataPtr cap0 [] pa1 sa1)
              (StringRecvAt m dataPtr cap0 lit0 pa1 sa1)
              dataPtr (pl.atomAddr tplAtom.id + 1#64) .discarded lit0)
            (Nat.le_refl _) (fun _ => Entails.rfl)
            (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _ hdbl_in)) hws0
        have hdbl_out := doubleOwn_to_stringRecvAt m dataPtr (pa - physNeed) (sa - slotsNeed) 0
        exact fmt_write_tpl1_custom_ok wsSn (448 + wsSn) (SpqrErrorOwn errPtr dqErr err)
          (StringRecvAt m dataPtr cap0 [] pa1 sa1)
          (StringDoubleOwn m dataPtr (pa - physNeed) (sa - slotsNeed) dataPtr 71) finRecv
          tplAtom lit0
          dataPtr (pl.atomAddr allocCliStringVtableAtom.id) (pl.atomAddr runtimeStringWriteStrAtom.id)
          argsPtr errPtr (pl.symAddr spqrErrorFmtSym) .full hrel hsz htpl hvt_al24 hvt_slot hro_tpl
          hpl.panicHook hph_ctx hws0_dbl
          (fun fmtPtr hfAl hfBd => AbiCallOk.conseq
            (spec := bfmtArgSpec vt (448 + vt.stackNeed)
              71 (SpqrErrorOwn errPtr dqErr err) errPtr fmtPtr dataPtr 71)
            (Nat.le_refl _)
            (fun _ => by dsimp only [bfmtArgSpec, fmtStepArgSpec, vt, mkRuntimeDoubleVtable]; exact Entails.rfl)
            (fun _ _ => by
              dsimp only [bfmtArgSpec, fmtStepArgSpec, vt, mkRuntimeDoubleVtable, Nat.sub_self, finRecv]
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hdbl_out)))
            (bfmt_spqr_error_non_param_ok vt errPtr fmtPtr dataPtr dqErr err 71
              (by cases err with | invalidParams msg => exact False.elim (hip ⟨msg, rfl⟩) | _ => trivial)
              (Nat.le_refl _) hfAl hfBd hpl.spqrFull.errorFmt hpl.panicHook hplEx
              hspqr_ctx hph_ctx hex_ctx)))
  refine Reaches.conseq ?_ (fun _ => Entails.rfl) (hfi rb stackNeed hsp (Nat.le_refl _))
  dsimp only [formatInnerTpl1Spec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_intro_left ⟨hx0, hx1, hx8, ha_al, ha_bd, hsr_al, hsr_bd, hpa, hsa⟩ Entails.rfl

/-- Discharges bounded `alloc_format_inner_err_ok` across all three CLI error templates
(`str1_1_off3d5Atom`, `str1_1_off2faAtom`, `str1_1_off567Atom`) whenever
`(match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)`
(`0` `sorry`). -/
theorem cli_alloc_format_inner_err_bounded_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hrt : RuntimeSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hfmt_load : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hpcs : piecesPtr = pl.atomAddr str1_1_off3d5Atom.id ∨
            piecesPtr = pl.atomAddr str1_1_off2faAtom.id ∨
            piecesPtr = pl.atomAddr str1_1_off567Atom.id)
    (herr_bnd : match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True)
    (hpn : 4250000 ≤ physNeed) (hsln : 68 ≤ slotsNeed) (hsn : 6000 ≤ stackNeed) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hpl) sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) mainCtx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa physNeed slotsNeed stackNeed) := by
  rcases hpcs with rfl | rfl | rfl
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off3d5Atom lit3d5
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_hrm Entails.rfl)
        (by unfold CliHrmLoadedCtx CliHandshakeDataCtx CliHandshakeDataCtxPart4; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off2faAtom lit2fa
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_hrm Entails.rfl)
        (by unfold CliHrmLoadedCtx CliHandshakeDataCtx CliHandshakeDataCtxPart4; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn
  · exact format_inner_spqr_err_atom_ok hpl hplFmt hrt hload hfmt_load str1_1_off567Atom lit567
      (by decide) (by decide) rfl rfl (by decide)
      (Entails.trans (cliAllLoadedCtx_to_spqrSend Entails.rfl)
        (by unfold CliSpqrSendLoadedCtx; sep_cancel))
      argsPtr errPtr sretPtr dqErr err pa sa physNeed slotsNeed stackNeed herr_bnd hpn hsln hsn

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2
