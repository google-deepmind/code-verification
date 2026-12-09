/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetDrop3
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms

/-!
# Narrow Context Helpers & Callee Drop-Glues for `Bug33` (`Bug33DecryptPrekeyBase`)

Extracts `.rodata` slices, `memcpy`, `rust_alloc`, `rust_dealloc`, and the
3 narrow `drop_glue` contracts (`process_prekey_impl`, `SignalProtocolError`,
`SessionStructure`) directly from `Bug33DecryptPrekeyCtx pl` +
`RuntimeLoadedCtx pl` without requiring `CliHrmLoadedCtx pl`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails Reaches SepPersistent SepProp emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym
)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_1Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off20Atom
  libsignal_cli_handshake_cst16_off30Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData SpeRuntimeVal)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap abiCallOk_of_twin_entry checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  StoresTraitVtablesLoaded getIdentityKeyPairSym getKyberPreKeySym
  getLocalRegistrationIdSym getPreKeySym getSignedPreKeySym
  identityStoreVtAtom isTrustedIdentitySym kyberPreKeyStoreVtAtom
  loadSessionSym markKyberPreKeyUsedSym preKeyStoreVtAtom saveIdentitySym
  sessionStoreVtAtom signedPreKeyStoreVtAtom storeSessionSym
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom dropGlueProcessPrekeyImplNoopSpec
  handshakeDecryptPrekeyAtom handshakeDropGlueChainAtom
  handshakeDropGlueSessionStructureAtom handshakeDropGlueSpeAtom
  handshakeDropGlueSpeJtAtom messageDecryptPrekeyClosureAtom reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpFrontArgsValid
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom dropSessionStructureAtom)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec handshake_drop_glue_spe_val_raw_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  reaches_with_subWindow subAtomsLoaded subAtomsLoaded_mem
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWins bug33OuterWins
)

/-! ## 1. `.rodata` & Runtime Extractions from `Bug33DecryptPrekeyCtx` -/

theorem bug33_ctx_outer_win {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ bug33OuterWins := by decide) :
    ctx ⊢ CodeAtomLoaded sub
      (shiftAtomPl pl handshakeDecryptPrekeyAtom.id sub.id startOff) :=
  Entails.trans hctx <|
    Entails.trans (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
      (subAtomsLoaded_mem hmem)

theorem bug33_ctx_mdp_win {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ bug33MdpWins := by decide) :
    ctx ⊢ CodeAtomLoaded sub
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id sub.id startOff) :=
  Entails.trans hctx <|
    Entails.trans (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
      (subAtomsLoaded_mem hmem)

theorem bug33_ctx_lanon_1 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_1Atom pl :=
  Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)

theorem bug33_ctx_lanon_89 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id)
      .discarded lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_ctx_cst16_20 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off20Atom.id)
      .discarded libsignal_cli_handshake_cst16_off20Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_ctx_cst16_30 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    ctx ⊢ ptsTo (pl.atomAddr libsignal_cli_handshake_cst16_off30Atom.id)
      .discarded libsignal_cli_handshake_cst16_off30Atom.bytes :=
  Entails.trans
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl)

theorem bug33_memcpy_uninit_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

/-! ## 2. Narrow `drop_glue` Contracts Without `CliHrmLoadedCtx` -/

theorem bug33_drop_glue_ppi_noop_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dq : Dfrac) (st : BitVec 8)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueProcessPrekeyImplAtom.id) ctx
      (dropGlueProcessPrekeyImplNoopSpec selfPtr dq st) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueProcessPrekeyImplAtom pl :=
    Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueProcessPrekeyImplNoopSpec]
  refine reaches_pure_4th fun ⟨hx0, hst⟩ => ?_
  subst hx0
  have hcases : st = 0#8 ∨ st = 1#8 ∨ st = 2#8 := by
    have : st.toNat = 0 ∨ st.toNat = 1 ∨ st.toNat = 2 := by omega
    rcases this with h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with rfl | rfl | rfl <;>
    (sym_stack_alloc 48; sym_steps; sym_stack_free; sym_ret)

theorem bug33_drop_glue_spe_val_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (rv : SpeRuntimeVal)
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSpeAtom.id) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv physAvail slotsAvail
        m.freeStackNeed) :=
  handshake_drop_glue_spe_val_raw_ok m selfPtr rv physAvail slotsAvail hven
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel))
    (fun ptr req =>
      dealloc_no_refund_in_runtime_ctx m ptr req physAvail slotsAvail
        ⟨hpl, hven⟩ hrt hm)

private def bug33DropSsRemap : PlRemap :=
  { atoms := [
      (dropSessionStructureAtom.id,
        .atom handshakeDropGlueSessionStructureAtom.id 0),
      (dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)
    ] }

private theorem bug33DropSs_twin_ok :
    checkTwinCodeAtom bug33DropSsRemap
      handshakeDropGlueSessionStructureAtom dropSessionStructureAtom = true := by
  decide +kernel

private theorem bug33DropChain_twin_ok :
    checkTwinCodeAtom bug33DropSsRemap
      handshakeDropGlueChainAtom dropChainAtom = true := by
  decide +kernel

theorem bug33_drop_glue_session_structure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueSessionStructureAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa
        m.freeStackNeed) := by
  have hsess : ctx ⊢ CodeAtomLoaded handshakeDropGlueSessionStructureAtom pl :=
    Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
  have hchain : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl :=
    Entails.trans hctx (by unfold Bug33DecryptPrekeyCtx; sep_cancel)
  have hok := drop_glue_session_structure_code_ok (bug33DropSsRemap.liftMallocng m)
    selfPtr sd pa sa
    ⟨bug33DropSsRemap.apply_no_veneers hven,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hsess bug33DropSs_twin_ok)
    (ctx_codeAtomLoaded_of_checkTwin hchain bug33DropChain_twin_ok)
  have hok' := abiCallOk_of_twin_entry (m := bug33DropSsRemap)
    (aSrc := handshakeDropGlueSessionStructureAtom)
    (aDst := dropSessionStructureAtom) (by decide) hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by
      dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
        dropGlueSessionStructureSpec]
      omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

/-! ## 3. Sub-Atom Entry Helpers -/

theorem reaches_with_bug33Mdp {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P rest : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hmem : (startOff, subAtom) ∈ bug33MdpWins := by decide)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + offBv) P post :=
  reaches_with_subWindow subAtom startOff localOff hven
    (bug33_ctx_mdp_win hctx hmem) hoff hperm hk

theorem reaches_with_bug33Outer {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P rest : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hmem : (startOff, subAtom) ∈ bug33OuterWins := by decide)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl handshakeDecryptPrekeyAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] →
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + offBv) P post :=
  reaches_with_subWindow subAtom startOff localOff hven
    (bug33_ctx_outer_win hctx hmem) hoff hperm hk

/-! ## 4. Store Trait Vtable Slot Projectors from `StoresTraitVtablesLoaded` -/

theorem vt_slot_load_session_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr loadSessionSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_store_session_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr storeSessionSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_id_kp_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_local_reg_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 32#64) .discarded
      (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_save_id_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr saveIdentitySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_is_trusted_id_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 48#64) .discarded
      (pl.symAddr isTrustedIdentitySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_opk_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr preKeyStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr getPreKeySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_spk_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr signedPreKeyStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr getSignedPreKeySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_get_kpk_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 24#64) .discarded
      (pl.symAddr getKyberPreKeySym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem vt_slot_mark_kpk_of_vt {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ StoresTraitVtablesLoaded pl) :
    ctx ⊢ ptsToU64 (pl.atomAddr kyberPreKeyStoreVtAtom.id + 40#64) .discarded
      (pl.symAddr markKyberPreKeyUsedSym) :=
  Entails.trans h (by
    unfold StoresTraitVtablesLoaded; dsimp only
    exact AtomSep.pure_sepConj_elim_left fun _ => by sep_cancel)

theorem exit_outerSub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp}
    {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr handshakeDecryptPrekeyAtom.id + targetOff)
    [hd : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.HasCtx ctx P]
    [hs : LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1.StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + targetOff)
      (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]
  exact Reaches.mono_pre (Entails.trans hd.dup (AtomSep.sepConj_mono_right ctx hs.entails)) hk

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
