/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDrop3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1a.MdpCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.HandshakeClone0

/-!
# Shared Mutant `message_decrypt_prekey` Helpers (`SynOpk.MdpCommon`)

Image-free, `CliHrmLoadedCtx`-free shared infrastructure for verifying the mutated
`message_decrypt_prekey::{closure#0}` atoms of `Synthetic/Bug06`, `Synthetic/Bug07`, and
`Synthetic/Bug04`:
- `PromotedCloneShape` & `FreshBobCloneShape`: branch-fixing shapes for `SessionStructure::clone`.
- `SynOpkPoolFor` / `SynOpkPool`: small-clone pool taking only `CodeAtomLoaded` + `RuntimeLoadedCtx`
  (zero `CliHrmLoadedCtx`, zero `CliHrmPlacement`).
- Generic `carveSubAtom` sub-window stepping & lifting combinators (`reaches_with_sub`,
  `liftSubSymOk`, `liftSubAtomOk`, `exit_sub`) parameterized over an arbitrary parent `CodeAtom`.
- Twin-atom transfer helpers for `memcpy` and `drop_glue<SessionStructure>`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace BugInjection.Proofs.Computational.SynOpk.MdpCommon

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  Reaches StackBelow regsOwn emp pers_dup GName
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right pure_sepConj_intro_left sepExists_intro sepImp_mp
  sepImp_mp_symm
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoSessionData RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom codeAtomLoaded_of_checkTwin ctx_codeAtomLoaded_of_checkTwin
  abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  chainCloneAtom dropChainAtom dropSessionStructureAtom
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_session_structure_code_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortized_chain_clone_raw_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap smallClonePoolHeap_mono enter_smallClonePool exit_smallClonePool
  rust_alloc_std_small_pool_in_runtime_ctx rust_alloc_amortized_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ClonedVecParts pack_clonedVecParts
)
open BugInjection.Proofs.Computational.Tier1a.MdpCommon (HasCtx StripMdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  regIdWord ptsToU32_regIds_eq Words96At ClonedOptPpkParts pack_clonedOptPpkParts
  ClonedOptPkpParts pack_clonedOptPkpParts
)

/-! ## 1. Fixed Branch Shapes for `SessionStructure::clone` -/

/-- Exact branch-fixing shape for post-`init` promoted sessions (`Synthetic/Bug06` & `Synthetic/Bug07`):
all 5 top-level byte vectors non-empty, `senderChain = some`, `receiverChains = [rc]`,
`pendingPreKey = some` (non-empty `baseKey`), `pendingKyberPreKey = some` (non-empty `ciphertext`). -/
@[expose] def PromotedCloneShape (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic ≠ [] ∧
  sd.remoteIdentityPublic ≠ [] ∧
  sd.rootKey ≠ [] ∧
  sd.aliceBaseKey ≠ [] ∧
  sd.pqRatchetState ≠ [] ∧
  (∃ sc, sd.senderChain = some sc) ∧
  (∃ rc, sd.receiverChains = [rc]) ∧
  (∃ ppk, sd.pendingPreKey = some ppk ∧ ppk.baseKey ≠ []) ∧
  (∃ pkp, sd.pendingKyberPreKey = some pkp ∧ pkp.ciphertext ≠ [])

/-- Exact branch-fixing shape for freshly initialized Bob PQXDH sessions (`Synthetic/Bug04`):
all 5 top-level byte vectors non-empty, `senderChain = some`, `receiverChains = []`,
`pendingPreKey = none`, `pendingKyberPreKey = none`. -/
@[expose] def FreshBobCloneShape (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic ≠ [] ∧
  sd.remoteIdentityPublic ≠ [] ∧
  sd.rootKey ≠ [] ∧
  sd.aliceBaseKey ≠ [] ∧
  sd.pqRatchetState ≠ [] ∧
  (∃ sc, sd.senderChain = some sc) ∧
  sd.receiverChains = [] ∧
  sd.pendingPreKey = none ∧
  sd.pendingKyberPreKey = none

/-! ## 2. Narrow `CliHrmLoadedCtx`-Free `memcpy`, `drop_glue<SessionStructure>`, & `SynOpkPool` -/

theorem memcpy_uninit_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
  AbiCallOk.mono_ctx hcode (memcpy_uninit_sym_ok dq bs hsym)

/-- Transfer `drop_glue<SessionStructure>` from clean `dropSessionStructureAtom` / `dropChainAtom`
to any byte-identical twin mutant atoms without requiring `CliHrmLoadedCtx` or `CliHrmPlacement`. -/
theorem drop_ss_of_twin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (mutDropSsAtom mutDropChainAtom : CodeAtom)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa : Nat)
    (hplR : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hss : ctx ⊢ CodeAtomLoaded mutDropSsAtom pl)
    (hch : ctx ⊢ CodeAtomLoaded mutDropChainAtom pl)
    (htwin_ss : checkTwinCodeAtom
      { atoms := [(dropSessionStructureAtom.id, .atom mutDropSsAtom.id 0),
                  (dropChainAtom.id, .atom mutDropChainAtom.id 0)] }
      mutDropSsAtom dropSessionStructureAtom = true)
    (htwin_ch : checkTwinCodeAtom
      { atoms := [(dropSessionStructureAtom.id, .atom mutDropSsAtom.id 0),
                  (dropChainAtom.id, .atom mutDropChainAtom.id 0)] }
      mutDropChainAtom dropChainAtom = true) :
    AbiCallOk onExit (pl.atomAddr mutDropSsAtom.id) ctx
      (dropGlueSessionStructureSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed) := by
  let rm : PlRemap :=
    { atoms := [(dropSessionStructureAtom.id, .atom mutDropSsAtom.id 0),
                (dropChainAtom.id, .atom mutDropChainAtom.id 0)] }
  have hmap : rm.idMapsTo dropSessionStructureAtom.id mutDropSsAtom.id = true := by
    simp [PlRemap.idMapsTo, rm]
  have hok := drop_glue_session_structure_code_ok (rm.liftMallocng m rfl) selfPtr sd pa sa
    ⟨rm.apply_no_veneers hno_ven,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hplR hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin (m := rm) hss htwin_ss)
    (ctx_codeAtomLoaded_of_checkTwin (m := rm) hch htwin_ch)
  have hok' := abiCallOk_of_twin_entry (m := rm)
    (aSrc := mutDropSsAtom) (aDst := dropSessionStructureAtom) hmap hok
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec
      m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
    (by dsimp [LibsignalBinary.Proofs.Cli.RatchetDrop3.dropGlueSessionStructureSpec,
          dropGlueSessionStructureSpec]; omega)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

/-- Narrow small-clone pool interface for `SynOpk` mutant `message_decrypt_prekey` proofs
(zero `CliHrmLoadedCtx`, zero `CliHrmPlacement`, zero `WireLoadedCtx`). -/
structure SynOpkPoolFor (PoolHeap : Nat → Nat → SepProp)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (chainCloneId : AtomId) : Prop where
  mono : ∀ {pa' pa0 sa' sa0}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa, m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (VerifiedLibraries.RustStd.rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr chainCloneId) ctx
      (amortizedProtoChainCloneSpec PoolHeap m.Block srcBlock sretPtr srcPtr dq ch pa sa
        m.mallocStackNeed)

@[expose] def SynOpkPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (chainCloneId : AtomId) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, SynOpkPoolFor PoolHeap onExit pl ctx m chainCloneId

theorem synOpkPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (mutChainCloneAtom : CodeAtom)
    (hplR : RuntimePlacement pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hmc_sym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hcc_code : ctx ⊢ CodeAtomLoaded mutChainCloneAtom pl)
    (htwin : checkTwinCodeAtom
      { atoms := [(chainCloneAtom.id, .atom mutChainCloneAtom.id 0)] }
      mutChainCloneAtom chainCloneAtom = true)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    SynOpkPool onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
      mutChainCloneAtom.id := by
  let rm : PlRemap := { atoms := [(chainCloneAtom.id, .atom mutChainCloneAtom.id 0)] }
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  have hmem : ∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) :=
    fun dq bs => memcpy_uninit_of_code dq bs hmc_sym hmc_code
  refine ⟨SmallClonePoolHeap γ pl,
    { mono := smallClonePoolHeap_mono
      enter := enter_smallClonePool γ pl
      exit := exit_smallClonePool γ pl
      alloc_std_ok := fun pa sa =>
        rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ hplR hrt hm pa sa
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa => by
        have hraw := amortized_chain_clone_raw_ok (pl := rm.apply pl)
          (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880 srcBlock sretPtr srcPtr dq ch pa sa
          (Entails.trans hcc_code (codeAtomLoaded_of_checkTwin (m := rm) htwin))
          (rm.apply_no_veneers hno_ven chainCloneAtom.id)
          hshim (hmem dq) smallClonePoolHeap_mono
          (fun pa' sa' => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs
            randPtr rand16 secureByte γ hplR hrt hm pa' sa')
        have haddr : (rm.apply pl).atomAddr chainCloneAtom.id = pl.atomAddr mutChainCloneAtom.id := by
          simp only [PlRemap.apply, rm, List.lookup, beq_self_eq_true,
            AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        rw [haddr] at hraw
        exact hraw }⟩

/-! ## 3. Generic Sub-Atom Stepping & Lifting Combinators (`O(window)`) -/

theorem liftSubSymOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (parentId : AtomId) (subAtom : CodeAtom) (startOff : Nat)
    {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl parentId subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_symAddr_apply]; exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftSubAtomOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (parentId : AtomId) (subAtom : CodeAtom) (startOff : Nat)
    {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl parentId subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_atomAddr_ne pl parentId subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (parentAtom subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded parentAtom pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hok : checkSubCodeAtom parentAtom subAtom startOff = true)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hperm : P ⊢ ctx ∗ rest := by sep_frame; exact Entails.rfl)
    (hk :
      let plSub := shiftAtomPl pl parentAtom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      ∀ [SepPersistent ctxSub],
        (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
        (∀ id off, plSub.veneerAt id off = none) →
        Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff) (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr parentAtom.id + offBv) P post := by
  subst hoff; refine Reaches.mono_pre hperm ?_
  let plSub := shiftAtomPl pl parentAtom.id subAtom.id startOff
  have hsub : ctx ⊢ CodeAtomLoaded subAtom plSub :=
    Entails.trans hcode (codeAtomLoaded_subAtom hok)
  have hdup : ctx ⊢ (CodeAtomLoaded subAtom plSub ∗ ctx) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub)
  have hpc : pl.atomAddr parentAtom.id + BitVec.ofNat 64 (startOff + localOff) =
      plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hven : ∀ id off, plSub.veneerAt id off = none :=
    shiftAtomPl_no_veneers (parentId := parentAtom.id)
      (subId := subAtom.id) (startOff := startOff) hno_ven
  rw [hpc]
  exact Reaches.mono_pre (sepConj_mono_left rest hdup)
    (@hk inferInstance (sepConj_elim_left _ _) hven)

theorem exit_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (parentId : AtomId) (ctx : SepProp) {P Q : SepProp} {post : BitVec 64 → SepProp}
    {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hpc : pcSub = pl.atomAddr parentId + targetOff)
    [hd : HasCtx ctx P] [hs : StripMdpSub ctx P Q]
    (hk : Reaches onExit (pl.atomAddr parentId + targetOff) (ctx ∗ Q) post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hd.dup (sepConj_mono_right ctx hs.entails)) hk

/-! ## 4. Shared `SessionStructureOwn` Assembly Helper -/

private theorem pack_cloned_ss_aux {block : BitVec 64 → Nat → SepProp}
    {base o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32}
    {scTail96 padPpkDst padPkpDst : List (BitVec 8)} {sd : ProtoSessionData}
    (hbnd : base.toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4) :
    ptsToU64 base .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x08#64) .full o1 ∗
    ptsToU64 (base + 0x10#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x18#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x20#64) .full o2 ∗
    ptsToU64 (base + 0x28#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x30#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x38#64) .full o3 ∗
    ptsToU64 (base + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (base + 0x50#64) .full rcOut ∗
    ptsToU64 (base + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (base + 0x60#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x68#64) .full oAlice ∗
    ptsToU64 (base + 0x70#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x80#64) .full oPq ∗
    ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x90#64) .full scW0 ∗ Words96At (base + 0x98#64) scTail96 ∗
    ptsToU64 (base + 0xf8#64) .full ppkWCap ∗ ptsToU64 (base + 0x100#64) .full ppkWBuf ∗
    ptsToU64 (base + 0x108#64) .full ppkWCap ∗ ptsToU32 (base + 0x110#64) .full ppkWOpt0 ∗
    ptsToU32 (base + 0x114#64) .full ppkWOpt1 ∗ ptsToU64 (base + 0x118#64) .full ppkWTs ∗
    ptsToU32 (base + 0x120#64) .full ppkWSpk ∗ ptsTo (base + 0x124#64) .full padPpkDst ∗
    ptsToU64 (base + 0x128#64) .full pkpWCap ∗ ptsToU64 (base + 0x130#64) .full pkpWBuf ∗
    ptsToU64 (base + 0x138#64) .full pkpWCap ∗ ptsToU32 (base + 0x140#64) .full pkpWId ∗
    ptsTo (base + 0x144#64) .full padPkpDst ∗ ptsToU32 (base + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (base + 0x14c#64) .full sd.previousCounter ∗
    ptsToU64 (base + 0x150#64) .full (regIdWord sd) ∗
    ClonedVecParts block o1 sd.localIdentityPublic ∗
    ClonedVecParts block o2 sd.remoteIdentityPublic ∗
    ClonedVecParts block o3 sd.rootKey ∗
    ClonedVecParts block oAlice sd.aliceBaseKey ∗
    ClonedVecParts block oPq sd.pqRatchetState ∗
    ((ptsToU64 (base + 0x90#64) .full scW0 ∗ Words96At (base + 0x98#64) scTail96) -∗
      OptProtoChainOwn block (base + 0x90#64) .full sd.senderChain) ∗
    ((ptsToU64 (base + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (base + 0x50#64) .full rcOut ∗
      ptsToU64 (base + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
      VecProtoChainOwn block (base + 0x48#64) .full sd.receiverChains) ∗
    ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
    ClonedOptPkpParts block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ⊢
    SessionStructureOwn block base .full sd := by
  dsimp only [SessionStructureOwn]; rw [pure_eq_emp hbnd, emp_sepConj]
  rw [← ptsToU32_regIds_eq (base + 0x150#64) sd]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := base) (outBuf := o1)
    (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := base + 0x18#64) (outBuf := o2)
    (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := base + 0x30#64) (outBuf := o3)
    (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := base + 0x60#64) (outBuf := oAlice)
    (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := base + 0x78#64) (outBuf := oPq)
    (bs := sd.pqRatchetState) (by bv_omega)
  have hppk := pack_clonedOptPpkParts (block := block) (p := base + 0xf8#64) (wCap := ppkWCap)
    (wBuf := ppkWBuf) (wTs := ppkWTs) (wOpt0 := ppkWOpt0) (wOpt1 := ppkWOpt1) (wSpk := ppkWSpk)
    (opt := sd.pendingPreKey) (by bv_omega) hpPpkDst
  have hpkp := pack_clonedOptPkpParts (block := block) (p := base + 0x128#64) (wCap := pkpWCap)
    (wBuf := pkpWBuf) (wId := pkpWId) (opt := sd.pendingKyberPreKey) (by bv_omega) hpPkpDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hppk hpkp
  sep_rw [hv1, hv2, hv3, hv4, hv5,
    sepImp_mp_symm (ptsToU64 (base + 0x90#64) .full scW0 ∗ Words96At (base + 0x98#64) scTail96)
      (OptProtoChainOwn block (base + 0x90#64) .full sd.senderChain),
    sepImp_mp_symm (ptsToU64 (base + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (base + 0x50#64) .full rcOut ∗
      ptsToU64 (base + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length))
      (VecProtoChainOwn block (base + 0x48#64) .full sd.receiverChains),
    hppk, hpkp]
  sep_perm

theorem pack_cloned_ss {block : BitVec 64 → Nat → SepProp}
    {base o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32}
    {scTail96 padPpkDst padPkpDst : List (BitVec 8)} {sd : ProtoSessionData}
    (hbnd : base.toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4) :
    ptsToU64 base .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x08#64) .full o1 ∗
    ptsToU64 (base + 0x10#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
    ptsToU64 (base + 0x18#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x20#64) .full o2 ∗
    ptsToU64 (base + 0x28#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
    ptsToU64 (base + 0x30#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x38#64) .full o3 ∗
    ptsToU64 (base + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (base + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (base + 0x50#64) .full rcOut ∗
    ptsToU64 (base + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (base + 0x60#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x68#64) .full oAlice ∗
    ptsToU64 (base + 0x70#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
    ptsToU64 (base + 0x78#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x80#64) .full oPq ∗
    ptsToU64 (base + 0x88#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
    ptsToU64 (base + 0x90#64) .full scW0 ∗ Words96At (base + 0x98#64) scTail96 ∗
    ptsToU64 (base + 0xf8#64) .full ppkWCap ∗ ptsToU64 (base + 0x100#64) .full ppkWBuf ∗
    ptsToU64 (base + 0x108#64) .full ppkWCap ∗ ptsToU32 (base + 0x110#64) .full ppkWOpt0 ∗
    ptsToU32 (base + 0x114#64) .full ppkWOpt1 ∗ ptsToU64 (base + 0x118#64) .full ppkWTs ∗
    ptsToU32 (base + 0x120#64) .full ppkWSpk ∗ ptsTo (base + 0x124#64) .full padPpkDst ∗
    ptsToU64 (base + 0x128#64) .full pkpWCap ∗ ptsToU64 (base + 0x130#64) .full pkpWBuf ∗
    ptsToU64 (base + 0x138#64) .full pkpWCap ∗ ptsToU32 (base + 0x140#64) .full pkpWId ∗
    ptsTo (base + 0x144#64) .full padPkpDst ∗ ptsToU32 (base + 0x148#64) .full sd.sessionVersion ∗
    ptsToU32 (base + 0x14c#64) .full sd.previousCounter ∗
    ptsToU64 (base + 0x150#64) .full (regIdWord sd) ∗
    ClonedVecParts block o1 sd.localIdentityPublic ∗
    ClonedVecParts block o2 sd.remoteIdentityPublic ∗
    ClonedVecParts block o3 sd.rootKey ∗
    ClonedVecParts block oAlice sd.aliceBaseKey ∗
    ClonedVecParts block oPq sd.pqRatchetState ∗
    ((ptsToU64 (base + 0x90#64) .full scW0 ∗ Words96At (base + 0x98#64) scTail96) -∗
      OptProtoChainOwn block (base + 0x90#64) .full sd.senderChain) ∗
    ((ptsToU64 (base + 0x48#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (base + 0x50#64) .full rcOut ∗
      ptsToU64 (base + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
      VecProtoChainOwn block (base + 0x48#64) .full sd.receiverChains) ∗
    ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
    ClonedOptPkpParts block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ⊢
    SessionStructureOwn block base .full sd :=
  pack_cloned_ss_aux hbnd hpPpkDst hpPkpDst

end BugInjection.Proofs.Computational.SynOpk.MdpCommon
