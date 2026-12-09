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
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1

/-!
# `Historical/WeakState` Stage B Part 1a (`WeakStateDecryptPrekey3a`)

Steps `WeakState`'s `message_decrypt_prekey<Coins>` from `+0x15a8` (exit of
`ws_step6b_local_reg_promote`) through `drop_glue<process_prekey_impl>`,
Stage B setup, and the straight-line fresh `SessionStructure::clone` of `bobSd`
into `spF + 0xa90`, stopping at `+0x1c08` right before the first
`try_decrypt_with_state` call.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a

open Arm64 (leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepPersistent SepProp StackBelow emp emp_sepConj ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToU128 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_comm sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepImp_mp ptsTo_append
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage KyberPayload)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimePlacement RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  KeyPairAt OptPendingKyberOwn OptPendingPreKeyOwn OptProtoChainOwn
  OptSessionStructureOwn ProtoChainData ProtoChainOwn ProtoSessionData
  RustVecU8Own RustVecVecU8Own SessionRecordRawOwn SessionStructureOwn
  VecProtoChainOwn resultOkNeg2Word vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomAddr shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom dropGlueProcessPrekeyImplNoopSpec
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  handshakeChainCloneAtom messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ProtoChainCloneBounded ofNat64_add_one_ne_zero ofNat64_eq_zero_iff
  reloc_protoChain
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  reaches_apply_sub readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  HandshakeSmallPool ptsToU32_regIds_eq regIdWord
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid MdpPpiEnv exit_mdpSub
  regs_eq_of_fields sepImp_mp_swap simdV10To15Eq_upd split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_forget_u32)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_keyPair)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase (
  bug33_memcpy_uninit_ok
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (
  Bug33FreshBobSd bug33ChainCloneSpec
  bug33ChainCloneSpec_frameX16 bug33ChainCloneSpec_frameX30
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateDecryptPrekeyCtx wsMdpWin_15a8 wsMdpWin_1858 wsMdpWin_19d4 wsMdpWin_1b10
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp ws_drop_glue_ppi_noop_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1 (
  liftWsMdpAtomOk liftWsMdpSymOk
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueProcessPrekeyImplNoopSpec_frameX16 dropGlueProcessPrekeyImplNoopSpec_frameX30
  bug33ChainCloneSpec_frameX16 bug33ChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

local macro "exit_ws3a_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

/-! ## 1. Pure Helpers & `HandshakeSmallPool -> bug33ChainCloneSpec` Adapter -/

/-- Adapts any `HandshakeSmallPool` to the direct `m.Heap` `bug33ChainCloneSpec`
interface via `enter`/`exit` around `chain_clone_ok`. -/
theorem ws_chain_clone_of_pool {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpool : HandshakeSmallPool onExit pl ctx m)
    (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
        m.mallocStackNeed) := by
  rcases hpool with ⟨PoolHeap, hps⟩
  have hok := hps.chain_clone_ok srcBlock sretPtr srcPtr dq ch
    (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
  refine AbiCallOk.conseq (spec := amortizedProtoChainCloneSpec PoolHeap m.Block
    srcBlock sretPtr srcPtr dq ch (pa - SMALL_POOL_ENTRY_PHYS)
    (sa - SMALL_POOL_ENTRY_SLOTS) m.mallocStackNeed) (Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) hok
  · dsimp only [bug33ChainCloneSpec, amortizedProtoChainCloneSpec]
    refine AtomSep.pure_sepConj_elim_left fun h => ?_
    rcases h with ⟨h0, h1, h104, hbd, hpa, hsa⟩
    have hp_eq : pa - SMALL_POOL_ENTRY_PHYS + SMALL_POOL_ENTRY_PHYS = pa := by omega
    have hs_eq : sa - SMALL_POOL_ENTRY_SLOTS + SMALL_POOL_ENTRY_SLOTS = sa := by omega
    have hent := hps.enter (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
    rw [hp_eq, hs_eq] at hent
    refine AtomSep.pure_sepConj_intro_left ⟨h0, h1, h104, hbd, by omega, by omega⟩ ?_
    sep_rw [hent]; sep_perm
  · dsimp only [bug33ChainCloneSpec, amortizedProtoChainCloneSpec]
    have hex := hps.exit
      (pa - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)
    sep_rw [hex]; sep_perm

private theorem pack_rustVecU8_exact {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlo : 1 ≤ bs.length) (hhi : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hnz : bs.length ≠ 0 := by omega
  have hsub : bs.length - bs.length = 0 := Nat.sub_self _
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, hhi, hne, hbuf_bnd⟩, emp_sepConj]
  simp only [hnz, ↓reduceIte, hsub, AtomSep.ptsToUninit_zero]
  sep_perm

private theorem pack_vecProtoChain_nil {block : BitVec 64 → Nat → SepProp}
    {hdrPtr : BitVec 64} (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗
     ptsToU64 (hdrPtr + 8#64) .full 8#64 ∗
     ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
    VecProtoChainOwn block hdrPtr .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 8#64)
  rw [pure_eq_emp ⟨hbnd, Nat.le_refl _, by decide, by decide, by decide, by decide, by decide⟩,
    emp_sepConj]
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  exact Entails.rfl

private theorem pack_optPendingPreKey_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 w32 : BitVec 64} {w24 w28 w40 : BitVec 32}
    {pad4 : List (BitVec 8)}
    (hbnd : p.toNat + 48 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗
     ptsToU64 (p + 8#64) .full w8 ∗
     ptsToU64 (p + 16#64) .full w16 ∗
     ptsToU32 (p + 24#64) .full w24 ∗
     ptsToU32 (p + 28#64) .full w28 ∗
     ptsToU64 (p + 32#64) .full w32 ∗
     ptsToU32 (p + 40#64) .full w40 ∗
     ptsTo (p + 44#64) .full pad4) ⊢
    OptPendingPreKeyOwn block p .full none := by
  let tail40 := leBytes64 w8 ++ leBytes64 w16 ++ leBytes32 w24 ++ leBytes32 w28 ++
    leBytes64 w32 ++ leBytes32 w40 ++ pad4
  have hl40 : tail40.length = 40 := by
    simp [tail40, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4]
  have hjoin :
      (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
       ptsToU32 (p + 24#64) .full w24 ∗ ptsToU32 (p + 28#64) .full w28 ∗
       ptsToU64 (p + 32#64) .full w32 ∗ ptsToU32 (p + 40#64) .full w40 ∗
       ptsTo (p + 44#64) .full pad4) =
      ptsTo (p + 8#64) .full tail40 := by
    dsimp only [tail40, ptsToU64, ptsToU32]
    have h1 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w8)
      (bs2 := leBytes64 w16 ++ leBytes32 w24 ++ leBytes32 w28 ++ leBytes64 w32 ++ leBytes32 w40 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := leBytes64 w16)
      (bs2 := leBytes32 w24 ++ leBytes32 w28 ++ leBytes64 w32 ++ leBytes32 w40 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h3 := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 w24)
      (bs2 := leBytes32 w28 ++ leBytes64 w32 ++ leBytes32 w40 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h4 := ptsTo_append (addr := p + 28#64) (dq := .full) (bs1 := leBytes32 w28)
      (bs2 := leBytes64 w32 ++ leBytes32 w40 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h5 := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := leBytes64 w32)
      (bs2 := leBytes32 w40 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h6 := ptsTo_append (addr := p + 40#64) (dq := .full) (bs1 := leBytes32 w40)
      (bs2 := pad4) (by simp [AtomSep.Pure.leBytes32_length, hpad4])
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      BitVec.add_assoc, BitVec.reduceAdd, List.append_assoc] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h2, h3, h4, h5, h6]
  unfold OptPendingPreKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  rw [pure_eq_emp ⟨hbnd, hl40⟩, emp_sepConj, ← hjoin]
  sep_perm

private theorem pack_optPendingKyber_none {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {w8 w16 : BitVec 64} {w24 : BitVec 32} {pad4 : List (BitVec 8)}
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (ptsToU64 p .full vecNoneNicheWord ∗
     ptsToU64 (p + 8#64) .full w8 ∗
     ptsToU64 (p + 16#64) .full w16 ∗
     ptsToU32 (p + 24#64) .full w24 ∗
     ptsTo (p + 28#64) .full pad4) ⊢
    OptPendingKyberOwn block p .full none := by
  let tail24 := leBytes64 w8 ++ leBytes64 w16 ++ leBytes32 w24 ++ pad4
  have hl24 : tail24.length = 24 := by
    simp [tail24, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4]
  have hjoin :
      (ptsToU64 (p + 8#64) .full w8 ∗ ptsToU64 (p + 16#64) .full w16 ∗
       ptsToU32 (p + 24#64) .full w24 ∗ ptsTo (p + 28#64) .full pad4) =
      ptsTo (p + 8#64) .full tail24 := by
    dsimp only [tail24, ptsToU64, ptsToU32]
    have h1 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w8)
      (bs2 := leBytes64 w16 ++ leBytes32 w24 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := leBytes64 w16)
      (bs2 := leBytes32 w24 ++ pad4)
      (by simp [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, hpad4])
    have h3 := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := leBytes32 w24)
      (bs2 := pad4) (by simp [AtomSep.Pure.leBytes32_length, hpad4])
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      BitVec.add_assoc, BitVec.reduceAdd, List.append_assoc] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  unfold OptPendingKyberOwn
  refine Entails.trans ?_ (sepExists_intro _ tail24)
  rw [pure_eq_emp ⟨hbnd, hl24⟩, emp_sepConj, ← hjoin]
  sep_perm

private theorem ws_vec_clone_budget (n1 n2 n3 n4 n5 : Nat)
    (h1 : n1 ≤ 4096) (h2 : n2 ≤ 4096) (h3 : n3 ≤ 4096) (h4 : n4 ≤ 4096)
    (h5 : n5 ≤ 262144) :
    mallocPhysCost n1 + mallocPhysCost n2 + mallocPhysCost n3 +
      mallocPhysCost n4 + mallocPhysCost n5 ≤ 6000000 ∧
    mallocSlotsCost n1 + mallocSlotsCost n2 + mallocSlotsCost n3 +
      mallocSlotsCost n4 + mallocSlotsCost n5 ≤ 320 := by
  have _ := mallocPhysCost_le_linear n1; have _ := mallocPhysCost_le_linear n2
  have _ := mallocPhysCost_le_linear n3; have _ := mallocPhysCost_le_linear n4
  have _ := mallocPhysCost_le_linear n5
  have _ := mallocSlotsCost_le_const n1; have _ := mallocSlotsCost_le_const n2
  have _ := mallocSlotsCost_le_const n3; have _ := mallocSlotsCost_le_const n4
  have _ := mallocSlotsCost_le_const n5
  omega

private theorem ws_chain_clone_budget (sc : ProtoChainData)
    (h1 : sc.senderRatchetKey.length ≤ 64)
    (h2 : sc.senderRatchetKeyPrivate.length ≤ 64)
    (h3 : ∀ ck, sc.chainKey = some ck → ck.key.length ≤ 64)
    (h4 : sc.messageKeys = []) :
    ProtoChainCloneBounded sc ∧
    SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ 4000000 ∧
    SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ 320 := by
  have hmax : ∀ n, n ≤ 64 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  have hp1 := mallocPhysCost_le_linear sc.senderRatchetKey.length
  have hp2 := mallocPhysCost_le_linear sc.senderRatchetKeyPrivate.length
  have hs1 := mallocSlotsCost_le_const sc.senderRatchetKey.length
  have hs2 := mallocSlotsCost_le_const sc.senderRatchetKeyPrivate.length
  have hEP : SMALL_POOL_ENTRY_PHYS = 295168 := rfl
  have hES : SMALL_POOL_ENTRY_SLOTS = 112 := rfl
  refine ⟨⟨hmax _ h1, hmax _ h2,
    by cases hck : sc.chainKey with
       | none => trivial
       | some ck => exact hmax _ (h3 ck hck),
    by rw [h4]; decide,
    fun mk hmk => by rw [h4] at hmk; cases hmk⟩, ?_, ?_⟩
  · unfold amortizedProtoChainClonePhys
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyClonePhysCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkClonePhys
    rw [h4, hEP]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have hk := h3 ck hck
      have hpk := mallocPhysCost_le_linear ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8ClonePhysCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
  · unfold amortizedProtoChainCloneSlots
      LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.optChainKeyCloneSlotsCost
      LibsignalBinary.Proofs.Cli.RatchetDefs.amortizedVecMkCloneSlots
    rw [h4, hES]
    cases hck : sc.chainKey with
    | none => simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega
    | some ck =>
      have hk := h3 ck hck
      have hsk := mallocSlotsCost_le_const ck.key.length
      dsimp only [LibsignalBinary.Proofs.Cli.RatchetDefs.vecU8CloneSlotsCost]
      simp only [List.length_nil, ↓reduceIte]; split_ifs <;> omega

private theorem ws_vecU8_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ w0 : BitVec 64,
        ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗
        (ptsToU64 p .full w0 -∗ RustVecU8Own block p .full bs) := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun h => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
  refine pure_sepConj_intro_left (ofNat64_add_one_ne_zero h.2.2.1) ?_
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine Entails.trans ?_ (pure_sepConj_intro_left h Entails.rfl)
  sep_perm

private theorem ws_protoChain_peek_word0 {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {sc : ProtoChainData} :
    ProtoChainOwn block p .full sc ⊢
      ∃ₛ w0 : BitVec 64,
        ⌜(w0 + 1#64 == 0#64) = false⌝ ∗
        ptsToU64 p .full w0 ∗
        (ptsToU64 p .full w0 -∗ ProtoChainOwn block p .full sc) := by
  unfold ProtoChainOwn
  refine pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (sepConj_mono_left _ ws_vecU8_peek_word0) ?_
  rw [sepConj_comm, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun w0 => ?_
  refine Entails.trans ?_ (sepExists_intro _ w0)
  rw [sepConj_comm, sepConj_assoc]
  refine pure_sepConj_elim_left fun hne => ?_
  refine pure_sepConj_intro_left hne ?_
  rw [sepConj_assoc]
  refine sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine pure_sepConj_intro_left hp ?_
  refine Entails.trans (by sep_perm)
    (sepConj_mono_left _ (sepImp_mp_swap (ptsToU64 p .full w0)
      (RustVecU8Own block p .full sc.senderRatchetKey)))

private theorem ws_split_ptsTo_104 (p : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = 104) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 16) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 16) ∗
       ptsTo (p + 40#64) .full ((bs.drop 40).take 16) ∗
       ptsTo (p + 56#64) .full ((bs.drop 56).take 16) ∗
       ptsTo (p + 72#64) .full ((bs.drop 72).take 16) ∗
       ptsTo (p + 88#64) .full ((bs.drop 88).take 16)) := by
  have split1 : ∀ (q : BitVec 64) (k n : Nat) (xs : List (BitVec 8)),
      xs.length = k + n → k + n ≤ 2 ^ 64 →
      ptsTo q .full xs =
        (ptsTo q .full (xs.take k) ∗ ptsTo (q + BitVec.ofNat 64 k) .full (xs.drop k)) := by
    intro q k n xs hlen hle
    have htk : (xs.take k).length = k := by rw [List.length_take]; omega
    have hdr : (xs.drop k).length = n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop k xs]
    rw [ptsTo_append (by rw [htk, hdr]; exact hle), htk]
  have e0 := split1 p 8 96 bs (by omega) (by decide)
  have e1 := split1 (p + 8#64) 16 80 (bs.drop 8) (by simp [hl]) (by decide)
  have e2 := split1 (p + 24#64) 16 64 (bs.drop 24) (by simp [hl]) (by decide)
  have e3 := split1 (p + 40#64) 16 48 (bs.drop 40) (by simp [hl]) (by decide)
  have e4 := split1 (p + 56#64) 16 32 (bs.drop 56) (by simp [hl]) (by decide)
  have e5 := split1 (p + 72#64) 16 16 (bs.drop 72) (by simp [hl]) (by decide)
  have e6 : (bs.drop 88).take 16 = bs.drop 88 := List.take_of_length_le (by simp [hl])
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    at e0 e1 e2 e3 e4 e5 e6
  rw [e0, e1, e2, e3, e4, e5, e6]

private theorem ws_split_ptsTo_104_words {bs : List (BitVec 8)}
    (hl : bs.length = 104) :
    ∃ (w0 : BitVec 64) (q1 q2 q3 q4 q5 q6 : BitVec 128),
      ∀ p : BitVec 64,
        ptsTo p .full bs =
          (ptsToU64 p .full w0 ∗
           ptsToU128 (p + 8#64) .full q1 ∗
           ptsToU128 (p + 24#64) .full q2 ∗
           ptsToU128 (p + 40#64) .full q3 ∗
           ptsToU128 (p + 56#64) .full q4 ∗
           ptsToU128 (p + 72#64) .full q5 ∗
           ptsToU128 (p + 88#64) .full q6) := by
  refine ⟨word64OfBytesLE bs 0, word128OfBytesLE (bs.drop 8) 0,
    word128OfBytesLE (bs.drop 24) 0, word128OfBytesLE (bs.drop 40) 0,
    word128OfBytesLE (bs.drop 56) 0, word128OfBytesLE (bs.drop 72) 0,
    word128OfBytesLE (bs.drop 88) 0, fun p => ?_⟩
  dsimp only [ptsToU64, ptsToU128]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl]),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hl])]
  simp only [List.drop_zero]
  exact ws_split_ptsTo_104 p hl

private theorem ws_split_uninit_a90 (spF : BitVec 64) :
    ptsToUninit (spF + 0xa90#64) 344 =
      (ptsToUninit (spF + 0xa90#64) 8 ∗ ptsToUninit (spF + 0xa98#64) 8 ∗
       ptsToUninit (spF + 0xaa0#64) 8 ∗ ptsToUninit (spF + 0xaa8#64) 8 ∗
       ptsToUninit (spF + 0xab0#64) 8 ∗ ptsToUninit (spF + 0xab8#64) 8 ∗
       ptsToUninit (spF + 0xac0#64) 8 ∗ ptsToUninit (spF + 0xac8#64) 8 ∗
       ptsToUninit (spF + 0xad0#64) 8 ∗ ptsToUninit (spF + 0xad8#64) 8 ∗
       ptsToUninit (spF + 0xae0#64) 8 ∗ ptsToUninit (spF + 0xae8#64) 8 ∗
       ptsToUninit (spF + 0xaf0#64) 8 ∗ ptsToUninit (spF + 0xaf8#64) 8 ∗
       ptsToUninit (spF + 0xb00#64) 8 ∗ ptsToUninit (spF + 0xb08#64) 8 ∗
       ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 8 ∗
       ptsToUninit (spF + 0xb20#64) 8 ∗ ptsToUninit (spF + 0xb28#64) 16 ∗
       ptsToUninit (spF + 0xb38#64) 16 ∗ ptsToUninit (spF + 0xb48#64) 16 ∗
       ptsToUninit (spF + 0xb58#64) 16 ∗ ptsToUninit (spF + 0xb68#64) 16 ∗
       ptsToUninit (spF + 0xb78#64) 16 ∗
       ptsToUninit (spF + 0xb88#64) 8 ∗ ptsToUninit (spF + 0xb90#64) 8 ∗
       ptsToUninit (spF + 0xb98#64) 8 ∗ ptsToUninit (spF + 0xba0#64) 4 ∗
       ptsToUninit (spF + 0xba4#64) 4 ∗ ptsToUninit (spF + 0xba8#64) 8 ∗
       ptsToUninit (spF + 0xbb0#64) 4 ∗ ptsToUninit (spF + 0xbb4#64) 4 ∗
       ptsToUninit (spF + 0xbb8#64) 8 ∗ ptsToUninit (spF + 0xbc0#64) 8 ∗
       ptsToUninit (spF + 0xbc8#64) 8 ∗ ptsToUninit (spF + 0xbd0#64) 4 ∗
       ptsToUninit (spF + 0xbd4#64) 4 ∗ ptsToUninit (spF + 0xbd8#64) 4 ∗
       ptsToUninit (spF + 0xbdc#64) 4 ∗ ptsToUninit (spF + 0xbe0#64) 8) := by
  rw [split_uninit (spF + 0xa90#64) 8 336 344,
    show (spF + 0xa90#64) + 8#64 = spF + 0xa98#64 by bv_omega,
    split_uninit (spF + 0xa98#64) 8 328 336,
    show (spF + 0xa98#64) + 8#64 = spF + 0xaa0#64 by bv_omega,
    split_uninit (spF + 0xaa0#64) 8 320 328,
    show (spF + 0xaa0#64) + 8#64 = spF + 0xaa8#64 by bv_omega,
    split_uninit (spF + 0xaa8#64) 8 312 320,
    show (spF + 0xaa8#64) + 8#64 = spF + 0xab0#64 by bv_omega,
    split_uninit (spF + 0xab0#64) 8 304 312,
    show (spF + 0xab0#64) + 8#64 = spF + 0xab8#64 by bv_omega,
    split_uninit (spF + 0xab8#64) 8 296 304,
    show (spF + 0xab8#64) + 8#64 = spF + 0xac0#64 by bv_omega,
    split_uninit (spF + 0xac0#64) 8 288 296,
    show (spF + 0xac0#64) + 8#64 = spF + 0xac8#64 by bv_omega,
    split_uninit (spF + 0xac8#64) 8 280 288,
    show (spF + 0xac8#64) + 8#64 = spF + 0xad0#64 by bv_omega,
    split_uninit (spF + 0xad0#64) 8 272 280,
    show (spF + 0xad0#64) + 8#64 = spF + 0xad8#64 by bv_omega,
    split_uninit (spF + 0xad8#64) 8 264 272,
    show (spF + 0xad8#64) + 8#64 = spF + 0xae0#64 by bv_omega,
    split_uninit (spF + 0xae0#64) 8 256 264,
    show (spF + 0xae0#64) + 8#64 = spF + 0xae8#64 by bv_omega,
    split_uninit (spF + 0xae8#64) 8 248 256,
    show (spF + 0xae8#64) + 8#64 = spF + 0xaf0#64 by bv_omega,
    split_uninit (spF + 0xaf0#64) 8 240 248,
    show (spF + 0xaf0#64) + 8#64 = spF + 0xaf8#64 by bv_omega,
    split_uninit (spF + 0xaf8#64) 8 232 240,
    show (spF + 0xaf8#64) + 8#64 = spF + 0xb00#64 by bv_omega,
    split_uninit (spF + 0xb00#64) 8 224 232,
    show (spF + 0xb00#64) + 8#64 = spF + 0xb08#64 by bv_omega,
    split_uninit (spF + 0xb08#64) 8 216 224,
    show (spF + 0xb08#64) + 8#64 = spF + 0xb10#64 by bv_omega,
    split_uninit (spF + 0xb10#64) 8 208 216,
    show (spF + 0xb10#64) + 8#64 = spF + 0xb18#64 by bv_omega,
    split_uninit (spF + 0xb18#64) 8 200 208,
    show (spF + 0xb18#64) + 8#64 = spF + 0xb20#64 by bv_omega,
    split_uninit (spF + 0xb20#64) 8 192 200,
    show (spF + 0xb20#64) + 8#64 = spF + 0xb28#64 by bv_omega,
    split_uninit (spF + 0xb28#64) 16 176 192,
    show (spF + 0xb28#64) + 16#64 = spF + 0xb38#64 by bv_omega,
    split_uninit (spF + 0xb38#64) 16 160 176,
    show (spF + 0xb38#64) + 16#64 = spF + 0xb48#64 by bv_omega,
    split_uninit (spF + 0xb48#64) 16 144 160,
    show (spF + 0xb48#64) + 16#64 = spF + 0xb58#64 by bv_omega,
    split_uninit (spF + 0xb58#64) 16 128 144,
    show (spF + 0xb58#64) + 16#64 = spF + 0xb68#64 by bv_omega,
    split_uninit (spF + 0xb68#64) 16 112 128,
    show (spF + 0xb68#64) + 16#64 = spF + 0xb78#64 by bv_omega,
    split_uninit (spF + 0xb78#64) 16 96 112,
    show (spF + 0xb78#64) + 16#64 = spF + 0xb88#64 by bv_omega,
    split_uninit (spF + 0xb88#64) 8 88 96,
    show (spF + 0xb88#64) + 8#64 = spF + 0xb90#64 by bv_omega,
    split_uninit (spF + 0xb90#64) 8 80 88,
    show (spF + 0xb90#64) + 8#64 = spF + 0xb98#64 by bv_omega,
    split_uninit (spF + 0xb98#64) 8 72 80,
    show (spF + 0xb98#64) + 8#64 = spF + 0xba0#64 by bv_omega,
    split_uninit (spF + 0xba0#64) 4 68 72,
    show (spF + 0xba0#64) + 4#64 = spF + 0xba4#64 by bv_omega,
    split_uninit (spF + 0xba4#64) 4 64 68,
    show (spF + 0xba4#64) + 4#64 = spF + 0xba8#64 by bv_omega,
    split_uninit (spF + 0xba8#64) 8 56 64,
    show (spF + 0xba8#64) + 8#64 = spF + 0xbb0#64 by bv_omega,
    split_uninit (spF + 0xbb0#64) 4 52 56,
    show (spF + 0xbb0#64) + 4#64 = spF + 0xbb4#64 by bv_omega,
    split_uninit (spF + 0xbb4#64) 4 48 52,
    show (spF + 0xbb4#64) + 4#64 = spF + 0xbb8#64 by bv_omega,
    split_uninit (spF + 0xbb8#64) 8 40 48,
    show (spF + 0xbb8#64) + 8#64 = spF + 0xbc0#64 by bv_omega,
    split_uninit (spF + 0xbc0#64) 8 32 40,
    show (spF + 0xbc0#64) + 8#64 = spF + 0xbc8#64 by bv_omega,
    split_uninit (spF + 0xbc8#64) 8 24 32,
    show (spF + 0xbc8#64) + 8#64 = spF + 0xbd0#64 by bv_omega,
    split_uninit (spF + 0xbd0#64) 4 20 24,
    show (spF + 0xbd0#64) + 4#64 = spF + 0xbd4#64 by bv_omega,
    split_uninit (spF + 0xbd4#64) 4 16 20,
    show (spF + 0xbd4#64) + 4#64 = spF + 0xbd8#64 by bv_omega,
    split_uninit (spF + 0xbd8#64) 4 12 16,
    show (spF + 0xbd8#64) + 4#64 = spF + 0xbdc#64 by bv_omega,
    split_uninit (spF + 0xbdc#64) 4 8 12,
    show (spF + 0xbdc#64) + 4#64 = spF + 0xbe0#64 by bv_omega]

private theorem ver_check_contra (sv : BitVec 32) (mv : BitVec 8)
    (heq : (if sv == 0#32 then 2#32 else sv) = mv.zeroExtend 32)
    (hne : (BitVec.truncate 32
      (if (sv == BitVec.truncate 32 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)
       else BitVec.zeroExtend 64 sv) != BitVec.zeroExtend 32 mv) = true) : False := by
  have htz (x : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
    apply BitVec.eq_of_toNat_eq; simp
  by_cases h0 : (sv == 0#32) = true
  · simp only [h0, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0] at hne
    simp only [↓reduceIte, show BitVec.truncate 32 2#64 = 2#32 from rfl, htz,
      heq] at hne
    simp at hne
  · have h0f : (sv == 0#32) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at heq
    rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, h0f] at hne
    simp only [Bool.false_eq_true, ↓reduceIte, htz, heq] at hne
    simp at hne

private theorem pack_rustVecU8_orig {block : BitVec 64 → Nat → SepProp}
    {p b : BitVec 64} {c : Nat} {bs : List (BitVec 8)}
    (hb : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ c) (h63 : c < 2 ^ 63)
    (hne : b ≠ 0#64) (hbb : b.toNat + c ≤ 2 ^ 64) (hcnz : c ≠ 0) :
    (ptsToU64 p .full (BitVec.ofNat 64 c) ∗
     ptsToU64 (p + 8#64) .full b ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo b .full bs ∗
     ptsToUninit (b + BitVec.ofNat 64 bs.length) (c - bs.length) ∗
     block b c) ⊢
    RustVecU8Own block p .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ c)
  refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp ⟨hb, hle, h63, hne, hbb⟩, emp_sepConj]
  simp only [hcnz, ↓reduceIte]; sep_perm

private theorem pack_vecProtoChain_nil_orig {block : BitVec 64 → Nat → SepProp}
    {p b : BitVec 64} {c : Nat}
    (hb : p.toNat + 24 ≤ 2 ^ 64) (hle : 0 ≤ c) (h63 : c < 2 ^ 63)
    (h104 : 104 * c < 2 ^ 63) (hne : b ≠ 0#64) (hal : b.toNat % 8 = 0)
    (hbb : b.toNat + 104 * c ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 c) ∗
     ptsToU64 (p + 8#64) .full b ∗
     ptsToU64 (p + 16#64) .full 0#64 ∗
     (if c = 0 then emp else
       LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn block b .full [] ∗
       ptsToUninit (b + 0#64) (104 * (c - 0)) ∗ block b (104 * c))) ⊢
    VecProtoChainOwn block p .full [] := by
  unfold VecProtoChainOwn
  refine Entails.trans ?_ (sepExists_intro _ c)
  refine Entails.trans ?_ (sepExists_intro _ b)
  rw [pure_eq_emp ⟨hb, hle, h63, h104, hne, hal, hbb⟩, emp_sepConj]
  simp only [List.length_nil]; sep_perm

private theorem pack_optPendingPreKey_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t40 : List (BitVec 8)}
    (hb : p.toNat + 48 ≤ 2 ^ 64) (hl : t40.length = 40) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t40) ⊢
      OptPendingPreKeyOwn block p .full none := by
  unfold OptPendingPreKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ t40)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem pack_optPendingKyber_none_orig {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {t24 : List (BitVec 8)}
    (hb : p.toNat + 32 ≤ 2 ^ 64) (hl : t24.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t24) ⊢
      OptPendingKyberOwn block p .full none := by
  unfold OptPendingKyberOwn
  refine Entails.trans ?_ (sepExists_intro _ t24)
  rw [pure_eq_emp ⟨hb, hl⟩, emp_sepConj]; exact Entails.rfl

private theorem reaches_forget_ptsTo_len' {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (n : Nat) {bs : List (BitVec 8)}
    (hsplit : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr n hlen hsplit hk

private theorem reaches_forget_keyPair {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (kp : CryptoGames.LibsignalSession.KeyPair)
    (h64 : addr.toNat + 64 ≤ 2 ^ 64)
    (hsplit : P ⊢ KeyPairAt addr .full kp ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 0x40 ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_apply_sub (reloc_keyPair .full kp addr addr h64) hsplit ?_
  sym_open_inv as ⟨bs, hbs⟩
  refine reaches_forget_ptsTo_len addr 0x40 hbs (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ hk
  sep_cancel

/-! ## 2. Live Stack State Between Clone (`+0x1c08`) and First `try_decrypt_with_state` -/

/-- Stack state left live at `+0x1c08` after `ws_stageb_clone_15a8`. -/
def WeakStatePostCloneStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (a : MdpFrontArgs)
    (pm : PreKeySignalMessage) (bobSd : ProtoSessionData) : SepProp :=
  ptsToUninit spF 0x58 ∗
  ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
  ptsToU64 (spF + 0x78#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x80#64) 0x20 ∗
  ptsToU64 (spF + 0xa0#64) .full a.ctPtr ∗
  ptsToU32 (spF + 0xa8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xac#64) 4 ∗
  ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
  ptsToUninit (spF + 0xb8#64) 0x18 ∗
  ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2c8 ∗
  ptsToU64 (spF + 0x3a0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x3a8#64) 4 ∗
  ptsToU8 (spF + 0x3ac#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3ad#64) 3 ∗
  ptsToU64 (spF + 0x3b0#64) .full (spF + 0x3ac#64) ∗
  ptsToU64 (spF + 0x3b8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3a0#64) ∗
  ptsToU64 (spF + 0x3c8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3d0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3e0#64) 0x6b0 ∗
  SessionStructureOwn m.Block (spF + 0xa90#64) .full bobSd ∗
  ptsToUninit (spF + 0xbe8#64) 0x88

/-! ## 3. Stage B Part 1a: `drop_glue<ppi>` + Fresh Bob `SessionStructure::clone` (`+0x15a8 -> +0x1c08`) -/

set_option maxHeartbeats 4000000 in
theorem ws_stageb_clone_15a8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (a : MdpFrontArgs)
    {rb0 rB : MachineRegs} {rem paB saB : Nat} {dqCt : Dfrac}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : CryptoGames.LibsignalSession.KeyPair}
    {prev : List (List (BitVec 8))} {bobSd : ProtoSessionData}
    {Keep : SepProp} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hpaB : 10000000 ≤ paB) (hsaB : 640 ≤ saB)
    (hfresh : Bug33FreshBobSd bobSd pm.message.messageVersion)
    (hspB : rB.sp = rb0.sp - 0xce0#64) (hx10 : rB.x10 = resultOkNeg2Word)
    (hx19 : rB.x19 = a.futPtr) (hx21 : rB.x21 = 0#64) (hx23 : rB.x23 = 0#64)
    (hx24 : rB.x24 = kp.preKeyId.zeroExtend 64) (hx25 : rB.x25 = 0#64)
    (hx26 : rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx28 : rB.x28 = a.cxPtr) (hx29 : rB.x29 = rb0.sp - 0x60#64)
    (hsimdB : SimdV10To15Eq rb0 rB)
    (hk : ∀ (opkWord : BitVec 64) paC saC (rC : MachineRegs),
      opkWord.truncate 32 = 0#32 →
      paB - 10000000 ≤ paC → saB - 640 ≤ saC →
      rC.sp = rb0.sp - 0xce0#64 → rC.x19 = a.futPtr →
      rC.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rC.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rC →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1c08#64)
        (ctx ∗ regsOwn rC ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some bobSd) ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
         ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
         ptsToU64 (a.futPtr + 0x2a0#64) .full
           (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
         ptsToU32 (a.futPtr + 0x2a8#64) .full pm.signedPreKeyId ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 0x52c ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         WeakStatePostCloneStack m spF a pm bobSd ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paC saC ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
      (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗
       ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       ptsToUninit spF 0x90 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
       ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
       ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
       ptsToUninit (spF + 0xc8#64) 8 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paB saB ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  rcases hfresh with ⟨⟨sc, hsc_s, hsc1, hsc2, hsc3, hsc4⟩, hrc_n, hppk_n, hpkp_n,
    h1_lo, h1_hi, h2_lo, h2_hi, h3_lo, h3_hi, h4_lo, h4_hi, h5_lo, h5_hi, hver_eq⟩
  have ⟨hsc_bnd, hsc_p, hsc_s_cost⟩ :=
    ws_chain_clone_budget sc hsc1 hsc2 hsc3 hsc4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have ⟨hbudP, hbudS⟩ := ws_vec_clone_budget
    bobSd.localIdentityPublic.length bobSd.remoteIdentityPublic.length
    bobSd.rootKey.length bobSd.aliceBaseKey.length bobSd.pqRatchetState.length
    h1_hi h2_hi h3_hi h4_hi h5_hi
  have hmax : ∀ n, n ≤ 262144 → n ≤ MAX_MALLOC_REQ := by
    intro n hn; dsimp [MAX_MALLOC_REQ]; omega
  -- Split stack scratch areas for 0x15a8..0x1c08
  have hsp_lo : ptsToUninit spF 0x90 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗
       ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x18#64) 8 ∗
       ptsToUninit (spF + 0x20#64) 4 ∗ ptsToUninit (spF + 0x24#64) 4 ∗
       ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
       ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
       ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 16 ∗
       ptsToUninit (spF + 0x58#64) 8 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
       ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x70#64) 16 ∗
       ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 8 0x88 0x90,
      split_uninit (spF + 8#64) 8 0x80 0x88,
      show (spF + 8#64) + 8#64 = spF + 0x10#64 by bv_omega,
      split_uninit (spF + 0x10#64) 8 0x78 0x80,
      show (spF + 0x10#64) + 8#64 = spF + 0x18#64 by bv_omega,
      split_uninit (spF + 0x18#64) 8 0x70 0x78,
      show (spF + 0x18#64) + 8#64 = spF + 0x20#64 by bv_omega,
      split_uninit (spF + 0x20#64) 4 0x6c 0x70,
      show (spF + 0x20#64) + 4#64 = spF + 0x24#64 by bv_omega,
      split_uninit (spF + 0x24#64) 4 0x68 0x6c,
      show (spF + 0x24#64) + 4#64 = spF + 0x28#64 by bv_omega,
      split_uninit (spF + 0x28#64) 8 0x60 0x68,
      show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by bv_omega,
      split_uninit (spF + 0x30#64) 8 0x58 0x60,
      show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega,
      split_uninit (spF + 0x38#64) 8 0x50 0x58,
      show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
      split_uninit (spF + 0x40#64) 4 0x4c 0x50,
      show (spF + 0x40#64) + 4#64 = spF + 0x44#64 by bv_omega,
      split_uninit (spF + 0x44#64) 4 0x48 0x4c,
      show (spF + 0x44#64) + 4#64 = spF + 0x48#64 by bv_omega,
      split_uninit (spF + 0x48#64) 16 0x38 0x48,
      show (spF + 0x48#64) + 16#64 = spF + 0x58#64 by bv_omega,
      split_uninit (spF + 0x58#64) 8 0x30 0x38,
      show (spF + 0x58#64) + 8#64 = spF + 0x60#64 by bv_omega,
      split_uninit (spF + 0x60#64) 8 0x28 0x30,
      show (spF + 0x60#64) + 8#64 = spF + 0x68#64 by bv_omega,
      split_uninit (spF + 0x68#64) 8 0x20 0x28,
      show (spF + 0x68#64) + 8#64 = spF + 0x70#64 by bv_omega,
      split_uninit (spF + 0x70#64) 16 0x10 0x20,
      show (spF + 0x70#64) + 16#64 = spF + 0x80#64 by bv_omega,
      split_uninit (spF + 0x80#64) 8 8 0x10,
      show (spF + 0x80#64) + 8#64 = spF + 0x88#64 by bv_omega]
  have hsp_hi : ptsToUninit (spF + 0xd8#64) 0xb98 =
      (ptsToUninit (spF + 0xd8#64) 0x2c8 ∗
       ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 4 ∗
       ptsToUninit (spF + 0x3ac#64) 1 ∗ ptsToUninit (spF + 0x3ad#64) 3 ∗
       ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗
       ptsToUninit (spF + 0x3c0#64) 8 ∗ ptsToUninit (spF + 0x3c8#64) 8 ∗
       ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 8 ∗
       ptsToUninit (spF + 0x3e0#64) 0x550 ∗
       ptsToUninit (spF + 0x930#64) 32 ∗ ptsToUninit (spF + 0x950#64) 32 ∗
       ptsToUninit (spF + 0x970#64) 32 ∗ ptsToUninit (spF + 0x990#64) 0x100 ∗
       ptsToUninit (spF + 0xa90#64) 344 ∗ ptsToUninit (spF + 0xbe8#64) 0x88) := by
    rw [split_uninit (spF + 0xd8#64) 0x2c8 0x8d0 0xb98,
      show (spF + 0xd8#64) + 0x2c8#64 = spF + 0x3a0#64 by bv_omega,
      split_uninit (spF + 0x3a0#64) 8 0x8c8 0x8d0,
      show (spF + 0x3a0#64) + 8#64 = spF + 0x3a8#64 by bv_omega,
      split_uninit (spF + 0x3a8#64) 4 0x8c4 0x8c8,
      show (spF + 0x3a8#64) + 4#64 = spF + 0x3ac#64 by bv_omega,
      split_uninit (spF + 0x3ac#64) 1 0x8c3 0x8c4,
      show (spF + 0x3ac#64) + 1#64 = spF + 0x3ad#64 by bv_omega,
      split_uninit (spF + 0x3ad#64) 3 0x8c0 0x8c3,
      show (spF + 0x3ad#64) + 3#64 = spF + 0x3b0#64 by bv_omega,
      split_uninit (spF + 0x3b0#64) 8 0x8b8 0x8c0,
      show (spF + 0x3b0#64) + 8#64 = spF + 0x3b8#64 by bv_omega,
      split_uninit (spF + 0x3b8#64) 8 0x8b0 0x8b8,
      show (spF + 0x3b8#64) + 8#64 = spF + 0x3c0#64 by bv_omega,
      split_uninit (spF + 0x3c0#64) 8 0x8a8 0x8b0,
      show (spF + 0x3c0#64) + 8#64 = spF + 0x3c8#64 by bv_omega,
      split_uninit (spF + 0x3c8#64) 8 0x8a0 0x8a8,
      show (spF + 0x3c8#64) + 8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 8 0x898 0x8a0,
      show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      split_uninit (spF + 0x3d8#64) 8 0x890 0x898,
      show (spF + 0x3d8#64) + 8#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 0x550 0x340 0x890,
      show (spF + 0x3e0#64) + 0x550#64 = spF + 0x930#64 by bv_omega,
      split_uninit (spF + 0x930#64) 32 0x320 0x340,
      show (spF + 0x930#64) + 32#64 = spF + 0x950#64 by bv_omega,
      split_uninit (spF + 0x950#64) 32 0x300 0x320,
      show (spF + 0x950#64) + 32#64 = spF + 0x970#64 by bv_omega,
      split_uninit (spF + 0x970#64) 32 0x2e0 0x300,
      show (spF + 0x970#64) + 32#64 = spF + 0x990#64 by bv_omega,
      split_uninit (spF + 0x990#64) 0x100 0x1e0 0x2e0,
      show (spF + 0x990#64) + 0x100#64 = spF + 0xa90#64 by bv_omega,
      split_uninit (spF + 0xa90#64) 344 0x88 0x1e0,
      show (spF + 0xa90#64) + 344#64 = spF + 0xbe8#64 by bv_omega]
  have h250_sp : ptsToUninit (a.futPtr + 0x250#64) 0x70 =
      (ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsToUninit (a.futPtr + 0x258#64) 8 ∗
       ptsToUninit (a.futPtr + 0x260#64) 8 ∗ ptsToUninit (a.futPtr + 0x268#64) 4 ∗
       ptsToUninit (a.futPtr + 0x26c#64) 4 ∗ ptsToUninit (a.futPtr + 0x270#64) 8 ∗
       ptsToUninit (a.futPtr + 0x278#64) 8 ∗ ptsToUninit (a.futPtr + 0x280#64) 0x18 ∗
       ptsToUninit (a.futPtr + 0x298#64) 16 ∗ ptsToUninit (a.futPtr + 0x2a8#64) 4 ∗
       ptsToUninit (a.futPtr + 0x2ac#64) 0x14) := by
    rw [split_uninit (a.futPtr + 0x250#64) 8 0x68 0x70,
      show (a.futPtr + 0x250#64) + 8#64 = a.futPtr + 0x258#64 by bv_omega,
      split_uninit (a.futPtr + 0x258#64) 8 0x60 0x68,
      show (a.futPtr + 0x258#64) + 8#64 = a.futPtr + 0x260#64 by bv_omega,
      split_uninit (a.futPtr + 0x260#64) 8 0x58 0x60,
      show (a.futPtr + 0x260#64) + 8#64 = a.futPtr + 0x268#64 by bv_omega,
      split_uninit (a.futPtr + 0x268#64) 4 0x54 0x58,
      show (a.futPtr + 0x268#64) + 4#64 = a.futPtr + 0x26c#64 by bv_omega,
      split_uninit (a.futPtr + 0x26c#64) 4 0x50 0x54,
      show (a.futPtr + 0x26c#64) + 4#64 = a.futPtr + 0x270#64 by bv_omega,
      split_uninit (a.futPtr + 0x270#64) 8 0x48 0x50,
      show (a.futPtr + 0x270#64) + 8#64 = a.futPtr + 0x278#64 by bv_omega,
      split_uninit (a.futPtr + 0x278#64) 8 0x40 0x48,
      show (a.futPtr + 0x278#64) + 8#64 = a.futPtr + 0x280#64 by bv_omega,
      split_uninit (a.futPtr + 0x280#64) 0x18 0x28 0x40,
      show (a.futPtr + 0x280#64) + 0x18#64 = a.futPtr + 0x298#64 by bv_omega,
      split_uninit (a.futPtr + 0x298#64) 16 0x18 0x28,
      show (a.futPtr + 0x298#64) + 16#64 = a.futPtr + 0x2a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x2a8#64) 4 0x14 0x18,
      show (a.futPtr + 0x2a8#64) + 4#64 = a.futPtr + 0x2ac#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hsp_hi]
  sep_rw [Entails.of_eq h250_sp]
  -- Unpack MdpPpiEnv, SessionRecordRawOwn + bobSd, MdpArgsBlock, PreKeySignalMessageOwn
  dsimp only [MdpPpiEnv]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨hrec_bnd, hss_bnd⟩
  rw [hsc_s, hrc_n, hppk_n, hpkp_n]
  dsimp only [RustVecU8Own, VecProtoChainOwn, OptProtoChainOwn,
    OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, cRc, bRc, c4, b4, c5, b5,
    ppkT40, pkpT24,
    hb1_h, h1_le, h1_63, hb1_ne, hb1_bnd,
    hb2_h, h2_le, h2_63, hb2_ne, hb2_bnd,
    hb3_h, h3_le, h3_63, hb3_ne, hb3_bnd,
    hbRc_h, hRc_le, hRc_63, hRc_104, hbRc_ne, hbRc_al, hbRc_bnd,
    hb4_h, h4_le, h4_63, hb4_ne, hb4_bnd,
    hb5_h, h5_le, h5_63, hb5_ne, hb5_bnd,
    hppk_bnd, hppk_40, hpkp_bnd, hpkp_24⟩
  have hc1_nz : c1 ≠ 0 := by omega
  have hc2_nz : c2 ≠ 0 := by omega
  have hc3_nz : c3 ≠ 0 := by omega
  have hc4_nz : c4 ≠ 0 := by omega
  have hc5_nz : c5 ≠ 0 := by omega
  have hlen1_mod : (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat =
      bobSd.localIdentityPublic.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen2_mod : (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat =
      bobSd.remoteIdentityPublic.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen3_mod : (BitVec.ofNat 64 bobSd.rootKey.length).toNat =
      bobSd.rootKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen4_mod : (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat =
      bobSd.aliceBaseKey.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen5_mod : (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat =
      bobSd.pqRatchetState.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hc1_nz, hc2_nz, hc3_nz, hc4_nz, hc5_nz, ↓reduceIte,
    BitVec.add_assoc, BitVec.reduceAdd]
  have hreg_join := ptsToU32_regIds_eq (a.futPtr + 0x248#64) bobSd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_join
  sep_rw [Entails.of_eq hreg_join]
  dsimp only [MdpArgsBlock, PreKeySignalMessageOwn]
  sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn]
  sym_open_inv as ⟨pad7Sm, hsm_bnd, hpad7Sm⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmb_pair := ptsToU64_pair_eq (a.futPtr + 0x70#64) a.ctPtr a.remoteAddrPtr
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmb_pair
  sep_rw [Entails.of_eq hmb_pair]
  -- Step 1a: wsMdpWin_15a8 (0x15a8..0x172c)
  refine reaches_with_wsMdp wsMdpWin_15a8 0x15a8 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0
  have _ := hven0 wsMdpWin_15a8.id 0x58
  have _ := hven0 wsMdpWin_15a8.id 0x160
  have _ := hven0 wsMdpWin_15a8.id 0x16c
  have _ := hven0 wsMdpWin_15a8.id 0x180
  rw [regs_eq_of_fields rB
    { rB with
      sp := spF, x10 := resultOkNeg2Word, x19 := a.futPtr, x21 := 0#64,
      x23 := 0#64, x24 := kp.preKeyId.zeroExtend 64, x25 := 0#64,
      x26 := spF + 0x370#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hspB) (h10 := hx10) (h19 := hx19) (h21 := hx21) (h23 := hx23)
    (h24 := hx24) (h25 := hx25) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x58
  have hppi_addr : (a.futPtr + 0x398#64) + 0x15a#64 = a.futPtr + 0x4f2#64 := by bv_omega
  have hppi_rem : 48 ≤ rem := by omega
  sym_call (liftWsMdpAtomOk wsMdpWin_15a8 0x15a8 (by decide)
    (ws_drop_glue_ppi_noop_ok (a.futPtr + 0x398#64) .full 1#8 hctx))
  sym_bind_regs rPpi; have hcsPpi := ‹CalleeSavedPreserved _ _›
  have hsimdPpi : SimdV10To15Eq rb0 rPpi :=
    simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdB) hcsPpi)
  sym_steps to 0xc0
  let opkWord : BitVec 64 :=
    0#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 56 - 1) * 2 ^ 8) |||
      ((0#64 ||| rB.x22 <<< 32) >>> 8 &&& BitVec.ofNat 64 (2 ^ 56 - 1)) <<< 8
  have hopk32 : opkWord.truncate 32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [opkWord]
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi]; intro _ _ hge; omega
  let kyberWord : BitVec 64 := 1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)
  have hkyb_eq :
      (1#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 32 - 1) * 2 ^ 32) |||
        (kp.preKeyId.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32) = kyberWord := by
    dsimp only [kyberWord]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h32 : i < 32
      · simp [h0, h32, hi]
      · simp [h0, h32, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega]
  have h258_join : (ptsToU64 (a.futPtr + 0x258#64) .full opkWord ∗
      ptsToU64 (a.futPtr + 0x260#64) .full
      (1#64 &&& ~~~BitVec.ofNat 64 ((2 ^ 32 - 1) * 2 ^ 32) |||
        (kp.preKeyId.zeroExtend 64 &&& BitVec.ofNat 64 (2 ^ 32 - 1)) <<< 32)) =
      ptsTo (a.futPtr + 0x258#64) .full (leBytes64 opkWord ++ leBytes64 kyberWord) := by
    rw [hkyb_eq]
    have hp := ptsToU64_pair_eq (a.futPtr + 0x258#64) opkWord kyberWord
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp; exact hp
  sep_rw [Entails.of_eq h258_join]
  -- Prepare stack slots overwritten in 0x1668..0x172c
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_
  have ha8_sp := split_uninit (spF + 0xa8#64) 4 4 8
  have hc0_sp := split_uninit (spF + 0xc0#64) 4 4 8
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha8_sp hc0_sp
  sep_rw [Entails.of_eq ha8_sp]; sep_rw [Entails.of_eq hc0_sp]
  sym_steps to 0x144; sym_branch hbr_none
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero h1_63) hbr_none)
  · sym_steps to 0x158; sym_branch hbr_l1z
    · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l1z; omega
    · sym_steps
      have hshim_rem : 0 ≤ rem := Nat.zero_le _
      have halloc_rem : m.mallocStackNeed ≤ rem := by omega
      have hmc_rem : 0 ≤ rem := Nat.zero_le _
      sym_call (liftWsMdpSymOk wsMdpWin_15a8 0x15a8 (hrts.rust_no_alloc_shim_ok hrt))
      sym_bind_regs rS1; have hcsS1 := ‹CalleeSavedPreserved _ _›
      have hsimdS1 : SimdV10To15Eq rb0 rS1 :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdPpi) hcsS1)
      sym_steps
      have hal1_p : 1 ≤ (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ∧
          (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ paB ∧
          mallocSlotsCost (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ saB := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ⟨h1_lo, hmax _ (by omega), by decide, h1_lo, by omega, by omega⟩
      sym_call (liftWsMdpSymOk wsMdpWin_15a8 0x15a8 (hrts.rust_alloc_ok m paB saB hrt hm))
      sym_bind_regs rA1; have hcsA1 := ‹CalleeSavedPreserved _ _›
      have hsimdA1 : SimdV10To15Eq rb0 rA1 :=
        simdV10To15Eq_upd (simdV10To15Eq_step hsimdS1 hcsA1)
      rw [hlen1_mod]
      refine Reaches.assert_pure
        (φ := rA1.x0 ≠ 0#64 ∧ rA1.x0.toNat % 16 = 0 ∧
          rA1.x0.toNat + bobSd.localIdentityPublic.length ≤ Arm64.USER_VA_LIMIT ∧
          rA1.x0.toNat + bobSd.localIdentityPublic.length ≤ 2 ^ 64)
        (by sep_cancel) fun ⟨ho1_ne, _, _, ho1_bnd⟩ => ?_
      sym_branch hoom1
      · exact False.elim (ho1_ne (beq_iff_eq.mp hoom1))
      · sym_steps
        have hmc1_len : bobSd.localIdentityPublic.length =
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hmc1_dst : rA1.x0.toNat +
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ 2 ^ 64 := by
          rw [← hmc1_len]; exact ho1_bnd
        have hmc1_src : b1.toNat +
            (BitVec.ofNat 64 bobSd.localIdentityPublic.length).toNat ≤ 2 ^ 64 := by
          rw [← hmc1_len]; omega
        sym_call (liftWsMdpSymOk wsMdpWin_15a8 0x15a8
          (bug33_memcpy_uninit_ok .full bobSd.localIdentityPublic hrtPl hrt))
        sym_bind_regs rM1; have hcsM1 := ‹CalleeSavedPreserved _ _›
        have hsimdM1 : SimdV10To15Eq rb0 rM1 :=
          simdV10To15Eq_upd (simdV10To15Eq_step hsimdA1 hcsM1)
        sym_steps; sym_bind_regs r1858
        exit_ws3a_to ctx 0x1858#64
        -- Step 1b: wsMdpWin_1858 (0x1858..0x19cc -> 0x1a18)
        let pa1 := paB - mallocPhysCost bobSd.localIdentityPublic.length
        let sa1 := saB - mallocSlotsCost bobSd.localIdentityPublic.length
        refine reaches_with_wsMdp wsMdpWin_1858 0x1858 0 hven hctx (by decide) rfl
          (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
        have _ := hcode1
        have _ := hven1 wsMdpWin_1858.id 0x10
        have _ := hven1 wsMdpWin_1858.id 0x1c
        have _ := hven1 wsMdpWin_1858.id 0x30
        have _ := hven1 wsMdpWin_1858.id 0x4c
        have _ := hven1 wsMdpWin_1858.id 0x58
        have _ := hven1 wsMdpWin_1858.id 0x6c
        have _ := hven1 wsMdpWin_1858.id 0x98
        sym_steps to 0x8; sym_branch hbr_l2z
        · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l2z; omega
        · sym_steps
          sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858 (hrts.rust_no_alloc_shim_ok hrt))
          sym_bind_regs rS2; have hcsS2 := ‹CalleeSavedPreserved _ _›
          have hsimdS2 : SimdV10To15Eq rb0 rS2 :=
            simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdM1) hcsS2)
          sym_steps
          have hal2_p : 1 ≤ (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ∧
              (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ∧
              mallocPhysCost (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ pa1 ∧
              mallocSlotsCost (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ sa1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact ⟨h2_lo, hmax _ (by omega), by decide, h2_lo, by omega, by omega⟩
          sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858 (hrts.rust_alloc_ok m pa1 sa1 hrt hm))
          sym_bind_regs rA2; have hcsA2 := ‹CalleeSavedPreserved _ _›
          have hsimdA2 : SimdV10To15Eq rb0 rA2 :=
            simdV10To15Eq_upd (simdV10To15Eq_step hsimdS2 hcsA2)
          rw [hlen2_mod]
          refine Reaches.assert_pure
            (φ := rA2.x0 ≠ 0#64 ∧ rA2.x0.toNat % 16 = 0 ∧
              rA2.x0.toNat + bobSd.remoteIdentityPublic.length ≤ Arm64.USER_VA_LIMIT ∧
              rA2.x0.toNat + bobSd.remoteIdentityPublic.length ≤ 2 ^ 64)
            (by sep_cancel) fun ⟨ho2_ne, _, _, ho2_bnd⟩ => ?_
          sym_branch hoom2
          · exact False.elim (ho2_ne (beq_iff_eq.mp hoom2))
          · sym_steps
            have hmc2_len : bobSd.remoteIdentityPublic.length =
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hmc2_dst : rA2.x0.toNat +
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ 2 ^ 64 := by
              rw [← hmc2_len]; exact ho2_bnd
            have hmc2_src : b2.toNat +
                (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length).toNat ≤ 2 ^ 64 := by
              rw [← hmc2_len]; omega
            sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858
              (bug33_memcpy_uninit_ok .full bobSd.remoteIdentityPublic hrtPl hrt))
            sym_bind_regs rM2; have hcsM2 := ‹CalleeSavedPreserved _ _›
            have hsimdM2 : SimdV10To15Eq rb0 rM2 :=
              simdV10To15Eq_upd (simdV10To15Eq_step hsimdA2 hcsM2)
            let pa2 := pa1 - mallocPhysCost bobSd.remoteIdentityPublic.length
            let sa2 := sa1 - mallocSlotsCost bobSd.remoteIdentityPublic.length
            sym_steps to 0x44; sym_branch hbr_l3z
            · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l3z; omega
            · sym_steps
              sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858 (hrts.rust_no_alloc_shim_ok hrt))
              sym_bind_regs rS3; have hcsS3 := ‹CalleeSavedPreserved _ _›
              have hsimdS3 : SimdV10To15Eq rb0 rS3 :=
                simdV10To15Eq_upd (simdV10To15Eq_step hsimdM2 hcsS3)
              sym_steps
              have hal3_p : 1 ≤ (BitVec.ofNat 64 bobSd.rootKey.length).toNat ∧
                  (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ MAX_MALLOC_REQ ∧
                  (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                  (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.rootKey.length).toNat ∧
                  mallocPhysCost (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ pa2 ∧
                  mallocSlotsCost (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ sa2 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact ⟨h3_lo, hmax _ (by omega), by decide, h3_lo, by omega, by omega⟩
              sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858 (hrts.rust_alloc_ok m pa2 sa2 hrt hm))
              sym_bind_regs rA3; have hcsA3 := ‹CalleeSavedPreserved _ _›
              have hsimdA3 : SimdV10To15Eq rb0 rA3 :=
                simdV10To15Eq_upd (simdV10To15Eq_step hsimdS3 hcsA3)
              rw [hlen3_mod]
              refine Reaches.assert_pure
                (φ := rA3.x0 ≠ 0#64 ∧ rA3.x0.toNat % 16 = 0 ∧
                  rA3.x0.toNat + bobSd.rootKey.length ≤ Arm64.USER_VA_LIMIT ∧
                  rA3.x0.toNat + bobSd.rootKey.length ≤ 2 ^ 64)
                (by sep_cancel) fun ⟨ho3_ne, _, _, ho3_bnd⟩ => ?_
              sym_branch hoom3
              · exact False.elim (ho3_ne (beq_iff_eq.mp hoom3))
              · sym_steps
                have hmc3_len : bobSd.rootKey.length =
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hmc3_dst : rA3.x0.toNat +
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ 2 ^ 64 := by
                  rw [← hmc3_len]; exact ho3_bnd
                have hmc3_src : b3.toNat +
                    (BitVec.ofNat 64 bobSd.rootKey.length).toNat ≤ 2 ^ 64 := by
                  rw [← hmc3_len]; omega
                sym_call (liftWsMdpSymOk wsMdpWin_1858 0x1858
                  (bug33_memcpy_uninit_ok .full bobSd.rootKey hrtPl hrt))
                sym_bind_regs rM3; have hcsM3 := ‹CalleeSavedPreserved _ _›
                have hsimdM3 : SimdV10To15Eq rb0 rM3 :=
                  simdV10To15Eq_upd (simdV10To15Eq_step hsimdA3 hcsM3)
                refine reaches_apply_sub
                  (ws_protoChain_peek_word0 (block := m.Block)
                    (p := a.futPtr + 0x188#64) (sc := sc))
                  (by sep_frame; exact Entails.rfl) ?_
                sym_open_inv as ⟨scW0, hscW0_ne⟩
                sym_steps to 0x90
                · refine reaches_apply_sub
                    (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x188#64) .full scW0)
                      (ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc))
                    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                  let pa3a := pa2 - mallocPhysCost bobSd.rootKey.length
                  let sa3a := sa2 - mallocSlotsCost bobSd.rootKey.length
                  have h3e0_sp := split_uninit (spF + 0x3e0#64) 104 0x4e8 0x550
                  sep_rw [Entails.of_eq h3e0_sp]
                  sym_steps
                  have hch_p : (spF + 0x3e0#64).toNat + 104 ≤ 2 ^ 64 ∧
                      ProtoChainCloneBounded sc ∧
                      SMALL_POOL_ENTRY_PHYS + amortizedProtoChainClonePhys sc ≤ pa3a ∧
                      SMALL_POOL_ENTRY_SLOTS + amortizedProtoChainCloneSlots sc ≤ sa3a :=
                    ⟨by bv_omega, hsc_bnd, by omega, by omega⟩
                  sym_call (liftWsMdpAtomOk wsMdpWin_1858 0x1858 (by decide)
                    (ws_chain_clone_of_pool m hpool m.Block (spF + 0x3e0#64)
                      (a.futPtr + 0x188#64) .full sc pa3a sa3a))
                  sym_bind_regs rCh; have hcsCh := ‹CalleeSavedPreserved _ _›
                  have hsimdCh : SimdV10To15Eq rb0 rCh :=
                    simdV10To15Eq_upd (simdV10To15Eq_step hsimdM3 hcsCh)
                  refine reaches_apply_sub
                    (reloc_protoChain m.Block .full sc (spF + 0x3e0#64)
                      (spF + 0xb20#64) (by bv_omega))
                    (by sep_frame; exact Entails.rfl) ?_
                  sym_open_inv as ⟨bsSc, hbsSc_len⟩
                  obtain ⟨scW, scQ1, scQ2, scQ3, scQ4, scQ5, scQ6, hsc_w⟩ :=
                    ws_split_ptsTo_104_words hbsSc_len
                  have hsc_sp := hsc_w (spF + 0x3e0#64)
                  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_sp
                  sep_rw [Entails.of_eq hsc_sp]
                  have hx26_ch : rCh.x26 = spF + 0x370#64 := by
                    simp only [rCh]
                  rw [regs_eq_of_fields rCh { rCh with x26 := spF + 0x370#64 }
                    (h26 := hx26_ch)]
                  sym_steps; sym_bind_regs r1a18
                  exit_ws3a_to ctx 0x1a18#64
                  sep_rw [Entails.of_eq hsc_sp.symm]
                  refine reaches_forget_ptsTo_len (spF + 0x3e0#64) 104 hbsSc_len
                    (by sep_frame; exact Entails.rfl) ?_
                  refine reaches_merge_uninit (spF + 0x3e0#64) 104 0x4e8 (by decide)
                    (by sep_frame; exact Entails.rfl) ?_
                  -- Step 1c: wsMdpWin_19d4 entered at +0x44 (0x1a18..0x1b0c)
                  let pa3 := pa3a - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys sc
                  let sa3 := sa3a - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots sc
                  refine reaches_with_wsMdp wsMdpWin_19d4 0x19d4 0x44 hven hctx (by decide) rfl
                    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
                  have _ := hcode2
                  have _ := hven2 wsMdpWin_19d4.id 0xc8
                  have _ := hven2 wsMdpWin_19d4.id 0xd4
                  have _ := hven2 wsMdpWin_19d4.id 0xec
                  have _ := hven2 wsMdpWin_19d4.id 0x108
                  have _ := hven2 wsMdpWin_19d4.id 0x114
                  have _ := hven2 wsMdpWin_19d4.id 0x128
                  sym_steps to 0xc0; sym_branch hbr_l4z
                  · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l4z; omega
                  · sym_steps
                    sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4 (hrts.rust_no_alloc_shim_ok hrt))
                    sym_bind_regs rS4; have hcsS4 := ‹CalleeSavedPreserved _ _›
                    have hsimdS4 : SimdV10To15Eq rb0 rS4 :=
                      simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdCh) hcsS4)
                    sym_steps
                    have hal4_p : 1 ≤ (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ∧
                        (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ MAX_MALLOC_REQ ∧
                        (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                        (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ∧
                        mallocPhysCost (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ pa3 ∧
                        mallocSlotsCost (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ sa3 := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      exact ⟨h4_lo, hmax _ (by omega), by decide, h4_lo, by omega, by omega⟩
                    sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4 (hrts.rust_alloc_ok m pa3 sa3 hrt hm))
                    sym_bind_regs rA4; have hcsA4 := ‹CalleeSavedPreserved _ _›
                    have hsimdA4 : SimdV10To15Eq rb0 rA4 :=
                      simdV10To15Eq_upd (simdV10To15Eq_step hsimdS4 hcsA4)
                    rw [hlen4_mod]
                    refine Reaches.assert_pure
                      (φ := rA4.x0 ≠ 0#64 ∧ rA4.x0.toNat % 16 = 0 ∧
                        rA4.x0.toNat + bobSd.aliceBaseKey.length ≤ Arm64.USER_VA_LIMIT ∧
                        rA4.x0.toNat + bobSd.aliceBaseKey.length ≤ 2 ^ 64)
                      (by sep_cancel) fun ⟨ho4_ne, _, _, ho4_bnd⟩ => ?_
                    sym_branch hoom4
                    · exact False.elim (ho4_ne (beq_iff_eq.mp hoom4))
                    · sym_steps
                      have hmc4_len : bobSd.aliceBaseKey.length =
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat := by
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      have hmc4_dst : rA4.x0.toNat +
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ 2 ^ 64 := by
                        rw [← hmc4_len]; exact ho4_bnd
                      have hmc4_src : b4.toNat +
                          (BitVec.ofNat 64 bobSd.aliceBaseKey.length).toNat ≤ 2 ^ 64 := by
                        rw [← hmc4_len]; omega
                      sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4
                        (bug33_memcpy_uninit_ok .full bobSd.aliceBaseKey hrtPl hrt))
                      sym_bind_regs rM4; have hcsM4 := ‹CalleeSavedPreserved _ _›
                      have hsimdM4 : SimdV10To15Eq rb0 rM4 :=
                        simdV10To15Eq_upd (simdV10To15Eq_step hsimdA4 hcsM4)
                      let pa4 := pa3 - mallocPhysCost bobSd.aliceBaseKey.length
                      let sa4 := sa3 - mallocSlotsCost bobSd.aliceBaseKey.length
                      sym_steps to 0x100; sym_branch hbr_l5z
                      · have := (ofNat64_eq_zero_iff (by omega)).mp hbr_l5z; omega
                      · sym_steps
                        sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4 (hrts.rust_no_alloc_shim_ok hrt))
                        sym_bind_regs rS5; have hcsS5 := ‹CalleeSavedPreserved _ _›
                        have hsimdS5 : SimdV10To15Eq rb0 rS5 :=
                          simdV10To15Eq_upd (simdV10To15Eq_step hsimdM4 hcsS5)
                        sym_steps
                        have hal5_p : 1 ≤ (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ∧
                            (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ MAX_MALLOC_REQ ∧
                            (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
                            (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ∧
                            mallocPhysCost (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ pa4 ∧
                            mallocSlotsCost (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ sa4 := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          exact ⟨h5_lo, hmax _ (by omega), by decide, h5_lo, by omega, by omega⟩
                        sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4 (hrts.rust_alloc_ok m pa4 sa4 hrt hm))
                        sym_bind_regs rA5; have hcsA5 := ‹CalleeSavedPreserved _ _›
                        have hsimdA5 : SimdV10To15Eq rb0 rA5 :=
                          simdV10To15Eq_upd (simdV10To15Eq_step hsimdS5 hcsA5)
                        rw [hlen5_mod]
                        refine Reaches.assert_pure
                          (φ := rA5.x0 ≠ 0#64 ∧ rA5.x0.toNat % 16 = 0 ∧
                            rA5.x0.toNat + bobSd.pqRatchetState.length ≤ Arm64.USER_VA_LIMIT ∧
                            rA5.x0.toNat + bobSd.pqRatchetState.length ≤ 2 ^ 64)
                          (by sep_cancel) fun ⟨ho5_ne, _, _, ho5_bnd⟩ => ?_
                        sym_branch hoom5
                        · exact False.elim (ho5_ne (beq_iff_eq.mp hoom5))
                        · sym_steps
                          have hmc5_len : bobSd.pqRatchetState.length =
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          have hmc5_dst : rA5.x0.toNat +
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ 2 ^ 64 := by
                            rw [← hmc5_len]; exact ho5_bnd
                          have hmc5_src : b5.toNat +
                              (BitVec.ofNat 64 bobSd.pqRatchetState.length).toNat ≤ 2 ^ 64 := by
                            rw [← hmc5_len]; omega
                          sym_call (liftWsMdpSymOk wsMdpWin_19d4 0x19d4
                            (bug33_memcpy_uninit_ok .full bobSd.pqRatchetState hrtPl hrt))
                          sym_bind_regs rM5; have hcsM5 := ‹CalleeSavedPreserved _ _›
                          have hsimdM5 : SimdV10To15Eq rb0 rM5 :=
                            simdV10To15Eq_upd (simdV10To15Eq_step hsimdA5 hcsM5)
                          sym_steps; sym_bind_regs r1b10
                          exit_ws3a_to ctx 0x1b10#64
                          -- Step 1d: wsMdpWin_1b10 (0x1b10..0x1c08, pack cloned bobSd at spF+0xa90)
                          sep_rw [Entails.of_eq (ws_split_uninit_a90 spF)]
                          refine reaches_materialize_uninit (spF + 8#64) 8
                            (by sep_frame; exact Entails.rfl) fun u08 hu08 => ?_
                          refine reaches_materialize_uninit (spF + 0x10#64) 8
                            (by sep_frame; exact Entails.rfl) fun u10 hu10 => ?_
                          refine reaches_materialize_uninit (spF + 0x18#64) 8
                            (by sep_frame; exact Entails.rfl) fun u18 hu18 => ?_
                          refine reaches_materialize_uninit (spF + 0x20#64) 4
                            (by sep_frame; exact Entails.rfl) fun u20 hu20 => ?_
                          refine reaches_materialize_uninit (spF + 0x24#64) 4
                            (by sep_frame; exact Entails.rfl) fun u24 hu24 => ?_
                          refine reaches_materialize_uninit (spF + 0x28#64) 8
                            (by sep_frame; exact Entails.rfl) fun u28 hu28 => ?_
                          refine reaches_materialize_uninit (spF + 0xbb4#64) 4
                            (by sep_frame; exact Entails.rfl) fun pPpk huPpk => ?_
                          refine reaches_materialize_uninit (spF + 0xbd4#64) 4
                            (by sep_frame; exact Entails.rfl) fun pPkp huPkp => ?_
                          have hp30 := ptsToU64_pair_eq (spF + 0x30#64) scW rA3.x0
                          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp30
                          sep_rw [Entails.of_eq hp30]
                          refine reaches_with_wsMdp wsMdpWin_1b10 0x1b10 0 hven hctx
                            (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
                          have _ := hcode3
                          sym_steps to 0xf4; sym_branch hver_ne
                          · exfalso
                            exact ver_check_contra bobSd.sessionVersion pm.message.messageVersion
                              hver_eq hver_ne
                          · sym_bind_regs rC
                            exit_ws3a_to ctx 0x1c08#64
                            -- Pack cloned SessionStructureOwn at spF + 0xa90
                            have hsc_out := (hsc_w (spF + 0xb20#64)).symm
                            dsimp only [ptsToU64, ptsToU128] at hsc_out
                            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsc_out
                            have hpack_clone :
                                (ptsTo (spF + 0xa90#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
                                 ptsTo (spF + 0xa98#64) .full (leBytes64 rA1.x0) ∗
                                 ptsTo (spF + 0xaa0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.localIdentityPublic.length)) ∗
                                 ptsTo rA1.x0 .full bobSd.localIdentityPublic ∗ m.Block rA1.x0 bobSd.localIdentityPublic.length ∗
                                 ptsTo (spF + 0xaa8#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
                                 ptsTo (spF + 0xab0#64) .full (leBytes64 rA2.x0) ∗
                                 ptsTo (spF + 0xab8#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)) ∗
                                 ptsTo rA2.x0 .full bobSd.remoteIdentityPublic ∗ m.Block rA2.x0 bobSd.remoteIdentityPublic.length ∗
                                 ptsTo (spF + 0xac0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
                                 ptsTo (spF + 0xac8#64) .full (leBytes64 rA3.x0) ∗
                                 ptsTo (spF + 0xad0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.rootKey.length)) ∗
                                 ptsTo rA3.x0 .full bobSd.rootKey ∗ m.Block rA3.x0 bobSd.rootKey.length ∗
                                 ptsTo (spF + 0xad8#64) .full (leBytes64 0#64) ∗
                                 ptsTo (spF + 0xae0#64) .full (leBytes64 8#64) ∗
                                 ptsTo (spF + 0xae8#64) .full (leBytes64 0#64) ∗
                                 ptsTo (spF + 0xaf0#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
                                 ptsTo (spF + 0xaf8#64) .full (leBytes64 rA4.x0) ∗
                                 ptsTo (spF + 0xb00#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.aliceBaseKey.length)) ∗
                                 ptsTo rA4.x0 .full bobSd.aliceBaseKey ∗ m.Block rA4.x0 bobSd.aliceBaseKey.length ∗
                                 ptsTo (spF + 0xb08#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
                                 ptsTo (spF + 0xb10#64) .full (leBytes64 rA5.x0) ∗
                                 ptsTo (spF + 0xb18#64) .full (leBytes64 (BitVec.ofNat 64 bobSd.pqRatchetState.length)) ∗
                                 ptsTo rA5.x0 .full bobSd.pqRatchetState ∗ m.Block rA5.x0 bobSd.pqRatchetState.length ∗
                                 ptsTo (spF + 0xb20#64) .full bsSc ∗
                                 (ptsTo (spF + 0xb20#64) .full bsSc -∗ ProtoChainOwn m.Block (spF + 0xb20#64) .full sc) ∗
                                 ptsTo (spF + 0xb88#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xb90#64) .full (leBytes64 (word64OfBytesLE u18 0)) ∗
                                 ptsTo (spF + 0xb98#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xba0#64) .full (leBytes32 (word32OfBytesLE u28 0)) ∗
                                 ptsTo (spF + 0xba4#64) .full (leBytes32 (word32OfBytesLE u28 4)) ∗
                                 ptsTo (spF + 0xba8#64) .full (leBytes64 (word64OfBytesLE u10 0)) ∗
                                 ptsTo (spF + 0xbb0#64) .full (leBytes32 (word32OfBytesLE u24 0)) ∗
                                 ptsTo (spF + 0xbb4#64) .full pPpk ∗
                                 ptsTo (spF + 0xbb8#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xbc0#64) .full (leBytes64 (word64OfBytesLE u08 0)) ∗
                                 ptsTo (spF + 0xbc8#64) .full (leBytes64 (-1#64)) ∗
                                 ptsTo (spF + 0xbd0#64) .full (leBytes32 (word32OfBytesLE u20 0)) ∗
                                 ptsTo (spF + 0xbd4#64) .full pPkp ∗
                                 ptsTo (spF + 0xbd8#64) .full (leBytes32 bobSd.sessionVersion) ∗
                                 ptsTo (spF + 0xbdc#64) .full (leBytes32 bobSd.previousCounter) ∗
                                 ptsTo (spF + 0xbe0#64) .full (leBytes64 (regIdWord bobSd))) ⊢
                                SessionStructureOwn m.Block (spF + 0xa90#64) .full bobSd := by
                              unfold SessionStructureOwn
                              rw [pure_eq_emp (by bv_omega), emp_sepConj, hsc_s, hrc_n, hppk_n, hpkp_n]
                              have hreg_out := ptsToU32_regIds_eq ((spF + 0xa90#64) + 0x150#64) bobSd
                              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg_out ⊢
                              rw [hreg_out]
                              have hv1 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xa90#64) (bufPtr := rA1.x0)
                                (by bv_omega) h1_lo (by omega) ho1_ne ho1_bnd
                              have hv2 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xaa8#64) (bufPtr := rA2.x0)
                                (by bv_omega) h2_lo (by omega) ho2_ne ho2_bnd
                              have hv3 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xac0#64) (bufPtr := rA3.x0)
                                (by bv_omega) h3_lo (by omega) ho3_ne ho3_bnd
                              have hrc := pack_vecProtoChain_nil (block := m.Block)
                                (hdrPtr := spF + 0xad8#64) (by bv_omega)
                              have hv4 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xaf0#64) (bufPtr := rA4.x0)
                                (by bv_omega) h4_lo (by omega) ho4_ne ho4_bnd
                              have hv5 := pack_rustVecU8_exact (block := m.Block)
                                (hdrPtr := spF + 0xb08#64) (bufPtr := rA5.x0)
                                (by bv_omega) h5_lo (by omega) ho5_ne ho5_bnd
                              have hsc := sepImp_mp_swap
                                (ptsTo (spF + 0xb20#64) .full bsSc)
                                (ProtoChainOwn m.Block (spF + 0xb20#64) .full sc)
                              have hppk := pack_optPendingPreKey_none (block := m.Block)
                                (p := spF + 0xb88#64)
                                (w8 := word64OfBytesLE u18 0) (w16 := -1#64)
                                (w24 := word32OfBytesLE u28 0) (w28 := word32OfBytesLE u28 4)
                                (w32 := word64OfBytesLE u10 0) (w40 := word32OfBytesLE u24 0)
                                (pad4 := pPpk) (by bv_omega) huPpk
                              have hpkp := pack_optPendingKyber_none (block := m.Block)
                                (p := spF + 0xbb8#64)
                                (w8 := word64OfBytesLE u08 0) (w16 := -1#64)
                                (w24 := word32OfBytesLE u20 0) (pad4 := pPkp) (by bv_omega) huPkp
                              dsimp only [ptsToU64, ptsToU32, ptsToU128, vecNoneNicheWord, OptProtoChainOwn]
                                at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                at hv1 hv2 hv3 hrc hv4 hv5 hsc hppk hpkp ⊢
                              sep_rw [hv1, hv2, hv3, hrc, hv4, hv5, hsc, hppk, hpkp]; sep_perm
                            have hd8_eq : rM5.simd.v8.truncate 64 = regIdWord bobSd := by
                              rw [hcsM5.d8_eq, hcsA5.d8_eq, hcsS5.d8_eq, hcsM4.d8_eq,
                                hcsA4.d8_eq, hcsS4.d8_eq]
                              simp
                            rw [hd8_eq]
                            sep_rw [Entails.of_eq hsc_out]
                            refine reaches_apply_sub hpack_clone (by sep_frame; exact Entails.rfl) ?_
                            -- Repack original SessionRecordRawOwn at a.futPtr + 0xe0
                            have hrepack_rec :
                                (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full prev ∗
                                 ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 c1) ∗
                                 ptsToU64 (a.futPtr + 0x100#64) .full b1 ∗
                                 ptsToU64 (a.futPtr + 0x108#64) .full (BitVec.ofNat 64 bobSd.localIdentityPublic.length) ∗
                                 ptsTo b1 .full bobSd.localIdentityPublic ∗
                                 ptsToUninit (b1 + BitVec.ofNat 64 bobSd.localIdentityPublic.length)
                                   (c1 - bobSd.localIdentityPublic.length) ∗ m.Block b1 c1 ∗
                                 ptsToU64 (a.futPtr + 0x110#64) .full (BitVec.ofNat 64 c2) ∗
                                 ptsToU64 (a.futPtr + 0x118#64) .full b2 ∗
                                 ptsToU64 (a.futPtr + 0x120#64) .full (BitVec.ofNat 64 bobSd.remoteIdentityPublic.length) ∗
                                 ptsTo b2 .full bobSd.remoteIdentityPublic ∗
                                 ptsToUninit (b2 + BitVec.ofNat 64 bobSd.remoteIdentityPublic.length)
                                   (c2 - bobSd.remoteIdentityPublic.length) ∗ m.Block b2 c2 ∗
                                 ptsToU64 (a.futPtr + 0x128#64) .full (BitVec.ofNat 64 c3) ∗
                                 ptsToU64 (a.futPtr + 0x130#64) .full b3 ∗
                                 ptsToU64 (a.futPtr + 0x138#64) .full (BitVec.ofNat 64 bobSd.rootKey.length) ∗
                                 ptsTo b3 .full bobSd.rootKey ∗
                                 ptsToUninit (b3 + BitVec.ofNat 64 bobSd.rootKey.length)
                                   (c3 - bobSd.rootKey.length) ∗ m.Block b3 c3 ∗
                                 ptsToU64 (a.futPtr + 0x140#64) .full (BitVec.ofNat 64 cRc) ∗
                                 ptsToU64 (a.futPtr + 0x148#64) .full bRc ∗
                                 ptsToU64 (a.futPtr + 0x150#64) .full 0#64 ∗
                                 (if cRc = 0 then emp else
                                   LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainSliceOwn m.Block bRc .full [] ∗
                                   ptsToUninit (bRc + 0#64) (104 * (cRc - 0)) ∗ m.Block bRc (104 * cRc)) ∗
                                 ptsToU64 (a.futPtr + 0x158#64) .full (BitVec.ofNat 64 c4) ∗
                                 ptsToU64 (a.futPtr + 0x160#64) .full b4 ∗
                                 ptsToU64 (a.futPtr + 0x168#64) .full (BitVec.ofNat 64 bobSd.aliceBaseKey.length) ∗
                                 ptsTo b4 .full bobSd.aliceBaseKey ∗
                                 ptsToUninit (b4 + BitVec.ofNat 64 bobSd.aliceBaseKey.length)
                                   (c4 - bobSd.aliceBaseKey.length) ∗ m.Block b4 c4 ∗
                                 ptsToU64 (a.futPtr + 0x170#64) .full (BitVec.ofNat 64 c5) ∗
                                 ptsToU64 (a.futPtr + 0x178#64) .full b5 ∗
                                 ptsToU64 (a.futPtr + 0x180#64) .full (BitVec.ofNat 64 bobSd.pqRatchetState.length) ∗
                                 ptsTo b5 .full bobSd.pqRatchetState ∗
                                 ptsToUninit (b5 + BitVec.ofNat 64 bobSd.pqRatchetState.length)
                                   (c5 - bobSd.pqRatchetState.length) ∗ m.Block b5 c5 ∗
                                 ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc ∗
                                 ptsToU64 (a.futPtr + 0x1f0#64) .full (-1#64) ∗
                                 ptsTo (a.futPtr + 0x1f8#64) .full ppkT40 ∗
                                 ptsToU64 (a.futPtr + 0x220#64) .full (-1#64) ∗
                                 ptsTo (a.futPtr + 0x228#64) .full pkpT24 ∗
                                 ptsToU32 (a.futPtr + 0x240#64) .full bobSd.sessionVersion ∗
                                 ptsToU32 (a.futPtr + 0x244#64) .full bobSd.previousCounter ∗
                                 ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord bobSd)) ⊢
                                SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some bobSd) := by
                              dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
                              rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega,
                                pure_eq_emp hrec_bnd, emp_sepConj, pure_eq_emp hss_bnd,
                                hsc_s, hrc_n, hppk_n, hpkp_n]
                              simp only [emp_sepConj, OptProtoChainOwn]
                              have hrg := ptsToU32_regIds_eq ((a.futPtr + 0xf8#64) + 0x150#64) bobSd
                              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrg ⊢; rw [hrg]
                              have hr1 := pack_rustVecU8_orig (block := m.Block)
                                hb1_h h1_le h1_63 hb1_ne hb1_bnd hc1_nz
                              have hr2 := pack_rustVecU8_orig (block := m.Block)
                                hb2_h h2_le h2_63 hb2_ne hb2_bnd hc2_nz
                              have hr3 := pack_rustVecU8_orig (block := m.Block)
                                hb3_h h3_le h3_63 hb3_ne hb3_bnd hc3_nz
                              have hrRc := pack_vecProtoChain_nil_orig (block := m.Block)
                                hbRc_h hRc_le hRc_63 hRc_104 hbRc_ne hbRc_al hbRc_bnd
                              have hr4 := pack_rustVecU8_orig (block := m.Block)
                                hb4_h h4_le h4_63 hb4_ne hb4_bnd hc4_nz
                              have hr5 := pack_rustVecU8_orig (block := m.Block)
                                hb5_h h5_le h5_63 hb5_ne hb5_bnd hc5_nz
                              have hrPpk := pack_optPendingPreKey_none_orig (block := m.Block)
                                hppk_bnd hppk_40
                              have hrPkp := pack_optPendingKyber_none_orig (block := m.Block)
                                hpkp_bnd hpkp_24
                              simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                at hr1 hr2 hr3 hrRc hr4 hr5 hrPpk hrPkp ⊢
                              sep_rw [hr1, hr2, hr3, hrRc, hr4, hr5, hrPpk, hrPkp]; sep_perm
                            refine reaches_apply_sub hrepack_rec
                              (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            -- Repack PreKeySignalMessageOwn and MdpArgsBlock
                            have hrepack_pm :
                                (RustVecU8Own m.Block a.ctPtr dqCt pm.message.pqRatchet ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x28#64) dqCt pm.message.serialized ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.OptBoxSliceOwn m.Block (a.ctPtr + 0x58#64) dqCt innerAddrs ∗
                                 ptsToU32 (a.ctPtr + 0x68#64) dqCt pm.message.counter ∗
                                 ptsToU32 (a.ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
                                 ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗
                                 ptsTo (a.ctPtr + 0x71#64) dqCt pad7Sm ∗
                                 LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
                                 LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
                                 LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
                                 ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
                                 ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
                                 ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
                                 ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
                                PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
                              unfold PreKeySignalMessageOwn
                              have hsm : (RustVecU8Own m.Block a.ctPtr dqCt pm.message.pqRatchet ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x18#64) dqCt pm.message.ciphertext ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x28#64) dqCt pm.message.serialized ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0x38#64) dqCt pm.message.senderRatchetKey ∗
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.OptBoxSliceOwn m.Block (a.ctPtr + 0x58#64) dqCt innerAddrs ∗
                                  ptsToU32 (a.ctPtr + 0x68#64) dqCt pm.message.counter ∗
                                  ptsToU32 (a.ctPtr + 0x6c#64) dqCt pm.message.previousCounter ∗
                                  ptsToU8 (a.ctPtr + 0x70#64) dqCt pm.message.messageVersion ∗
                                  ptsTo (a.ctPtr + 0x71#64) dqCt pad7Sm) ⊢
                                  LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs := by
                                unfold LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn
                                refine Entails.trans ?_ (sepExists_intro _ pad7Sm)
                                rw [pure_eq_emp ⟨hsm_bnd, hpad7Sm⟩, emp_sepConj]; exact Entails.rfl
                              refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
                              rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]
                              sep_rw [hsm]; sep_perm
                            refine reaches_apply_sub hrepack_pm
                              (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
                            sep_rw [Entails.of_eq hmb_pair.symm]
                            -- Split [a.futPtr + 0x298..0x2a8] into opkWord + kyberWord
                            have h298_split :
                                ptsTo (a.futPtr + 0x298#64) .full
                                  (leBytes128 (kyberWord ++ opkWord)) =
                                (ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
                                 ptsToU64 (a.futPtr + 0x2a0#64) .full kyberWord) := by
                              rw [AtomSep.Pure.leBytes128_append]
                              have hp := (ptsToU64_pair_eq (a.futPtr + 0x298#64) opkWord kyberWord).symm
                              simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp; exact hp
                            sep_rw [Entails.of_eq h298_split]
                            -- Split [spF + 0x70..0x80] into remoteAddrPtr + localAddrPtr
                            have h70_split := (ptsToU64_pair_eq (spF + 0x70#64) a.remoteAddrPtr a.localAddrPtr).symm
                            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h70_split
                            sep_rw [Entails.of_eq h70_split]
                            -- Forget scratch stack slots and merge into WeakStatePostCloneStack
                            sep_rw [Entails.of_eq hp30.symm]
                            refine reaches_forget_ptsTo_len (spF + 8#64) 8 hu08 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x10#64) 8 hu10 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x18#64) 8 hu18 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x20#64) 4 hu20 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x24#64) 4 hu24 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len (spF + 0x28#64) 8 hu28 (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x30#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x38#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (spF + 0x44#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x48#64) 16 (by sep_frame; exact Entails.rfl)
                              (by simp [AtomSep.Pure.leBytes64_length]) ?_
                            refine reaches_forget_u64 (spF + 0x80#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0x90#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (spF + 0xb8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (spF + 0xc0#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x930#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x950#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            refine reaches_forget_ptsTo_len' (spF + 0x970#64) 32 (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
                            -- Forget a.futPtr + 0x250..0x298 and 0x2ac..0x7d8
                            refine reaches_forget_u64 (a.futPtr + 0x250#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_ptsTo_len' (a.futPtr + 0x258#64) 16 (by sep_frame; exact Entails.rfl)
                              (by simp [AtomSep.Pure.leBytes64_length]) ?_
                            refine reaches_forget_u32 (a.futPtr + 0x268#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u32 (a.futPtr + 0x26c#64) _ (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x270#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x278#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x330#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x388#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u8 (a.futPtr + 0x390#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_keyPair (a.futPtr + 0x398#64) ourSpkKp (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x3f8#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x400#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x408#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x410#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x418#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x420#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x468#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x470#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x478#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u64 (a.futPtr + 0x480#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u8 (a.futPtr + 0x4f1#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_forget_u8 (a.futPtr + 0x4f2#64) _ (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
                            -- Merge a.futPtr + 0x250..0x298 (0x48)
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x250#64) 48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            -- Merge a.futPtr + 0x2ac..0x7d8 (0x52c)
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x14 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x15 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1c 0x68 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x84 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x8c 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0xdc 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0xe4 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0xe5 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0xec 0x40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x12c 0x20 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x14c 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x154 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x15c 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x164 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x16c 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x174 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x17c 0x40 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1bc 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1c4 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1cc 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1d4 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x1dc 0x69 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x245 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x246 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (a.futPtr + 0x2ac#64) 0x247 0x2e5 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            -- Merge spF uninit ranges
                            refine reaches_merge_uninit spF 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 32 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 36 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 64 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 68 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit spF 72 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x80#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x80#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x80#64) 24 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xb8#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xb8#64) 12 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3e0#64) 0x550 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3e0#64) 0x570 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3e0#64) 0x590 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            refine reaches_merge_uninit (spF + 0x3e0#64) 0x5b0 0x100 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
                            exact Reaches.mono_pre
                              (by dsimp only [WeakStatePostCloneStack, MdpArgsBlock, kyberWord,
                                    ptsToU64, ptsToU32, ptsToU8, spF]
                                  rw [show a.futPtr + 248#64 - 24#64 = a.futPtr + 224#64 by bv_omega,
                                    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
                                    show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#8 from rfl]
                                  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
                                  sep_perm)
                              (hk opkWord
                                (pa4 - mallocPhysCost bobSd.pqRatchetState.length)
                                (sa4 - mallocSlotsCost bobSd.pqRatchetState.length) rC
                                hopk32 (by omega) (by omega) rfl rfl rfl rfl
                                (simdV10To15Eq_upd hsimdM5))

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
