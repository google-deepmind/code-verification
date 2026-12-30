/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import BugInjection.Proofs.Computational.PrekeyReject.MdpKit
import BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms

/-!
# `Natural/Bug35` `message_decrypt_prekey` Stage B Clone (`+0x08a0` → `+0x1554`)

Proves Bug35's inlined `SessionStructure::clone` on the existing-session fast path
(`+0x08a0` → `+0x1554`) using a `CliHrmLoadedCtx`-free `Bug35SmallPool` backed by
`SmallClonePoolHeap`, ending right at the call to `try_decrypt_with_state`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  GName Dfrac SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  Reaches ReachesAt StackBelow emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsToUninit_zero emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepImp_intro sepImp_mp
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecVecU8Own ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn
  OptSessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame abiCallOk_frame_conseq)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeySignalMessageOwn)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots amortizedChainSliceClonePhys
  amortizedChainSliceCloneSlots amortizedVecChainClonePhys amortizedVecChainCloneSlots
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost
  optPendingKyberCloneSlotsCost amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (
  amortizedProtoChainCloneSpec amortizedProtoChainCloneSpec_frameX16
  amortizedProtoChainCloneSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SmallClonePool (
  SmallClonePoolHeap smallClonePoolHeap_mono enter_smallClonePool exit_smallClonePool
  rust_alloc_std_small_pool_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub ss_cap_ne_neg1
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ClonedVecParts)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_contradict_false reaches_mat_uninit ptsToU64_pair_eq
  ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure reloc_protoChain
  clonedVecParts_nonempty pack_clonedVecParts max_malloc_req_lt_pow63
  pack_rustVecU8Src alloc_u8_pure memcpy_u8_pure
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (sepImp_mp_swap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  MdpArgsBlock
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  ptsToU32_pair_eq regIdWord ptsToU32_regIds_eq uninit_merge
  Words96At Pairs96At Words104At ptsTo_eq_words96 ptsTo_eq_pairs96 ptsTo_eq_words104
  unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap
  ppkIdBytes ppkIdField_eq_u32_pair ClonedOptPpkParts pack_clonedOptPpkParts
  ClonedOptPkpParts pack_clonedOptPkpParts
)
open BugInjection.Proofs.Computational.PrekeyReject.MdpKit (
  zext128_trunc64 reaches_forget_at regs_eq_of_fields simdV10To15Eq_upd split_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomAddr)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekeySubAtoms (
  bug35MdpClosureAtom bug35ChainCloneAtomId
  b35Win05b8Atom b35Win05b8Atom_ok b35Win0d18Atom b35Win0d18Atom_ok
  b35Win1370Atom b35Win1370Atom_ok
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey1 (
  Bug35DecPrekeyPlacement Bug35DecPrekeyCtx b35_memcpy_uninit_ok
  bug35_chain_clone_small_pool_ok liftB35SymOk liftB35AtomOk reaches_with_b35Sub
)
open BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey2 (
  MdpFrontArgs B35FrontArgsValid B35StageBPre exit_b35Sub
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  amortizedProtoChainCloneSpec_frameX16 amortizedProtoChainCloneSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

/-! ## 1. `CliHrmLoadedCtx`-Free Small Clone Pool Interface & Post-Clone State -/

/-- `CliHrmLoadedCtx`-free small-allocation pool interface for Bug35's `SessionStructure::clone`. -/
structure Bug35SmallPoolFor (PoolHeap : Nat → Nat → SepProp)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  mono : ∀ {pa' pa0 sa' sa0}, pa' ≤ pa0 → sa' ≤ sa0 → PoolHeap pa0 sa0 ⊢ PoolHeap pa' sa'
  enter : ∀ pa sa,
    m.Heap (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢ PoolHeap pa sa
  exit : ∀ pa sa, PoolHeap pa sa ⊢ m.Heap pa sa
  alloc_std_ok : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec PoolHeap m.Block pa sa m.mallocStackNeed)
  chain_clone_ok : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
    AbiCallOk onExit (pl.atomAddr bug35ChainCloneAtomId) ctx
      (amortizedProtoChainCloneSpec PoolHeap m.Block srcBlock sretPtr srcPtr dq ch
        pa sa m.mallocStackNeed)

@[expose] def Bug35SmallPool (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∃ PoolHeap : Nat → Nat → SepProp, Bug35SmallPoolFor PoolHeap onExit pl ctx m

theorem bug35SmallPool_of_mkMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hplM : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ).Ctx) :
    Bug35SmallPool onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) :=
  ⟨SmallClonePoolHeap γ pl,
   { mono := smallClonePoolHeap_mono
     enter := enter_smallClonePool γ pl
     exit := exit_smallClonePool γ pl
     alloc_std_ok := fun pa sa =>
       rust_alloc_std_small_pool_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
         secureByte γ hpl.hrm.runtime hrt hm pa sa
     chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
       bug35_chain_clone_small_pool_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
         srcBlock sretPtr srcPtr dq ch pa sa hpl hctx hrt hm }⟩

theorem bug35SmallPool_withFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hp : Bug35SmallPool onExit pl ctx m) (R : SepProp) :
    Bug35SmallPool onExit pl ctx (mallocngWithFrame m R) := by
  rcases hp with ⟨PoolHeap, hpFor⟩
  refine ⟨fun pa sa => PoolHeap pa sa ∗ R,
    { mono := fun hp' hs' => sepConj_mono_left R (hpFor.mono hp' hs')
      enter := fun pa sa => sepConj_mono_left R (hpFor.enter pa sa)
      exit := fun pa sa => sepConj_mono_left R (hpFor.exit pa sa)
      alloc_std_ok := fun pa sa =>
        abiCallOk_frame_conseq R (hpFor.alloc_std_ok pa sa) (Nat.le_refl _)
          (fun _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq (by dsimp only [rdlAllocSpec, mallocngWithFrame]; sep_perm))
      chain_clone_ok := fun srcBlock sretPtr srcPtr dq ch pa sa =>
        abiCallOk_frame_conseq R (hpFor.chain_clone_ok srcBlock sretPtr srcPtr dq ch pa sa)
          (Nat.le_refl _)
          (fun _ => Entails.of_eq
            (by dsimp only [amortizedProtoChainCloneSpec, mallocngWithFrame]; sep_perm))
          (fun _ _ => Entails.of_eq
            (by dsimp only [amortizedProtoChainCloneSpec, mallocngWithFrame]; sep_perm)) }⟩

/-- Spatial state of `bug35MdpClosureAtom` at `+0x1554#64` (right after `SessionStructure::clone`
and version check, ready for `try_decrypt_with_state`). -/
@[expose] def B35PostClonePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 rb : MachineRegs)
    (rem pa sa : Nat) (dqCt : Dfrac) (pm : PreKeySignalMessage)
    (innerAddrs : Option (List (BitVec 8))) (sd : ProtoSessionData)
    (ctx Frame : SepProp) : SepProp :=
  let spF := rb0.sp - 0xcf0#64
  ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
  ptsToU32 (a.futPtr + 0x298#64) .full 2#32 ∗
  ptsToUninit (a.futPtr + 0x29c#64) 0x24 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
  ptsToUninit (a.futPtr + 0x2c1#64) 0x4cf ∗
  PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
  ptsToUninit spF 0x60 ∗
  ptsToU64 (spF + 0x60#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (spF + 0x70#64) 0x18 ∗
  ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x90#64) 0x10 ∗
  ptsToU64 (spF + 0xa0#64) .full a.remoteAddrPtr ∗
  ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xbc#64) 0xc ∗
  ptsToU64 (spF + 0xc8#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd8#64) 0x2d8 ∗
  ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗
  ptsToUninit (spF + 0x3b8#64) 4 ∗
  ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗
  ptsToUninit (spF + 0x3bd#64) 0x1b ∗
  ptsToU64 (spF + 0x3d8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x3e0#64) .full 8#64 ∗
  ptsToU64 (spF + 0x3e8#64) .full 0#64 ∗
  ptsToUninit (spF + 0x3f0#64) 0x6b0 ∗
  SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗
  ptsToUninit (spF + 0xbf8#64) 0x88 ∗
  MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame

/-! ## 2. Local Helpers & Exit Macro -/

local macro "exit_b35_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_b35Sub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]; try rfl)))

private theorem unpack_rustVecU8_full (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hne0 : bs.length ≠ 0) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ (cap : Nat) (buf : BitVec 64),
        ⌜cap < 2 ^ 63 ∧ buf.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs ∗
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full buf ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo buf .full bs) -∗
          RustVecU8Own block p .full bs) := by
  conv => lhs; unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ptsToU64 p .full _ ∗ ptsToU64 (p + 8#64) .full buf ∗
        ptsToU64 (p + 16#64) .full _ ∗ ptsTo buf .full bs ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro ?_)))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full)
    (cap := cap) (bs := bs) ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

private theorem unpack_vecProtoChain_singleton (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rc0 : ProtoChainData) :
    VecProtoChainOwn block p .full [rc0] ⊢
      ∃ₛ (rcCap : Nat) (rcSrcBuf : BitVec 64),
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
          rcSrcBuf ≠ 0#64 ∧ rcSrcBuf.toNat % 8 = 0 ∧ rcSrcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcSrcBuf ∗
        ptsToU64 (p + 16#64) .full 1#64 ∗ ProtoChainOwn block rcSrcBuf .full rc0 ∗
        ptsToUninit (rcSrcBuf + 104#64) (104 * (rcCap - 1)) ∗ block rcSrcBuf (104 * rcCap) := by
  dsimp only [VecProtoChainOwn, ProtoChainSliceOwn]
  refine sepExists_elim fun rcCap => sepExists_elim fun rcSrcBuf =>
    pure_sepConj_elim_left fun hp => ?_
  have hcNe : rcCap ≠ 0 := by dsimp only [List.length_cons, List.length_nil] at hp; omega
  simp only [hcNe, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.mul_one, sepConj_emp] at hp ⊢
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
  exact pure_sepConj_intro_left hp (by sep_perm)

private theorem pack_vecProtoChain_singleton (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rcCap : Nat) (rcSrcBuf : BitVec 64) (rc0 : ProtoChainData)
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ 1 ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
      rcSrcBuf ≠ 0#64 ∧ rcSrcBuf.toNat % 8 = 0 ∧ rcSrcBuf.toNat + 104 * rcCap ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcSrcBuf ∗
      ptsToU64 (p + 16#64) .full 1#64 ∗ ProtoChainOwn block rcSrcBuf .full rc0 ∗
      ptsToUninit (rcSrcBuf + 104#64) (104 * (rcCap - 1)) ∗ block rcSrcBuf (104 * rcCap)) ⊢
    VecProtoChainOwn block p .full [rc0] := by
  dsimp only [VecProtoChainOwn, ProtoChainSliceOwn]
  have hcNe : rcCap ≠ 0 := by omega
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
  simp only [hcNe, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.mul_one, sepConj_emp]
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem unpack_optPpk_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (hp24 : p.toNat + 48 ≤ 2 ^ 64 → (p + 24#64).toNat + 8 ≤ 2 ^ 64) :
    OptPendingPreKeyOwn block p .full (some ppk) ⊢
      ∃ₛ (padOpt padEnd : List (BitVec 8)),
        ⌜p.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
          Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True)⌝ ∗
        RustVecU8Own block p .full ppk.baseKey ∗
        ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
        ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
        ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
        ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
        ptsTo (p + 0x2c#64) .full padEnd := by
  conv => lhs; unfold OptPendingPreKeyOwn
  refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpE⟩ => ?_
  have h24 := hp24 hb48
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [Option.elim]
    rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine sepExists_elim fun padId => ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜padId.length = 4⌝ ∗ _)
      (pure_sepConj_elim_left fun hpI => ?_)
    refine Entails.trans ?_ (sepExists_intro _ padId)
    refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hb48, hpE, hpI⟩, emp_sepConj]
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) none padId h24 hpI
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    sep_rw [Entails.of_eq hid]; sep_perm
  · simp only [Option.elim]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hb48, hpE, trivial⟩, emp_sepConj]
    have hid := ppkIdField_eq_u32_pair (p + 0x18#64) (some id) [] h24 trivial
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    sep_rw [Entails.of_eq hid]; sep_perm

private theorem pack_optPpk_some (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (ppk : ProtoPendingPreKeyData) (padOpt padEnd : List (BitVec 8))
    (hb48 : p.toNat + 48 ≤ 2 ^ 64) (hpE : padEnd.length = 4)
    (hpO : Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True)) :
    (RustVecU8Own block p .full ppk.baseKey ∗
      ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
      ptsToU32 (p + 0x1c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
      ptsToU64 (p + 0x20#64) .full ppk.timestamp ∗
      ptsToU32 (p + 0x28#64) .full ppk.signedPreKeyId ∗
      ptsTo (p + 0x2c#64) .full padEnd) ⊢
    OptPendingPreKeyOwn block p .full (some ppk) := by
  have h24 : (p + 0x18#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  unfold OptPendingPreKeyOwn
  refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hb48, hpE⟩, emp_sepConj]
  rcases hpk : ppk.preKeyId with _ | id
  · simp only [hpk, Option.elim] at hpO ⊢
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) none padOpt h24 hpO).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    sep_rw [Entails.of_eq hid]
    have hex : (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsTo (p + 0x1c#64) .full padOpt) ⊢
        ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
          ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsTo (p + 0x1c#64) .full padId := by
      refine Entails.trans ?_ (sepExists_intro _ padOpt)
      rw [pure_eq_emp hpO, emp_sepConj]; exact Entails.rfl
    sep_rw [hex]; sep_perm
  · simp only [hpk] at hpO ⊢
    have hid := (ppkIdField_eq_u32_pair (p + 0x18#64) (some id) padOpt h24 trivial).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
    sep_rw [Entails.of_eq hid]; sep_perm

private theorem ptsTo_eq_words104_ldp (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 104) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE (bs.take 96) 0) ∗
        ptsTo (p + 0x10#64) .full
          (leBytes128 (word128OfBytesLE ((bs.take 96).drop 0x10) 0) ++
            leBytes128 (word128OfBytesLE ((bs.take 96).drop 0x20) 0)) ∗
        ptsTo (p + 0x30#64) .full
          (leBytes128 (word128OfBytesLE ((bs.take 96).drop 0x30) 0) ++
            leBytes128 (word128OfBytesLE ((bs.take 96).drop 0x40) 0)) ∗
        ptsToU128 (p + 0x50#64) .full (word128OfBytesLE ((bs.take 96).drop 0x50) 0) ∗
        ptsToU64 (p + 0x60#64) .full (word64OfBytesLE (bs.drop 0x60) 0)) := by
  rw [ptsTo_eq_words104 p hl]; dsimp only [Words104At, Words96At]
  have h1 := ptsToU128_pair_eq (p + 0x10#64) (word128OfBytesLE ((bs.take 96).drop 0x10) 0)
    (word128OfBytesLE ((bs.take 96).drop 0x20) 0)
  have h2 := ptsToU128_pair_eq (p + 0x30#64) (word128OfBytesLE ((bs.take 96).drop 0x30) 0)
    (word128OfBytesLE ((bs.take 96).drop 0x40) 0)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h1, ← h2]; sep_perm

/-! ## 3. Part 1 (`+0x08a0` → `+0x0d98`): `localIdentityPublic`, `remoteIdentityPublic`, `rootKey` -/

private def b35Part1Phys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey

private def b35Part1Slots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey

set_option maxHeartbeats 500000 in
private theorem b35_clone_part1 {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (hpool : Bug35SmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (ha : B35FrontArgsValid a)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (h1ne : sd.localIdentityPublic ≠ []) (h2ne : sd.remoteIdentityPublic ≠ [])
    (h3ne : sd.rootKey ≠ [])
    (hpa : b35Part1Phys sd ≤ pa) (hsa : b35Part1Slots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx24 : rb.x24 = spF + 0x380#64) (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x08a0#64)
      (pl.atomAddr bug35MdpClosureAtom.id + 0x0d98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0xc0#64) 8 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗ PoolHeap pa sa)
      (∃ₛ (r3 : MachineRegs) (o1 o2 o3 : BitVec 64),
        ⌜r3.sp = spF ∧ r3.x19 = a.futPtr ∧ r3.x20 = sd.sessionVersion.zeroExtend 64 ∧
          r3.x22 = spF + 0x940#64 ∧ r3.x23 = BitVec.ofNat 64 sd.rootKey.length ∧
          r3.x24 = spF + 0x380#64 ∧ r3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧
          r3.x26 = o1 ∧ r3.x27 = spF + 0x220#64 ∧
          r3.x28 = BitVec.ofNat 64 sd.remoteIdentityPublic.length ∧
          r3.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r3⌝ ∗
        regsOwn r3 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU64 (spF + 0x38#64) .full o3 ∗ ptsToU64 (spF + 0xc0#64) .full o2 ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        PoolHeap (pa - b35Part1Phys sd) (sa - b35Part1Slots sd)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨hm1, hm2, hm3, _⟩
  have h10 : sd.localIdentityPublic.length ≠ 0 := by intro h; exact h1ne (List.eq_nil_of_length_eq_zero h)
  have h20 : sd.remoteIdentityPublic.length ≠ 0 := by intro h; exact h2ne (List.eq_nil_of_length_eq_zero h)
  have h30 : sd.rootKey.length ≠ 0 := by intro h; exact h3ne (List.eq_nil_of_length_eq_zero h)
  have hfut_bnd : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
  let pa1 := pa - vecU8ClonePhysCost sd.localIdentityPublic
  let sa1 := sa - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic
  let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  let pa3 := pa2 - vecU8ClonePhysCost sd.rootKey
  let sa3 := sa2 - vecU8CloneSlotsCost sd.rootKey
  -- Step 1.1: localIdentityPublic (`+0x08a0` -> `+0x0d18`)
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
  sym_open_inv as ⟨b1, hbnd1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b35Sub b35Win05b8Atom 0x5b8 0x2e8 hpl hctx b35Win05b8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub1 hven1 => ?_
  have _ := hsub1; have _ := hven1 b35Win05b8Atom.id 0x2fc
  have _ := hven1 b35Win05b8Atom.id 0x308; have _ := hven1 b35Win05b8Atom.id 0x31c
  have _ := hsp_al; have _ := hrem
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x24 := spF + 0x380#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h24 := hx24)]
  sym_steps; sym_branch hbr1
  · exfalso; exact h10 ((ofNat64_eq_zero_iff (by omega)).mp hbr1)
  · sym_steps; sym_call (liftB35SymOk b35Win05b8Atom 0x5b8 hshim0)
    have hcs1a := ‹CalleeSavedPreserved _ _›
    have hs1a := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1a
    sym_steps
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1
      (by dsimp only [b35Part1Phys, vecU8ClonePhysCost] at hpa ⊢; simp only [h10, ↓reduceIte] at hpa ⊢; omega)
      (by dsimp only [b35Part1Slots, vecU8CloneSlotsCost] at hsa ⊢; simp only [h10, ↓reduceIte] at hsa ⊢; omega)
    sym_call (liftB35SymOk b35Win05b8Atom 0x5b8 (hpool.alloc_std_ok pa sa))
    have hcs1b := ‹CalleeSavedPreserved _ _›; have hs1b := simdV10To15Eq_step hs1a hcs1b
    sym_branch hbr1_oom
    · simp only [beq_iff_eq] at hbr1_oom
      simp only [hbr1_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length)
        (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
      sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm1 ho1Bnd hbnd1
      sym_call (liftB35SymOk b35Win05b8Atom 0x5b8
        (b35_memcpy_uninit_ok .full sd.localIdentityPublic hpl hctx))
      have hcs1c := ‹CalleeSavedPreserved _ _›; have hs1c := simdV10To15Eq_step hs1b hcs1c
      sym_steps; sym_bind_regs r1; exit_b35_to ctx 0x0d18#64
      have hp1 : pa - mallocPhysCost sd.localIdentityPublic.length = pa1 := by
        simp [pa1, vecU8ClonePhysCost, h10]
      have hs1_eq : sa - mallocSlotsCost sd.localIdentityPublic.length = sa1 := by
        simp [sa1, vecU8CloneSlotsCost, h10]
      rw [hp1, hs1_eq]
      refine reaches_apply_sub
        (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 (by omega) ho1Ne ho1Bnd)
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      -- Step 1.2 & 1.3: remoteIdentityPublic + rootKey (`+0x0d18` -> `+0x0d98`)
      sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
      sym_open_inv as ⟨b2, hbnd2⟩
      sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
      sym_open_inv as ⟨b3, hbnd3⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_b35Sub b35Win0d18Atom 0xd18 0 hpl hctx b35Win0d18Atom_ok rfl
        (by sep_frame; exact Entails.rfl) fun [_] hsub2 hven2 => ?_
      have _ := hsub2; have _ := hven2 b35Win0d18Atom.id 0x14
      have _ := hven2 b35Win0d18Atom.id 0x20; have _ := hven2 b35Win0d18Atom.id 0x34
      have _ := hven2 b35Win0d18Atom.id 0x50; have _ := hven2 b35Win0d18Atom.id 0x5c
      have _ := hven2 b35Win0d18Atom.id 0x70
      have hr1_sp : r1.sp = spF := rfl; have hr1_19 : r1.x19 = a.futPtr := rfl
      have hr1_20 : r1.x20 = sd.sessionVersion.zeroExtend 64 := rfl
      have hr1_24 : r1.x24 = spF + 0x380#64 := rfl
      have hr1_25 : r1.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length := rfl
      have hr1_26 : r1.x26 = o1 := rfl; have hr1_29 : r1.x29 = rb.x29 := rfl
      have hs1_r1 : SimdV10To15Eq rb0 r1 := simdV10To15Eq_upd hs1c
      clear_value r1
      rw [regs_eq_of_fields r1 ({ r1 with
          sp := spF, x19 := a.futPtr, x20 := sd.sessionVersion.zeroExtend 64,
          x24 := spF + 0x380#64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length,
          x26 := o1, x29 := rb.x29 })
        (hsp := hr1_sp) (h19 := hr1_19) (h20 := hr1_20) (h24 := hr1_24) (h25 := hr1_25)
        (h26 := hr1_26) (h29 := hr1_29)]
      sym_steps; sym_branch hbr2
      · exfalso; exact h20 ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
      · sym_steps; sym_call (liftB35SymOk b35Win0d18Atom 0xd18 hshim0)
        have hcs2a := ‹CalleeSavedPreserved _ _›
        have hs2a := simdV10To15Eq_step (simdV10To15Eq_upd hs1_r1) hcs2a
        sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2
          (by dsimp only [pa1, b35Part1Phys, vecU8ClonePhysCost] at hpa ⊢; simp only [h20, ↓reduceIte] at hpa ⊢; omega)
          (by dsimp only [sa1, b35Part1Slots, vecU8CloneSlotsCost] at hsa ⊢; simp only [h20, ↓reduceIte] at hsa ⊢; omega)
        sym_call (liftB35SymOk b35Win0d18Atom 0xd18 (hpool.alloc_std_ok pa1 sa1))
        have hcs2b := ‹CalleeSavedPreserved _ _›; have hs2b := simdV10To15Eq_step hs2a hcs2b
        sym_branch hbr2_oom
        · simp only [beq_iff_eq] at hbr2_oom
          simp only [hbr2_oom, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length)
            (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
          sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm2 ho2Bnd hbnd2
          sym_call (liftB35SymOk b35Win0d18Atom 0xd18
            (b35_memcpy_uninit_ok .full sd.remoteIdentityPublic hpl hctx))
          have hcs2c := ‹CalleeSavedPreserved _ _›; have hs2c := simdV10To15Eq_step hs2b hcs2c
          have hp2 : pa1 - mallocPhysCost sd.remoteIdentityPublic.length = pa2 := by
            simp [pa2, vecU8ClonePhysCost, h20]
          have hs2_eq : sa1 - mallocSlotsCost sd.remoteIdentityPublic.length = sa2 := by
            simp [sa2, vecU8CloneSlotsCost, h20]
          rw [hp2, hs2_eq]
          sym_steps; sym_branch hbr3
          · exfalso; exact h30 ((ofNat64_eq_zero_iff (by omega)).mp hbr3)
          · sym_steps; sym_call (liftB35SymOk b35Win0d18Atom 0xd18 hshim0)
            have hcs3a := ‹CalleeSavedPreserved _ _›
            have hs3a := simdV10To15Eq_step (simdV10To15Eq_upd hs2c) hcs3a
            sym_steps
            obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3
              (by dsimp only [pa2, pa1, b35Part1Phys, vecU8ClonePhysCost] at hpa ⊢; simp only [h30, ↓reduceIte] at hpa ⊢; omega)
              (by dsimp only [sa2, sa1, b35Part1Slots, vecU8CloneSlotsCost] at hsa ⊢; simp only [h30, ↓reduceIte] at hsa ⊢; omega)
            sym_call (liftB35SymOk b35Win0d18Atom 0xd18 (hpool.alloc_std_ok pa2 sa2))
            have hcs3b := ‹CalleeSavedPreserved _ _›; have hs3b := simdV10To15Eq_step hs3a hcs3b
            sym_branch hbr3_oom
            · simp only [beq_iff_eq] at hbr3_oom
              simp only [hbr3_oom, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
              refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length)
                (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
              sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm3 ho3Bnd hbnd3
              sym_call (liftB35SymOk b35Win0d18Atom 0xd18
                (b35_memcpy_uninit_ok .full sd.rootKey hpl hctx))
              have hcs3c := ‹CalleeSavedPreserved _ _›; have hs3c := simdV10To15Eq_step hs3b hcs3c
              sym_steps to 0x80; sym_bind_regs r3; exit_b35_to ctx 0x0d98#64
              have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa - b35Part1Phys sd := by
                dsimp only [pa2, pa1, b35Part1Phys, vecU8ClonePhysCost]
                simp only [h30, ↓reduceIte]; omega
              have hs3_eq : sa2 - mallocSlotsCost sd.rootKey.length = sa - b35Part1Slots sd := by
                dsimp only [sa2, sa1, b35Part1Slots, vecU8CloneSlotsCost]
                simp only [h30, ↓reduceIte]; omega
              rw [hp3, hs3_eq]
              refine reaches_apply_sub
                (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 (by omega) ho2Ne ho2Bnd)
                (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
              refine reaches_apply_sub
                (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 (by omega) ho3Ne ho3Bnd)
                (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
              exact Reaches.mono_pre
                (by refine Entails.trans ?_ (sepExists_intro _ r3)
                    refine Entails.trans ?_ (sepExists_intro _ o1)
                    refine Entails.trans ?_ (sepExists_intro _ o2)
                    refine Entails.trans ?_ (sepExists_intro _ o3)
                    rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        simdV10To15Eq_upd hs3c⟩, emp_sepConj]
                    dsimp only [ptsToU64]; sep_cancel)
                (Reaches.refl _ _ _)

/-! ## 4. Part 2 (`+0x0d98` → `+0x1370`): `senderChain`, `receiverChains = [rc0]`, `pendingPreKey` -/

private def b35Part2Phys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains +
  optPendingPreKeyClonePhysCost sd.pendingPreKey

private def b35Part2Slots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains +
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey

set_option maxHeartbeats 500000 in
private theorem b35_clone_part2 {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (hpool : Bug35SmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF o1 : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    {sc rc0 : ProtoChainData} {ppk : ProtoPendingPreKeyData}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (ha : B35FrontArgsValid a)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc0])
    (hppk_eq : sd.pendingPreKey = some ppk) (hppk_ne : ppk.baseKey ≠ [])
    (hpa : b35Part2Phys sd ≤ pa) (hsa : b35Part2Slots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = sd.sessionVersion.zeroExtend 64) (hx22 : rb.x22 = spF + 0x940#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 sd.rootKey.length) (hx24 : rb.x24 = spF + 0x380#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length) (hx26 : rb.x26 = o1)
    (hx27 : rb.x27 = spF + 0x220#64)
    (hx28 : rb.x28 = BitVec.ofNat 64 sd.remoteIdentityPublic.length)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x0d98#64)
      (pl.atomAddr bug35MdpClosureAtom.id + 0x1370#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗
        ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 8 ∗
        ptsToUninit (spF + 0x50#64) 16 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
        ptsToUninit (spF + 0x90#64) 4 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 104 ∗ ptsToUninit (spF + 0x940#64) 96 ∗ PoolHeap pa sa)
      (∃ₛ (r2 : MachineRegs) (scW0 rcOut ppkWBuf : BitVec 64)
          (ppkWOpt0 ppkWOpt1 : BitVec 32) (scTail96 : List (BitVec 8)),
        ⌜scTail96.length = 96 ∧ r2.sp = spF ∧ r2.x19 = a.futPtr ∧ r2.x20 = a.pollSretPtr ∧
          r2.x22 = rcOut ∧ r2.x26 = BitVec.ofNat 64 ppk.baseKey.length ∧
          r2.x27 = spF + 0x220#64 ∧ r2.x28 = 1#64 ∧ r2.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗
        ptsToU32 (spF + 0x1c#64) .full ppk.signedPreKeyId ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗
        ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0x58#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0x90#64) .full sd.sessionVersion ∗
        ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0x3f0#64) 104 ∗ Words96At (spF + 0x940#64) scTail96 ∗
        ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xae8#64) .full 1#64 ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
          ptsToU64 (spF + 0xaf8#64) .full 1#64) -∗
          VecProtoChainOwn m.Block (spF + 0xae8#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) ppkWBuf ppk.timestamp
          ppkWOpt0 ppkWOpt1 ppk.signedPreKeyId sd.pendingPreKey ∗
        PoolHeap (pa - b35Part2Phys sd) (sa - b35Part2Slots sd)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_max, hrc_all, hppk_bnd, _, _, _⟩
  dsimp only [b35Part2Phys, b35Part2Slots] at hpa hsa
  rw [hsc_eq] at hsc_bnd hpa hsa ⊢
  rw [hrc_eq] at hrc_max hrc_all hpa hsa ⊢
  rw [hppk_eq] at hppk_bnd hpa hsa ⊢
  have hrc0_bnd : ProtoChainCloneBounded rc0 := hrc_all rc0 (List.Mem.head _)
  have hppk0 : ppk.baseKey.length ≠ 0 := by
    intro h; exact hppk_ne (List.eq_nil_of_length_eq_zero h)
  have hfut_bnd : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hb30_104 : (spF + 0xb30#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hae8_24 : (spF + 0xae8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
  let pa1 := pa - amortizedProtoChainClonePhys sc
  let sa1 := sa - amortizedProtoChainCloneSlots sc
  let pa2 := pa1 - mallocPhysCost 104
  let sa2 := sa1 - mallocSlotsCost 104
  let pa3 := pa2 - amortizedProtoChainClonePhys rc0
  let sa3 := sa2 - amortizedProtoChainCloneSlots rc0
  have h940_sp : ptsToUninit (spF + 0x940#64) 96 =
      (ptsToUninit (spF + 0x940#64) 32 ∗ ptsToUninit (spF + 0x960#64) 32 ∗
        ptsToUninit (spF + 0x980#64) 32) := by
    rw [split_uninit (spF + 0x940#64) 32 64 96,
        show (spF + 0x940#64) + 32#64 = spF + 0x960#64 by bv_omega,
        split_uninit (spF + 0x960#64) 32 32 64,
        show (spF + 0x960#64) + 32#64 = spF + 0x980#64 by bv_omega]
  sep_rw [Entails.of_eq h940_sp]
  -- Unpack senderChain cap, receiverChains singleton, pendingPreKey
  have hsc_def : OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full (some sc) =
      ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sc := rfl
  rw [hsc_def]
  sep_rw [protoChain_peek_cap m.Block (a.futPtr + 0x188#64) sc]
  sym_open_inv as ⟨scCap, hsc63⟩
  sep_rw [unpack_vecProtoChain_singleton m.Block (a.futPtr + 0x140#64) rc0]
  sym_open_inv as ⟨rcCap, rcSrcBuf, hrc1, hrc2, hrc3, hrc4, hrc5, hrc6, hrc7⟩
  sep_rw [unpack_optPpk_some m.Block (a.futPtr + 0x1f0#64) ppk (fun _ => by bv_omega)]
  sym_open_inv as ⟨padOpt, padEnd, h1f0_48, hpEnd, hpOpt⟩
  sep_rw [unpack_rustVecU8_full m.Block (a.futPtr + 0x1f0#64) ppk.baseKey hppk0]
  sym_open_inv as ⟨ppkCap, ppkBuf, hppk63, hppkBufBnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_b35Sub b35Win0d18Atom 0xd18 0x80 hpl hctx b35Win0d18Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub hven => ?_
  have _ := hsub; have _ := hven b35Win0d18Atom.id 0xa8
  have _ := hven b35Win0d18Atom.id 0xfc; have _ := hven b35Win0d18Atom.id 0x108
  have _ := hven b35Win0d18Atom.id 0x140; have _ := hven b35Win0d18Atom.id 0x1b0
  have _ := hven b35Win0d18Atom.id 0x1bc; have _ := hven b35Win0d18Atom.id 0x1d0
  have _ := hsp_al; have _ := hrem
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := sd.sessionVersion.zeroExtend 64,
      x22 := spF + 0x940#64, x23 := BitVec.ofNat 64 sd.rootKey.length,
      x24 := spF + 0x380#64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length,
      x26 := o1, x27 := spF + 0x220#64,
      x28 := BitVec.ofNat 64 sd.remoteIdentityPublic.length })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28)]
  -- Step 2.1: senderChain (`+0x0d98` -> `+0x0df8`)
  sym_steps; sym_branch hcmn_sc
  · exact False.elim (ss_cap_ne_neg1 hsc63 (beq_iff_eq.mp hcmn_sc))
  · refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 392#64) .full (BitVec.ofNat 64 scCap))
        (ProtoChainOwn m.Block (a.futPtr + 392#64) .full sc))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    sym_steps
    have hsc_pre : spF + 1008#64 = spF + 0x3f0#64 ∧ a.futPtr + 392#64 = a.futPtr + 392#64 ∧
        (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded sc ∧
        amortizedProtoChainClonePhys sc ≤ pa ∧ amortizedProtoChainCloneSlots sc ≤ sa :=
      ⟨rfl, rfl, h3f0_104, hsc_bnd,
       by dsimp only [b35Part2Phys, amortizedOptChainClonePhys] at hpa; omega,
       by dsimp only [b35Part2Slots, amortizedOptChainCloneSlots] at hsa; omega⟩
    obtain ⟨_, _, _, _, _, _⟩ := hsc_pre
    sym_call (liftB35AtomOk b35Win0d18Atom 0xd18
      (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) (a.futPtr + 392#64) .full sc pa sa))
    have hcs_sc := ‹CalleeSavedPreserved _ _›
    have hs_sc := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs_sc
    refine reaches_apply_sub
      (reloc_protoChain m.Block .full sc (spF + 0x3f0#64) (spF + 0xb30#64) hb30_104)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rawSc, hrawSc⟩
    have hrawSc_sp : ptsTo (spF + 0x3f0#64) .full rawSc =
        (ptsToU64 (spF + 0x3f0#64) .full (word64OfBytesLE rawSc 0) ∗
          Words96At (spF + 0x3f8#64) (rawSc.drop 8)) := by
      rw [split_ptsTo_word64 (spF + 0x3f0#64) (n := 96) hrawSc,
          ptsTo_eq_words96 ((spF + 0x3f0#64) + 8#64) (by simp [hrawSc])]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hrawSc_sp]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0xe0
    repeat rw [← ptsToU128_pair_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub (Entails.of_eq hrawSc_sp.symm)
      (by dsimp only [Words96At, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_at (spF + 0x3f0#64) 104 ?_ (hlen := hrawSc)
    -- Step 2.2: receiverChains = [rc0] (`+0x0df8` -> `+0x0e9c`)
    sym_steps
    sym_call (liftB35SymOk b35Win0d18Atom 0xd18 hshim0)
    have hcs_r1 := ‹CalleeSavedPreserved _ _›
    have hs_r1 := simdV10To15Eq_step (simdV10To15Eq_upd hs_sc) hcs_r1
    sym_steps
    have hrc_alloc : 1 ≤ (104#64 : BitVec 64).toNat ∧ (104#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (104#64 : BitVec 64).toNat ∧
        mallocPhysCost (104#64 : BitVec 64).toNat ≤ pa1 ∧
        mallocSlotsCost (104#64 : BitVec 64).toNat ≤ sa1 := by
      dsimp only [pa1, sa1, b35Part2Phys, b35Part2Slots, amortizedOptChainClonePhys,
        amortizedOptChainCloneSlots, amortizedVecChainClonePhys, amortizedVecChainCloneSlots,
        amortizedChainSliceClonePhys, amortizedChainSliceCloneSlots] at hpa hsa ⊢
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
        ↓reduceIte, Nat.mul_one, show (104#64 : BitVec 64).toNat = 104 from rfl] at hpa hsa ⊢
      exact ⟨by decide, by dsimp [MAX_MALLOC_REQ]; decide, by decide, by decide, by omega, by omega⟩
    obtain ⟨_, _, _, _, _, _⟩ := hrc_alloc
    sym_call (liftB35SymOk b35Win0d18Atom 0xd18 (hpool.alloc_std_ok pa1 sa1))
    have hcs_r2 := ‹CalleeSavedPreserved _ _›; have hs_r2 := simdV10To15Eq_step hs_r1 hcs_r2
    sym_branch hbr_rc_oom
    · simp only [beq_iff_eq] at hbr_rc_oom
      simp only [hbr_rc_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let rcOut := rb_ret.x0
      refine reaches_strip_alloc_pure (o := rcOut) (n := 104)
        (by sep_frame; exact Entails.rfl) fun hrcOutNe hrcOutAl16 hrcOutBnd => ?_
      have hrcOut_sp : ptsToUninit rcOut 104 =
          (ptsToUninit rcOut 32 ∗ ptsToUninit (rcOut + 0x20#64) 16 ∗
            ptsToUninit (rcOut + 0x30#64) 32 ∗ ptsToUninit (rcOut + 0x50#64) 16 ∗
            ptsToUninit (rcOut + 0x60#64) 8) := by
        rw [split_uninit rcOut 32 72 104,
            split_uninit (rcOut + 0x20#64) 16 56 72,
            show (rcOut + 0x20#64) + 16#64 = rcOut + 0x30#64 by bv_omega,
            split_uninit (rcOut + 0x30#64) 32 24 56,
            show (rcOut + 0x30#64) + 32#64 = rcOut + 0x50#64 by bv_omega,
            split_uninit (rcOut + 0x50#64) 16 8 24,
            show (rcOut + 0x50#64) + 16#64 = rcOut + 0x60#64 by bv_omega]
      sep_rw [Entails.of_eq hrcOut_sp]
      sym_steps
      have hrc_ch_pre : spF + 1008#64 = spF + 0x3f0#64 ∧ rcSrcBuf = rcSrcBuf ∧
          (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded rc0 ∧
          amortizedProtoChainClonePhys rc0 ≤ pa2 ∧ amortizedProtoChainCloneSlots rc0 ≤ sa2 :=
        ⟨rfl, rfl, h3f0_104, hrc0_bnd,
         by dsimp only [pa2, pa1, b35Part2Phys, amortizedOptChainClonePhys,
              amortizedVecChainClonePhys, amortizedChainSliceClonePhys] at hpa ⊢
            simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
              ↓reduceIte, Nat.mul_one] at hpa ⊢; omega,
         by dsimp only [sa2, sa1, b35Part2Slots, amortizedOptChainCloneSlots,
              amortizedVecChainCloneSlots, amortizedChainSliceCloneSlots] at hsa ⊢
            simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
              ↓reduceIte, Nat.mul_one] at hsa ⊢; omega⟩
      obtain ⟨_, _, _, _, _, _⟩ := hrc_ch_pre
      sym_call (liftB35AtomOk b35Win0d18Atom 0xd18
        (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) rcSrcBuf .full rc0 pa2 sa2))
      have hcs_r3 := ‹CalleeSavedPreserved _ _›
      have hs_r3 := simdV10To15Eq_step (simdV10To15Eq_upd hs_r2) hcs_r3
      refine reaches_apply_sub
        (reloc_protoChain m.Block .full rc0 (spF + 0x3f0#64) rcOut hrcOutBnd)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨rawRc, hrawRc⟩
      have hrawRc_sp := ptsTo_eq_words104_ldp (spF + 0x3f0#64) hrawRc
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrawRc_sp
      sep_rw [Entails.of_eq hrawRc_sp]
      sym_steps to 0x184
      refine reaches_apply_sub (Entails.of_eq hrawRc_sp.symm)
        (by sep_frame; exact Entails.rfl) ?_
      repeat rw [← ptsToU128_pair_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_at (spF + 0x3f0#64) 104 ?_ (hlen := hrawRc)
      have hrcOut_re :
          (ptsToU128 rcOut .full (word128OfBytesLE (rawRc.take 96) 0) ∗
            ptsToU128 (rcOut + 0x10#64) .full (word128OfBytesLE ((rawRc.take 96).drop 0x10) 0) ∗
            ptsToU128 (rcOut + 0x20#64) .full (word128OfBytesLE ((rawRc.take 96).drop 0x20) 0) ∗
            ptsToU128 (rcOut + 0x30#64) .full (word128OfBytesLE ((rawRc.take 96).drop 0x30) 0) ∗
            ptsToU128 (rcOut + 0x40#64) .full (word128OfBytesLE ((rawRc.take 96).drop 0x40) 0) ∗
            ptsToU128 (rcOut + 0x50#64) .full (word128OfBytesLE ((rawRc.take 96).drop 0x50) 0) ∗
            ptsToU64 (rcOut + 0x60#64) .full (word64OfBytesLE (rawRc.drop 0x60) 0)) ⊢
          ptsTo rcOut .full rawRc := by
        rw [ptsTo_eq_words104 rcOut hrawRc]; dsimp only [Words104At, Words96At]; sep_perm
      refine reaches_apply_sub hrcOut_re
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub
        (sepImp_mp_swap (ptsTo rcOut .full rawRc) (ProtoChainOwn m.Block rcOut .full rc0))
        (by sep_frame; exact Entails.rfl) ?_
      -- Step 2.3: pendingPreKey = some ppk (`+0x0e9c` -> `+0x1370`)
      sym_steps; sym_branch hcmn_ppk
      · exact False.elim (ss_cap_ne_neg1 hppk63 (beq_iff_eq.mp hcmn_ppk))
      · sym_steps; sym_branch hbr_ppk
        · exfalso; exact hppk0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_ppk)
        · sym_steps; sym_call (liftB35SymOk b35Win0d18Atom 0xd18 hshim0)
          have hcs_p1 := ‹CalleeSavedPreserved _ _›
          have hs_p1 := simdV10To15Eq_step (simdV10To15Eq_upd hs_r3) hcs_p1
          sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa3) (sa := sa3) (by omega) hppk_bnd
            (by dsimp only [pa3, pa2, pa1, b35Part2Phys, amortizedOptChainClonePhys,
                  amortizedVecChainClonePhys, amortizedChainSliceClonePhys,
                  optPendingPreKeyClonePhysCost, vecU8ClonePhysCost] at hpa ⊢
                simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
                  hppk0, ↓reduceIte, Nat.mul_one] at hpa ⊢; omega)
            (by dsimp only [sa3, sa2, sa1, b35Part2Slots, amortizedOptChainCloneSlots,
                  amortizedVecChainCloneSlots, amortizedChainSliceCloneSlots,
                  optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa ⊢
                simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
                  hppk0, ↓reduceIte, Nat.mul_one] at hsa ⊢; omega)
          sym_call (liftB35SymOk b35Win0d18Atom 0xd18 (hpool.alloc_std_ok pa3 sa3))
          have hcs_p2 := ‹CalleeSavedPreserved _ _›; have hs_p2 := simdV10To15Eq_step hs_p1 hcs_p2
          sym_branch hbr_ppk_oom
          · simp only [beq_iff_eq] at hbr_ppk_oom
            simp only [hbr_ppk_oom, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
          · let ppkWBuf := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := ppkWBuf) (n := ppk.baseKey.length)
              (by sep_frame; exact Entails.rfl) fun hppkNe _ hppkBnd => ?_
            sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_bnd hppkBnd hppkBufBnd
            sym_call (liftB35SymOk b35Win0d18Atom 0xd18
              (b35_memcpy_uninit_ok .full ppk.baseKey hpl hctx))
            have hcs_p3 := ‹CalleeSavedPreserved _ _›
            have hs_p3 := simdV10To15Eq_step hs_p2 hcs_p3
            sym_steps; sym_bind_regs r2; exit_b35_to ctx 0x1370#64
            -- Split [spF + 0x50..0x60] stp pair into [0x50] and [0x58]
            have hp50 := ptsToU64_pair_eq (spF + 0x50#64)
              (BitVec.ofNat 64 sd.remoteIdentityPublic.length) o1
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp50
            sep_rw [Entails.of_eq hp50.symm]
            -- Repack source receiverChains & pendingPreKey
            refine reaches_apply_sub
              (pack_vecProtoChain_singleton m.Block (a.futPtr + 0x140#64) rcCap rcSrcBuf rc0
                ⟨hrc1, hrc2, hrc3, hrc4, hrc5, hrc6, hrc7⟩)
              (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub
              (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x1f0#64) .full (BitVec.ofNat 64 ppkCap) ∗
                  ptsToU64 (a.futPtr + 0x1f8#64) .full ppkBuf ∗
                  ptsToU64 (a.futPtr + 0x200#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗
                  ptsTo ppkBuf .full ppk.baseKey)
                (RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full ppk.baseKey))
              (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub
              (pack_optPpk_some m.Block (a.futPtr + 0x1f0#64) ppk padOpt padEnd h1f0_48 hpEnd hpOpt)
              (by dsimp only [ptsToU32, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  sep_frame; exact Entails.rfl) ?_
            -- Build wands & ClonedOptPpkParts
            have hwand_sc :
                (ptsTo (spF + 0xb30#64) .full rawSc -∗ ProtoChainOwn m.Block (spF + 0xb30#64) .full sc) ⊢
                ((ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE rawSc 0) ∗
                  Words96At (spF + 0xb38#64) (rawSc.drop 8)) -∗
                  OptProtoChainOwn m.Block (spF + 0xb30#64) .full (some sc)) := by
              refine sepImp_intro ?_
              have hb30_eq : (ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE rawSc 0) ∗
                  Words96At (spF + 0xb38#64) (rawSc.drop 8)) = ptsTo (spF + 0xb30#64) .full rawSc := by
                rw [split_ptsTo_word64 (spF + 0xb30#64) (n := 96) hrawSc,
                    ptsTo_eq_words96 ((spF + 0xb30#64) + 8#64) (by simp [hrawSc])]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
              rw [hb30_eq]; exact sepImp_mp _ _
            have hwand_rc :
                (ProtoChainOwn m.Block rcOut .full rc0 ∗ m.Block rcOut 104) ⊢
                ((ptsToU64 (spF + 0xae8#64) .full 1#64 ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
                  ptsToU64 (spF + 0xaf8#64) .full 1#64) -∗
                  VecProtoChainOwn m.Block (spF + 0xae8#64) .full [rc0]) := by
              refine sepImp_intro ?_
              have hpack := pack_vecProtoChain_singleton m.Block (spF + 0xae8#64) 1 rcOut rc0
                ⟨hae8_24, Nat.le_refl 1, by decide, by decide, hrcOutNe, by omega, hrcOutBnd⟩
              simp only [Nat.sub_self, Nat.mul_zero, Nat.mul_one, ptsToUninit_zero,
                emp_sepConj] at hpack
              refine Entails.trans ?_ hpack; sep_perm
            have hc_ppk :
                (ptsTo ppkWBuf .full ppk.baseKey ∗ m.Block ppkWBuf ppk.baseKey.length) ⊢
                ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) ppkWBuf
                  ppk.timestamp (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0)
                  (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0)
                  ppk.signedPreKeyId (some ppk) := by
              dsimp only [ClonedOptPpkParts]
              refine Entails.trans ?_ (sepExists_intro _ padOpt)
              have hpOpt' : match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True := by
                cases hpk : ppk.preKeyId <;> simp [hpk, Option.elim] at hpOpt ⊢; exact hpOpt
              rw [pure_eq_emp ⟨hpOpt', rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]
              exact clonedVecParts_nonempty hppk0 (by omega) hppkNe hppkBnd
            refine reaches_apply_sub hwand_sc (by sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hwand_rc (by sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hc_ppk (by sep_frame; exact Entails.rfl) ?_
            have hp_fin : pa3 - mallocPhysCost ppk.baseKey.length = pa - b35Part2Phys sd := by
              dsimp only [pa3, pa2, pa1, b35Part2Phys]
              rw [hsc_eq, hrc_eq, hppk_eq]
              dsimp only [amortizedOptChainClonePhys, amortizedVecChainClonePhys,
                amortizedChainSliceClonePhys, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost]
              simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
                hppk0, ↓reduceIte, Nat.mul_one]; omega
            have hs_fin : sa3 - mallocSlotsCost ppk.baseKey.length = sa - b35Part2Slots sd := by
              dsimp only [sa3, sa2, sa1, b35Part2Slots]
              rw [hsc_eq, hrc_eq, hppk_eq]
              dsimp only [amortizedOptChainCloneSlots, amortizedVecChainCloneSlots,
                amortizedChainSliceCloneSlots, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost]
              simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_one_ne_zero,
                hppk0, ↓reduceIte, Nat.mul_one]; omega
            rw [hp_fin, hs_fin]
            exact Reaches.mono_pre
              (by dsimp only [Words96At, ptsToU32, ptsToU64]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  refine Entails.trans ?_ (sepExists_intro _ r2)
                  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE rawSc 0))
                  refine Entails.trans ?_ (sepExists_intro _ rcOut)
                  refine Entails.trans ?_ (sepExists_intro _ ppkWBuf)
                  refine Entails.trans ?_ (sepExists_intro _
                    (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0))
                  refine Entails.trans ?_ (sepExists_intro _
                    (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0))
                  refine Entails.trans ?_ (sepExists_intro _ (rawSc.drop 8))
                  rw [pure_eq_emp ⟨by simp [hrawSc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                      simdV10To15Eq_upd hs_p3⟩, emp_sepConj]
                  sep_cancel)
              (Reaches.refl _ _ _)

/-! ## 5. Part 3 (`+0x1370` → `+0x1454`): `ppk.timestamp`, `pendingKyberPreKey`, `aliceBaseKey`, `pqRatchetState` -/

private def b35Part3Phys (sd : ProtoSessionData) : Nat :=
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState

private def b35Part3Slots (sd : ProtoSessionData) : Nat :=
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

set_option maxHeartbeats 500000 in
private theorem b35_clone_part3 {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (hpool : Bug35SmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF rcOut : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (ha : B35FrontArgsValid a)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hppk_eq : sd.pendingPreKey = some ppk) (hpkp_eq : sd.pendingKyberPreKey = some pkp)
    (hpkp_ne : pkp.ciphertext ≠ []) (halice_ne : sd.aliceBaseKey ≠ [])
    (hpq_ne : sd.pqRatchetState ≠ [])
    (hpa : b35Part3Phys sd ≤ pa) (hsa : b35Part3Slots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx22 : rb.x22 = rcOut) (hx26 : rb.x26 = BitVec.ofNat 64 ppk.baseKey.length)
    (hx27 : rb.x27 = spF + 0x220#64) (hx28 : rb.x28 = 1#64)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x1370#64)
      (pl.atomAddr bug35MdpClosureAtom.id + 0x1454#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 8 ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ PoolHeap pa sa)
      (∃ₛ (r3 : MachineRegs) (pkpWBuf oAlice oPq : BitVec 64),
        ⌜r3.sp = spF ∧ r3.x19 = a.futPtr ∧ r3.x20 = a.pollSretPtr ∧ r3.x21 = oPq ∧
          r3.x22 = rcOut ∧ r3.x23 = oAlice ∧
          r3.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length ∧
          r3.x25 = BitVec.ofNat 64 pkp.ciphertext.length ∧
          r3.x26 = BitVec.ofNat 64 sd.pqRatchetState.length ∧
          r3.x27 = spF + 0x220#64 ∧ r3.x28 = BitVec.ofNat 64 ppk.baseKey.length ∧
          r3.x29 = rb.x29 ∧ r3.simd.v8.truncate 64 = regIdWord sd ∧ SimdV10To15Eq rb0 r3⌝ ∗
        regsOwn r3 ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppk.timestamp ∗
        ptsToU32 (spF + 0x18#64) .full pkp.preKeyId ∗ ptsToU64 (spF + 0x28#64) .full 1#64 ∗
        ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) pkpWBuf pkp.preKeyId
          sd.pendingKyberPreKey ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        PoolHeap (pa - b35Part3Phys sd) (sa - b35Part3Slots sd)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨_, _, _, _, _, _, _, hpkp_bnd, hal_bnd, hpq_bnd⟩
  dsimp only [b35Part3Phys, b35Part3Slots] at hpa hsa
  rw [hppk_eq] at ⊢
  rw [hpkp_eq] at hpkp_bnd hpa hsa ⊢
  have hpkp0 : pkp.ciphertext.length ≠ 0 := by
    intro h; exact hpkp_ne (List.eq_nil_of_length_eq_zero h)
  have hal0 : sd.aliceBaseKey.length ≠ 0 := by
    intro h; exact halice_ne (List.eq_nil_of_length_eq_zero h)
  have hpq0 : sd.pqRatchetState.length ≠ 0 := by
    intro h; exact hpq_ne (List.eq_nil_of_length_eq_zero h)
  have hfut_bnd : a.futPtr.toNat + 0x790 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
  let pa1 := pa - vecU8ClonePhysCost pkp.ciphertext
  let sa1 := sa - vecU8CloneSlotsCost pkp.ciphertext
  let pa2 := pa1 - vecU8ClonePhysCost sd.aliceBaseKey
  let sa2 := sa1 - vecU8CloneSlotsCost sd.aliceBaseKey
  -- Unpack ppk.timestamp, pkp, aliceBaseKey, pqRatchetState, regIds
  sep_rw [unpack_optPpk_some m.Block (a.futPtr + 0x1f0#64) ppk (fun _ => by bv_omega)]
  sym_open_inv as ⟨padOpt, padEnd, h1f0_48, hpEnd, hpOpt⟩
  refine reaches_apply_sub
    (show OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ⊢
      (∃ₛ padPkp : List (BitVec 8),
        ⌜(a.futPtr + 0x220#64).toNat + 32 ≤ 2 ^ 64 ∧ padPkp.length = 4⌝ ∗
        RustVecU8Own m.Block (a.futPtr + 0x220#64) .full pkp.ciphertext ∗
        ptsToU32 (a.futPtr + 0x220#64 + 24#64) .full pkp.preKeyId ∗
        ptsTo (a.futPtr + 0x220#64 + 28#64) .full padPkp) by
      unfold OptPendingKyberOwn; exact Entails.rfl)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨padPkp, h220_32, hpPkp⟩
  sep_rw [unpack_rustVecU8_full m.Block (a.futPtr + 0x220#64) pkp.ciphertext hpkp0]
  sym_open_inv as ⟨pkpCap, pkpBuf, hpkp63, hpkpBufBnd⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey hal0]
  sym_open_inv as ⟨alBuf, halBufBnd⟩
  sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState hpq0]
  sym_open_inv as ⟨pqBuf, hpqBufBnd⟩
  have hreg := ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hreg ⊢
  sep_rw [Entails.of_eq hreg]
  refine reaches_with_b35Sub b35Win1370Atom 0x1370 0 hpl hctx b35Win1370Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub hven => ?_
  have _ := hsub; have _ := hven b35Win1370Atom.id 0x28
  have _ := hven b35Win1370Atom.id 0x34; have _ := hven b35Win1370Atom.id 0x48
  have _ := hven b35Win1370Atom.id 0x74; have _ := hven b35Win1370Atom.id 0x80
  have _ := hven b35Win1370Atom.id 0x98; have _ := hven b35Win1370Atom.id 0xb4
  have _ := hven b35Win1370Atom.id 0xc0; have _ := hven b35Win1370Atom.id 0xd4
  have _ := hsp_al; have _ := hrem
  rw [regs_eq_of_fields rb ({ rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := rcOut,
      x26 := BitVec.ofNat 64 ppk.baseKey.length, x27 := spF + 0x220#64, x28 := 1#64 })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h22 := hx22) (h26 := hx26) (h27 := hx27)
    (h28 := hx28)]
  -- Step 3.1: ppk.timestamp + pendingKyberPreKey (`+0x1370` -> `+0x13d0`)
  sym_steps; sym_branch hcmn_pkp
  · exact False.elim (ss_cap_ne_neg1 hpkp63 (beq_iff_eq.mp hcmn_pkp))
  · sym_steps; sym_branch hbr_pkp
    · exfalso; exact hpkp0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_pkp)
    · sym_steps; sym_call (liftB35SymOk b35Win1370Atom 0x1370 hshim0)
      have hcs1a := ‹CalleeSavedPreserved _ _›
      have hs1a := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1a
      sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hpkp_bnd
        (by dsimp only [b35Part3Phys, optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa ⊢
            simp only [hpkp0, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [b35Part3Slots, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa ⊢
            simp only [hpkp0, ↓reduceIte] at hsa ⊢; omega)
      sym_call (liftB35SymOk b35Win1370Atom 0x1370 (hpool.alloc_std_ok pa sa))
      have hcs1b := ‹CalleeSavedPreserved _ _›; have hs1b := simdV10To15Eq_step hs1a hcs1b
      sym_branch hbr1_oom
      · simp only [beq_iff_eq] at hbr1_oom
        simp only [hbr1_oom, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let pkpWBuf := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := pkpWBuf) (n := pkp.ciphertext.length)
          (by sep_frame; exact Entails.rfl) fun hpkpNe _ hpkpBnd => ?_
        sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpkp_bnd hpkpBnd hpkpBufBnd
        sym_call (liftB35SymOk b35Win1370Atom 0x1370
          (b35_memcpy_uninit_ok .full pkp.ciphertext hpl hctx))
        have hcs1c := ‹CalleeSavedPreserved _ _›; have hs1c := simdV10To15Eq_step hs1b hcs1c
        have hp1 : pa - mallocPhysCost pkp.ciphertext.length = pa1 := by
          simp [pa1, vecU8ClonePhysCost, hpkp0]
        have hs1_eq : sa - mallocSlotsCost pkp.ciphertext.length = sa1 := by
          simp [sa1, vecU8CloneSlotsCost, hpkp0]
        rw [hp1, hs1_eq]
        -- Step 3.2: aliceBaseKey + d8 := regIdWord sd (`+0x13d0` -> `+0x1418`)
        sym_steps; sym_branch hbr_al
        · exfalso; exact hal0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_al)
        · sym_steps; sym_call (liftB35SymOk b35Win1370Atom 0x1370 hshim0)
          have hcs2a := ‹CalleeSavedPreserved _ _›
          have hs2a := simdV10To15Eq_step (simdV10To15Eq_upd hs1c) hcs2a
          sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hal_bnd
            (by dsimp only [pa1, b35Part3Phys, optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa ⊢
                simp only [hal0, ↓reduceIte] at hpa ⊢; omega)
            (by dsimp only [sa1, b35Part3Slots, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa ⊢
                simp only [hal0, ↓reduceIte] at hsa ⊢; omega)
          sym_call (liftB35SymOk b35Win1370Atom 0x1370 (hpool.alloc_std_ok pa1 sa1))
          have hcs2b := ‹CalleeSavedPreserved _ _›; have hs2b := simdV10To15Eq_step hs2a hcs2b
          sym_branch hbr2_oom
          · simp only [beq_iff_eq] at hbr2_oom
            simp only [hbr2_oom, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
          · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length)
              (by sep_frame; exact Entails.rfl) fun halNe _ halBnd => ?_
            sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hal_bnd halBnd halBufBnd
            sym_call (liftB35SymOk b35Win1370Atom 0x1370
              (b35_memcpy_uninit_ok .full sd.aliceBaseKey hpl hctx))
            have hcs2c := ‹CalleeSavedPreserved _ _›; have hs2c := simdV10To15Eq_step hs2b hcs2c
            have hp2 : pa1 - mallocPhysCost sd.aliceBaseKey.length = pa2 := by
              simp [pa2, vecU8ClonePhysCost, hal0]
            have hs2_eq : sa1 - mallocSlotsCost sd.aliceBaseKey.length = sa2 := by
              simp [sa2, vecU8CloneSlotsCost, hal0]
            rw [hp2, hs2_eq]
            -- Step 3.3: pqRatchetState (`+0x1418` -> `+0x1454`)
            sym_steps; sym_branch hbr_pq
            · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hbr_pq)
            · sym_steps; sym_call (liftB35SymOk b35Win1370Atom 0x1370 hshim0)
              have hcs3a := ‹CalleeSavedPreserved _ _›
              have hs3a := simdV10To15Eq_step (simdV10To15Eq_upd hs2c) hcs3a
              sym_steps
              obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hpq_bnd
                (by dsimp only [pa2, pa1, b35Part3Phys, optPendingKyberClonePhysCost,
                      vecU8ClonePhysCost] at hpa ⊢
                    simp only [hpq0, ↓reduceIte] at hpa ⊢; omega)
                (by dsimp only [sa2, sa1, b35Part3Slots, optPendingKyberCloneSlotsCost,
                      vecU8CloneSlotsCost] at hsa ⊢
                    simp only [hpq0, ↓reduceIte] at hsa ⊢; omega)
              sym_call (liftB35SymOk b35Win1370Atom 0x1370 (hpool.alloc_std_ok pa2 sa2))
              have hcs3b := ‹CalleeSavedPreserved _ _›; have hs3b := simdV10To15Eq_step hs3a hcs3b
              sym_branch hbr3_oom
              · simp only [beq_iff_eq] at hbr3_oom
                simp only [hbr3_oom, ne_eq, not_true_eq_false, false_and]
                exact reaches_contradict_false (by sep_cancel)
              · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
                refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length)
                  (by sep_frame; exact Entails.rfl) fun hpqNe _ hpqBnd => ?_
                sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpq_bnd hpqBnd hpqBufBnd
                sym_call (liftB35SymOk b35Win1370Atom 0x1370
                  (b35_memcpy_uninit_ok .full sd.pqRatchetState hpl hctx))
                have hcs3c := ‹CalleeSavedPreserved _ _›
                have hs3c := simdV10To15Eq_step hs3b hcs3c
                sym_steps to 0xe4; sym_bind_regs r3; exit_b35_to ctx 0x1454#64
                have hd8_r3 : r3.simd.v8.truncate 64 = regIdWord sd := by
                  dsimp only [r3]
                  rw [hcs3c.d8_eq, hcs3b.d8_eq, hcs3a.d8_eq, hcs2c.d8_eq, hcs2b.d8_eq, hcs2a.d8_eq]
                  exact zext128_trunc64 (regIdWord sd)
                -- Repack source fields & ClonedOptPkpParts
                sep_rw [Entails.of_eq hreg.symm]
                refine reaches_apply_sub
                  (pack_optPpk_some m.Block (a.futPtr + 0x1f0#64) ppk padOpt padEnd h1f0_48 hpEnd hpOpt)
                  (by dsimp only [ptsToU32, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      sep_frame; exact Entails.rfl) ?_
                refine reaches_apply_sub
                  (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x220#64) .full (BitVec.ofNat 64 pkpCap) ∗
                      ptsToU64 (a.futPtr + 0x228#64) .full pkpBuf ∗
                      ptsToU64 (a.futPtr + 0x230#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗
                      ptsTo pkpBuf .full pkp.ciphertext)
                    (RustVecU8Own m.Block (a.futPtr + 0x220#64) .full pkp.ciphertext))
                  (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
                have hpack_pkp :
                    (RustVecU8Own m.Block (a.futPtr + 0x220#64) .full pkp.ciphertext ∗
                      ptsToU32 (a.futPtr + 0x238#64) .full pkp.preKeyId ∗
                      ptsTo (a.futPtr + 0x23c#64) .full padPkp) ⊢
                    OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) := by
                  unfold OptPendingKyberOwn
                  refine Entails.trans ?_ (sepExists_intro _ padPkp)
                  rw [pure_eq_emp ⟨h220_32, hpPkp⟩, emp_sepConj]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                refine reaches_apply_sub hpack_pkp
                  (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
                refine reaches_apply_sub
                  (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) alBuf oAlice hal0 (by omega) halNe halBnd)
                  (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      sep_frame; exact Entails.rfl) ?_
                refine reaches_apply_sub
                  (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) pqBuf oPq hpq0 (by omega) hpqNe hpqBnd)
                  (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                      sep_frame; exact Entails.rfl) ?_
                have hc_pkp :
                    (ptsTo pkpWBuf .full pkp.ciphertext ∗ m.Block pkpWBuf pkp.ciphertext.length) ⊢
                    ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) pkpWBuf
                      pkp.preKeyId (some pkp) := by
                  dsimp only [ClonedOptPkpParts]
                  rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
                  exact clonedVecParts_nonempty hpkp0 (by omega) hpkpNe hpkpBnd
                refine reaches_apply_sub hc_pkp (by sep_frame; exact Entails.rfl) ?_
                have hp_fin : pa2 - mallocPhysCost sd.pqRatchetState.length = pa - b35Part3Phys sd := by
                  dsimp only [pa2, pa1, b35Part3Phys]
                  rw [hpkp_eq]
                  dsimp only [optPendingKyberClonePhysCost, vecU8ClonePhysCost]
                  simp only [hpkp0, hal0, hpq0, ↓reduceIte]; omega
                have hs_fin : sa2 - mallocSlotsCost sd.pqRatchetState.length = sa - b35Part3Slots sd := by
                  dsimp only [sa2, sa1, b35Part3Slots]
                  rw [hpkp_eq]
                  dsimp only [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost]
                  simp only [hpkp0, hal0, hpq0, ↓reduceIte]; omega
                rw [hp_fin, hs_fin]
                exact Reaches.mono_pre
                  (by dsimp only [ptsToU32, ptsToU64]
                      refine Entails.trans ?_ (sepExists_intro _ r3)
                      refine Entails.trans ?_ (sepExists_intro _ pkpWBuf)
                      refine Entails.trans ?_ (sepExists_intro _ oAlice)
                      refine Entails.trans ?_ (sepExists_intro _ oPq)
                      rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                          hd8_r3, simdV10To15Eq_upd hs3c⟩, emp_sepConj]
                      sep_cancel)
                  (Reaches.refl _ _ _)

/-! ## 6. Part 4 (`+0x1454` → `+0x1554`): Pack `SessionStructureOwn` & Version Check -/

private def B35DstRaw (block : BitVec 64 → Nat → SepProp)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32)
    (scTail96 padPpkDst padPkpDst : List (BitVec 8)) (sd : ProtoSessionData) : SepProp :=
  ptsToU64 (spF + 0xaa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xaa8#64) .full o1 ∗
  ptsToU64 (spF + 0xab0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xab8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xac0#64) .full o2 ∗
  ptsToU64 (spF + 0xac8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xad0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xad8#64) .full o3 ∗
  ptsToU64 (spF + 0xae0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
  ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xb00#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xb08#64) .full oAlice ∗
  ptsToU64 (spF + 0xb10#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xb18#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xb20#64) .full oPq ∗
  ptsToU64 (spF + 0xb28#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96 ∗
  ptsToU64 (spF + 0xb98#64) .full ppkWCap ∗ ptsToU64 (spF + 0xba0#64) .full ppkWBuf ∗
  ptsToU64 (spF + 0xba8#64) .full ppkWCap ∗ ptsToU32 (spF + 0xbb0#64) .full ppkWOpt0 ∗
  ptsToU32 (spF + 0xbb4#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 0xbb8#64) .full ppkWTs ∗
  ptsToU32 (spF + 0xbc0#64) .full ppkWSpk ∗ ptsTo (spF + 0xbc4#64) .full padPpkDst ∗
  ptsToU64 (spF + 0xbc8#64) .full pkpWCap ∗ ptsToU64 (spF + 0xbd0#64) .full pkpWBuf ∗
  ptsToU64 (spF + 0xbd8#64) .full pkpWCap ∗ ptsToU32 (spF + 0xbe0#64) .full pkpWId ∗
  ptsTo (spF + 0xbe4#64) .full padPkpDst ∗ ptsToU32 (spF + 0xbe8#64) .full sd.sessionVersion ∗
  ptsToU32 (spF + 0xbec#64) .full sd.previousCounter ∗
  ptsToU64 (spF + 0xbf0#64) .full (regIdWord sd) ∗
  ClonedVecParts block o1 sd.localIdentityPublic ∗
  ClonedVecParts block o2 sd.remoteIdentityPublic ∗
  ClonedVecParts block o3 sd.rootKey ∗ ClonedVecParts block oAlice sd.aliceBaseKey ∗
  ClonedVecParts block oPq sd.pqRatchetState ∗
  ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
    OptProtoChainOwn block (spF + 0xb30#64) .full sd.senderChain) ∗
  ((ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
    ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
    ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
    VecProtoChainOwn block (spF + 0xae8#64) .full sd.receiverChains) ∗
  ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
  ClonedOptPkpParts block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey

private theorem pack_b35DstRaw {block : BitVec 64 → Nat → SepProp}
    {spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32}
    {scTail96 padPpkDst padPkpDst : List (BitVec 8)} {sd : ProtoSessionData}
    (haa0_bnd : (spF + 0xaa0#64).toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpPkpDst : padPkpDst.length = 4) :
    B35DstRaw block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf
      ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId scTail96 padPpkDst padPkpDst sd ⊢
    SessionStructureOwn block (spF + 0xaa0#64) .full sd := by
  dsimp only [B35DstRaw, SessionStructureOwn]; rw [pure_eq_emp haa0_bnd, emp_sepConj]
  rw [← ptsToU32_regIds_eq (spF + 0xbf0#64) sd]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xaa0#64) (outBuf := o1)
    (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xab8#64) (outBuf := o2)
    (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xad0#64) (outBuf := o3)
    (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xb00#64) (outBuf := oAlice)
    (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xb18#64) (outBuf := oPq)
    (bs := sd.pqRatchetState) (by bv_omega)
  have hppk := pack_clonedOptPpkParts (block := block) (p := spF + 0xb98#64) (wCap := ppkWCap)
    (wBuf := ppkWBuf) (wTs := ppkWTs) (wOpt0 := ppkWOpt0) (wOpt1 := ppkWOpt1) (wSpk := ppkWSpk)
    (opt := sd.pendingPreKey) (by bv_omega) hpPpkDst
  have hpkp := pack_clonedOptPkpParts (block := block) (p := spF + 0xbc8#64) (wCap := pkpWCap)
    (wBuf := pkpWBuf) (wId := pkpWId) (opt := sd.pendingKyberPreKey) (by bv_omega) hpPkpDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hppk hpkp
  sep_rw [hv1, hv2, hv3, hv4, hv5,
    sepImp_mp_swap (ptsToU64 (spF + 2864#64) .full scW0 ∗ Words96At (spF + 2872#64) scTail96)
      (OptProtoChainOwn block (spF + 2864#64) .full sd.senderChain),
    sepImp_mp_swap (ptsToU64 (spF + 2792#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ptsToU64 (spF + 2800#64) .full rcOut ∗
      ptsToU64 (spF + 2808#64) .full (BitVec.ofNat 64 sd.receiverChains.length))
      (VecProtoChainOwn block (spF + 2792#64) .full sd.receiverChains),
    hppk, hpkp]
  sep_perm

set_option maxHeartbeats 500000 in
private theorem b35_clone_part4_assemble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl) (rb0 r : MachineRegs)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32) (scTail96 : List (BitVec 8))
    (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hsc96 : scTail96.length = 96) (hsv4 : sd.sessionVersion = 4#32)
    (hrc1 : sd.receiverChains.length = 1)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx20 : r.x20 = a.pollSretPtr)
    (hx21 : r.x21 = oPq) (hx22 : r.x22 = rcOut) (hx23 : r.x23 = oAlice)
    (hx24 : r.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length) (hx25 : r.x25 = pkpWCap)
    (hx26 : r.x26 = BitVec.ofNat 64 sd.pqRatchetState.length)
    (hx27 : r.x27 = spF + 0x220#64) (hx28 : r.x28 = ppkWCap)
    (hd8 : r.simd.v8.truncate 64 = regIdWord sd) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x27 = spF + 0x220#64 → rOut.x29 = r.x29 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x1554#64)
        (ctx ∗ regsOwn rOut ∗ ptsToUninit spF 0x60 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
          ptsToUninit (spF + 0x90#64) 4 ∗ ptsToU32 (spF + 0xb8#64) .full 4#32 ∗
          ptsToUninit (spF + 0xc0#64) 8 ∗ ptsToUninit (spF + 0x940#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x1454#64)
      (ctx ∗ regsOwn r ∗ ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppkWTs ∗
        ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗ ptsToU32 (spF + 0x18#64) .full pkpWId ∗
        ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ptsToU64 (spF + 0x28#64) .full 1#64 ∗ ptsToU64 (spF + 0x30#64) .full scW0 ∗
        ptsToU64 (spF + 0x38#64) .full o3 ∗ ptsToUninit (spF + 0x40#64) 4 ∗
        ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU64 (spF + 0x58#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU32 (spF + 0x90#64) .full sd.sessionVersion ∗
        ptsToU32 (spF + 0xb8#64) .full 4#32 ∗ ptsToU64 (spF + 0xc0#64) .full o2 ∗
        Words96At (spF + 0x940#64) scTail96 ∗ ptsToUninit (spF + 0xaa0#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xae8#64) .full 1#64 ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
          ptsToU64 (spF + 0xaf8#64) .full 1#64) -∗
          VecProtoChainOwn m.Block (spF + 0xae8#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ∗ Frame) post := by
  have _ := hsp_al; have _ := hsp_bnd
  sep_rw [← uninit_merge (spF + 0xaa0#64) 152 192 344, ← uninit_merge (spF + 0xb38#64) 96 96 192,
    ← uninit_merge (spF + 0xaa0#64) 8 144 152, ← uninit_merge (spF + 0xaa8#64) 8 136 144,
    ← uninit_merge (spF + 0xab0#64) 8 128 136, ← uninit_merge (spF + 0xab8#64) 8 120 128,
    ← uninit_merge (spF + 0xac0#64) 8 112 120, ← uninit_merge (spF + 0xac8#64) 8 104 112,
    ← uninit_merge (spF + 0xad0#64) 8 96 104, ← uninit_merge (spF + 0xad8#64) 8 88 96,
    ← uninit_merge (spF + 0xae0#64) 8 80 88, ← uninit_merge (spF + 0xae8#64) 8 72 80,
    ← uninit_merge (spF + 0xaf0#64) 8 64 72, ← uninit_merge (spF + 0xaf8#64) 8 56 64,
    ← uninit_merge (spF + 0xb00#64) 8 48 56, ← uninit_merge (spF + 0xb08#64) 8 40 48,
    ← uninit_merge (spF + 0xb10#64) 8 32 40, ← uninit_merge (spF + 0xb18#64) 8 24 32,
    ← uninit_merge (spF + 0xb20#64) 8 16 24, ← uninit_merge (spF + 0xb28#64) 8 8 16,
    ← uninit_merge (spF + 0xb38#64) 16 80 96, ← uninit_merge (spF + 0xb48#64) 16 64 80,
    ← uninit_merge (spF + 0xb58#64) 16 48 64, ← uninit_merge (spF + 0xb68#64) 16 32 48,
    ← uninit_merge (spF + 0xb78#64) 16 16 32,
    ← uninit_merge (spF + 0xb98#64) 8 88 96, ← uninit_merge (spF + 0xba0#64) 8 80 88,
    ← uninit_merge (spF + 0xba8#64) 8 72 80, ← uninit_merge (spF + 0xbb0#64) 4 68 72,
    ← uninit_merge (spF + 0xbb4#64) 4 64 68, ← uninit_merge (spF + 0xbb8#64) 8 56 64,
    ← uninit_merge (spF + 0xbc0#64) 4 52 56, ← uninit_merge (spF + 0xbc4#64) 4 48 52,
    ← uninit_merge (spF + 0xbc8#64) 8 40 48, ← uninit_merge (spF + 0xbd0#64) 8 32 40,
    ← uninit_merge (spF + 0xbd8#64) 8 24 32, ← uninit_merge (spF + 0xbe0#64) 4 20 24,
    ← uninit_merge (spF + 0xbe4#64) 4 16 20, ← uninit_merge (spF + 0xbe8#64) 4 12 16,
    ← uninit_merge (spF + 0xbec#64) 4 8 12]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (spF + 0xbc4#64) 4 (by sep_frame; exact Entails.rfl)
    fun padPpkDst hpPpkDst =>
    reaches_mat_uninit (spF + 0xbe4#64) 4 (by sep_frame; exact Entails.rfl)
      fun padPkpDst hpPkpDst => ?_
  have hp28 := ptsToU64_pair_eq (spF + 0x28#64) 1#64 scW0
  have hp48 := ptsToU64_pair_eq (spF + 0x48#64)
    (BitVec.ofNat 64 sd.rootKey.length) (BitVec.ofNat 64 sd.remoteIdentityPublic.length)
  have hw96_p : Words96At (spF + 0x940#64) scTail96 = Pairs96At (spF + 0x940#64) scTail96 := by
    rw [← ptsTo_eq_words96 (spF + 0x940#64) hsc96, ptsTo_eq_pairs96 (spF + 0x940#64) hsc96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp28 hp48
  sep_rw [hp28, hp48, Entails.of_eq hw96_p]
  rw [hsv4]
  refine reaches_with_b35Sub b35Win1370Atom 0x1370 0xe4 hpl hctx b35Win1370Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun [_] hsub _ => ?_
  have _ := hsub
  rw [regs_eq_of_fields r ({ r with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := oPq, x22 := rcOut,
      x23 := oAlice, x24 := BitVec.ofNat 64 sd.aliceBaseKey.length, x25 := pkpWCap,
      x26 := BitVec.ofNat 64 sd.pqRatchetState.length, x27 := spF + 0x220#64, x28 := ppkWCap })
    (hsp := hsp) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23)
    (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28)]
  dsimp only [Pairs96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x1e4; sym_bind_regs rOut; exit_b35_to ctx 0x1554#64
  rw [hd8]
  sep_rw [← hp28, ← hp48]
  have hrc_bv : BitVec.ofNat 64 sd.receiverChains.length = 1#64 := by rw [hrc1]
  have hdst : (ptsToU64 (spF + 0xaa0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsToU64 (spF + 0xaa8#64) .full o1 ∗
      ptsToU64 (spF + 0xab0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
      ptsToU64 (spF + 0xab8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      ptsToU64 (spF + 0xac0#64) .full o2 ∗
      ptsToU64 (spF + 0xac8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
      ptsToU64 (spF + 0xad0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
      ptsToU64 (spF + 0xad8#64) .full o3 ∗
      ptsToU64 (spF + 0xae0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
      ptsToU64 (spF + 0xae8#64) .full 1#64 ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
      ptsToU64 (spF + 0xaf8#64) .full 1#64 ∗
      ptsToU64 (spF + 0xb00#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
      ptsToU64 (spF + 0xb08#64) .full oAlice ∗
      ptsToU64 (spF + 0xb10#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
      ptsToU64 (spF + 0xb18#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      ptsToU64 (spF + 0xb20#64) .full oPq ∗
      ptsToU64 (spF + 0xb28#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
      ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96 ∗
      ptsToU64 (spF + 0xb98#64) .full ppkWCap ∗ ptsToU64 (spF + 0xba0#64) .full ppkWBuf ∗
      ptsToU64 (spF + 0xba8#64) .full ppkWCap ∗ ptsToU32 (spF + 0xbb0#64) .full ppkWOpt0 ∗
      ptsToU32 (spF + 0xbb4#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 0xbb8#64) .full ppkWTs ∗
      ptsToU32 (spF + 0xbc0#64) .full ppkWSpk ∗ ptsTo (spF + 0xbc4#64) .full padPpkDst ∗
      ptsToU64 (spF + 0xbc8#64) .full pkpWCap ∗ ptsToU64 (spF + 0xbd0#64) .full pkpWBuf ∗
      ptsToU64 (spF + 0xbd8#64) .full pkpWCap ∗ ptsToU32 (spF + 0xbe0#64) .full pkpWId ∗
      ptsTo (spF + 0xbe4#64) .full padPkpDst ∗ ptsToU32 (spF + 0xbe8#64) .full 4#32 ∗
      ptsToU32 (spF + 0xbec#64) .full sd.previousCounter ∗
      ptsToU64 (spF + 0xbf0#64) .full (regIdWord sd) ∗
      ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
      ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
      ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
      ClonedVecParts m.Block oPq sd.pqRatchetState ∗
      ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
        OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
      ((ptsToU64 (spF + 0xae8#64) .full 1#64 ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
        ptsToU64 (spF + 0xaf8#64) .full 1#64) -∗
        VecProtoChainOwn m.Block (spF + 0xae8#64) .full sd.receiverChains) ∗
      ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
      ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey) ⊢
      SessionStructureOwn m.Block (spF + 0xaa0#64) .full sd := by
    have hp := pack_b35DstRaw (block := m.Block) (spF := spF) (o1 := o1) (o2 := o2) (o3 := o3)
      (oAlice := oAlice) (oPq := oPq) (scW0 := scW0) (rcOut := rcOut) (ppkWCap := ppkWCap)
      (ppkWBuf := ppkWBuf) (ppkWTs := ppkWTs) (pkpWCap := pkpWCap) (pkpWBuf := pkpWBuf)
      (ppkWOpt0 := ppkWOpt0) (ppkWOpt1 := ppkWOpt1) (ppkWSpk := ppkWSpk) (pkpWId := pkpWId)
      (scTail96 := scTail96) (padPpkDst := padPpkDst) (padPkpDst := padPkpDst) (sd := sd)
      (by bv_omega) hpPpkDst hpPkpDst
    dsimp only [B35DstRaw] at hp; rw [hsv4, hrc_bv] at hp; exact hp
  refine reaches_apply_sub hdst
    (by dsimp only [Words96At, ptsToU32, ptsToU64, ptsToU128]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h940_back : Pairs96At (spF + 0x940#64) scTail96 = ptsTo (spF + 0x940#64) .full scTail96 :=
    (ptsTo_eq_pairs96 (spF + 0x940#64) hsc96).symm
  refine reaches_apply_sub (Entails.of_eq h940_back)
    (by dsimp only [Pairs96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at spF 8 ?_; refine reaches_forget_at (spF + 0x08#64) 8 ?_
  refine reaches_forget_at (spF + 0x10#64) 8 ?_; refine reaches_forget_at (spF + 0x18#64) 4 ?_
  refine reaches_forget_at (spF + 0x1c#64) 4 ?_; refine reaches_forget_at (spF + 0x20#64) 8 ?_
  refine reaches_forget_at (spF + 0x28#64) 8 ?_; refine reaches_forget_at (spF + 0x30#64) 8 ?_
  refine reaches_forget_at (spF + 0x38#64) 8 ?_; refine reaches_forget_at (spF + 0x44#64) 4 ?_
  refine reaches_forget_at (spF + 0x48#64) 8 ?_; refine reaches_forget_at (spF + 0x50#64) 8 ?_
  refine reaches_forget_at (spF + 0x58#64) 8 ?_; refine reaches_forget_at (spF + 0x70#64) 8 ?_
  refine reaches_forget_at (spF + 0x90#64) 4 ?_; refine reaches_forget_at (spF + 0xc0#64) 8 ?_
  refine reaches_forget_at (spF + 0x940#64) 96 ?_ (hlen := hsc96)
  sep_rw [uninit_merge spF 8 8 16, uninit_merge spF 16 8 24, uninit_merge spF 24 4 28,
    uninit_merge spF 28 4 32, uninit_merge spF 32 8 40, uninit_merge spF 40 8 48,
    uninit_merge spF 48 8 56, uninit_merge spF 56 8 64, uninit_merge spF 64 4 68,
    uninit_merge spF 68 4 72, uninit_merge spF 72 8 80, uninit_merge spF 80 8 88,
    uninit_merge spF 88 8 0x60]
  exact Reaches.mono_pre (by sep_cancel) (hk rOut rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))

/-! ## 7. Composed Stage B Clone Theorem (`+0x08a0` → `+0x1554`) -/

/-- Steps Bug35's `message_decrypt_prekey` closure from `+0x08a0#64` through `SessionStructure::clone`
and version check (`4#32 == 4#32`) to `+0x1554#64`, entering and exiting `SmallClonePoolHeap`. -/
theorem b35_stageB_clone_to_1554 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (hpool : Bug35SmallPool onExit pl ctx m)
    {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {sd : ProtoSessionData} {sc rc0 : ProtoChainData}
    {ppk : ProtoPendingPreKeyData} {pkp : ProtoPendingKyberData}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Bug35DecPrekeyPlacement pl) (hctx : ctx ⊢ Bug35DecPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (ha : B35FrontArgsValid a)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed ≤ rem)
    (hcl_bnd : SessionStructureCloneBounded sd)
    (hsv4 : sd.sessionVersion = 4#32) (hmv4 : pm.message.messageVersion = 4#8)
    (h1ne : sd.localIdentityPublic ≠ []) (h2ne : sd.remoteIdentityPublic ≠ [])
    (h3ne : sd.rootKey ≠ []) (hal_ne : sd.aliceBaseKey ≠ []) (hpq_ne : sd.pqRatchetState ≠ [])
    (hsc_eq : sd.senderChain = some sc) (hrc_eq : sd.receiverChains = [rc0])
    (hppk_eq : sd.pendingPreKey = some ppk) (hppk_ne : ppk.baseKey ≠ [])
    (hpkp_eq : sd.pendingKyberPreKey = some pkp) (hpkp_ne : pkp.ciphertext ≠ [])
    (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx24 : rb.x24 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x1554#64)
        (B35PostClonePre m a rb0 rOut rem
          (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
          (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd)
          dqCt pm innerAddrs sd ctx Frame) post) :
    Reaches onExit (pl.atomAddr bug35MdpClosureAtom.id + 0x08a0#64)
      (B35StageBPre m a rb0 rb rem pa sa dqCt pm innerAddrs sd ctx Frame) post := by
  rcases hpool with ⟨PoolHeap, hpFor⟩
  dsimp only [B35StageBPre]; set spF := rb0.sp - 0xcf0#64
  have hsp_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa_sum : b35Part1Phys sd + b35Part2Phys sd + b35Part3Phys sd =
      amortizedSessionClonePhysCost sd := by
    dsimp only [b35Part1Phys, b35Part2Phys, b35Part3Phys, amortizedSessionClonePhysCost]; omega
  have hsa_sum : b35Part1Slots sd + b35Part2Slots sd + b35Part3Slots sd =
      amortizedSessionCloneSlotsCost sd := by
    dsimp only [b35Part1Slots, b35Part2Slots, b35Part3Slots, amortizedSessionCloneSlotsCost]; omega
  -- Enter SmallClonePoolHeap
  let paP := pa - SMALL_POOL_ENTRY_PHYS
  let saP := sa - SMALL_POOL_ENTRY_SLOTS
  have henter : m.Heap pa sa ⊢ PoolHeap paP saP := by
    rw [show pa = paP + SMALL_POOL_ENTRY_PHYS by omega,
        show sa = saP + SMALL_POOL_ENTRY_SLOTS by omega]
    exact hpFor.enter paP saP
  refine reaches_apply_sub henter (by sep_frame; exact Entails.rfl) ?_
  -- Split scratch stack regions & unpack SessionRecordRawOwn / SessionStructureOwn
  have hsp00 : ptsToUninit spF 0x60 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗
        ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
        ptsToUninit (spF + 0x40#64) 4 ∗ ptsToUninit (spF + 0x44#64) 4 ∗
        ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 16) := by
    rw [split_uninit spF 8 0x58 0x60,
        split_uninit (spF + 0x08#64) 8 0x50 0x58, show (spF + 0x08#64) + 8#64 = spF + 0x10#64 by bv_omega,
        split_uninit (spF + 0x10#64) 8 0x48 0x50, show (spF + 0x10#64) + 8#64 = spF + 0x18#64 by bv_omega,
        split_uninit (spF + 0x18#64) 4 0x44 0x48, show (spF + 0x18#64) + 4#64 = spF + 0x1c#64 by bv_omega,
        split_uninit (spF + 0x1c#64) 4 0x40 0x44, show (spF + 0x1c#64) + 4#64 = spF + 0x20#64 by bv_omega,
        split_uninit (spF + 0x20#64) 8 0x38 0x40, show (spF + 0x20#64) + 8#64 = spF + 0x28#64 by bv_omega,
        split_uninit (spF + 0x28#64) 8 0x30 0x38, show (spF + 0x28#64) + 8#64 = spF + 0x30#64 by bv_omega,
        split_uninit (spF + 0x30#64) 8 0x28 0x30, show (spF + 0x30#64) + 8#64 = spF + 0x38#64 by bv_omega,
        split_uninit (spF + 0x38#64) 8 0x20 0x28, show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
        split_uninit (spF + 0x40#64) 4 0x1c 0x20, show (spF + 0x40#64) + 4#64 = spF + 0x44#64 by bv_omega,
        split_uninit (spF + 0x44#64) 4 0x18 0x1c, show (spF + 0x44#64) + 4#64 = spF + 0x48#64 by bv_omega,
        split_uninit (spF + 0x48#64) 8 16 0x18, show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega]
  have hsp70 : ptsToUninit (spF + 0x70#64) 0x18 =
      (ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 16) := by
    rw [split_uninit (spF + 0x70#64) 8 16 0x18,
        show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega]
  have hsp90 : ptsToUninit (spF + 0x90#64) 0x10 =
      (ptsToUninit (spF + 0x90#64) 4 ∗ ptsToUninit (spF + 0x94#64) 12) := by
    rw [split_uninit (spF + 0x90#64) 4 12 0x10,
        show (spF + 0x90#64) + 4#64 = spF + 0x94#64 by bv_omega]
  have hspbc : ptsToUninit (spF + 0xbc#64) 0xc =
      (ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToUninit (spF + 0xc0#64) 8) := by
    rw [split_uninit (spF + 0xbc#64) 4 8 0xc,
        show (spF + 0xbc#64) + 4#64 = spF + 0xc0#64 by bv_omega]
  have hsp3f0 : ptsToUninit (spF + 0x3f0#64) 0x890 =
      (ptsToUninit (spF + 0x3f0#64) 104 ∗ ptsToUninit (spF + 0x458#64) 0x4e8 ∗
        ptsToUninit (spF + 0x940#64) 96 ∗ ptsToUninit (spF + 0x9a0#64) 0x100 ∗
        ptsToUninit (spF + 0xaa0#64) 344 ∗ ptsToUninit (spF + 0xbf8#64) 0x88) := by
    rw [split_uninit (spF + 0x3f0#64) 104 0x828 0x890,
        show (spF + 0x3f0#64) + 104#64 = spF + 0x458#64 by bv_omega,
        split_uninit (spF + 0x458#64) 0x4e8 0x340 0x828,
        show (spF + 0x458#64) + 0x4e8#64 = spF + 0x940#64 by bv_omega,
        split_uninit (spF + 0x940#64) 96 0x2e0 0x340,
        show (spF + 0x940#64) + 96#64 = spF + 0x9a0#64 by bv_omega,
        split_uninit (spF + 0x9a0#64) 0x100 0x1e0 0x2e0,
        show (spF + 0x9a0#64) + 0x100#64 = spF + 0xaa0#64 by bv_omega,
        split_uninit (spF + 0xaa0#64) 344 0x88 0x1e0,
        show (spF + 0xaa0#64) + 344#64 = spF + 0xbf8#64 by bv_omega]
  sep_rw [Entails.of_eq hsp00, Entails.of_eq hsp70, Entails.of_eq hsp90,
    Entails.of_eq hspbc, Entails.of_eq hsp3f0]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, SessionStructureOwn]
  sym_open_inv as ⟨hrec_368, hss_344⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Chain Parts 1 -> 2 -> 3 -> 4
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b35_clone_part1 m a hpFor hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd h1ne h2ne h3ne
      (by omega) (by omega) hsp hx19 hx20 hx24 hsimd) ?_
  sym_open_inv as ⟨r1, o1, o2, o3, r1_sp, r1_19, r1_20, r1_22, r1_23, r1_24, r1_25, r1_26,
    r1_27, r1_28, r1_29, hs1⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b35_clone_part2 m a hpFor hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd hsc_eq hrc_eq
      hppk_eq hppk_ne (by omega) (by omega) r1_sp r1_19 r1_20 r1_22 r1_23 r1_24 r1_25 r1_26
      r1_27 r1_28 hs1) ?_
  sym_open_inv as ⟨r2, scW0, rcOut, ppkWBuf, ppkWOpt0, ppkWOpt1, scTail96,
    hsc96, r2_sp, r2_19, r2_20, r2_22, r2_26, r2_27, r2_28, r2_29, hs2⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (b35_clone_part3 m a hpFor hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd hppk_eq hpkp_eq
      hpkp_ne hal_ne hpq_ne (by omega) (by omega) r2_sp r2_19 r2_20 r2_22 r2_26 r2_27 r2_28 hs2) ?_
  sym_open_inv as ⟨r3, pkpWBuf, oAlice, oPq, r3_sp, r3_19, r3_20, r3_21, r3_22, r3_23, r3_24,
    r3_25, r3_26, r3_27, r3_28, r3_29, hd8, hs3⟩
  -- Exit SmallClonePoolHeap back to m.Heap & repack source SessionRecordRawOwn
  have hpa_fin : paP - b35Part1Phys sd - b35Part2Phys sd - b35Part3Phys sd =
      pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd := by omega
  have hsa_fin : saP - b35Part1Slots sd - b35Part2Slots sd - b35Part3Slots sd =
      sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd := by omega
  rw [hpa_fin, hsa_fin]
  refine reaches_apply_sub (hpFor.exit _ _) (by sep_frame; exact Entails.rfl) ?_
  have hrepack_src :
      (RustVecVecU8Own m.Block (a.futPtr + 0xe0#64) .full [] ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) ⊢
      SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] (some sd) := by
    unfold SessionRecordRawOwn OptSessionStructureOwn SessionStructureOwn
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hss_344 ⊢
    rw [pure_eq_emp hrec_368, emp_sepConj, pure_eq_emp hss_344, emp_sepConj]; sep_perm
  refine reaches_apply_sub hrepack_src (by sep_frame; exact Entails.rfl) ?_
  have hmv32 : pm.message.messageVersion.zeroExtend 32 = 4#32 := by rw [hmv4]; rfl
  rw [hmv32]
  have hrc_len1 : sd.receiverChains.length = 1 := by rw [hrc_eq]; rfl
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (b35_clone_part4_assemble m a hpl hctx rb0 r3 spF o1 o2 o3 oAlice oPq scW0 rcOut
      (BitVec.ofNat 64 ppk.baseKey.length) ppkWBuf ppk.timestamp
      (BitVec.ofNat 64 pkp.ciphertext.length) pkpWBuf ppkWOpt0 ppkWOpt1 ppk.signedPreKeyId
      pkp.preKeyId scTail96 sd _ post hsp_al hsp_bnd hsc96 hsv4 hrc_len1
      r3_sp r3_19 r3_20 r3_21 r3_22 r3_23 r3_24 r3_25 r3_26 r3_27 r3_28 hd8 hs3
      fun rOut ho1 ho2 ho3 ho4 ho5 hso => ?_)
  have hmerge3f0 :
      (ptsToUninit (spF + 0x3f0#64) 104 ∗ ptsToUninit (spF + 0x458#64) 0x4e8 ∗
        ptsToUninit (spF + 0x940#64) 96 ∗ ptsToUninit (spF + 0x9a0#64) 0x100) =
      ptsToUninit (spF + 0x3f0#64) 0x6b0 := by
    have h1 := uninit_merge (spF + 0x940#64) 96 0x100 0x160
    have h2 := uninit_merge (spF + 0x458#64) 0x4e8 0x160 0x648
    have h3 := uninit_merge (spF + 0x3f0#64) 104 0x648 0x6b0
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [h1, h2, h3]
  sep_rw [Entails.of_eq hsp70.symm, Entails.of_eq hsp90.symm, Entails.of_eq hspbc.symm,
    Entails.of_eq hmerge3f0]
  exact Reaches.mono_pre
    (by dsimp only [B35PostClonePre, spF]; rw [hmv32]; sep_cancel)
    (hk rOut ho1 ho2 ho3 ho4 (ho5.trans (r3_29.trans (r2_29.trans (r1_29.trans hx29)))) hso)

end BugInjection.Proofs.Computational.NatTail.Bug35DecryptPrekey3
