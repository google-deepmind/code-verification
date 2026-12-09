/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.SmallClonePool3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b

/-!
# `message_decrypt_prekey` Stage B Part 1c: `SessionStructure::clone` Stage 1 (`Cli.HandshakeDecryptPrekey2c`)

Proves `mdp_clone_stage1` (`+0x1738..+0x1a1c`: `localIdentityPublic`, `remoteIdentityPublic`,
`rootKey`, `senderChain`, `receiverChains`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches ReachesAt StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_zero emp_sepConj sepConj_emp pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepImp_intro sepImp_mp)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.RatchetDefs (vecU8ClonePhysCost vecU8CloneSlotsCost
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots amortizedChainSliceClonePhys
  amortizedChainSliceCloneSlots amortizedVecChainClonePhys amortizedVecChainCloneSlots
  ProtoChainCloneBounded SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_hrm)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit
  ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure reloc_protoChain
  ClonedVecParts max_malloc_req_lt_pow63 alloc_u8_pure memcpy_u8_pure)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec_frameX16
  amortizedProtoChainCloneSpec_frameX30)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  sepImp_mp_swap liftMdpSymOk liftMdpAtomOk reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  mdpWin16b4Atom mdpWin16b4Atom_ok mdpWin189cAtom mdpWin189cAtom_ok
  reaches_forget_at reaches_exit_sub Words96At ptsTo_eq_words96 peek_rustVecU8_len peek_vecProtoChain_len
  repack_vec_empty unpack_rustVecU8_nonempty repack_vec_nonempty protoChain_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (mdp_clone_receiver_loop)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 amortizedProtoChainCloneSpec_frameX16
  amortizedProtoChainCloneSpec_frameX30 readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

private theorem reaches_finish_ex2 {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : MachineRegs → α → Prop} {R : MachineRegs → α → SepProp}
    (r : MachineRegs) (x : α) (hq : Q r x) (h : P ⊢ R r x) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ ∃ₛ r' x', ⌜Q r' x'⌝ ∗ R r' x') :=
  Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hq h)
    (Entails.trans (sepExists_intro (fun x' => ⌜Q r x'⌝ ∗ R r x') x)
      (sepExists_intro (fun r' => ∃ₛ x', ⌜Q r' x'⌝ ∗ R r' x') r))) (Reaches.refl onExit pc _)

private theorem unpack_vecProtoChain_nonempty (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (rcs : List ProtoChainData) (hne : rcs.length ≠ 0) :
    VecProtoChainOwn block p .full rcs ⊢
      ∃ₛ (rcCap : Nat) (rcSrcBuf : BitVec 64),
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ rcs.length ≤ rcCap ∧ rcCap < 2 ^ 63 ∧ 104 * rcCap < 2 ^ 63 ∧
          rcSrcBuf ≠ 0#64 ∧ rcSrcBuf.toNat % 8 = 0 ∧ rcSrcBuf.toNat + 104 * rcCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (p + 8#64) .full rcSrcBuf ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 rcs.length) ∗
        ProtoChainSliceOwn block rcSrcBuf .full rcs ∗
        ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * rcs.length)) (104 * (rcCap - rcs.length)) ∗
        block rcSrcBuf (104 * rcCap) := by
  dsimp only [VecProtoChainOwn]
  refine sepExists_elim fun rcCap => sepExists_elim fun rcSrcBuf => pure_sepConj_elim_left fun hp => ?_
  have hcNe : rcCap ≠ 0 := by omega
  simp only [hcNe, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
  exact pure_sepConj_intro_left hp (by sep_perm)

@[expose] def stage1Phys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + amortizedOptChainClonePhys sd.senderChain +
  amortizedVecChainClonePhys sd.receiverChains

@[expose] def stage1Slots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + amortizedOptChainCloneSlots sd.senderChain +
  amortizedVecChainCloneSlots sd.receiverChains

set_option maxHeartbeats 400000 in
private theorem mdp_clone_stage1a {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
      vecU8ClonePhysCost sd.rootKey ≤ pa)
    (hsa : vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
      vecU8CloneSlotsCost sd.rootKey ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx26 : rb.x26 = spF + 0x380#64) (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1738#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1924#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x90#64) 8 ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 4 ∗ PoolHeap pa sa)
      (∃ₛ (r3 : MachineRegs) (o1 o2 o3 : BitVec 64),
        ⌜r3.sp = spF ∧ r3.x19 = a.futPtr ∧ r3.x20 = a.pollSretPtr ∧ r3.x22 = spF + 0x940#64 ∧
          r3.x23 = BitVec.ofNat 64 sd.rootKey.length ∧
          r3.x24 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧ r3.x25 = o1 ∧
          r3.x26 = spF + 0x380#64 ∧ r3.x27 = spF + 0x220#64 ∧ r3.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r3⌝ ∗
        regsOwn r3 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU64 (spF + 0x38#64) .full o3 ∗ ptsToU64 (spF + 0x90#64) .full o2 ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        PoolHeap (pa - vecU8ClonePhysCost sd.localIdentityPublic - vecU8ClonePhysCost sd.remoteIdentityPublic -
            vecU8ClonePhysCost sd.rootKey)
          (sa - vecU8CloneSlotsCost sd.localIdentityPublic - vecU8CloneSlotsCost sd.remoteIdentityPublic -
            vecU8CloneSlotsCost sd.rootKey)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨hm1, hm2, hm3, _⟩
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hfut_bnd; have _ := hsp_bnd
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - vecU8ClonePhysCost sd.localIdentityPublic
  let sa1 := sa - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic
  let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  let pa3 := pa2 - vecU8ClonePhysCost sd.rootKey
  let sa3 := sa2 - vecU8CloneSlotsCost sd.rootKey
  -- Step 1.1: `localIdentityPublic` (`0x1738 -> 0x18a0`)
  have hs_v1 : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1738#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x18a0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗ ptsToUninit (spF + 0xd0#64) 4 ∗ PoolHeap pa sa)
      (∃ₛ (r1 : MachineRegs) (o1 : BitVec 64),
        ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧
          r1.x24 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧ r1.x25 = o1 ∧
          r1.x26 = spF + 0x380#64 ∧ r1.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗ ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ PoolHeap pa1 sa1) := by
    unfold ReachesAt
    have hr0 : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x26 := spF + 0x380#64 } := by
      cases rb; dsimp only at hsp hx19 hx20 hx26 ⊢; rw [hsp, hx19, hx20, hx26]
    by_cases h10 : sd.localIdentityPublic.length = 0
    · sep_rw [peek_rustVecU8_len m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin16b4Atom 0x16b4 0x84 hpl hctx mdpWin16b4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr0]; sym_steps; sym_branch hbr1
      · refine reaches_exit_sub pl ctx 0x189c#64 ?_; sym_bind_regs r1a
        refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
        have _ := hsub2; sym_steps to 0x04; refine reaches_exit_sub pl ctx 0x18a0#64 ?_; sym_bind_regs r1
        have hp1 : pa = pa1 := by simp [pa1, vecU8ClonePhysCost, h10]
        have hs1 : sa = sa1 := by simp [sa1, vecU8CloneSlotsCost, h10]
        refine reaches_apply_sub (repack_vec_empty m.Block (a.futPtr + 0xf8#64) h10)
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact reaches_finish_ex2 r1 1#64 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd (simdV10To15Eq_upd hsimd)⟩
          (by rw [hp1, hs1]; dsimp only [ptsToU32]; sep_cancel)
      · exfalso; simp [h10] at hbr1
    · sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0xf8#64) sd.localIdentityPublic h10]
      sym_open_inv as ⟨b1, hbnd1⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin16b4Atom 0x16b4 0x84 hpl hctx mdpWin16b4Atom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin16b4Atom.id 0x98; have _ := hven mdpWin16b4Atom.id 0xa4; have _ := hven mdpWin16b4Atom.id 0xb8
      have _ := hsp_al; have _ := hrem; rw [hr0]; sym_steps; sym_branch hbr1
      · exfalso; exact h10 ((ofNat64_eq_zero_iff (by omega)).mp hbr1)
      · sym_steps; sym_call (liftMdpSymOk mdpWin16b4Atom 0x16b4 hshim0)
        have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsA; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hm1
          (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [h10, ↓reduceIte] at hpa; omega)
          (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [h10, ↓reduceIte] at hsa; omega)
        sym_call (liftMdpSymOk mdpWin16b4Atom 0x16b4 (hpool.alloc_std_ok pa sa))
        have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let o1 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o1) (n := sd.localIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun ho1Ne _ ho1Bnd => ?_
          sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm1 ho1Bnd hbnd1
          sym_call (liftMdpSymOk mdpWin16b4Atom 0x16b4 (memcpy_in_hrm .full sd.localIdentityPublic hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
          sym_steps 1; refine reaches_exit_sub pl ctx 0x18a0#64 ?_; sym_bind_regs r1
          have hp1 : pa - mallocPhysCost sd.localIdentityPublic.length = pa1 := by simp [pa1, vecU8ClonePhysCost, h10]
          have hs1 : sa - mallocSlotsCost sd.localIdentityPublic.length = sa1 := by simp [sa1, vecU8CloneSlotsCost, h10]
          refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0xf8#64) b1 o1 h10 (by omega) ho1Ne ho1Bnd)
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact reaches_finish_ex2 r1 o1
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsC⟩
            (by rw [hp1, hs1]; dsimp only [ptsToU32]; sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_v1 ?_
  sym_open_inv as ⟨r1, o1, r1_sp, r1_19, r1_20, r1_24, r1_25, r1_26, r1_29, hs1⟩
  -- Step 1.2: `remoteIdentityPublic` (`0x18a0 -> 0x18e8`)
  have hs_v2 : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x18a0#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x18e8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        ptsToUninit (spF + 0x90#64) 8 ∗ ptsToUninit (spF + 0xc8#64) 8 ∗ PoolHeap pa1 sa1)
      (∃ₛ (r2 : MachineRegs) (o2 : BitVec 64),
        ⌜r2.sp = spF ∧ r2.x19 = a.futPtr ∧ r2.x20 = a.pollSretPtr ∧ r2.x22 = spF + 0x940#64 ∧
          r2.x24 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧ r2.x25 = o1 ∧
          r2.x26 = spF + 0x380#64 ∧ r2.x27 = spF + 0x220#64 ∧ r2.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        ptsToU64 (spF + 0x90#64) .full o2 ∗ ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗ PoolHeap pa2 sa2) := by
    unfold ReachesAt
    have hr1 : r1 = { r1 with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
        x24 := BitVec.ofNat 64 sd.localIdentityPublic.length, x25 := o1, x26 := spF + 0x380#64 } := by
      cases r1; dsimp only at r1_sp r1_19 r1_20 r1_24 r1_25 r1_26 ⊢; rw [r1_sp, r1_19, r1_20, r1_24, r1_25, r1_26]
    by_cases h20 : sd.remoteIdentityPublic.length = 0
    · sep_rw [peek_rustVecU8_len m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x04 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr1]; sym_steps; sym_branch hbr2
      · sym_steps to 0x4c; refine reaches_exit_sub pl ctx 0x18e8#64 ?_; sym_bind_regs r2
        have hp2 : pa1 = pa2 := by simp [pa2, vecU8ClonePhysCost, h20]
        have hs2 : sa1 = sa2 := by simp [sa2, vecU8CloneSlotsCost, h20]
        refine reaches_apply_sub (repack_vec_empty m.Block (a.futPtr + 0x110#64) h20)
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact reaches_finish_ex2 r2 1#64 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r1_29, simdV10To15Eq_upd hs1⟩
          (by rw [hp2, hs2]; dsimp only [ptsToU64]; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]; sep_cancel)
      · exfalso; simp [h20] at hbr2
    · sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x110#64) sd.remoteIdentityPublic h20]
      sym_open_inv as ⟨b2, hbnd2⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x04 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0x18; have _ := hven mdpWin189cAtom.id 0x24; have _ := hven mdpWin189cAtom.id 0x38
      have _ := hsp_al; have _ := hrem; rw [hr1]; sym_steps; sym_branch hbr2
      · exfalso; exact h20 ((ofNat64_eq_zero_iff (by omega)).mp hbr2)
      · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
        have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs1) hcsA; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hm2
          (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h20, ↓reduceIte] at hpa ⊢; omega)
          (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h20, ↓reduceIte] at hsa ⊢; omega)
        sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa1 sa1))
        have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let o2 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o2) (n := sd.remoteIdentityPublic.length) (by sep_frame; exact Entails.rfl) fun ho2Ne _ ho2Bnd => ?_
          sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm2 ho2Bnd hbnd2
          sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full sd.remoteIdentityPublic hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
          sym_steps to 0x4c; refine reaches_exit_sub pl ctx 0x18e8#64 ?_; sym_bind_regs r2
          have hp2 : pa1 - mallocPhysCost sd.remoteIdentityPublic.length = pa2 := by simp [pa2, vecU8ClonePhysCost, h20]
          have hs2 : sa1 - mallocSlotsCost sd.remoteIdentityPublic.length = sa2 := by simp [sa2, vecU8CloneSlotsCost, h20]
          refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x110#64) b2 o2 h20 (by omega) ho2Ne ho2Bnd)
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact reaches_finish_ex2 r2 o2
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r1_29, simdV10To15Eq_upd hsC⟩
            (by rw [hp2, hs2]; dsimp only [r2, ptsToU64]; sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_v2 ?_
  sym_open_inv as ⟨r2, o2, r2_sp, r2_19, r2_20, r2_22, r2_24, r2_25, r2_26, r2_27, r2_29, hs2⟩
  -- Step 1.3: `rootKey` (`0x18e8 -> 0x1924`)
  have hs_v3 : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x18e8#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1924#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToUninit (spF + 0x38#64) 8 ∗ PoolHeap pa2 sa2)
      (∃ₛ (r3 : MachineRegs) (o3 : BitVec 64),
        ⌜r3.sp = spF ∧ r3.x19 = a.futPtr ∧ r3.x20 = a.pollSretPtr ∧ r3.x22 = spF + 0x940#64 ∧
          r3.x23 = BitVec.ofNat 64 sd.rootKey.length ∧
          r3.x24 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧ r3.x25 = o1 ∧
          r3.x26 = spF + 0x380#64 ∧ r3.x27 = spF + 0x220#64 ∧ r3.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r3⌝ ∗
        regsOwn r3 ∗ StackBelow spF rem ∗ RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        ptsToU64 (spF + 0x38#64) .full o3 ∗ ClonedVecParts m.Block o3 sd.rootKey ∗ PoolHeap pa3 sa3) := by
    unfold ReachesAt
    have hr2 : r2 = { r2 with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := spF + 0x940#64,
        x24 := BitVec.ofNat 64 sd.localIdentityPublic.length, x25 := o1,
        x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
      cases r2; dsimp only at r2_sp r2_19 r2_20 r2_22 r2_24 r2_25 r2_26 r2_27 ⊢
      rw [r2_sp, r2_19, r2_20, r2_22, r2_24, r2_25, r2_26, r2_27]
    by_cases h30 : sd.rootKey.length = 0
    · sep_rw [peek_rustVecU8_len m.Block (a.futPtr + 0x128#64) sd.rootKey]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x4c hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr2]; sym_steps; sym_branch hbr3
      · sym_steps to 0x88; refine reaches_exit_sub pl ctx 0x1924#64 ?_; sym_bind_regs r3
        have hp3 : pa2 = pa3 := by simp [pa3, vecU8ClonePhysCost, h30]
        have hs3 : sa2 = sa3 := by simp [sa3, vecU8CloneSlotsCost, h30]
        refine reaches_apply_sub (repack_vec_empty m.Block (a.futPtr + 0x128#64) h30)
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact reaches_finish_ex2 r3 1#64 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r2_29, simdV10To15Eq_upd hs2⟩
          (by rw [hp3, hs3]; dsimp only [ptsToU64]; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]; sep_cancel)
      · exfalso; simp [h30] at hbr3
    · sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x128#64) sd.rootKey h30]
      sym_open_inv as ⟨b3, hbnd3⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x4c hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0x58; have _ := hven mdpWin189cAtom.id 0x64; have _ := hven mdpWin189cAtom.id 0x78
      have _ := hsp_al; have _ := hrem; rw [hr2]; sym_steps; sym_branch hbr3
      · exfalso; exact h30 ((ofNat64_eq_zero_iff (by omega)).mp hbr3)
      · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
        have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs2) hcsA; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa2) (sa := sa2) (by omega) hm3
          (by dsimp only [pa2, pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [h30, ↓reduceIte] at hpa ⊢; omega)
          (by dsimp only [sa2, sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [h30, ↓reduceIte] at hsa ⊢; omega)
        sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa2 sa2))
        have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let o3 := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := o3) (n := sd.rootKey.length) (by sep_frame; exact Entails.rfl) fun ho3Ne _ ho3Bnd => ?_
          sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hm3 ho3Bnd hbnd3
          sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full sd.rootKey hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
          sym_steps to 0x88; refine reaches_exit_sub pl ctx 0x1924#64 ?_; sym_bind_regs r3
          have hp3 : pa2 - mallocPhysCost sd.rootKey.length = pa3 := by simp [pa3, vecU8ClonePhysCost, h30]
          have hs3 : sa2 - mallocSlotsCost sd.rootKey.length = sa3 := by simp [sa3, vecU8CloneSlotsCost, h30]
          refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x128#64) b3 o3 h30 (by omega) ho3Ne ho3Bnd)
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact reaches_finish_ex2 r3 o3
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r2_29, simdV10To15Eq_upd hsC⟩
            (by rw [hp3, hs3]; dsimp only [ptsToU64]; sep_cancel)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_v3 ?_
  sym_open_inv as ⟨r3, o3, r3_sp, r3_19, r3_20, r3_22, r3_23, r3_24, r3_25, r3_26, r3_27, r3_29, hs3⟩
  exact Reaches.mono_pre
    (by dsimp only [pa3, pa2, pa1, sa3, sa2, sa1]
        refine Entails.trans ?_ (sepExists_intro _ r3)
        refine Entails.trans ?_ (sepExists_intro _ o1)
        refine Entails.trans ?_ (sepExists_intro _ o2)
        refine Entails.trans ?_ (sepExists_intro _ o3)
        rw [pure_eq_emp ⟨r3_sp, r3_19, r3_20, r3_22, r3_23, r3_24, r3_25, r3_26, r3_27, r3_29, hs3⟩, emp_sepConj]
        sep_cancel)
    (Reaches.refl _ _ _)

set_option maxHeartbeats 400000 in
theorem mdp_clone_stage1 {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1Phys sd ≤ pa) (hsa : stage1Slots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx26 : rb.x26 = spF + 0x380#64) (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1738#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
        ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 16 ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x90#64) 8 ∗
        ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 4 ∗
        ptsToUninit (spF + 0x3f0#64) 104 ∗ ptsToUninit (spF + 0x940#64) 96 ∗ PoolHeap pa sa)
      (∃ₛ (rb' : MachineRegs) (o1 o2 o3 scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8)),
        ⌜scTail96.length = 96 ∧ rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧
          rb'.x25 = rcOut ∧ rb'.x27 = spF + 0x220#64 ∧
          rb'.x28 = BitVec.ofNat 64 sd.receiverChains.length ∧ rb'.x29 = rb.x29 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0xf8#64) .full sd.localIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x110#64) .full sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (a.futPtr + 0x128#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        ptsToU32 (a.futPtr + 0x240#64) .full sd.sessionVersion ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU64 (spF + 0x38#64) .full o3 ∗
        ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
        ptsToU64 (spF + 0x50#64) .full o1 ∗
        ptsToU64 (spF + 0x70#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0x90#64) .full o2 ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
        ptsToU32 (spF + 0xd0#64) .full sd.sessionVersion ∗
        ptsToUninit (spF + 0x3f0#64) 104 ∗ Words96At (spF + 0x940#64) scTail96 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗
        ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
          ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (spF + 0xae8#64) .full sd.receiverChains) ∗
        PoolHeap (pa - stage1Phys sd) (sa - stage1Slots sd)) := by
  unfold ReachesAt
  have hcl_bnd0 := hcl_bnd
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_max, hrc_all, _⟩
  dsimp only [stage1Phys, stage1Slots] at hpa hsa
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let pa1 := pa - vecU8ClonePhysCost sd.localIdentityPublic
  let sa1 := sa - vecU8CloneSlotsCost sd.localIdentityPublic
  let pa2 := pa1 - vecU8ClonePhysCost sd.remoteIdentityPublic
  let sa2 := sa1 - vecU8CloneSlotsCost sd.remoteIdentityPublic
  let pa3 := pa2 - vecU8ClonePhysCost sd.rootKey
  let sa3 := sa2 - vecU8CloneSlotsCost sd.rootKey
  let pa4 := pa3 - amortizedOptChainClonePhys sd.senderChain
  let sa4 := sa3 - amortizedOptChainCloneSlots sd.senderChain
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage1a m a hpool hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd0 (by omega) (by omega)
      hsp hx19 hx20 hx26 hsimd) ?_
  sym_open_inv as ⟨r3, o1, o2, o3, r3_sp, r3_19, r3_20, r3_22, r3_23, r3_24, r3_25, r3_26, r3_27, r3_29, hs3⟩
  -- Step 1.4: `senderChain` (`0x1924 -> 0x1978`)
  have hb30_bnd : (spF + 0xb30#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hs_sc : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1924#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1978#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x3f0#64) 104 ∗ ptsToUninit (spF + 0x940#64) 96 ∗ PoolHeap pa3 sa3)
      (∃ₛ (r4 : MachineRegs) (scW0 : BitVec 64) (scTail96 : List (BitVec 8)),
        ⌜scTail96.length = 96 ∧ r4.sp = spF ∧ r4.x19 = a.futPtr ∧ r4.x20 = a.pollSretPtr ∧
          r4.x23 = BitVec.ofNat 64 sd.rootKey.length ∧
          r4.x24 = BitVec.ofNat 64 sd.localIdentityPublic.length ∧ r4.x25 = o1 ∧
          r4.x27 = spF + 0x220#64 ∧ r4.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r4⌝ ∗
        regsOwn r4 ∗ StackBelow spF rem ∗ OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full sd.senderChain ∗
        ptsToU32 (a.futPtr + 0x244#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x30#64) .full scW0 ∗ ptsToU32 (spF + 0x44#64) .full sd.previousCounter ∗
        ptsToUninit (spF + 0x3f0#64) 104 ∗ Words96At (spF + 0x940#64) scTail96 ∗
        ((ptsToU64 (spF + 0xb30#64) .full scW0 ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full sd.senderChain) ∗
        PoolHeap pa4 sa4) := by
    unfold ReachesAt
    have hr3 : r3 = { r3 with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := spF + 0x940#64,
        x23 := BitVec.ofNat 64 sd.rootKey.length,
        x24 := BitVec.ofNat 64 sd.localIdentityPublic.length, x25 := o1,
        x26 := spF + 0x380#64, x27 := spF + 0x220#64 } := by
      cases r3; dsimp only at r3_sp r3_19 r3_20 r3_22 r3_23 r3_24 r3_25 r3_26 r3_27 ⊢
      rw [r3_sp, r3_19, r3_20, r3_22, r3_23, r3_24, r3_25, r3_26, r3_27]
    cases hsc_eq : sd.senderChain with
    | none =>
      have hunpack_sc : OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full none ⊢
          ∃ₛ scSrcTail : List (BitVec 8),
            ⌜(a.futPtr + 0x188#64).toNat + 104 ≤ 2 ^ 64 ∧ scSrcTail.length = 96⌝ ∗
            ptsToU64 (a.futPtr + 0x188#64) .full vecNoneNicheWord ∗
            ptsTo ((a.futPtr + 0x188#64) + 8#64) .full scSrcTail := by
        dsimp only [OptProtoChainOwn]; exact Entails.rfl
      sep_rw [hunpack_sc]; sym_open_inv as ⟨scSrcTail, h188_104, hscSrc96⟩
      refine reaches_mat_uninit (spF + 0x940#64) 96 (by sep_frame; exact Entails.rfl) fun scTail96 hsc96 => ?_
      rw [ptsTo_eq_words96 (spF + 0x940#64) hsc96]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x88 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0xdc; refine reaches_exit_sub pl ctx 0x1978#64 ?_; sym_bind_regs r4
      have hp4 : pa3 = pa4 := by simp [pa4, hsc_eq, amortizedOptChainClonePhys]
      have hs4 : sa3 = sa4 := by simp [sa4, hsc_eq, amortizedOptChainCloneSlots]
      have hpack_src : (ptsToU64 (a.futPtr + 392#64) .full vecNoneNicheWord ∗ ptsTo (a.futPtr + 400#64) .full scSrcTail) ⊢
          OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full none := by
        dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepExists_intro _ scSrcTail); rw [pure_eq_emp ⟨h188_104, hscSrc96⟩, emp_sepConj]; exact Entails.rfl
      have hwand_dst : emp ⊢ ((ptsToU64 (spF + 0xb30#64) .full vecNoneNicheWord ∗ Words96At (spF + 0xb38#64) scTail96) -∗
          OptProtoChainOwn m.Block (spF + 0xb30#64) .full none) := by
        refine sepImp_intro ?_; rw [emp_sepConj, ← ptsTo_eq_words96 (spF + 0xb38#64) hsc96]; dsimp only [OptProtoChainOwn]
        rw [show (spF + 0xb30#64) + 8#64 = spF + 0xb38#64 by bv_omega]
        refine Entails.trans ?_ (sepExists_intro _ scTail96); rw [pure_eq_emp ⟨hb30_bnd, hsc96⟩, emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hpack_src (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre
        (by rw [hp4, hs4, ← emp_sepConj (PoolHeap pa4 sa4)]; sep_rw [hwand_dst]
            dsimp only [ptsToU32, ptsToU64]
            refine Entails.trans ?_ (sepExists_intro _ r4); refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
            refine Entails.trans ?_ (sepExists_intro _ scTail96)
            rw [pure_eq_emp ⟨hsc96, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r3_29, simdV10To15Eq_upd hs3⟩, emp_sepConj]; sep_cancel)
        (Reaches.refl _ _ _)
    | some ch =>
      rw [hsc_eq] at hsc_bnd
      have hunpack_sc : OptProtoChainOwn m.Block (a.futPtr + 0x188#64) .full (some ch) =
          ProtoChainOwn m.Block (a.futPtr + 0x188#64) .full ch := rfl
      rw [hunpack_sc]
      sep_rw [protoChain_peek_cap m.Block (a.futPtr + 0x188#64) ch]; sym_open_inv as ⟨scCap, hsc63⟩
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x88 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0xa4; have _ := hsp_al; have _ := hrem
      have h3f0_104 : (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
      rw [hr3]; sym_steps; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hsc63 (beq_iff_eq.mp hcmn))
      · refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 392#64) .full (BitVec.ofNat 64 scCap)) (ProtoChainOwn m.Block (a.futPtr + 392#64) .full ch))
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        sym_steps
        have hp_ch : spF + 1008#64 = spF + 0x3f0#64 ∧ a.futPtr + 392#64 = a.futPtr + 392#64 ∧
            (spF + 0x3f0#64).toNat + 104 ≤ 2 ^ 64 ∧ ProtoChainCloneBounded ch ∧
            amortizedProtoChainClonePhys ch ≤ pa3 ∧ amortizedProtoChainCloneSlots ch ≤ sa3 :=
          ⟨rfl, rfl, h3f0_104, hsc_bnd,
           by rw [hsc_eq] at hpa; dsimp only [pa3, pa2, pa1, amortizedOptChainClonePhys] at hpa ⊢; omega,
           by rw [hsc_eq] at hsa; dsimp only [sa3, sa2, sa1, amortizedOptChainCloneSlots] at hsa ⊢; omega⟩
        obtain ⟨_, _, _, _, _, _⟩ := hp_ch
        sym_call (liftMdpAtomOk mdpWin189cAtom 0x189c (hpool.chain_clone_ok m.Block (spF + 0x3f0#64) (a.futPtr + 392#64) .full ch pa3 sa3))
        have hcs1 := ‹CalleeSavedPreserved _ _›; have hs3a := simdV10To15Eq_step (simdV10To15Eq_upd hs3) hcs1
        refine reaches_apply_sub (reloc_protoChain m.Block .full ch (spF + 0x3f0#64) (spF + 0xb30#64) hb30_bnd)
          (by sep_frame; exact Entails.rfl) ?_
        sym_open_inv as ⟨raw104, hraw104⟩
        have hraw_sp : ptsTo (spF + 0x3f0#64) .full raw104 =
            (ptsToU64 (spF + 0x3f0#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0x3f8#64) (raw104.drop 8)) := by
          rw [split_ptsTo_word64 (spF + 0x3f0#64) (n := 96) hraw104, ptsTo_eq_words96 ((spF + 0x3f0#64) + 8#64) (by simp [hraw104])]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hraw_sp]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0xdc; refine reaches_exit_sub pl ctx 0x1978#64 ?_; sym_bind_regs r4
        repeat rw [← ptsToU128_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hp4 : pa3 - amortizedProtoChainClonePhys ch = pa4 := by simp [pa4, hsc_eq, amortizedOptChainClonePhys]
        have hs4 : sa3 - amortizedProtoChainCloneSlots ch = sa4 := by simp [sa4, hsc_eq, amortizedOptChainCloneSlots]
        have hwand_dst : (ptsTo (spF + 0xb30#64) .full raw104 -∗ ProtoChainOwn m.Block (spF + 0xb30#64) .full ch) ⊢
            ((ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0xb38#64) (raw104.drop 8)) -∗
              OptProtoChainOwn m.Block (spF + 0xb30#64) .full (some ch)) := by
          refine sepImp_intro ?_
          have hb30_eq : (ptsToU64 (spF + 0xb30#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0xb38#64) (raw104.drop 8)) =
              ptsTo (spF + 0xb30#64) .full raw104 := by
            rw [split_ptsTo_word64 (spF + 0xb30#64) (n := 96) hraw104, ptsTo_eq_words96 ((spF + 0xb30#64) + 8#64) (by simp [hraw104])]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hb30_eq]; exact sepImp_mp _ _
        refine reaches_apply_sub (Entails.of_eq hraw_sp.symm)
          (by dsimp only [Words96At, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_at (spF + 0x3f0#64) 104 ?_ (hlen := hraw104)
        refine reaches_apply_sub hwand_dst (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by rw [hp4, hs4]; dsimp only [Words96At, ptsToU32, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
              refine Entails.trans ?_ (sepExists_intro _ r4)
              refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE raw104 0))
              refine Entails.trans ?_ (sepExists_intro _ (raw104.drop 8))
              rw [pure_eq_emp ⟨by simp [hraw104], rfl, rfl, rfl, rfl, rfl, rfl, rfl, (r3_29 : r4.x29 = rb.x29), simdV10To15Eq_upd hs3a⟩, emp_sepConj]
              sep_cancel)
          (Reaches.refl _ _ _)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_sc ?_
  sym_open_inv as ⟨r4, scW0, scTail96, hsc96, r4_sp, r4_19, r4_20, r4_23, r4_24, r4_25, r4_27, r4_29, hs4⟩
  -- Step 1.5: `receiverChains` (`0x1978 -> 0x1a1c`)
  have hae8_24 : (spF + 0xae8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hp_end : pa4 - amortizedVecChainClonePhys sd.receiverChains = pa - stage1Phys sd := by
    dsimp only [pa4, pa3, pa2, pa1, stage1Phys]; omega
  have hs_end : sa4 - amortizedVecChainCloneSlots sd.receiverChains = sa - stage1Slots sd := by
    dsimp only [sa4, sa3, sa2, sa1, stage1Slots]; omega
  have hr4 : r4 = { r4 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x23 := BitVec.ofNat 64 sd.rootKey.length,
      x24 := BitVec.ofNat 64 sd.localIdentityPublic.length, x25 := o1, x27 := spF + 0x220#64 } := by
    cases r4; dsimp only at r4_sp r4_19 r4_20 r4_23 r4_24 r4_25 r4_27 ⊢
    rw [r4_sp, r4_19, r4_20, r4_23, r4_24, r4_25, r4_27]
  have hp48 := ptsToU64_pair_eq (spF + 0x48#64) (BitVec.ofNat 64 sd.rootKey.length) o1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp48
  cases hrcs : sd.receiverChains with
  | nil =>
    sep_rw [peek_vecProtoChain_len m.Block (a.futPtr + 0x140#64) []]
    simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0xdc hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub; rw [hr4]; sym_steps to 0x180; refine reaches_exit_sub pl ctx 0x1a1c#64 ?_; sym_bind_regs r5
    sep_rw [← hp48]
    refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 336#64) .full 0#64) (VecProtoChainOwn m.Block (a.futPtr + 320#64) .full []))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    have hp5 : pa4 = pa - stage1Phys sd := by rw [← hp_end]; simp [amortizedVecChainClonePhys, hrcs]
    have hs5 : sa4 = sa - stage1Slots sd := by rw [← hs_end]; simp [amortizedVecChainCloneSlots, hrcs]
    have hwand_rc : emp ⊢ ((ptsToU64 (spF + 0xae8#64) .full 0#64 ∗ ptsToU64 (spF + 0xaf0#64) .full 8#64 ∗ ptsToU64 (spF + 0xaf8#64) .full 0#64) -∗
        VecProtoChainOwn m.Block (spF + 0xae8#64) .full []) := by
      refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [VecProtoChainOwn, List.length_nil]
      refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
      rw [pure_eq_emp ⟨hae8_24, Nat.le_refl 0, by simp, by simp, by decide, by decide, by bv_omega⟩, emp_sepConj]
      simp only [↓reduceIte, sepConj_emp]; sep_perm
    exact Reaches.mono_pre
      (by rw [hp5, hs5, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hwand_rc]
          dsimp only [ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ r5); refine Entails.trans ?_ (sepExists_intro _ o1)
          refine Entails.trans ?_ (sepExists_intro _ o2); refine Entails.trans ?_ (sepExists_intro _ o3)
          refine Entails.trans ?_ (sepExists_intro _ scW0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
          refine Entails.trans ?_ (sepExists_intro _ scTail96)
          rw [pure_eq_emp ⟨hsc96, rfl, rfl, rfl, rfl, rfl, rfl, r4_29, simdV10To15Eq_upd hs4⟩, emp_sepConj]; sep_cancel)
      (Reaches.refl _ _ _)
  | cons ch0 chs0 =>
    let rcs := ch0 :: chs0
    have hrc0 : rcs.length ≠ 0 := by simp [rcs]
    rw [hrcs] at hrc_max hrc_all
    sep_rw [unpack_vecProtoChain_nonempty m.Block (a.futPtr + 0x140#64) (ch0 :: chs0) hrc0]
    sym_open_inv as ⟨rcCap, rcSrcBuf, h140_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
    have hrcCapNe : rcCap ≠ 0 := by dsimp only [rcs] at hrc0; omega
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0xdc hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin189cAtom.id 0xf8; have _ := hven mdpWin189cAtom.id 0x104
    have _ := hsp_al; have _ := hrem
    have hmul104 : BitVec.ofNat 64 (chs0.length + 1) * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
        BitVec.ofNat 64 (104 * (ch0 :: chs0).length) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, ofNat64_toNat (by dsimp only [List.length_cons] at hrc_max ⊢; omega),
          show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
          Nat.mod_eq_of_lt (by dsimp only [List.length_cons] at hrc_max ⊢; omega),
          ofNat64_toNat (by dsimp only [List.length_cons] at hrc_max ⊢; omega)]
      dsimp only [List.length_cons]; omega
    rw [hr4]; sym_steps; sym_branch hbr_rc
    · exfalso; exact hrc0 ((ofNat64_eq_zero_iff (by dsimp only [rcs, List.length_cons] at hrc_max ⊢; omega)).mp hbr_rc)
    · sym_steps; rw [hmul104]; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
      have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs4) hcsA; sym_steps
      have hcne : (ch0 :: chs0).length ≠ 0 := by simp
      have halloc_pre : 1 ≤ (BitVec.ofNat 64 (104 * (ch0 :: chs0).length)).toNat ∧
          (BitVec.ofNat 64 (104 * (ch0 :: chs0).length)).toNat ≤ MAX_MALLOC_REQ ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ (BitVec.ofNat 64 (104 * (ch0 :: chs0).length)).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 (104 * (ch0 :: chs0).length)).toNat ≤ pa4 ∧
          mallocSlotsCost (BitVec.ofNat 64 (104 * (ch0 :: chs0).length)).toNat ≤ sa4 := by
        rw [ofNat64_toNat (by dsimp only [List.length_cons] at hrc_max ⊢; omega),
            show (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 from rfl]
        dsimp only [pa4, pa3, pa2, pa1, sa4, sa3, sa2, sa1, amortizedVecChainClonePhys, amortizedVecChainCloneSlots] at hpa hsa ⊢
        rw [hrcs] at hpa hsa; simp only [hcne, ↓reduceIte] at hpa hsa
        exact ⟨by simp; omega, hrc_max, by decide, by simp; omega, by omega, by omega⟩
      obtain ⟨_, _, _, _, _, _⟩ := halloc_pre
      sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa4 sa4))
      have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let rcOut := rb_ret.x0
        rw [ofNat64_toNat (by dsimp only [List.length_cons] at hrc_max ⊢; omega)]
        refine reaches_strip_alloc_pure (o := rcOut) (n := 104 * (ch0 :: chs0).length)
          (by sep_frame; exact Entails.rfl) fun hrcOutNe hrcOutAl16 hrcOutBnd => ?_
        sym_steps to 0x124; refine reaches_exit_sub pl ctx 0x19c0#64 ?_; sym_bind_regs rLoop
        sep_rw [← hp48]
        have hx22_l : rLoop.x22 = BitVec.ofNat 64 (104 * (ch0 :: chs0).length) := hmul104
        have hdst0 : rcOut + BitVec.ofNat 64 0 = rcOut := by simp
        refine reaches_bind_framed (by rw [hdst0]; sep_frame; exact Entails.rfl)
          (mdp_clone_receiver_loop m a hpool hpl hctx hsp_al hsp_bnd hrem
            (totBytes := 104 * (ch0 :: chs0).length) (totLenBv := BitVec.ofNat 64 (ch0 :: chs0).length)
            (outBase := rcOut)
            (by dsimp only [List.length_cons] at hrc_max ⊢; omega)
            chs0 ch0 0 rcSrcBuf
            (pa4 - mallocPhysCost (104 * (ch0 :: chs0).length)) (sa4 - mallocSlotsCost (104 * (ch0 :: chs0).length))
            rLoop (by omega) (by rw [hdst0]; exact hrcOutBnd) hrc_all
            (by dsimp only [pa4, pa3, pa2, pa1, amortizedVecChainClonePhys] at hpa ⊢; rw [hrcs] at hpa; simp only [hcne, ↓reduceIte] at hpa; omega)
            (by dsimp only [sa4, sa3, sa2, sa1, amortizedVecChainCloneSlots] at hsa ⊢; rw [hrcs] at hsa; simp only [hcne, ↓reduceIte] at hsa; omega)
            rfl rfl rfl rfl rfl hx22_l rfl rfl rfl rfl (simdV10To15Eq_upd hsB)) ?_
        sym_open_inv as ⟨r5, p1, p2, p3, p4, p5, p6, p7, hs5⟩
        rw [hdst0]
        have hp5 : pa4 - mallocPhysCost (104 * (ch0 :: chs0).length) - amortizedChainSliceClonePhys (ch0 :: chs0) = pa - stage1Phys sd := by
          rw [← hp_end, hrcs]; dsimp only [amortizedVecChainClonePhys]; simp only [hcne, ↓reduceIte]; omega
        have hs5_eq : sa4 - mallocSlotsCost (104 * (ch0 :: chs0).length) - amortizedChainSliceCloneSlots (ch0 :: chs0) = sa - stage1Slots sd := by
          rw [← hs_end, hrcs]; dsimp only [amortizedVecChainCloneSlots]; simp only [hcne, ↓reduceIte]; omega
        have hpack_src_rc : (ptsToU64 (a.futPtr + 320#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (a.futPtr + 328#64) .full rcSrcBuf ∗
            ptsToU64 (a.futPtr + 336#64) .full (BitVec.ofNat 64 (ch0 :: chs0).length) ∗ ProtoChainSliceOwn m.Block rcSrcBuf .full (ch0 :: chs0) ∗
            ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * (ch0 :: chs0).length)) (104 * (rcCap - (ch0 :: chs0).length)) ∗
            m.Block rcSrcBuf (104 * rcCap)) ⊢ VecProtoChainOwn m.Block (a.futPtr + 0x140#64) .full (ch0 :: chs0) := by
          dsimp only [VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
          rw [pure_eq_emp ⟨h140_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩, emp_sepConj]; simp only [hrcCapNe, ↓reduceIte]; sep_perm
        have hwand_dst_rc : (ProtoChainSliceOwn m.Block rcOut .full (ch0 :: chs0) ∗ m.Block rcOut (104 * (ch0 :: chs0).length)) ⊢
            ((ptsToU64 (spF + 0xae8#64) .full (BitVec.ofNat 64 (ch0 :: chs0).length) ∗ ptsToU64 (spF + 0xaf0#64) .full rcOut ∗
              ptsToU64 (spF + 0xaf8#64) .full (BitVec.ofNat 64 (ch0 :: chs0).length)) -∗
              VecProtoChainOwn m.Block (spF + 0xae8#64) .full (ch0 :: chs0)) := by
          refine sepImp_intro ?_; dsimp only [VecProtoChainOwn]
          refine Entails.trans ?_ (sepExists_intro _ (ch0 :: chs0).length); refine Entails.trans ?_ (sepExists_intro _ rcOut)
          rw [pure_eq_emp ⟨hae8_24, Nat.le_refl _, by dsimp only [List.length_cons] at hrc_max ⊢; omega,
            by dsimp only [List.length_cons] at hrc_max ⊢; omega, hrcOutNe, by omega, hrcOutBnd⟩, emp_sepConj]
          simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]; sep_perm
        refine reaches_apply_sub hpack_src_rc (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub hwand_dst_rc (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by rw [hp5, hs5_eq]; dsimp only [ptsToU64]
              refine Entails.trans ?_ (sepExists_intro _ r5); refine Entails.trans ?_ (sepExists_intro _ o1)
              refine Entails.trans ?_ (sepExists_intro _ o2); refine Entails.trans ?_ (sepExists_intro _ o3)
              refine Entails.trans ?_ (sepExists_intro _ scW0); refine Entails.trans ?_ (sepExists_intro _ rcOut)
              refine Entails.trans ?_ (sepExists_intro _ scTail96)
              rw [pure_eq_emp ⟨hsc96, p1, p2, p3, p4, p5, p6, (p7.trans r4_29 : r5.x29 = rb.x29), hs5⟩, emp_sepConj]; sep_cancel)
          (Reaches.refl _ _ _)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2c
