/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Clone Stage 1b & Stage 2 Assembly (`Cli.RatchetDecrypt2b`)

Proves Stage 1b (`+0x0308..+0x0408 / +0x0548`), option-field packers (`ClonedOptPpkParts`,
`ClonedOptKyberParts`), and Stage 2 assembly + `session_version` gate (`+0x058c..+0x0690 / +0x07e0`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc
  sepConj_mono_right pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro sepImp_mp regsOwn ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_zero ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainOwn OptProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots amortizedVecChainClonePhys
  amortizedVecChainCloneSlots optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reaches_contradict_false
  reaches_forget_ptsTo ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure
  reloc_protoChain ClonedVecParts max_malloc_req_lt_pow63 pack_clonedVecParts ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step
  sepImp_mp_swap ptsToU32_pair_u64 zext32_or_shift32_lo zext32_or_shift32_hi
  liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub
  RatchetSmallPoolFor decWin0200Atom decWin0200Atom_ok Words96At ptsTo_eq_words96
  peek_vecProtoChain_len protoChain_peek_cap ppkIdTag ppkIdVal ppkIdField_pack dec_clone_receiver_loop)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Stage 1b (`sender_chain` + `receiver_chains`, `+0x0308..+0x0408 / +0x0548`) -/

@[expose] def stage1bPhys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains
@[expose] def stage1bSlots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains
@[expose] def stage2Phys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey +
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState
@[expose] def stage2Slots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey +
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

set_option maxHeartbeats 400000 in
theorem dec_clone_stage1b {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb3 : MachineRegs) (spF o1 o2 : BitVec 64) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hsret_bnd : (spF + 0x610#64).toNat + 104 ≤ 2 ^ 64) (hd50_bnd : (spF + 0xd50#64).toNat + 104 ≤ 2 ^ 64)
    (hd08_24 : (spF + 0xd08#64).toNat + 24 ≤ 2 ^ 64) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage1bPhys sd ≤ pa) (hsa : stage1bSlots sd ≤ sa)
    (hsp : rb3.sp = spF) (hx23 : rb3.x23 = spF + 0x610#64) (hx24 : rb3.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb3.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length) (hx20 : rb3.x20 = o1)
    (hx21 : rb3.x21 = BitVec.ofNat 64 sd.remoteIdentityPublic.length) (hx22 : rb3.x22 = o2)
    (hx26 : rb3.x26 = BitVec.ofNat 64 sd.rootKey.length) (hsimd : SimdV10To15Eq rb0 rb3)
    (hk : ∀ (rb4 : MachineRegs) (scW0 rcOut : BitVec 64) (scTail96 : List (BitVec 8)),
      scTail96.length = 96 → rb4.sp = spF → rb4.x24 = sd.sessionVersion.zeroExtend 64 →
      rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length →
      rb4.x26 = BitVec.ofNat 64 sd.receiverChains.length → rb4.x28 = rcOut → SimdV10To15Eq rb0 rb4 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.receiverChains.length = 0 then 0x548#64 else 0x408#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x40#64) .full scW0 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
          ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsToU64 (spF + 0x80#64) .full o2 ∗
          ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0xb0#64) .full o1 ∗ ptsToUninit (spF + 0x610#64) 104 ∗ Words96At (spF + 0xb60#64) scTail96 ∗
          ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗
            OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
          ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
            ptsToU64 (spF + 0xd10#64) .full rcOut ∗ ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
            VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
          VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
          OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
          ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap (pa - stage1bPhys sd) (sa - stage1bSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x308#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x40#64) 8 ∗ ptsToUninit (spF + 0x54#64) 4 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
        ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
        VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗
        OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
        ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, hsc_bnd, hrc_max, hrc_all, _⟩
  dsimp only [stage1bPhys, stage1bSlots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - amortizedOptChainClonePhys sd.senderChain; let sa1 := sa - amortizedOptChainCloneSlots sd.senderChain
  have hrc_step : ∀ (r : MachineRegs) (scW0 : BitVec 64) (scTail96 : List (BitVec 8)),
      scTail96.length = 96 → r.sp = spF → r.x24 = sd.sessionVersion.zeroExtend 64 →
      r.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → r.x26 = BitVec.ofNat 64 sd.receiverChains.length → SimdV10To15Eq rb0 r →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x40#64) .full scW0 ∗
          ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗ ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
          ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
          ptsToU64 (spF + 0xb0#64) .full o1 ∗ ptsToUninit (spF + 0x610#64) 104 ∗ Words96At (spF + 0xb60#64) scTail96 ∗
          ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
          VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗ OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
          ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap pa1 sa1 ∗ Frame) post := by
    intro r scW0 scTail96 hsc96 s_sp s_24 s_25 s_26 hs
    have hp_end : pa1 - amortizedVecChainClonePhys sd.receiverChains = pa - stage1bPhys sd := by dsimp only [pa1, stage1bPhys]; omega
    have hs_end : sa1 - amortizedVecChainCloneSlots sd.receiverChains = sa - stage1bSlots sd := by dsimp only [sa1, stage1bSlots]; omega
    have hr : r = { r with sp := spF, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x26 := BitVec.ofNat 64 sd.receiverChains.length } := by
      cases r; dsimp only at s_sp s_24 s_25 s_26 ⊢; rw [s_sp, s_24, s_25, s_26]
    by_cases hrc0 : sd.receiverChains.length = 0
    · have hrc_nil := List.eq_nil_of_length_eq_zero hrc0; rw [ite_true_of hrc0]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x344 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr]; sym_steps 1; exit_dec_sub pl ctx 0x548#64; sym_bind_regs rb4
      rw [show (0x548#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x548#64 else 0x408#64 by simp [hrc0]]
      have hp2 : pa1 = pa - stage1bPhys sd := by rw [← hp_end]; simp [amortizedVecChainClonePhys, hrc0]
      have hs2 : sa1 = sa - stage1bSlots sd := by rw [← hs_end]; simp [amortizedVecChainCloneSlots, hrc0]
      have hwand_rc : emp ⊢ ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
          ptsToU64 (spF + 0xd10#64) .full 8#64 ∗ ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗
          VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) := by
        refine sepImp_intro ?_; rw [emp_sepConj, hrc_nil]; dsimp only [VecProtoChainOwn, List.length_nil]
        refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
        rw [pure_eq_emp ⟨hd08_24, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]
        simp only [↓reduceIte, sepConj_emp]; sep_perm
      exact Reaches.mono_pre (by rw [hp2, hs2, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hwand_rc]; sep_cancel)
        (hk rb4 scW0 8#64 scTail96 hsc96 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs))
    · rw [ite_false_of hrc0]; conv_lhs => unfold VecProtoChainOwn
      sym_open_inv as ⟨rcCap, rcSrcBuf, h1a0_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩
      have hrcCapNe : rcCap ≠ 0 := by omega
      simp only [hrcCapNe, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x178 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin0200Atom.id 0x184; have _ := hven decWin0200Atom.id 0x190; have _ := hsp_al; have _ := hstk
      have hmul104 : BitVec.ofNat 64 sd.receiverChains.length * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
          BitVec.ofNat 64 (104 * sd.receiverChains.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, ofNat64_toNat (n := sd.receiverChains.length) (by omega), ofNat64_toNat (n := 104 * sd.receiverChains.length) (by omega),
            show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl]; omega
      rw [hr]; sym_steps 3; rw [hmul104]; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hsA := simdV10To15Eq_step hs ‹CalleeSavedPreserved _ _›; sym_steps 2
      have halloc_pre : 1 ≤ (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ∧
          (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ MAX_MALLOC_REQ ∧
          (8#64 : BitVec 64).toNat ≤ 16 ∧ (8#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ∧
          mallocPhysCost (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ pa1 ∧
          mallocSlotsCost (BitVec.ofNat 64 (104 * sd.receiverChains.length)).toNat ≤ sa1 := by
        rw [ofNat64_toNat (n := 104 * sd.receiverChains.length) (by omega), show (8#64 : BitVec 64).toNat = 8 from rfl]
        dsimp only [pa1, sa1, amortizedVecChainClonePhys, amortizedVecChainCloneSlots] at hpa hsa ⊢
        simp only [hrc0, ↓reduceIte] at hpa hsa; exact ⟨by omega, hrc_max, by decide, by omega, by omega, by omega⟩
      obtain ⟨_, _, _, _, _, _⟩ := halloc_pre
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
      have hsB := simdV10To15Eq_step hsA ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let rcOut := rb_ret.x0; rw [ofNat64_toNat (n := 104 * sd.receiverChains.length) (by omega)]
        refine reaches_strip_alloc_pure (o := rcOut) (n := 104 * sd.receiverChains.length) (by sep_frame; exact Entails.rfl) fun hrcOutNe _ hrcOutBnd => ?_
        sym_steps 6; rw [hmul104]; exit_dec_sub pl ctx 0x3b0#64; sym_bind_regs rbLoop
        have hdst0 : rcOut + BitVec.ofNat 64 0 = rcOut := by simp
        refine Reaches.mono_pre (by rw [hdst0]; sep_frame; exact Entails.rfl)
          (dec_clone_receiver_loop m hpool hpl hctx rb0 spF rcOut rem hsp_al hstk hsret_bnd sd.receiverChains 0
            (104 * sd.receiverChains.length) (pa1 - mallocPhysCost (104 * sd.receiverChains.length))
            (sa1 - mallocSlotsCost (104 * sd.receiverChains.length)) rcSrcBuf rbLoop _ post
            (by omega) (by omega) (by omega) hrcOutBnd hrc_all
            (by dsimp only [pa1, amortizedVecChainClonePhys] at hpa ⊢; simp only [hrc0, ↓reduceIte] at hpa; omega)
            (by dsimp only [sa1, amortizedVecChainCloneSlots] at hsa ⊢; simp only [hrc0, ↓reduceIte] at hsa; omega)
            rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsB) fun rb4 hsp4 hx24_4 hx25_4 hx26_4 hx28_4 hs4 => ?_)
        rw [hdst0, show (0x408#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x548#64 else 0x408#64 by simp [hrc0]]
        have hp2 : pa1 - mallocPhysCost (104 * sd.receiverChains.length) - amortizedChainSliceClonePhys sd.receiverChains = pa - stage1bPhys sd := by
          rw [← hp_end]; dsimp only [amortizedVecChainClonePhys]; simp only [hrc0, ↓reduceIte]; omega
        have hs2 : sa1 - mallocSlotsCost (104 * sd.receiverChains.length) - amortizedChainSliceCloneSlots sd.receiverChains = sa - stage1bSlots sd := by
          rw [← hs_end]; dsimp only [amortizedVecChainCloneSlots]; simp only [hrc0, ↓reduceIte]; omega
        have hpack_src_rc : (ptsToU64 (spF + 416#64) .full (BitVec.ofNat 64 rcCap) ∗ ptsToU64 (spF + 424#64) .full rcSrcBuf ∗
            ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ProtoChainSliceOwn m.Block rcSrcBuf .full sd.receiverChains ∗
            ptsToUninit (rcSrcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rcCap - sd.receiverChains.length)) ∗
            m.Block rcSrcBuf (104 * rcCap)) ⊢ VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains := by
          dsimp only [VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ rcCap); refine Entails.trans ?_ (sepExists_intro _ rcSrcBuf)
          rw [pure_eq_emp ⟨h1a0_24, hrcLe, hrc63, hrc104, hrcSrcNe, hrcSrcAl, hrcSrcBnd⟩, emp_sepConj]; simp only [hrcCapNe, ↓reduceIte]; sep_perm
        have hwand_dst_rc : (ProtoChainSliceOwn m.Block rcOut .full sd.receiverChains ∗ m.Block rcOut (104 * sd.receiverChains.length)) ⊢
            ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
              ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) := by
          refine sepImp_intro ?_; dsimp only [VecProtoChainOwn]
          refine Entails.trans ?_ (sepExists_intro _ sd.receiverChains.length); refine Entails.trans ?_ (sepExists_intro _ rcOut)
          rw [pure_eq_emp ⟨hd08_24, Nat.le_refl _, by omega, by omega, hrcOutNe, by omega, hrcOutBnd⟩, emp_sepConj]
          simp only [hrc0, ↓reduceIte, Nat.sub_self, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]; sep_perm
        sep_rw [hpack_src_rc]; sep_rw [hwand_dst_rc]
        exact Reaches.mono_pre (by rw [hp2, hs2]; sep_cancel) (hk rb4 scW0 rcOut scTail96 hsc96 hsp4 hx24_4 hx25_4 hx26_4 hx28_4 hs4)
  have hr3 : rb3 = { rb3 with sp := spF, x23 := spF + 0x610#64, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x20 := o1, x21 := BitVec.ofNat 64 sd.remoteIdentityPublic.length, x22 := o2, x26 := BitVec.ofNat 64 sd.rootKey.length } := by
    cases rb3; dsimp only at hsp hx23 hx24 hx25 hx20 hx21 hx22 hx26 ⊢; rw [hsp, hx23, hx24, hx25, hx20, hx21, hx22, hx26]
  sep_rw [peek_vecProtoChain_len m.Block (spF + 0x1a0#64) sd.receiverChains]
  cases hsc_eq : sd.senderChain with
  | none =>
    rw [hsc_eq] at hrc_step; dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨scSrcTail, h1e8_104, hscSrc96⟩
    refine reaches_materialize_uninit (spF + 0xb60#64) 96 (by sep_frame; exact Entails.rfl) fun scTail96 hsc96 => ?_
    rw [ptsTo_eq_words96 (spF + 0xb60#64) hsc96]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x108 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 10
    have hp1 : pa1 = pa := by simp [pa1, hsc_eq, amortizedOptChainClonePhys]
    have hs1_eq : sa1 = sa := by simp [sa1, hsc_eq, amortizedOptChainCloneSlots]
    have hpack_sc_src : (ptsToU64 (spF + 488#64) .full vecNoneNicheWord ∗ ptsTo (spF + 496#64) .full scSrcTail) ⊢ OptProtoChainOwn m.Block (spF + 0x1e8#64) .full none := by
      dsimp only [OptProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ scSrcTail); rw [pure_eq_emp ⟨h1e8_104, hscSrc96⟩, emp_sepConj]; exact Entails.rfl
    have hwand_sc_dst : emp ⊢ ((ptsToU64 (spF + 0xd50#64) .full vecNoneNicheWord ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full none) := by
      refine sepImp_intro ?_; rw [emp_sepConj, ← ptsTo_eq_words96 (spF + 0xd58#64) hsc96]; dsimp only [OptProtoChainOwn]
      rw [show (spF + 0xd50#64) + 8#64 = spF + 0xd58#64 by bv_omega]; refine Entails.trans ?_ (sepExists_intro _ scTail96); rw [pure_eq_emp ⟨hd50_bnd, hsc96⟩, emp_sepConj]; exact Entails.rfl
    sym_branch hbr_rc
    · exit_dec_sub pl ctx 0x378#64; sym_bind_regs r
      have hrc_nz : sd.receiverChains.length ≠ 0 := by intro hz; simp [hz] at hbr_rc
      rw [show (0x378#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [hrc_nz], ← ptsToU64_pair_eq (spF + 0xa8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
      sep_rw [hpack_sc_src]
      exact Reaches.mono_pre (by rw [← hp1, ← hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hwand_sc_dst]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hrc_step r vecNoneNicheWord scTail96 hsc96 rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x544#64; sym_bind_regs r
      have hrc_z := (ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_rc))
      rw [show (0x544#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [hrc_z], ← ptsToU64_pair_eq (spF + 0xa8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
      sep_rw [hpack_sc_src]
      exact Reaches.mono_pre (by rw [← hp1, ← hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hwand_sc_dst]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hrc_step r vecNoneNicheWord scTail96 hsc96 rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  | some ch =>
    rw [hsc_eq] at hsc_bnd hrc_step; dsimp only [OptProtoChainOwn]
    sep_rw [protoChain_peek_cap m.Block (spF + 0x1e8#64) ch]; sym_open_inv as ⟨scCap, hsc63⟩
    refine reaches_with_decSub decWin0200Atom 0x0200 0x108 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin0200Atom.id 0x130; have _ := hsp_al; have _ := hstk
    rw [hr3]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 6; sym_branch hcmn
    · exact False.elim (ss_cap_ne_neg1 hsc63 (beq_iff_eq.mp hcmn))
    · sep_rw [sepImp_mp_swap (ptsToU64 (spF + 488#64) .full (BitVec.ofNat 64 scCap)) (ProtoChainOwn m.Block (spF + 488#64) .full ch)]
      sym_steps 3
      have hp_ch : amortizedProtoChainClonePhys ch ≤ pa := by rw [hsc_eq] at hpa; dsimp only [amortizedOptChainClonePhys] at hpa; omega
      have hs_ch : amortizedProtoChainCloneSlots ch ≤ sa := by rw [hsc_eq] at hsa; dsimp only [amortizedOptChainCloneSlots] at hsa; omega
      sym_call (liftDecAtomOk decWin0200Atom 0x0200 (hpool.chain_clone_ok m.Block (spF + 0x610#64) (spF + 488#64) .full ch pa sa))
      have hs1 := simdV10To15Eq_step hsimd ‹CalleeSavedPreserved _ _›
      sep_rw [reloc_protoChain m.Block .full ch (spF + 0x610#64) (spF + 0xd50#64) hd50_bnd]; sym_open_inv as ⟨raw104, hraw104⟩
      have hraw_sp : ptsTo (spF + 0x610#64) .full raw104 =
          (ptsToU64 (spF + 0x610#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0x618#64) (raw104.drop 8)) := by
        rw [split_ptsTo_word64 (spF + 0x610#64) (n := 96) hraw104, ptsTo_eq_words96 ((spF + 0x610#64) + 8#64) (by simp [hraw104])]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hraw_sp]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 16
      have hp1 : pa - amortizedProtoChainClonePhys ch = pa1 := by simp [pa1, hsc_eq, amortizedOptChainClonePhys]
      have hs1_eq : sa - amortizedProtoChainCloneSlots ch = sa1 := by simp [sa1, hsc_eq, amortizedOptChainCloneSlots]
      have hwand_sc_dst : (ptsTo (spF + 0xd50#64) .full raw104 -∗ ProtoChainOwn m.Block (spF + 0xd50#64) .full ch) ⊢
          ((ptsToU64 (spF + 0xd50#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0xd58#64) (raw104.drop 8)) -∗
            OptProtoChainOwn m.Block (spF + 0xd50#64) .full (some ch)) := by
        refine sepImp_intro ?_
        have hd50_eq : (ptsToU64 (spF + 0xd50#64) .full (word64OfBytesLE raw104 0) ∗ Words96At (spF + 0xd58#64) (raw104.drop 8)) = ptsTo (spF + 0xd50#64) .full raw104 := by
          rw [split_ptsTo_word64 (spF + 0xd50#64) (n := 96) hraw104, ptsTo_eq_words96 ((spF + 0xd50#64) + 8#64) (by simp [hraw104])]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hd50_eq]; exact sepImp_mp _ _
      sym_branch hbr_rc
      · exit_dec_sub pl ctx 0x544#64; sym_bind_regs r
        have hrc_z := (ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp hbr_rc
        rw [show (0x544#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [hrc_z], ← ptsToU64_pair_eq (spF + 0xa8#64)]
        refine reaches_apply_sub (Entails.of_eq hraw_sp.symm) (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x610#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
        sep_rw [hwand_sc_dst]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [Words96At, OptProtoChainOwn, ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hrc_step r (word64OfBytesLE raw104 0) (raw104.drop 8) (by simp [hraw104]) rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
      · exit_dec_sub pl ctx 0x378#64; sym_bind_regs r
        have hrc_nz : sd.receiverChains.length ≠ 0 := by intro hz; simp [hz] at hbr_rc
        rw [show (0x378#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [hrc_nz], ← ptsToU64_pair_eq (spF + 0xa8#64)]
        refine reaches_apply_sub (Entails.of_eq hraw_sp.symm) (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x610#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
        sep_rw [hwand_sc_dst]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [Words96At, OptProtoChainOwn, ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hrc_step r (word64OfBytesLE raw104 0) (raw104.drop 8) (by simp [hraw104]) rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

/-! ## 2. Stage 2 Cloned-Option Packers & Registration-ID Word Helpers -/

@[simp] theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    Carbon.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by unfold Carbon.Pure.readSlice leBytes32; rfl

@[simp] theorem word32_leBytes32_pair_0 (x y : BitVec 32) : word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have hle : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) hle

@[simp] theorem word32_leBytes32_pair_4 (x y : BitVec 32) : word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have hle : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) hle

theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) = ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp [leBytes32])).symm

@[expose] def regIdsWord (sd : ProtoSessionData) : BitVec 64 :=
  sd.remoteRegistrationId.zeroExtend 64 ||| (sd.localRegistrationId.zeroExtend 64 <<< 32)

theorem ptsToU32_regIds_eq (p : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 p .full sd.remoteRegistrationId ∗ ptsToU32 (p + 4#64) .full sd.localRegistrationId) = ptsToU64 p .full (regIdsWord sd) := by
  have h := ptsToU32_pair_u64 p (regIdsWord sd)
  simpa only [regIdsWord, zext32_or_shift32_lo, zext32_or_shift32_hi] using h

@[expose] def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf wTs : BitVec 64) (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk =>
    ∃ₛ padOpt : List (BitVec 8),
      ⌜padOpt.length = 4 ∧
        wCap = BitVec.ofNat 64 ppk.baseKey.length ∧
        wOpt0 = ppkIdTag ppk.preKeyId ∧
        wOpt1 = ppkIdVal ppk.preKeyId padOpt ∧
        wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ ClonedVecParts block wBuf ppk.baseKey

theorem pack_clonedOptPpk {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf wTs : BitVec 64}
    {wOpt0 wOpt1 wSpk : BitVec 32} {padEnd : List (BitVec 8)} {opt : Option ProtoPendingPreKeyData}
    (hptr : ptr.toNat + 48 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
      ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗
      ptsTo (ptr + 44#64) .full padEnd ∗ ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk opt) ⊢
    OptPendingPreKeyOwn block ptr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    have hp : (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
        ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd ∗ ⌜wCap = vecNoneNicheWord⌝) =
      (⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
        ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hc => ?_; subst hc
    let b1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord
    let b2 := b1 ++ leBytes32 wOpt0; let b3 := b2 ++ leBytes32 wOpt1
    let b4 := b3 ++ leBytes64 wTs; let b5 := b4 ++ leBytes32 wSpk; let b6 := b5 ++ padEnd
    have a1 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have a2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b1) (bs2 := leBytes32 wOpt0) (by simp [b1])).symm
    have a3 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b2) (bs2 := leBytes32 wOpt1) (by simp [b2, b1])).symm
    have a4 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b3) (bs2 := leBytes64 wTs) (by simp [b3, b2, b1])).symm
    have a5 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b4) (bs2 := leBytes32 wSpk) (by simp [b4, b3, b2, b1])).symm
    have a6 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b5) (bs2 := padEnd) (by simp [b5, b4, b3, b2, b1, hpadEnd])).symm
    simp only [b1, b2, b3, b4, b5, List.length_append, show ∀ x, (leBytes64 x).length = 8 from fun _ => rfl,
      show ∀ x, (leBytes32 x).length = 4 from fun _ => rfl, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3 a4 a5 a6
    refine Entails.trans ?_ (sepExists_intro _ b6)
    rw [pure_eq_emp ⟨hptr, by simp [b6, b5, b4, b3, b2, b1, hpadEnd]⟩, emp_sepConj]; dsimp only [b6, b5, b4, b3, b2, b1]
    rw [← a6, ← a5, ← a4, ← a3, ← a2, ← a1]; dsimp only [ptsToU64, ptsToU32]; sep_frame
  | some ppk =>
    rcases ppk with ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩
    have hex : (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗ ptsToU64 (ptr + 32#64) .full wTs ∗
        ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd ∗
        ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk (some ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩)) =
      (ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk (some ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩) ∗
        ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗ ptsToU64 (ptr + 32#64) .full wTs ∗
        ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) := by sep_perm
    rw [hex]; dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padOpt => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpadOpt, hc, ho0, ho1, hts, hspk⟩ => ?_; subst hc ho0 ho1 hts hspk
    refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hptr, hpadEnd⟩, emp_sepConj]
    have hid := ppkIdField_pack (ptr + 24#64) preKeyId padOpt hpadOpt
    rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at hid; sep_rw [hid]
    sep_rw [pack_clonedVecParts (hdrPtr := ptr) (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]
    cases preKeyId <;> dsimp only <;> sep_perm

@[expose] def ClonedOptKyberParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf : BitVec 64) (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pk => ⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗ ClonedVecParts block wBuf pk.ciphertext

theorem pack_clonedOptKyber {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf : BitVec 64}
    {wId : BitVec 32} {pad : List (BitVec 8)} {opt : Option ProtoPendingKyberData}
    (hptr : ptr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad ∗ ClonedOptKyberParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block ptr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptKyberParts, OptPendingKyberOwn]
    have hp : (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad ∗ ⌜wCap = vecNoneNicheWord⌝) =
      (⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hc => ?_; subst hc
    let b1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord; let b2 := b1 ++ leBytes32 wId; let b3 := b2 ++ pad
    have a1 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := leBytes64 wBuf) (bs2 := leBytes64 vecNoneNicheWord) (by simp)).symm
    have a2 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b1) (bs2 := leBytes32 wId) (by simp [b1])).symm
    have a3 := (ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := b2) (bs2 := pad) (by simp [b2, b1, hpad])).symm
    simp only [b1, b2, List.length_append, show ∀ x, (leBytes64 x).length = 8 from fun _ => rfl,
      show ∀ x, (leBytes32 x).length = 4 from fun _ => rfl, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at a1 a2 a3
    refine Entails.trans ?_ (sepExists_intro _ b3)
    rw [pure_eq_emp ⟨hptr, by simp [b3, b2, b1, hpad]⟩, emp_sepConj]; dsimp only [b3, b2, b1]
    rw [← a3, ← a2, ← a1]; dsimp only [ptsToU64, ptsToU32]; sep_frame
  | some pk =>
    dsimp only [ClonedOptKyberParts, OptPendingKyberOwn]
    have hp : (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
        ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad ∗
        (⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗ ClonedVecParts block wBuf pk.ciphertext)) =
      (⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗
        (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗ ClonedVecParts block wBuf pk.ciphertext) ∗
        ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) := by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun ⟨hc, hid⟩ => ?_; subst hc hid
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hptr, hpad⟩, emp_sepConj]
    sep_rw [pack_clonedVecParts (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]; sep_frame

/-! ## 3. Stage 2 Assembly (`+0x058c..+0x0690 / +0x07e0`) -/

theorem uninit_split (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit addr (m + n) = (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add (addr := addr) (m := m) (n := n) h

@[expose] def Stage2DstRaw (block : BitVec 64 → Nat → SepProp)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32)
    (scTail96 padPpkDst padKybDst : List (BitVec 8)) (sd : ProtoSessionData) : SepProp :=
  ptsToU64 (spF + 0xcc0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xcc8#64) .full o1 ∗ ptsToU64 (spF + 0xcd0#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
  ptsToU64 (spF + 0xcd8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xce0#64) .full o2 ∗ ptsToU64 (spF + 0xce8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗
  ptsToU64 (spF + 0xcf0#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xcf8#64) .full o3 ∗ ptsToU64 (spF + 0xd00#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
  ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xd10#64) .full rcOut ∗ ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
  ptsToU64 (spF + 0xd20#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xd28#64) .full oAlice ∗ ptsToU64 (spF + 0xd30#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗
  ptsToU64 (spF + 0xd38#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xd40#64) .full oPq ∗ ptsToU64 (spF + 0xd48#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length) ∗
  ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96 ∗
  ptsToU64 (spF + 0xdb8#64) .full ppkWCap ∗ ptsToU64 (spF + 0xdc0#64) .full ppkWBuf ∗
  ptsToU64 (spF + 0xdc8#64) .full ppkWCap ∗ ptsToU32 (spF + 0xdd0#64) .full ppkWOpt0 ∗
  ptsToU32 (spF + 0xdd4#64) .full ppkWOpt1 ∗ ptsToU64 (spF + 0xdd8#64) .full ppkWTs ∗
  ptsToU32 (spF + 0xde0#64) .full ppkWSpk ∗ ptsTo (spF + 0xde4#64) .full padPpkDst ∗
  ptsToU64 (spF + 0xde8#64) .full kybWCap ∗ ptsToU64 (spF + 0xdf0#64) .full kybWBuf ∗
  ptsToU64 (spF + 0xdf8#64) .full kybWCap ∗ ptsToU32 (spF + 0xe00#64) .full kybWId ∗
  ptsTo (spF + 0xe04#64) .full padKybDst ∗ ptsToU32 (spF + 0xe08#64) .full sd.sessionVersion ∗
  ptsToU32 (spF + 0xe0c#64) .full sd.previousCounter ∗ ptsToU64 (spF + 0xe10#64) .full (regIdsWord sd) ∗
  ClonedVecParts block o1 sd.localIdentityPublic ∗ ClonedVecParts block o2 sd.remoteIdentityPublic ∗
  ClonedVecParts block o3 sd.rootKey ∗ ClonedVecParts block oAlice sd.aliceBaseKey ∗
  ClonedVecParts block oPq sd.pqRatchetState ∗
  ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn block (spF + 0xd50#64) .full sd.senderChain) ∗
  ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
    ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn block (spF + 0xd08#64) .full sd.receiverChains) ∗
  ClonedOptPpkParts block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
  ClonedOptKyberParts block kybWCap kybWBuf kybWId sd.pendingKyberPreKey

attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ClonedVecParts ClonedOptPpkParts ClonedOptKyberParts

private theorem pack_stage2_ss {block : BitVec 64 → Nat → SepProp}
    {spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32}
    {scTail96 padPpkDst padKybDst : List (BitVec 8)} {sd : ProtoSessionData}
    (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64)
    (hpPpkDst : padPpkDst.length = 4) (hpKybDst : padKybDst.length = 4) :
    Stage2DstRaw block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf
      ppkWOpt0 ppkWOpt1 ppkWSpk kybWId scTail96 padPpkDst padKybDst sd ⊢
    SessionStructureOwn block (spF + 0xcc0#64) .full sd := by
  dsimp only [Stage2DstRaw, SessionStructureOwn]; rw [pure_eq_emp hcc0_bnd, emp_sepConj]
  rw [← ptsToU32_regIds_eq (spF + 0xe10#64) sd]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hv1 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xcc0#64) (outBuf := o1) (bs := sd.localIdentityPublic) (by bv_omega)
  have hv2 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xcd8#64) (outBuf := o2) (bs := sd.remoteIdentityPublic) (by bv_omega)
  have hv3 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xcf0#64) (outBuf := o3) (bs := sd.rootKey) (by bv_omega)
  have hv4 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xd20#64) (outBuf := oAlice) (bs := sd.aliceBaseKey) (by bv_omega)
  have hv5 := pack_clonedVecParts (block := block) (hdrPtr := spF + 0xd38#64) (outBuf := oPq) (bs := sd.pqRatchetState) (by bv_omega)
  have hppk := pack_clonedOptPpk (block := block) (ptr := spF + 0xdb8#64) (wCap := ppkWCap) (wBuf := ppkWBuf) (wTs := ppkWTs)
    (wOpt0 := ppkWOpt0) (wOpt1 := ppkWOpt1) (wSpk := ppkWSpk) (opt := sd.pendingPreKey) (by bv_omega) hpPpkDst
  have hkyb := pack_clonedOptKyber (block := block) (ptr := spF + 0xde8#64) (wCap := kybWCap) (wBuf := kybWBuf)
    (wId := kybWId) (opt := sd.pendingKyberPreKey) (by bv_omega) hpKybDst
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv1 hv2 hv3 hv4 hv5 hppk hkyb
  sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hv4]; sep_rw [hv5]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 3408#64) .full scW0 ∗ Words96At (spF + 3416#64) scTail96) (OptProtoChainOwn block (spF + 3408#64) .full sd.senderChain)]
  sep_rw [sepImp_mp_swap (ptsToU64 (spF + 3336#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 3344#64) .full rcOut ∗ ptsToU64 (spF + 3352#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn block (spF + 3336#64) .full sd.receiverChains)]
  sep_rw [hppk]; sep_rw [hkyb]; sep_perm

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2_fin
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (rb0 rbOut : MachineRegs)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf tgt : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 : BitVec 32)
    (scTail96 padPpkDst padKybDst : List (BitVec 8)) (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64) (hsc96 : scTail96.length = 96)
    (hpPpkDst : padPpkDst.length = 4) (hpKybDst : padKybDst.length = 4)
    (htgt : tgt = if (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == msgVer32 then 0x690#64 else 0x7e0#64)
    (hspO : rbOut.sp = spF) (hx9O : rbOut.x9 = msgVer32.zeroExtend 64) (hsO : SimdV10To15Eq rb0 rbOut)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sessVer == msgVer32 then 0x690#64 else 0x7e0#64)
        (ctx ∗ regsOwn rbOut ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
          ptsToUninit (spF + 0x80#64) 8 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + tgt)
      (ctx ∗ regsOwn rbOut ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToU64 (spF + 0x10#64) .full kybWBuf ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToU32 (spF + 0x1c#64) .full kybWId ∗
        ptsToU64 (spF + 0x20#64) .full ppkWBuf ∗ ptsTo (spF + 0x28#64) .full (leBytes32 ppkWSpk ++ leBytes32 ppkWOpt0) ∗
        ptsToU64 (spF + 0x30#64) .full kybWCap ∗ ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗ ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsToU64 (spF + 0x80#64) .full o2 ∗
        ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ ptsToU64 (spF + 0xb0#64) .full o1 ∗
        Words96At (spF + 0xb60#64) scTail96 ∗
        Stage2DstRaw m.Block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf
          ppkWOpt0 ppkWOpt1 ppkWSpk kybWId scTail96 padPpkDst padKybDst sd ∗ Frame) post := by
  subst htgt
  refine reaches_apply_sub (pack_stage2_ss hcc0_bnd hpPpkDst hpKybDst) (by sep_frame; exact Entails.rfl) ?_
  rw [← ptsTo_eq_words96 (spF + 0xb60#64) hsc96]
  refine reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x1c#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x28#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x54#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xb60#64) 96 hsc96 (by sep_frame; exact Entails.rfl) ?_
  have h08_eq : ptsToUninit (spF + 0x08#64) 0x50 =
      (ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x18#64) 4 ∗
        ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 4 ∗ ptsToUninit (spF + 0x54#64) 4) := by
    rw [uninit_split _ 8 72, uninit_split _ 8 64, uninit_split _ 4 60, uninit_split _ 4 56,
        uninit_split _ 8 48, uninit_split _ 8 40, uninit_split _ 8 32, uninit_split _ 8 24,
        uninit_split _ 8 16, uninit_split _ 8 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [uninit_split (spF + 0x50#64) 4 4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ha8_eq : ptsToUninit (spF + 0xa8#64) 16 = (ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 8) := by
    rw [uninit_split _ 8 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by rw [h08_eq, ha8_eq]; sep_cancel) (hk rbOut hspO hx9O hsO)

set_option maxHeartbeats 400000 in
theorem dec_clone_stage2_assemble
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (rb0 r : MachineRegs) (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 : BitVec 32) (scTail96 : List (BitVec 8))
    (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64) (hsc96 : scTail96.length = 96)
    (hsp : r.sp = spF) (hx19 : r.x19 = ppkWTs) (hx20 : r.x20 = BitVec.ofNat 64 sd.pqRatchetState.length)
    (hx21 : r.x21 = ppkWCap) (hx22 : r.x22 = oPq) (hx23 : r.x23.truncate 32 = ppkWOpt1)
    (hx24 : r.x24 = sd.sessionVersion.zeroExtend 64) (hx25 : r.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length)
    (hx26 : r.x26 = BitVec.ofNat 64 sd.receiverChains.length) (hx27 : r.x27 = oAlice) (hx28 : r.x28 = rcOut)
    (hd8 : r.simd.v8.truncate 64 = regIdsWord sd) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sessVer == msgVer32 then 0x690#64 else 0x7e0#64)
        (ctx ∗ regsOwn rbOut ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
          ptsToUninit (spF + 0x80#64) 8 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x58c#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToU64 (spF + 0x10#64) .full kybWBuf ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToU32 (spF + 0x1c#64) .full kybWId ∗
        ptsToU64 (spF + 0x20#64) .full ppkWBuf ∗ ptsTo (spF + 0x28#64) .full (leBytes32 ppkWSpk ++ leBytes32 ppkWOpt0) ∗
        ptsToU64 (spF + 0x30#64) .full kybWCap ∗ ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
        ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗ ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsToU64 (spF + 0x80#64) .full o2 ∗
        ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ ptsToU64 (spF + 0xb0#64) .full o1 ∗
        Words96At (spF + 0xb60#64) scTail96 ∗ ptsToUninit (spF + 0xcc0#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗
        ClonedVecParts m.Block o3 sd.rootKey ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
          ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗ Frame) post := by
  have _ := hsp_al
  have h152 : ptsToUninit (spF + 0xcc0#64) 152 =
      (ptsToUninit (spF + 0xcc0#64) 8 ∗ ptsToUninit (spF + 0xcc8#64) 8 ∗ ptsToUninit (spF + 0xcd0#64) 8 ∗ ptsToUninit (spF + 0xcd8#64) 8 ∗
        ptsToUninit (spF + 0xce0#64) 8 ∗ ptsToUninit (spF + 0xce8#64) 8 ∗ ptsToUninit (spF + 0xcf0#64) 8 ∗ ptsToUninit (spF + 0xcf8#64) 8 ∗
        ptsToUninit (spF + 0xd00#64) 8 ∗ ptsToUninit (spF + 0xd08#64) 8 ∗ ptsToUninit (spF + 0xd10#64) 8 ∗ ptsToUninit (spF + 0xd18#64) 8 ∗
        ptsToUninit (spF + 0xd20#64) 8 ∗ ptsToUninit (spF + 0xd28#64) 8 ∗ ptsToUninit (spF + 0xd30#64) 8 ∗ ptsToUninit (spF + 0xd38#64) 8 ∗
        ptsToUninit (spF + 0xd40#64) 8 ∗ ptsToUninit (spF + 0xd48#64) 8 ∗ ptsToUninit (spF + 0xd50#64) 8) := by
    rw [uninit_split _ 8 144, uninit_split _ 8 136, uninit_split _ 8 128, uninit_split _ 8 120, uninit_split _ 8 112,
        uninit_split _ 8 104, uninit_split _ 8 96, uninit_split _ 8 88, uninit_split _ 8 80, uninit_split _ 8 72,
        uninit_split _ 8 64, uninit_split _ 8 56, uninit_split _ 8 48, uninit_split _ 8 40, uninit_split _ 8 32,
        uninit_split _ 8 24, uninit_split _ 8 16, uninit_split _ 8 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h96a : ptsToUninit (spF + 0xd58#64) 96 =
      (ptsToUninit (spF + 0xd58#64) 16 ∗ ptsToUninit (spF + 0xd68#64) 16 ∗ ptsToUninit (spF + 0xd78#64) 16 ∗
        ptsToUninit (spF + 0xd88#64) 16 ∗ ptsToUninit (spF + 0xd98#64) 16 ∗ ptsToUninit (spF + 0xda8#64) 16) := by
    rw [uninit_split _ 16 80, uninit_split _ 16 64, uninit_split _ 16 48, uninit_split _ 16 32, uninit_split _ 16 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h96b : ptsToUninit (spF + 0xdb8#64) 96 =
      (ptsToUninit (spF + 0xdb8#64) 8 ∗ ptsToUninit (spF + 0xdc0#64) 8 ∗ ptsToUninit (spF + 0xdc8#64) 8 ∗
        ptsToUninit (spF + 0xdd0#64) 4 ∗ ptsToUninit (spF + 0xdd4#64) 4 ∗ ptsToUninit (spF + 0xdd8#64) 8 ∗
        ptsToUninit (spF + 0xde0#64) 4 ∗ ptsToUninit (spF + 0xde4#64) 4 ∗ ptsToUninit (spF + 0xde8#64) 8 ∗
        ptsToUninit (spF + 0xdf0#64) 8 ∗ ptsToUninit (spF + 0xdf8#64) 8 ∗ ptsToUninit (spF + 0xe00#64) 4 ∗
        ptsToUninit (spF + 0xe04#64) 4 ∗ ptsToUninit (spF + 0xe08#64) 4 ∗ ptsToUninit (spF + 0xe0c#64) 4 ∗ ptsToUninit (spF + 0xe10#64) 8) := by
    rw [uninit_split _ 8 88, uninit_split _ 8 80, uninit_split _ 8 72, uninit_split _ 4 68, uninit_split _ 4 64,
        uninit_split _ 8 56, uninit_split _ 4 52, uninit_split _ 4 48, uninit_split _ 8 40, uninit_split _ 8 32,
        uninit_split _ 8 24, uninit_split _ 4 20, uninit_split _ 4 16, uninit_split _ 4 12, uninit_split _ 4 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [uninit_split (spF + 0xcc0#64) 152 192, show (spF + 0xcc0#64) + BitVec.ofNat 64 152 = spF + 0xd58#64 by bv_omega,
      uninit_split (spF + 0xd58#64) 96 96, show (spF + 0xd58#64) + BitVec.ofNat 64 96 = spF + 0xdb8#64 by bv_omega, h152, h96a, h96b]
  refine reaches_materialize_uninit (spF + 0xde4#64) 4 (by sep_frame; exact Entails.rfl) fun padPpkDst hpPpkDst =>
    reaches_materialize_uninit (spF + 0xe04#64) 4 (by sep_frame; exact Entails.rfl) fun padKybDst hpKybDst => ?_
  let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  refine reaches_with_decSub decWin0200Atom 0x0200 0x38c hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : r = { r with sp := spF, x19 := ppkWTs, x20 := BitVec.ofNat 64 sd.pqRatchetState.length, x21 := ppkWCap, x22 := oPq, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.aliceBaseKey.length, x26 := BitVec.ofNat 64 sd.receiverChains.length, x27 := oAlice, x28 := rcOut } := by
    cases r; dsimp only at hsp hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx21, hx22, hx24, hx25, hx26, hx27, hx28]
  rw [hr]; dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 53; sym_bind_regs rc1
  have hrc1_x8 : rc1.x8 = sessVer.zeroExtend 64 := by
    dsimp only [rc1, sessVer]
    by_cases h0 : sd.sessionVersion = 0#32
    · rw [h0]; rfl
    · simp [h0]
  have hs_rc1 : SimdV10To15Eq rb0 rc1 := simdV10To15Eq_upd hsimd
  have hd8_rc1 : rc1.simd.v8.truncate 64 = regIdsWord sd := hd8
  have hx23_rc1 : rc1.x23.truncate 32 = ppkWOpt1 := hx23
  have p1 : rc1.sp = spF := rfl; have p2 : rc1.x9 = msgVer32.zeroExtend 64 := rfl
  have p3 : rc1.x19 = ppkWTs := rfl; have p4 : rc1.x20 = BitVec.ofNat 64 sd.pqRatchetState.length := rfl
  have p5 : rc1.x21 = ppkWCap := rfl; have p6 : rc1.x22 = oPq := rfl
  have p7 : rc1.x24 = sd.sessionVersion.zeroExtend 64 := rfl; have p8 : rc1.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length := rfl
  clear_value rc1
  have hrc1_rw : rc1 = { rc1 with sp := spF, x8 := sessVer.zeroExtend 64, x9 := msgVer32.zeroExtend 64, x19 := ppkWTs, x20 := BitVec.ofNat 64 sd.pqRatchetState.length, x21 := ppkWCap, x22 := oPq, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.aliceBaseKey.length } := by
    cases rc1; dsimp only at p1 hrc1_x8 p2 p3 p4 p5 p6 p7 p8 ⊢; rw [p1, hrc1_x8, p2, p3, p4, p5, p6, p7, p8]
  rw [hrc1_rw]; sym_steps 11
  rw [hx23_rc1, hd8_rc1]; sym_branch hbr_ver
  · exit_dec_sub pl ctx 0x7e0#64; sym_bind_regs rbOut
    have hne : (sessVer == msgVer32) = false := by
      apply beq_eq_false_iff_ne.mpr; simpa [Carbon.conditionHolds_NE_subPState] using hbr_ver
    exact Reaches.mono_pre (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (dec_clone_stage2_fin m rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 0x7e0#64
        ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 scTail96 padPpkDst padKybDst sd Frame post
        hcc0_bnd hsc96 hpPpkDst hpKybDst (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hne]; rfl) rfl rfl (simdV10To15Eq_upd hs_rc1) hk)
  · exit_dec_sub pl ctx 0x690#64; sym_bind_regs rbOut
    have heq : (sessVer == msgVer32) = true := by
      apply beq_iff_eq.mpr; simpa [Carbon.conditionHolds_NE_subPState] using hbr_ver
    exact Reaches.mono_pre (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (dec_clone_stage2_fin m rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 0x690#64
        ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 scTail96 padPpkDst padKybDst sd Frame post
        hcc0_bnd hsc96 hpPpkDst hpKybDst (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, heq]; rfl) rfl rfl (simdV10To15Eq_upd hs_rc1) hk)

end LibsignalBinary.Proofs.Cli.RatchetDecrypt2b
