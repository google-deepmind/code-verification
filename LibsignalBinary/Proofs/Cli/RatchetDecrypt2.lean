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
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_ratchet::decrypt_signal` Inline `SessionStructure::clone` (`Cli.RatchetDecrypt2`)

Proves Stage 1b (`+0x0308..+0x0408 / +0x0548`), Stage 2 vector/option cloning and assembly
(`+0x0408 / +0x0548..+0x0690 / +0x07e0`), and the complete slab-amortized inline
`SessionStructure::clone` + `session_version` gate (`+0x0200..+0x0690 / +0x07e0`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_right pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro sepImp_mp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_zero ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (listNatSum UninitSegments ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  ProtoChainOwn OptProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom
  vecU8ClonePhysCost vecU8CloneSlotsCost amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots amortizedVecChainClonePhys
  amortizedVecChainCloneSlots optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reaches_contradict_false
  reaches_forget_ptsTo ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure
  reloc_protoChain ClonedVecParts max_malloc_req_lt_pow63 pack_clonedVecParts clonedVecParts_empty
  clonedVecParts_nonempty alloc_u8_pure memcpy_u8_pure memcpy_in_rd ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  reaches_apply_sub ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step
  sepImp_mp_swap ptsToU32_pair_u64 zext32_or_shift32_lo zext32_or_shift32_hi
  leBytes32_word32_exact zext128_trunc64
  liftDecSymOk liftDecAtomOk reaches_with_decSub reaches_exit_decSub
  RatchetSmallPoolFor RatchetSmallPool decWin0200Atom decWin0200Atom_ok decWin1930Atom decWin1930Atom_ok
  Words96At ptsTo_eq_words96 peek_rustVecU8_len unpack_rustVecU8_nonempty unpack_rustVecU8_full
  peek_vecProtoChain_len protoChain_peek_cap ppkIdTag ppkIdVal ppkIdField_pack
  stage1aPhys stage1aSlots dec_clone_stage1a dec_clone_receiver_loop)

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns := hsum ▸ ptsToUninit_eq_segments ns a hb

private theorem cap_add_one_ne_zero {c : Nat} (hc : c < 2 ^ 63) : BitVec.ofNat 64 c + 1#64 ≠ 0#64 := by
  intro hz
  have htn : (BitVec.ofNat 64 c + 1#64).toNat = c + 1 := by
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h0 := congrArg BitVec.toNat hz; rw [htn] at h0; simp at h0

/-! ## 1. Stage 1b (`sender_chain` + `receiver_chains`, `+0x0308..+0x0408 / +0x0548`) -/

private def stage1bPhys (sd : ProtoSessionData) : Nat :=
  amortizedOptChainClonePhys sd.senderChain + amortizedVecChainClonePhys sd.receiverChains
private def stage1bSlots (sd : ProtoSessionData) : Nat :=
  amortizedOptChainCloneSlots sd.senderChain + amortizedVecChainCloneSlots sd.receiverChains
private def stage2Phys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey +
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState
private def stage2Slots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey +
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

section Private

variable {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage1b (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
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
          ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
          ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
            ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
          VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗ OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
          ptsToU32 (spF + 0x2a4#64) .full sd.previousCounter ∗ PoolHeap (pa - stage1bPhys sd) (sa - stage1bSlots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x308#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x40#64) 8 ∗ ptsToUninit (spF + 0x54#64) 4 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 16 ∗
        ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
        VecProtoChainOwn m.Block (spF + 0x1a0#64) .full sd.receiverChains ∗ OptProtoChainOwn m.Block (spF + 0x1e8#64) .full sd.senderChain ∗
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
        rw [pure_eq_emp ⟨hd08_24, by decide, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [↓reduceIte, sepConj_emp]; sep_perm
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
      rw [show (0x378#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [show sd.receiverChains.length ≠ 0 from fun hz => by simp [hz] at hbr_rc], ← ptsToU64_pair_eq (spF + 0xa8#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
      sep_rw [hpack_sc_src]
      exact Reaches.mono_pre (by rw [← hp1, ← hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hwand_sc_dst]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hrc_step r vecNoneNicheWord scTail96 hsc96 rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x544#64; sym_bind_regs r
      rw [show (0x544#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [(ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_rc))], ← ptsToU64_pair_eq (spF + 0xa8#64)]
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
          rw [split_ptsTo_word64 (spF + 0xd50#64) (n := 96) hraw104, ptsTo_eq_words96 ((spF + 0xd50#64) + 8#64) (by simp [hraw104])]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hd50_eq]; exact sepImp_mp _ _
      sym_branch hbr_rc
      · exit_dec_sub pl ctx 0x544#64; sym_bind_regs r
        rw [show (0x544#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [(ofNat64_eq_zero_iff (n := sd.receiverChains.length) (by omega)).mp hbr_rc], ← ptsToU64_pair_eq (spF + 0xa8#64)]
        refine reaches_apply_sub (Entails.of_eq hraw_sp.symm) (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x610#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
        sep_rw [hwand_sc_dst]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [Words96At, OptProtoChainOwn, ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hrc_step r (word64OfBytesLE raw104 0) (raw104.drop 8) (by simp [hraw104]) rfl rfl rfl rfl (simdV10To15Eq_upd hs1))
      · exit_dec_sub pl ctx 0x378#64; sym_bind_regs r
        rw [show (0x378#64 : BitVec 64) = if sd.receiverChains.length = 0 then 0x544#64 else 0x378#64 by simp [show sd.receiverChains.length ≠ 0 from fun hz => by simp [hz] at hbr_rc], ← ptsToU64_pair_eq (spF + 0xa8#64)]
        refine reaches_apply_sub (Entails.of_eq hraw_sp.symm) (by dsimp only [Words96At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_ptsTo (spF + 0x610#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 432#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) (VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains)]
        sep_rw [hwand_sc_dst]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [Words96At, OptProtoChainOwn, ptsToU64, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
          (hrc_step r (word64OfBytesLE raw104 0) (raw104.drop 8) (by simp [hraw104]) rfl rfl rfl rfl (simdV10To15Eq_upd hs1))

/-! ## 2. Stage 2 Cloned-Option Packers, Assembly, & Vector/Option Cloning -/

@[local simp] private theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by unfold AtomSep.Pure.readSlice leBytes32; rfl

@[local simp] private theorem word32_leBytes32_pair_0 (x y : BitVec 32) : word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have hle : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) hle

@[local simp] private theorem word32_leBytes32_pair_4 (x y : BitVec 32) : word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have hle : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y; rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) hle

private theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) = ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp [leBytes32])).symm

private def regIdsWord (sd : ProtoSessionData) : BitVec 64 :=
  sd.remoteRegistrationId.zeroExtend 64 ||| (sd.localRegistrationId.zeroExtend 64 <<< 32)

private theorem ptsToU32_regIds_eq (p : BitVec 64) (sd : ProtoSessionData) :
    (ptsToU32 p .full sd.remoteRegistrationId ∗ ptsToU32 (p + 4#64) .full sd.localRegistrationId) = ptsToU64 p .full (regIdsWord sd) := by
  simpa only [regIdsWord, zext32_or_shift32_lo, zext32_or_shift32_hi] using ptsToU32_pair_u64 p (regIdsWord sd)

private def ClonedOptPpkParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf wTs : BitVec 64) (wOpt0 wOpt1 wSpk : BitVec 32) : Option ProtoPendingPreKeyData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some ppk =>
    ∃ₛ padOpt : List (BitVec 8),
      ⌜padOpt.length = 4 ∧ wCap = BitVec.ofNat 64 ppk.baseKey.length ∧
        wOpt0 = ppkIdTag ppk.preKeyId ∧ wOpt1 = ppkIdVal ppk.preKeyId padOpt ∧
        wTs = ppk.timestamp ∧ wSpk = ppk.signedPreKeyId⌝ ∗ ClonedVecParts block wBuf ppk.baseKey

private theorem pack_clonedOptPpk {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf wTs : BitVec 64}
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
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗
      ptsToU64 (ptr + 16#64) .full wCap ∗ ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗
      ptsToU64 (ptr + 32#64) .full wTs ∗ ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) (pure_sepConj_elim_left fun hc => ?_)
    subst hc
    let b1 := leBytes64 wBuf ++ leBytes64 vecNoneNicheWord; let b2 := b1 ++ leBytes32 wOpt0
    let b3 := b2 ++ leBytes32 wOpt1; let b4 := b3 ++ leBytes64 wTs; let b5 := b4 ++ leBytes32 wSpk; let b6 := b5 ++ padEnd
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
    refine Entails.trans (by sep_perm : _ ⊢ ClonedOptPpkParts block wCap wBuf wTs wOpt0 wOpt1 wSpk (some ⟨baseKey, preKeyId, timestamp, signedPreKeyId⟩) ∗
      ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wOpt0 ∗ ptsToU32 (ptr + 28#64) .full wOpt1 ∗ ptsToU64 (ptr + 32#64) .full wTs ∗
      ptsToU32 (ptr + 40#64) .full wSpk ∗ ptsTo (ptr + 44#64) .full padEnd) ?_
    dsimp only [ClonedOptPpkParts, OptPendingPreKeyOwn]; rw [sepExists_sepConj_left]; refine sepExists_elim fun padOpt => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpadOpt, hc, ho0, ho1, hts, hspk⟩ => ?_; subst hc ho0 ho1 hts hspk
    refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨hptr, hpadEnd⟩, emp_sepConj]
    have hid := ppkIdField_pack (ptr + 24#64) preKeyId padOpt hpadOpt
    rw [show (ptr + 24#64) + 4#64 = ptr + 28#64 by bv_omega] at hid; sep_rw [hid]
    sep_rw [pack_clonedVecParts (hdrPtr := ptr) (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]
    cases preKeyId <;> dsimp only <;> sep_perm

private def ClonedOptKyberParts (block : BitVec 64 → Nat → SepProp)
    (wCap wBuf : BitVec 64) (wId : BitVec 32) : Option ProtoPendingKyberData → SepProp
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some pk => ⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗ ClonedVecParts block wBuf pk.ciphertext

private theorem pack_clonedOptKyber {block : BitVec 64 → Nat → SepProp} {ptr wCap wBuf : BitVec 64}
    {wId : BitVec 32} {pad : List (BitVec 8)} {opt : Option ProtoPendingKyberData}
    (hptr : ptr.toNat + 32 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗
      ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad ∗ ClonedOptKyberParts block wCap wBuf wId opt) ⊢
    OptPendingKyberOwn block ptr .full opt := by
  cases opt with
  | none =>
    dsimp only [ClonedOptKyberParts, OptPendingKyberOwn]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = vecNoneNicheWord⌝ ∗ ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗
      ptsToU64 (ptr + 16#64) .full wCap ∗ ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) (pure_sepConj_elim_left fun hc => ?_)
    subst hc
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
    refine Entails.trans (by sep_perm : _ ⊢ ⌜wCap = BitVec.ofNat 64 pk.ciphertext.length ∧ wId = pk.preKeyId⌝ ∗
      (ptsToU64 ptr .full wCap ∗ ptsToU64 (ptr + 8#64) .full wBuf ∗ ptsToU64 (ptr + 16#64) .full wCap ∗ ClonedVecParts block wBuf pk.ciphertext) ∗
      ptsToU32 (ptr + 24#64) .full wId ∗ ptsTo (ptr + 28#64) .full pad) (pure_sepConj_elim_left fun ⟨hc, hid⟩ => ?_)
    subst hc hid
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hptr, hpad⟩, emp_sepConj]
    sep_rw [pack_clonedVecParts (by omega : ptr.toNat + 24 ≤ 2 ^ 64)]; sep_frame

private def Stage2DstRaw (block : BitVec 64 → Nat → SepProp)
    (spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64)
    (ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32) (scTail96 padPpkDst padKybDst : List (BitVec 8)) (sd : ProtoSessionData) : SepProp :=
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

section Assemble
attribute [local irreducible]
  RustVecU8Own VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ClonedVecParts ClonedOptPpkParts ClonedOptKyberParts

private theorem pack_stage2_ss {block : BitVec 64 → Nat → SepProp}
    {spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf : BitVec 64}
    {ppkWOpt0 ppkWOpt1 ppkWSpk kybWId : BitVec 32} {scTail96 padPpkDst padKybDst : List (BitVec 8)} {sd : ProtoSessionData}
    (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64) (hpPpkDst : padPpkDst.length = 4) (hpKybDst : padKybDst.length = 4) :
    Stage2DstRaw block spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf
      ppkWOpt0 ppkWOpt1 ppkWSpk kybWId scTail96 padPpkDst padKybDst sd ⊢
    SessionStructureOwn block (spF + 0xcc0#64) .full sd := by
  dsimp only [Stage2DstRaw, SessionStructureOwn]; rw [pure_eq_emp hcc0_bnd, emp_sepConj, ← ptsToU32_regIds_eq (spF + 0xe10#64) sd]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
private theorem dec_clone_stage2_fin (m : MallocngIface onExit pl) (rb0 rbOut : MachineRegs)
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
  refine reaches_forget_u64 (spF + 0x10#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (spF + 0x1c#64) 4 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x20#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (spF + 0x28#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 (spF + 0x30#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 (spF + 0x38#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 (spF + 0x40#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 (spF + 0x48#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (spF + 0x54#64) 4 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_u64 (spF + 0x60#64) _ (by sep_frame; exact Entails.rfl)
                      (reaches_forget_u64 (spF + 0x80#64) _ (by sep_frame; exact Entails.rfl)
                        (reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl)
                          (reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (spF + 0xb60#64) 96 hsc96 (by sep_frame; exact Entails.rfl) ?_)))))))))))))
  have h08 := uninit_seg (spF + 0x08#64) [8, 8, 4, 4, 8, 8, 8, 8, 8, 8, 4, 4] (N := 0x50)
  have ha8 := uninit_seg (spF + 0xa8#64) [8, 8] (N := 16)
  exact Reaches.mono_pre (by rw [h08, ha8]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel) (hk rbOut hspO hx9O hsO)

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2_assemble (m : MallocngIface onExit pl) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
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
  have hcc0_sp := uninit_seg (spF + 0xcc0#64) [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8, 16,16,16,16,16,16, 8,8,8,4,4,8,4,4,8,8,8,4,4,4,4,8] (N := 344)
  rw [hcc0_sp]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
  rw [hrc1_rw]; sym_steps 11; rw [hx23_rc1, hd8_rc1]; sym_branch hbr_ver
  · exit_dec_sub pl ctx 0x7e0#64; sym_bind_regs rbOut
    have hne : (sessVer == msgVer32) = false := beq_eq_false_iff_ne.mpr (by simpa [AtomSep.conditionHolds_NE_subPState] using hbr_ver)
    exact Reaches.mono_pre (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (dec_clone_stage2_fin m rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 0x7e0#64
        ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 scTail96 padPpkDst padKybDst sd Frame post
        hcc0_bnd hsc96 hpPpkDst hpKybDst (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hne]; rfl) rfl rfl (simdV10To15Eq_upd hs_rc1) hk)
  · exit_dec_sub pl ctx 0x690#64; sym_bind_regs rbOut
    have heq : (sessVer == msgVer32) = true := beq_iff_eq.mpr (by simpa [AtomSep.conditionHolds_NE_subPState] using hbr_ver)
    exact Reaches.mono_pre (by dsimp only [Stage2DstRaw, Words96At, ptsToU32, ptsToU64, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
      (dec_clone_stage2_fin m rb0 rbOut spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf 0x690#64
        ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 scTail96 padPpkDst padKybDst sd Frame post
        hcc0_bnd hsc96 hpPpkDst hpKybDst (by rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, heq]; rfl) rfl rfl (simdV10To15Eq_upd hs_rc1) hk)

end Assemble

attribute [local irreducible] VecProtoChainOwn OptProtoChainOwn ClonedVecParts

section Vecs
attribute [local irreducible] RustVecU8Own

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2_vecs (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 r : MachineRegs) (spF kybWCap : BitVec 64) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ) (hpq_max : sd.pqRatchetState.length ≤ MAX_MALLOC_REQ)
    (hpa : vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState ≤ pa)
    (hsa : vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState ≤ sa)
    (hsp : r.sp = spF) (hx22 : r.x22 = kybWCap) (hx24 : r.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : r.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length)
    (hd8 : r.simd.v8.truncate 64 = regIdsWord sd) (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ (rOut : MachineRegs) (oAlice oPq : BitVec 64),
      rOut.sp = spF → rOut.x19 = r.x19 → rOut.x20 = BitVec.ofNat 64 sd.pqRatchetState.length →
      rOut.x21 = r.x21 → rOut.x22 = oPq → rOut.x23.truncate 32 = r.x23.truncate 32 →
      rOut.x24 = sd.sessionVersion.zeroExtend 64 → rOut.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length →
      rOut.x26 = r.x26 → rOut.x27 = oAlice → rOut.x28 = r.x28 →
      rOut.simd.v8.truncate 64 = regIdsWord sd → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x58c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 8 ∗
          ptsToU64 (spF + 0x30#64) .full kybWCap ∗ ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
          ClonedVecParts m.Block oPq sd.pqRatchetState ∗ RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
          PoolHeap (pa - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState)
            (sa - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗ PoolHeap pa sa ∗ Frame) post := by
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hlt63 := max_malloc_req_lt_pow63
  let pa1 := pa - vecU8ClonePhysCost sd.aliceBaseKey; let sa1 := sa - vecU8CloneSlotsCost sd.aliceBaseKey
  have hpq_step : ∀ (r1 : MachineRegs) (oAlice : BitVec 64),
      r1.sp = spF → r1.x19 = r.x19 → r1.x20 = BitVec.ofNat 64 sd.pqRatchetState.length →
      r1.x21 = r.x21 → r1.x23.truncate 32 = r.x23.truncate 32 →
      r1.x24 = sd.sessionVersion.zeroExtend 64 → r1.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length → r1.x26 = r.x26 →
      r1.x27 = oAlice → r1.x28 = r.x28 → r1.simd.v8.truncate 64 = regIdsWord sd → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToU64 (spF + 0x30#64) .full kybWCap ∗
          ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗ RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗
          RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗ PoolHeap pa1 sa1 ∗ Frame) post := by
    intro r1 oAlice s_sp s_19 s_20 s_21 s_23 s_24 s_25 s_26 s_27 s_28 sd8 hs1
    have hr1 : r1 = { r1 with sp := spF, x19 := r.x19, x20 := BitVec.ofNat 64 sd.pqRatchetState.length, x21 := r.x21, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.aliceBaseKey.length, x26 := r.x26, x27 := oAlice, x28 := r.x28 } := by
      cases r1; dsimp only at s_sp s_19 s_20 s_21 s_24 s_25 s_26 s_27 s_28 ⊢; rw [s_sp, s_19, s_20, s_21, s_24, s_25, s_26, s_27, s_28]
    by_cases hpq0 : sd.pqRatchetState.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hpq0; rw [ite_true_of hpq0]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x388 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr1]; sym_steps 1; exit_dec_sub pl ctx 0x58c#64; sym_bind_regs rOut
      have hc : emp ⊢ ClonedVecParts m.Block 1#64 sd.pqRatchetState := hnil ▸ clonedVecParts_empty m.Block
      have hp2 : pa1 = pa1 - vecU8ClonePhysCost sd.pqRatchetState := by simp [vecU8ClonePhysCost, hpq0]
      have hs2 : sa1 = sa1 - vecU8CloneSlotsCost sd.pqRatchetState := by simp [vecU8CloneSlotsCost, hpq0]
      exact Reaches.mono_pre (by rw [hp2, hs2, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hc]; sep_cancel)
        (hk rOut oAlice 1#64 rfl rfl rfl rfl rfl s_23 rfl rfl rfl rfl rfl sd8 (simdV10To15Eq_upd hs1))
    · rw [ite_false_of hpq0]; sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1d0#64) sd.pqRatchetState hpq0]
      sym_open_inv as ⟨bPq, hbnd_pq⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x2e0 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin0200Atom.id 0x2f8; have _ := hven decWin0200Atom.id 0x304; have _ := hven decWin0200Atom.id 0x318; have _ := hsp_al; have _ := hstk
      rw [hr1]; sym_steps 6; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
      have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step hs1 hcsA; sym_steps 2
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hpq_max
        (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [hpq0, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [hpq0, ↓reduceIte] at hsa ⊢; omega)
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
      have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length) (by sep_frame; exact Entails.rfl) fun hoPqNe _ hoPqBnd => ?_
        sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpq_max hoPqBnd hbnd_pq
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full sd.pqRatchetState hpl hctx))
        have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
        sym_steps 6; exit_dec_sub pl ctx 0x58c#64; sym_bind_regs rOut
        refine reaches_forget_u64 (spF + 0x08#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        have hp2 : pa1 - mallocPhysCost sd.pqRatchetState.length = pa1 - vecU8ClonePhysCost sd.pqRatchetState := by simp [vecU8ClonePhysCost, hpq0]
        have hs2 : sa1 - mallocSlotsCost sd.pqRatchetState.length = sa1 - vecU8CloneSlotsCost sd.pqRatchetState := by simp [vecU8CloneSlotsCost, hpq0]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 472#64) .full bPq ∗ ptsTo bPq .full sd.pqRatchetState) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
        sep_rw [clonedVecParts_nonempty (block := m.Block) (outBuf := oPq) hpq0 (by omega) hoPqNe hoPqBnd]
        have hx24_out : rOut.x24 = sd.sessionVersion.zeroExtend 64 := by dsimp only [rOut]; apply BitVec.eq_of_getLsbD_eq; intro i hi; by_cases h32 : i < 32 <;> simp [h32]
        have hx23_out : rOut.x23.truncate 32 = r.x23.truncate 32 := by dsimp only [rOut]; rw [← s_23]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        have hd8_out : rOut.simd.v8.truncate 64 = regIdsWord sd := by dsimp only [rOut]; rw [hcsC.d8_eq]; dsimp only; rw [hcsB.d8_eq]; dsimp only; rw [hcsA.d8_eq]; exact sd8
        exact Reaches.mono_pre (by rw [hp2, hs2]; sep_cancel) (hk rOut oAlice oPq rfl rfl rfl rfl rfl hx23_out hx24_out rfl rfl rfl rfl hd8_out (simdV10To15Eq_upd hsC))
  have hr0 : r = { r with sp := spF, x22 := kybWCap, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.aliceBaseKey.length } := by
    cases r; dsimp only at hsp hx22 hx24 hx25 ⊢; rw [hsp, hx22, hx24, hx25]
  sep_rw [peek_rustVecU8_len m.Block (spF + 0x1d0#64) sd.pqRatchetState]
  by_cases ha0 : sd.aliceBaseKey.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero ha0; rw [ite_true_of ha0]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x378 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 3
    have hc : emp ⊢ ClonedVecParts m.Block 1#64 sd.aliceBaseKey := hnil ▸ clonedVecParts_empty m.Block
    have hp1 : pa = pa1 := by simp [pa1, vecU8ClonePhysCost, ha0]
    have hs1 : sa = sa1 := by simp [sa1, vecU8CloneSlotsCost, ha0]
    sym_branch hbr_pq
    · exit_dec_sub pl ctx 0x4e0#64; sym_bind_regs r1
      rw [show (0x4e0#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [show sd.pqRatchetState.length ≠ 0 from fun hz => by simp [hz] at hbr_pq]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
      exact Reaches.mono_pre (by rw [hp1, hs1, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc]; dsimp only [ptsToU64]; sep_cancel)
        (hpq_step r1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x588#64; sym_bind_regs r1
      rw [show (0x588#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [(ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_pq))]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
      exact Reaches.mono_pre (by rw [hp1, hs1, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc]; dsimp only [ptsToU64]; sep_cancel)
        (hpq_step r1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (simdV10To15Eq_upd hsimd))
  · rw [ite_false_of ha0]; sep_rw [unpack_rustVecU8_nonempty m.Block (spF + 0x1b8#64) sd.aliceBaseKey ha0]
    sym_open_inv as ⟨bAlice, hbnd_a⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x2ac hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
    have _ := hsub; have _ := hven decWin0200Atom.id 0x2b0; have _ := hven decWin0200Atom.id 0x2bc; have _ := hven decWin0200Atom.id 0x2d0; have _ := hsp_al; have _ := hstk
    rw [hr0]; sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
    have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step hsimd hcsA; sym_steps 2
    obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) ha_max
      (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [ha0, ↓reduceIte] at hpa; omega)
      (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [ha0, ↓reduceIte] at hsa; omega)
    sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
    have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
    · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
      refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length) (by sep_frame; exact Entails.rfl) fun hoANe _ hoABnd => ?_
      sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure ha_max hoABnd hbnd_a
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full sd.aliceBaseKey hpl hctx))
      have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
      sym_steps 2; sym_bind_regs rM
      have hd8_c : rM.simd.v8.truncate 64 = regIdsWord sd := by dsimp only [rM]; rw [hcsC.d8_eq]; dsimp only; rw [hcsB.d8_eq]; dsimp only; rw [hcsA.d8_eq]; exact hd8
      have hp1 : pa - mallocPhysCost sd.aliceBaseKey.length = pa1 := by simp [pa1, vecU8ClonePhysCost, ha0]
      have hs1 : sa - mallocSlotsCost sd.aliceBaseKey.length = sa1 := by simp [sa1, vecU8CloneSlotsCost, ha0]
      have hc := clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha0 (by omega) hoANe hoABnd
      sym_branch hbr_pq
      · exit_dec_sub pl ctx 0x588#64; sym_bind_regs r1
        rw [show (0x588#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [(ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp hbr_pq]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
        sep_rw [hc]
        exact Reaches.mono_pre (by rw [hp1, hs1]; dsimp only [ptsToU64]; sep_cancel) (hpq_step r1 oAlice rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_c (simdV10To15Eq_upd hsC))
      · exit_dec_sub pl ctx 0x4e0#64; sym_bind_regs r1
        rw [show (0x4e0#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [show sd.pqRatchetState.length ≠ 0 from fun hz => by simp [hz] at hbr_pq]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
        sep_rw [hc]
        exact Reaches.mono_pre (by rw [hp1, hs1]; dsimp only [ptsToU64]; sep_cancel) (hpq_step r1 oAlice rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_c (simdV10To15Eq_upd hsC))

end Vecs

private theorem optKyber_peek (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full opt ⊢ ∃ₛ kw0 : BitVec 64, ⌜(kw0 + 1#64 = 0#64) ↔ opt = none⌝ ∗
      ptsToU64 ptr .full kw0 ∗ (ptsToU64 ptr .full kw0 -∗ OptPendingKyberOwn block ptr .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPendingKyberOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); rw [pure_eq_emp ⟨fun _ => rfl, fun _ => by decide⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some pk =>
    dsimp only [OptPendingKyberOwn, RustVecU8Own]; refine sepExists_elim fun pad => pure_sepConj_elim_left fun hp => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
    rw [pure_eq_emp ⟨fun hz => False.elim (cap_add_one_ne_zero hv.2.2.1 hz), fun h => by cases h⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

private theorem optPpk_peek (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full opt ⊢ ∃ₛ pw0 : BitVec 64, ⌜(pw0 + 1#64 = 0#64) ↔ opt = none⌝ ∗
      ptsToU64 ptr .full pw0 ∗ (ptsToU64 ptr .full pw0 -∗ OptPendingPreKeyOwn block ptr .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun t => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord); rw [pure_eq_emp ⟨fun _ => rfl, fun _ => by decide⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ t); rw [pure_eq_emp hp, emp_sepConj]; sep_perm
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn, RustVecU8Own]; refine sepExists_elim fun p1 => pure_sepConj_elim_left fun hp => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun c => ?_; rw [sepExists_sepConj_left]; refine sepExists_elim fun b => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv => Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 c))
    rw [pure_eq_emp ⟨fun hz => False.elim (cap_add_one_ne_zero hv.2.2.1 hz), fun h => by cases h⟩, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1); rw [pure_eq_emp hp, emp_sepConj, sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

section Stage2
attribute [local irreducible] RustVecU8Own

private theorem optPpk_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full (some ppk) ⊢
      ∃ₛ padOpt padEnd : List (BitVec 8), ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ padOpt.length = 4⌝ ∗
        RustVecU8Own block ptr .full ppk.baseKey ∗ ptsToU32 (ptr + 24#64) .full (ppkIdTag ppk.preKeyId) ∗
        ptsToU32 (ptr + 28#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
        ptsToU64 (ptr + 32#64) .full ppk.timestamp ∗ ptsToU32 (ptr + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) .full padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hp48, hpEnd⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    rw [← sepConj_assoc, sepConj_comm (RustVecU8Own _ _ _ _), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpOpt => ?_
    refine Entails.trans ?_ (sepExists_intro _ padOpt); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, hpOpt⟩, emp_sepConj]; dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact hpOpt]; sep_perm
  | some id =>
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8]); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, (rfl : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4)⟩, emp_sepConj]; dsimp only [ppkIdTag, ppkIdVal]; sep_perm

private theorem optPpk_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (ppk : ProtoPendingPreKeyData)
    {padOpt padEnd : List (BitVec 8)} (hp48 : (spF + 0x250#64).toNat + 48 ≤ 2 ^ 64) (hpEnd : padEnd.length = 4) (hpOpt : padOpt.length = 4) :
    (RustVecU8Own block (spF + 592#64) .full ppk.baseKey ∗ ptsToU32 (spF + 616#64) .full (ppkIdTag ppk.preKeyId) ∗
      ptsToU32 (spF + 620#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗ ptsToU64 (spF + 624#64) .full ppk.timestamp ∗
      ptsToU32 (spF + 632#64) .full ppk.signedPreKeyId ∗ ptsTo (spF + 636#64) .full padEnd) ⊢
    OptPendingPreKeyOwn block (spF + 592#64) .full (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hp48, hpEnd⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hid := ppkIdField_pack (spF + 616#64) ppk.preKeyId padOpt hpOpt
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid; sep_rw [hid]; cases ppk.preKeyId <;> dsimp only <;> sep_perm

private theorem optKyber_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pk : ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full (some pk) ⊢
      ∃ₛ padKyb : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ padKyb.length = 4⌝ ∗
        RustVecU8Own block ptr .full pk.ciphertext ∗ ptsToU32 (ptr + 24#64) .full pk.preKeyId ∗ ptsTo (ptr + 28#64) .full padKyb := by
  dsimp only [OptPendingKyberOwn]; refine sepExists_elim fun padKyb => Entails.trans ?_ (sepExists_intro _ padKyb)
  refine pure_sepConj_elim_left fun h => ?_; rw [pure_eq_emp h, emp_sepConj]; sep_perm

private theorem optKyber_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (pk : ProtoPendingKyberData)
    {padKyb : List (BitVec 8)} (hp32 : (spF + 0x280#64).toNat + 32 ≤ 2 ^ 64) (hpKyb : padKyb.length = 4) :
    (RustVecU8Own block (spF + 640#64) .full pk.ciphertext ∗ ptsToU32 (spF + 664#64) .full pk.preKeyId ∗ ptsTo (spF + 668#64) .full padKyb) ⊢
    OptPendingKyberOwn block (spF + 640#64) .full (some pk) := by
  dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ padKyb)
  rw [pure_eq_emp ⟨hp32, hpKyb⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

attribute [local irreducible] OptPendingPreKeyOwn OptPendingKyberOwn

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2_kyb (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 r1 : MachineRegs) (spF w10 ppkWCap ppkWTs rcOut : BitVec 64) (w1c ppkWOpt1 : BitVec 32)
    (rem pa1 sa1 : Nat) (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hkyb_bnd : match sd.pendingKyberPreKey with | none => True | some pk => pk.ciphertext.length ≤ MAX_MALLOC_REQ)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpa1 : optPendingKyberClonePhysCost sd.pendingKyberPreKey ≤ pa1) (hsa1 : optPendingKyberCloneSlotsCost sd.pendingKyberPreKey ≤ sa1)
    (s_sp : r1.sp = spF) (s_19 : r1.x19 = ppkWTs) (s_21 : r1.x21 = ppkWCap) (s_23 : r1.x23.truncate 32 = ppkWOpt1)
    (s_24 : r1.x24 = sd.sessionVersion.zeroExtend 64) (s_26 : r1.x26 = BitVec.ofNat 64 sd.receiverChains.length)
    (s_28 : r1.x28 = rcOut) (hs1 : SimdV10To15Eq rb0 r1)
    (hvecs_cont : ∀ (r2 : MachineRegs) (kybWCap kybWBuf : BitVec 64) (kybWId : BitVec 32),
      r2.sp = spF → r2.x19 = ppkWTs → r2.x21 = ppkWCap → r2.x22 = kybWCap → r2.x23.truncate 32 = ppkWOpt1 →
      r2.x24 = sd.sessionVersion.zeroExtend 64 → r2.x25 = BitVec.ofNat 64 sd.aliceBaseKey.length →
      r2.x26 = BitVec.ofNat 64 sd.receiverChains.length → r2.x28 = rcOut →
      r2.simd.v8.truncate 64 = regIdsWord sd → SimdV10To15Eq rb0 r2 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x10#64) .full kybWBuf ∗ ptsToU32 (spF + 0x1c#64) .full kybWId ∗
          ClonedOptKyberParts m.Block kybWCap kybWBuf kybWId sd.pendingKyberPreKey ∗
          RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗ OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU64 (spF + 0x2a8#64) .full (regIdsWord sd) ∗
          PoolHeap (pa1 - optPendingKyberClonePhysCost sd.pendingKyberPreKey) (sa1 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x10#64) .full w10 ∗ ptsToU32 (spF + 0x1c#64) .full w1c ∗
        RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗ OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗
        PoolHeap pa1 sa1 ∗ Frame) post := by
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt; have hlt63 := max_malloc_req_lt_pow63
  have hr1 : r1 = { r1 with sp := spF, x19 := ppkWTs, x21 := ppkWCap, x24 := sd.sessionVersion.zeroExtend 64, x26 := BitVec.ofNat 64 sd.receiverChains.length, x28 := rcOut } := by
    cases r1; dsimp only at s_sp s_19 s_21 s_24 s_26 s_28 ⊢; rw [s_sp, s_19, s_21, s_24, s_26, s_28]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU32_regIds_eq (spF + 0x2a8#64) sd)]
  sep_rw [peek_rustVecU8_len m.Block (spF + 0x1b8#64) sd.aliceBaseKey]
  cases hkyb_eq : sd.pendingKyberPreKey with
  | none =>
    rw [hkyb_eq] at hvecs_cont
    have hp2 : pa1 - optPendingKyberClonePhysCost none = pa1 := rfl; have hs2_eq : sa1 - optPendingKyberCloneSlotsCost none = sa1 := rfl
    have hc_kyb : emp ⊢ ClonedOptKyberParts m.Block vecNoneNicheWord w10 w1c none := by dsimp only [ClonedOptKyberParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    refine reaches_with_decSub decWin0200Atom 0x0200 0x368 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 3; sym_branch hbr_a
    · exit_dec_sub pl ctx 0x4ac#64; sym_bind_regs r2
      rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [show sd.aliceBaseKey.length ≠ 0 from fun hz => by simp [hz] at hbr_a]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
      exact Reaches.mono_pre (by rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hvecs_cont r2 vecNoneNicheWord w10 w1c rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
    · exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
      rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [(ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_a))]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
      exact Reaches.mono_pre (by rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
        (hvecs_cont r2 vecNoneNicheWord w10 w1c rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
  | some pk =>
    rw [hkyb_eq] at hkyb_bnd hvecs_cont; sep_rw [optKyber_some_unpack m.Block (spF + 0x280#64) pk]; sym_open_inv as ⟨padKyb, h280_32, hpadKyb⟩
    by_cases hk0 : pk.ciphertext.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hk0
      sep_rw [peek_rustVecU8_len m.Block (spF + 0x280#64) pk.ciphertext]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x268 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr1]; sym_steps 3; sym_branch hbr_k0; swap
      · exfalso; simp [hk0] at hbr_k0
      · exit_dec_sub pl ctx 0x1950#64
        refine reaches_with_decSub decWin1930Atom 0x1930 0x020 hpl hctx decWin1930Atom_ok rfl fun hsub2 _ => ?_
        have _ := hsub2; sym_steps 4
        have hp2 : pa1 - optPendingKyberClonePhysCost (some pk) = pa1 := by simp [optPendingKyberClonePhysCost, vecU8ClonePhysCost, hk0]
        have hs2_eq : sa1 - optPendingKyberCloneSlotsCost (some pk) = sa1 := by simp [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hk0]
        have hc_kyb : emp ⊢ ClonedOptKyberParts m.Block (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId (some pk) := by
          dsimp only [ClonedOptKyberParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact hnil ▸ clonedVecParts_empty m.Block
        sym_branch hbr_a
        · exit_dec_sub pl ctx 0x4ac#64; sym_bind_regs r2
          rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [show sd.aliceBaseKey.length ≠ 0 from fun hz => by simp [hz] at hbr_a]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length)) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
          sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]
          exact Reaches.mono_pre (by rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
            (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
        · sym_steps 1; exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
          rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [(ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_a))]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length)) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
          sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]
          exact Reaches.mono_pre (by rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
            (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
    · sep_rw [unpack_rustVecU8_full m.Block (spF + 0x280#64) pk.ciphertext hk0]
      sym_open_inv as ⟨bKyb, hbnd_k⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_decSub decWin0200Atom 0x0200 0x268 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
      have _ := hsub; have _ := hven decWin0200Atom.id 0x27c; have _ := hven decWin0200Atom.id 0x288; have _ := hven decWin0200Atom.id 0x29c; have _ := hsp_al; have _ := hstk
      rw [hr1]; sym_steps 3; sym_branch hbr_k0
      · exfalso; exact hk0 ((ofNat64_eq_zero_iff (n := pk.ciphertext.length) (by omega)).mp hbr_k0)
      · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
        have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step hs1 hcsA; sym_steps 2
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hkyb_bnd
          (by rw [hkyb_eq] at hpa1; dsimp only [optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa1; simp only [hk0, ↓reduceIte] at hpa1; omega)
          (by rw [hkyb_eq] at hsa1; dsimp only [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa1; simp only [hk0, ↓reduceIte] at hsa1; omega)
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa1 sa1))
        have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let oKyb := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oKyb) (n := pk.ciphertext.length) (by sep_frame; exact Entails.rfl) fun hoKNe _ hoKBnd => ?_
          sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hkyb_bnd hoKBnd hbnd_k
          sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full pk.ciphertext hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC; sym_steps 2
          have hp2 : pa1 - mallocPhysCost pk.ciphertext.length = pa1 - optPendingKyberClonePhysCost (some pk) := by simp [optPendingKyberClonePhysCost, vecU8ClonePhysCost, hk0]
          have hs2_eq : sa1 - mallocSlotsCost pk.ciphertext.length = sa1 - optPendingKyberCloneSlotsCost (some pk) := by simp [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hk0]
          have hc_kyb : (ptsTo oKyb .full pk.ciphertext ∗ m.Block oKyb pk.ciphertext.length) ⊢
              ClonedOptKyberParts m.Block (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId (some pk) := by
            dsimp only [ClonedOptKyberParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty (block := m.Block) (outBuf := oKyb) hk0 (by omega) hoKNe hoKBnd
          sym_branch hbr_a
          · exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
            rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [(ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp hbr_a]]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗ ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length) ∗ ptsTo bKyb .full pk.ciphertext) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
            sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]; sep_rw [hc_kyb]
            exact Reaches.mono_pre (by rw [hp2, hs2_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hsC))
          · exit_dec_sub pl ctx 0x4ac#64; sym_bind_regs r2
            rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [show sd.aliceBaseKey.length ≠ 0 from fun hz => by simp [hz] at hbr_a]]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗ ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length) ∗ ptsTo bKyb .full pk.ciphertext) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
            sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]; sep_rw [hc_kyb]
            exact Reaches.mono_pre (by rw [hp2, hs2_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hsC))

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2 (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb4 : MachineRegs) (spF o1 o2 o3 scW0 rcOut : BitVec 64) (msgVer32 : BitVec 32)
    (scTail96 : List (BitVec 8)) (rem pa sa : Nat) (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hcc0_bnd : (spF + 0xcc0#64).toNat + 344 ≤ 2 ^ 64) (hcl_bnd : SessionStructureCloneBounded sd)
    (hsc96 : scTail96.length = 96) (hpa : stage2Phys sd ≤ pa) (hsa : stage2Slots sd ≤ sa)
    (hsp : rb4.sp = spF) (hx24 : rb4.x24 = sd.sessionVersion.zeroExtend 64)
    (hx25 : rb4.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length)
    (hx26 : rb4.x26 = BitVec.ofNat 64 sd.receiverChains.length) (hx28 : rb4.x28 = rcOut) (hsimd : SimdV10To15Eq rb0 rb4)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sessVer == msgVer32 then 0x690#64 else 0x7e0#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
          ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗ SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗
          RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗ RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
          OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗
          PoolHeap (pa - stage2Phys sd) (sa - stage2Slots sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sd.receiverChains.length = 0 then 0x548#64 else 0x408#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x38 ∗
        ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗
        ptsToUninit (spF + 0x50#64) 4 ∗ ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗
        ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗ ptsToU64 (spF + 0x80#64) .full o2 ∗
        ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ ptsToU64 (spF + 0xb0#64) .full o1 ∗
        Words96At (spF + 0xb60#64) scTail96 ∗ ptsToUninit (spF + 0xcc0#64) 344 ∗
        ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗ ClonedVecParts m.Block o3 sd.rootKey ∗
        ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
        ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
          ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
        RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗ RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗
        OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa sa ∗ Frame) post := by
  rcases hcl_bnd with ⟨_, _, _, _, _, _, hppk_bnd, hkyb_bnd, ha_max, hpq_max⟩
  dsimp only [stage2Phys, stage2Slots] at hpa hsa
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt; have hlt63 := max_malloc_req_lt_pow63
  have h08_sp := uninit_seg (spF + 0x08#64) [8, 8, 4, 4, 8, 4, 4, 8, 8] (N := 0x38)
  rw [h08_sp]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_materialize_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun bs10 hbs10 =>
    reaches_materialize_uninit (spF + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) fun bs1c hbs1c =>
    reaches_materialize_uninit (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun bs20 hbs20 =>
    reaches_materialize_uninit (spF + 0x28#64) 4 (by sep_frame; exact Entails.rfl) fun bs28a hbs28a =>
    reaches_materialize_uninit (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) fun bs28b hbs28b => ?_
  have hm10 : ptsTo (spF + 0x10#64) .full bs10 = ptsToU64 (spF + 0x10#64) .full (word64OfBytesLE bs10 0) := by
    rw [split_ptsTo_word64 (spF + 0x10#64) (n := 0) hbs10, show bs10.drop 8 = [] by simp [hbs10], AtomSep.ptsTo_nil, sepConj_emp]
  have hm1c : ptsTo (spF + 0x1c#64) .full bs1c = ptsToU32 (spF + 0x1c#64) .full (word32OfBytesLE bs1c 0) := by dsimp only [ptsToU32]; rw [leBytes32_word32_exact hbs1c]
  have hm20 : ptsTo (spF + 0x20#64) .full bs20 = ptsToU64 (spF + 0x20#64) .full (word64OfBytesLE bs20 0) := by
    rw [split_ptsTo_word64 (spF + 0x20#64) (n := 0) hbs20, show bs20.drop 8 = [] by simp [hbs20], AtomSep.ptsTo_nil, sepConj_emp]
  have hm28 : (ptsTo (spF + 0x28#64) .full bs28a ∗ ptsTo (spF + 0x2c#64) .full bs28b) =
      ptsTo (spF + 0x28#64) .full (leBytes32 (word32OfBytesLE bs28a 0) ++ leBytes32 (word32OfBytesLE bs28b 0)) := by
    rw [← ptsToU32_pair_eq (spF + 0x28#64)]; dsimp only [ptsToU32]
    rw [leBytes32_word32_exact hbs28a, leBytes32_word32_exact hbs28b, show (spF + 0x28#64) + 4#64 = spF + 0x2c#64 by bv_omega]
  rw [hm10, hm1c, hm20]; sep_rw [Entails.of_eq hm28]
  let pa1 := pa - optPendingPreKeyClonePhysCost sd.pendingPreKey; let sa1 := sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  let pa2 := pa1 - optPendingKyberClonePhysCost sd.pendingKyberPreKey; let sa2 := sa1 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey
  let InvMid : SepProp :=
    ptsToU64 (spF + 0x40#64) .full scW0 ∗ ptsToU64 (spF + 0x48#64) .full o3 ∗ ptsToUninit (spF + 0x50#64) 4 ∗
    ptsToU32 (spF + 0x54#64) .full sd.previousCounter ∗ ptsToU64 (spF + 0x60#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
    ptsToU64 (spF + 0x80#64) .full o2 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
    ptsToU64 (spF + 0xa8#64) .full (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ ptsToU64 (spF + 0xb0#64) .full o1 ∗
    Words96At (spF + 0xb60#64) scTail96 ∗ ptsToUninit (spF + 0xcc0#64) 344 ∗
    ClonedVecParts m.Block o1 sd.localIdentityPublic ∗ ClonedVecParts m.Block o2 sd.remoteIdentityPublic ∗ ClonedVecParts m.Block o3 sd.rootKey ∗
    ((ptsToU64 (spF + 0xd50#64) .full scW0 ∗ Words96At (spF + 0xd58#64) scTail96) -∗ OptProtoChainOwn m.Block (spF + 0xd50#64) .full sd.senderChain) ∗
    ((ptsToU64 (spF + 0xd08#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗ ptsToU64 (spF + 0xd10#64) .full rcOut ∗
      ptsToU64 (spF + 0xd18#64) .full (BitVec.ofNat 64 sd.receiverChains.length)) -∗ VecProtoChainOwn m.Block (spF + 0xd08#64) .full sd.receiverChains) ∗
    RustVecU8Own m.Block (spF + 0x1b8#64) .full sd.aliceBaseKey ∗ RustVecU8Own m.Block (spF + 0x1d0#64) .full sd.pqRatchetState ∗ Frame
  have hkyb_step : ∀ (r1 : MachineRegs) (ppkWCap ppkWBuf ppkWTs : BitVec 64) (ppkWOpt0 ppkWOpt1 ppkWSpk : BitVec 32),
      r1.sp = spF → r1.x19 = ppkWTs → r1.x21 = ppkWCap → r1.x23.truncate 32 = ppkWOpt1 →
      r1.x24 = sd.sessionVersion.zeroExtend 64 → r1.x26 = BitVec.ofNat 64 sd.receiverChains.length → r1.x28 = rcOut → SimdV10To15Eq rb0 r1 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 8 ∗
          ptsToU64 (spF + 0x10#64) .full (word64OfBytesLE bs10 0) ∗ ptsToUninit (spF + 0x18#64) 4 ∗
          ptsToU32 (spF + 0x1c#64) .full (word32OfBytesLE bs1c 0) ∗ ptsToU64 (spF + 0x20#64) .full ppkWBuf ∗
          ptsTo (spF + 0x28#64) .full (leBytes32 ppkWSpk ++ leBytes32 ppkWOpt0) ∗ ptsToUninit (spF + 0x30#64) 8 ∗
          ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
          ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
          OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa1 sa1 ∗ InvMid) post := by
    intro r1 ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk s_sp s_19 s_21 s_23 s_24 s_26 s_28 hs1; dsimp only [InvMid]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dec_clone_stage2_kyb m hpool hpl hctx hrt rb0 r1 spF (word64OfBytesLE bs10 0) ppkWCap ppkWTs rcOut
        (word32OfBytesLE bs1c 0) ppkWOpt1 rem pa1 sa1 sd _ post hsp_al hstk hkyb_bnd ha_max
        (by dsimp only [pa1]; omega) (by dsimp only [sa1]; omega) s_sp s_19 s_21 s_23 s_24 s_26 s_28 hs1
        fun r2 kybWCap kybWBuf kybWId p_sp p_19 p_21 p_22 p_23 p_24 p_25 p_26 p_28 pd8 hs2 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dec_clone_stage2_vecs m hpool hpl hctx hrt rb0 r2 spF kybWCap rem pa2 sa2 sd _ post hsp_al hstk ha_max hpq_max
        (by dsimp only [pa2, pa1]; omega) (by dsimp only [sa2, sa1]; omega)
        p_sp p_22 p_24 p_25 pd8 hs2 fun r3 oAlice oPq q_sp q_19 q_20 q_21 q_22 q_23 q_24 q_25 q_26 q_27 q_28 qd8 hs3 => ?_)
    have hp_end : pa2 - vecU8ClonePhysCost sd.aliceBaseKey - vecU8ClonePhysCost sd.pqRatchetState = pa - stage2Phys sd := by dsimp only [pa2, pa1, stage2Phys]; omega
    have hs_end : sa2 - vecU8CloneSlotsCost sd.aliceBaseKey - vecU8CloneSlotsCost sd.pqRatchetState = sa - stage2Slots sd := by dsimp only [sa2, sa1, stage2Slots]; omega
    rw [← ptsToU32_regIds_eq (spF + 0x2a8#64) sd, hp_end, hs_end]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (dec_clone_stage2_assemble m hpl hctx rb0 r3 spF o1 o2 o3 oAlice oPq scW0 rcOut ppkWCap ppkWBuf ppkWTs kybWCap kybWBuf
        ppkWOpt0 ppkWOpt1 ppkWSpk kybWId msgVer32 scTail96 sd _ post hsp_al hcc0_bnd hsc96
        q_sp (q_19.trans p_19) q_20 (q_21.trans p_21) q_22 (q_23.trans p_23) q_24 q_25 (q_26.trans p_26) q_27 (q_28.trans p_28) qd8 hs3
        fun rbOut o_sp o_x9 hsO => Reaches.mono_pre (by sep_cancel) (hk rbOut o_sp o_x9 hsO))
  have hr4 : rb4 = { rb4 with sp := spF, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x26 := BitVec.ofNat 64 sd.receiverChains.length, x28 := rcOut } := by
    cases rb4; dsimp only at hsp hx24 hx25 hx26 hx28 ⊢; rw [hsp, hx24, hx25, hx26, hx28]
  have hppk_body : ∀ r0 : MachineRegs, r0.sp = spF → r0.x24 = sd.sessionVersion.zeroExtend 64 →
      r0.x25 = BitVec.ofNat 64 sd.localIdentityPublic.length → r0.x26 = BitVec.ofNat 64 sd.receiverChains.length →
      r0.x28 = rcOut → SimdV10To15Eq rb0 r0 →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + match sd.pendingPreKey with | none => 0x554#64 | some _ => 0x414#64)
        (ctx ∗ regsOwn r0 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 8 ∗
          ptsToU64 (spF + 0x10#64) .full (word64OfBytesLE bs10 0) ∗ ptsToUninit (spF + 0x18#64) 4 ∗
          ptsToU32 (spF + 0x1c#64) .full (word32OfBytesLE bs1c 0) ∗ ptsToU64 (spF + 0x20#64) .full (word64OfBytesLE bs20 0) ∗
          ptsTo (spF + 0x28#64) .full (leBytes32 (word32OfBytesLE bs28a 0) ++ leBytes32 (word32OfBytesLE bs28b 0)) ∗
          ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
          OptPendingPreKeyOwn m.Block (spF + 0x250#64) .full sd.pendingPreKey ∗
          OptPendingKyberOwn m.Block (spF + 0x280#64) .full sd.pendingKyberPreKey ∗
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa sa ∗ InvMid) post := by
    intro r0 e_sp e_24 e_25 e_26 e_28 hs0; dsimp only [InvMid] at hkyb_step ⊢
    have hr0 : r0 = { r0 with sp := spF, x24 := sd.sessionVersion.zeroExtend 64, x25 := BitVec.ofNat 64 sd.localIdentityPublic.length, x26 := BitVec.ofNat 64 sd.receiverChains.length, x28 := rcOut } := by
      cases r0; dsimp only at e_sp e_24 e_25 e_26 e_28 ⊢; rw [e_sp, e_24, e_25, e_26, e_28]
    sep_rw [optKyber_peek m.Block (spF + 0x280#64) sd.pendingKyberPreKey]; sym_open_inv as ⟨kw0, hkw0⟩
    cases hppk_eq : sd.pendingPreKey with
    | none =>
      rw [hppk_eq] at hkyb_step
      have hp1 : pa = pa1 := by simp [pa1, hppk_eq, optPendingPreKeyClonePhysCost]
      have hs1_eq : sa = sa1 := by simp [sa1, hppk_eq, optPendingPreKeyCloneSlotsCost]
      have hc_ppk : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord (word64OfBytesLE bs20 0) r0.x19 (word32OfBytesLE bs28b 0) (r0.x23.truncate 32) (word32OfBytesLE bs28a 0) none := by
        dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
      refine reaches_with_decSub decWin0200Atom 0x0200 0x354 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
      have _ := hsub; rw [hr0]; sym_steps 4; sym_branch hbr_k
      · exit_dec_sub pl ctx 0x468#64; sym_bind_regs r1
        rw [show (0x468#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by
          cases hkyb : sd.pendingKyberPreKey with
          | none => exfalso; simp [hkw0.mpr hkyb] at hbr_k
          | some _ => rfl]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
          (hkyb_step r1 vecNoneNicheWord (word64OfBytesLE bs20 0) r0.x19 (word32OfBytesLE bs28b 0) (r0.x23.truncate 32) (word32OfBytesLE bs28a 0) rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs0))
      · exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
        rw [show (0x568#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by rw [hkw0.mp (bne_eq_false_iff_eq.mp hbr_k)]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
          (hkyb_step r1 vecNoneNicheWord (word64OfBytesLE bs20 0) r0.x19 (word32OfBytesLE bs28b 0) (r0.x23.truncate 32) (word32OfBytesLE bs28a 0) rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs0))
    | some ppk =>
      rw [hppk_eq] at hppk_bnd hkyb_step
      sep_rw [optPpk_some_unpack m.Block (spF + 0x250#64) ppk]; sym_open_inv as ⟨padOpt, padEnd, h250_48, hpadEnd, hpadOpt⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      let wOpt0 := ppkIdTag ppk.preKeyId; let wOpt1 := ppkIdVal ppk.preKeyId padOpt
      have hx23_tr : (BitVec.zeroExtend 64 wOpt1).truncate 32 = wOpt1 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      by_cases hp0 : ppk.baseKey.length = 0
      · have hnil := List.eq_nil_of_length_eq_zero hp0
        sep_rw [peek_rustVecU8_len m.Block (spF + 0x250#64) ppk.baseKey]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_with_decSub decWin0200Atom 0x0200 0x214 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
        have _ := hsub; rw [hr0]; sym_steps 5; sym_branch hbr_p0; swap
        · exfalso; simp [hp0] at hbr_p0
        · exit_dec_sub pl ctx 0x1930#64
          refine reaches_with_decSub decWin1930Atom 0x1930 0x000 hpl hctx decWin1930Atom_ok rfl fun hsub2 _ => ?_
          have _ := hsub2; sym_steps 6
          have hp1 : pa = pa1 := by simp [pa1, hppk_eq, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hp0]
          have hs1_eq : sa = sa1 := by simp [sa1, hppk_eq, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hp0]
          have hc_ppk : emp ⊢ ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId (some ppk) := by
            dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt)
            rw [pure_eq_emp ⟨hpadOpt, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]; exact hnil ▸ clonedVecParts_empty m.Block
          sym_branch hbr_k
          · exit_dec_sub pl ctx 0x468#64; sym_bind_regs r1
            rw [show (0x468#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by
          cases hkyb : sd.pendingKyberPreKey with
          | none => exfalso; simp [hkw0.mpr hkyb] at hbr_k
          | some _ => rfl]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length)) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
            sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]
            exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hs0))
          · sym_steps 1; exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
            rw [show (0x568#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by rw [hkw0.mp (bne_eq_false_iff_eq.mp hbr_k)]]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length)) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
            sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]
            exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hs0))
      · sep_rw [unpack_rustVecU8_full m.Block (spF + 0x250#64) ppk.baseKey hp0]
        sym_open_inv as ⟨bPpk, hbnd_p⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_with_decSub decWin0200Atom 0x0200 0x214 hpl hctx decWin0200Atom_ok rfl fun hsub hven => ?_
        have _ := hsub; have _ := hven decWin0200Atom.id 0x230; have _ := hven decWin0200Atom.id 0x23c; have _ := hven decWin0200Atom.id 0x250; have _ := hsp_al; have _ := hstk
        rw [hr0]; sym_steps 5; sym_branch hbr_p0
        · exfalso; exact hp0 ((ofNat64_eq_zero_iff (n := ppk.baseKey.length) (by omega)).mp hbr_p0)
        · sym_steps 1; sym_call (liftDecSymOk decWin0200Atom 0x0200 hshim0)
          have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step hs0 hcsA; sym_steps 2
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hppk_bnd
            (by rw [hppk_eq] at hpa; dsimp only [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost] at hpa; simp only [hp0, ↓reduceIte] at hpa; omega)
            (by rw [hppk_eq] at hsa; dsimp only [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa; simp only [hp0, ↓reduceIte] at hsa; omega)
          sym_call (liftDecSymOk decWin0200Atom 0x0200 (hpool.alloc_std_ok pa sa))
          have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
          · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
          · let oPpk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length) (by sep_frame; exact Entails.rfl) fun hoPNe _ hoPBnd => ?_
            sym_steps 3; obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_bnd hoPBnd hbnd_p
            sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_rd .full ppk.baseKey hpl hctx))
            have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC; sym_steps 4
            have hp1 : pa - mallocPhysCost ppk.baseKey.length = pa1 := by simp [pa1, hppk_eq, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hp0]
            have hs1_eq : sa - mallocSlotsCost ppk.baseKey.length = sa1 := by simp [sa1, hppk_eq, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hp0]
            have hc_ppk : (ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length) ⊢
                ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId (some ppk) := by
              dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt)
              rw [pure_eq_emp ⟨hpadOpt, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty (block := m.Block) (outBuf := oPpk) hp0 (by omega) hoPNe hoPBnd
            sym_branch hbr_k
            · exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
              rw [show (0x568#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by rw [hkw0.mp (beq_iff_eq.mp hbr_k)]]
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 600#64) .full bPpk ∗ ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsTo bPpk .full ppk.baseKey) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
              sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]; sep_rw [hc_ppk]
              exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
                (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hsC))
            · exit_dec_sub pl ctx 0x468#64; sym_bind_regs r1
              rw [show (0x468#64 : BitVec 64) = match sd.pendingKyberPreKey with | none => 0x568#64 | some _ => 0x468#64 by
          cases hkyb : sd.pendingKyberPreKey with
          | none => exfalso; simp [hkw0.mpr hkyb] at hbr_k
          | some _ => rfl]
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 600#64) .full bPpk ∗ ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsTo bPpk .full ppk.baseKey) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
              sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]; sep_rw [hc_ppk]
              exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
                (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hsC))
  sep_rw [optPpk_peek m.Block (spF + 0x250#64) sd.pendingPreKey]; sym_open_inv as ⟨pw0, hpw0⟩; dsimp only [InvMid] at hppk_body
  by_cases hrc0 : sd.receiverChains.length = 0
  · rw [ite_true_of hrc0]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x348 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr4]; sym_steps 2; sym_branch hbr_p
    · exit_dec_sub pl ctx 0x414#64; sym_bind_regs r0
      rw [show (0x414#64 : BitVec 64) = match sd.pendingPreKey with | none => 0x554#64 | some _ => 0x414#64 by
        cases hppk : sd.pendingPreKey with
        | none => exfalso; simp [hpw0.mpr hppk] at hbr_p
        | some _ => rfl]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x554#64; sym_bind_regs r0
      rw [show (0x554#64 : BitVec 64) = match sd.pendingPreKey with | none => 0x554#64 | some _ => 0x414#64 by rw [hpw0.mp (bne_eq_false_iff_eq.mp hbr_p)]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  · rw [ite_false_of hrc0]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x208 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr4]; sym_steps 2; sym_branch hbr_p
    · exit_dec_sub pl ctx 0x554#64; sym_bind_regs r0
      rw [show (0x554#64 : BitVec 64) = match sd.pendingPreKey with | none => 0x554#64 | some _ => 0x414#64 by rw [hpw0.mp (beq_iff_eq.mp hbr_p)]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x414#64; sym_bind_regs r0
      rw [show (0x414#64 : BitVec 64) = match sd.pendingPreKey with | none => 0x554#64 | some _ => 0x414#64 by
        cases hppk : sd.pendingPreKey with
        | none => exfalso; simp [hpw0.mpr hppk] at hbr_p
        | some _ => rfl]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))

end Stage2
end Private

/-! ## 3. Full Slab-Amortized Inline `SessionStructure::clone` (`+0x0200..+0x0690 / +0x07e0`) -/

attribute [local irreducible] RustVecU8Own OptPendingPreKeyOwn OptPendingKyberOwn ClonedOptPpkParts ClonedOptKyberParts

set_option maxHeartbeats 400000 in
theorem dec_inline_session_clone
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (msgVer32 : BitVec 32) (rem pa sa : Nat) (sd : ProtoSessionData)
    (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 3856 ≤ 2 ^ 64) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hcl_bnd : SessionStructureCloneBounded sd) (hpa : SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd ≤ pa)
    (hsa : SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd ≤ sa)
    (hsp : rb.sp = spF) (hx23 : rb.x23 = spF + 0x610#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rbOut : MachineRegs, rbOut.sp = spF → rbOut.x9 = msgVer32.zeroExtend 64 → SimdV10To15Eq rb0 rbOut →
      let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + if sessVer == msgVer32 then 0x690#64 else 0x7e0#64)
        (ctx ∗ regsOwn rbOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
          ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
          ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
          SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd ∗ SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗
          m.Heap (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd)
            (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x50 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗ ptsToU32 (spF + 0xa4#64) .full msgVer32 ∗
        ptsToUninit (spF + 0xa8#64) 16 ∗ ptsToUninit (spF + 0x610#64) 104 ∗ ptsToUninit (spF + 0xb60#64) 96 ∗
        ptsToUninit (spF + 0xcc0#64) 344 ∗ SessionStructureOwn m.Block (spF + 0x158#64) .full sd ∗ m.Heap pa sa ∗ Frame) post := by
  rcases hpool with ⟨PoolHeap, hpImpl⟩
  let pa0 := pa - SMALL_POOL_ENTRY_PHYS; let sa0 := sa - SMALL_POOL_ENTRY_SLOTS
  have henter : m.Heap pa sa ⊢ PoolHeap pa0 sa0 := by
    rw [show pa = pa0 + SMALL_POOL_ENTRY_PHYS by omega, show sa = sa0 + SMALL_POOL_ENTRY_SLOTS by omega]; exact hpImpl.enter pa0 sa0
  sep_rw [henter]
  have h08_sp := uninit_seg (spF + 0x08#64) [0x38, 8, 8, 4, 4] (N := 0x50)
  rw [h08_sp]; dsimp only [UninitSegments, SessionStructureOwn]; sym_open_inv as ⟨h158_344⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hp_tot : stage1aPhys sd + stage1bPhys sd + stage2Phys sd = amortizedSessionClonePhysCost sd := by dsimp only [stage1aPhys, stage1bPhys, stage2Phys, amortizedSessionClonePhysCost]; omega
  have hs_tot : stage1aSlots sd + stage1bSlots sd + stage2Slots sd = amortizedSessionCloneSlotsCost sd := by dsimp only [stage1aSlots, stage1bSlots, stage2Slots, amortizedSessionCloneSlotsCost]; omega
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_clone_stage1a m hpImpl hpl hctx hrt rb0 rb spF rem pa0 sa0 sd _ post hsp_al hstk hcl_bnd
      (by omega) (by omega) hsp hx23 hsimd fun rb3 o1 o2 o3 p_sp p_23 p_24 p_25 p_20 p_21 p_22 p_26 hs3 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_clone_stage1b m hpImpl hpl hctx hrt rb0 rb3 spF o1 o2 rem (pa0 - stage1aPhys sd) (sa0 - stage1aSlots sd) sd _ post
      hsp_al hstk (by bv_omega) (by bv_omega) (by bv_omega) hcl_bnd (by omega) (by omega)
      p_sp p_23 p_24 p_25 p_20 p_21 p_22 p_26 hs3 fun rb4 scW0 rcOut scTail96 hsc96 q_sp q_24 q_25 q_26 q_28 hs4 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_clone_stage2 m hpImpl hpl hctx hrt rb0 rb4 spF o1 o2 o3 scW0 rcOut msgVer32 scTail96 rem
      (pa0 - stage1aPhys sd - stage1bPhys sd) (sa0 - stage1aSlots sd - stage1bSlots sd) sd _ post
      hsp_al hstk (by bv_omega) hcl_bnd hsc96 (by omega) (by omega) q_sp q_24 q_25 q_26 q_28 hs4 fun rbOut o_sp o_x9 hsO => ?_)
  have hp_fin : pa0 - stage1aPhys sd - stage1bPhys sd - stage2Phys sd = pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd := by omega
  have hs_fin : sa0 - stage1aSlots sd - stage1bSlots sd - stage2Slots sd = sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd := by omega
  rw [hp_fin, hs_fin]; dsimp only
  sep_rw [hpImpl.exit (pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd) (sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd)]
  have hpack_src : (RustVecU8Own m.Block (spF + 344#64) .full sd.localIdentityPublic ∗
      RustVecU8Own m.Block (spF + 368#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own m.Block (spF + 392#64) .full sd.rootKey ∗
      VecProtoChainOwn m.Block (spF + 416#64) .full sd.receiverChains ∗ RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey ∗
      RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (spF + 488#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (spF + 672#64) .full sd.sessionVersion ∗ ptsToU32 (spF + 676#64) .full sd.previousCounter ∗
      ptsToU32 (spF + 680#64) .full sd.remoteRegistrationId ∗ ptsToU32 (spF + 684#64) .full sd.localRegistrationId) ⊢
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd := by
    dsimp only [SessionStructureOwn]; rw [pure_eq_emp h158_344, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hpack_src]; exact Reaches.mono_pre (by sep_cancel) (hk rbOut o_sp o_x9 hsO)

end LibsignalBinary.Proofs.Cli.RatchetDecrypt2
