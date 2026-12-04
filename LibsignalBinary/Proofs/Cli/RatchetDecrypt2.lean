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
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2

/-!
# `libsignal_cli_ratchet::decrypt_signal` Inline `SessionStructure::clone` (`Cli.RatchetDecrypt2`)

Proves Stage 2 vector/option cloning (`+0x0408 / +0x0548..+0x058c`) and the complete
slab-amortized inline `SessionStructure::clone` + `session_version` gate
(`+0x0200..+0x0690 / +0x07e0`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_emp sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_right pure_sepConj_elim_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  sepImp_intro regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  OptProtoChainOwn VecProtoChainOwn ProtoPendingPreKeyData ProtoPendingKyberData
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom
  vecU8ClonePhysCost vecU8CloneSlotsCost optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost amortizedSessionClonePhysCost
  amortizedSessionCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp reaches_contradict_false
  ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure
  ClonedVecParts max_malloc_req_lt_pow63 clonedVecParts_empty clonedVecParts_nonempty
  alloc_u8_pure memcpy_u8_pure memcpy_in_hrm ite_true_of ite_false_of)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (SimdV10To15Eq simdV10To15Eq_upd simdV10To15Eq_step
  sepImp_mp_swap leBytes32_word32_exact zext128_trunc64
  liftDecSymOk reaches_with_decSub reaches_exit_decSub
  RatchetSmallPoolFor RatchetSmallPool decWin0200Atom decWin0200Atom_ok decWin1930Atom decWin1930Atom_ok
  Words96At peek_rustVecU8_len unpack_rustVecU8_nonempty unpack_rustVecU8_full
  ppkIdTag ppkIdVal ppkIdField_pack stage1aPhys stage1aSlots dec_clone_stage1a)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2b (stage1bPhys stage1bSlots stage2Phys stage2Slots
  dec_clone_stage1b ptsToU32_pair_eq regIdsWord ptsToU32_regIds_eq
  ClonedOptPpkParts ClonedOptKyberParts uninit_split dec_clone_stage2_assemble)

/-! ## 1. Stage 2 Vector & Option Cloning (`+0x0408 / +0x0548..+0x058c`) -/

attribute [local irreducible] VecProtoChainOwn OptProtoChainOwn ClonedVecParts

section
attribute [local irreducible] RustVecU8Own

set_option maxHeartbeats 400000 in
theorem dec_clone_stage2_vecs {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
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
        sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_hrm .full sd.pqRatchetState hpl hctx))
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
      have hpq_nz : sd.pqRatchetState.length ≠ 0 := by intro hz; simp [hz] at hbr_pq
      rw [show (0x4e0#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [hpq_nz]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
      exact Reaches.mono_pre (by rw [hp1, hs1, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc]; dsimp only [ptsToU64]; sep_cancel)
        (hpq_step r1 1#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8 (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x588#64; sym_bind_regs r1
      have hpq_z := (ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_pq))
      rw [show (0x588#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [hpq_z]]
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
      sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_hrm .full sd.aliceBaseKey hpl hctx))
      have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
      sym_steps 2; sym_bind_regs rM
      have hd8_c : rM.simd.v8.truncate 64 = regIdsWord sd := by dsimp only [rM]; rw [hcsC.d8_eq]; dsimp only; rw [hcsB.d8_eq]; dsimp only; rw [hcsA.d8_eq]; exact hd8
      have hp1 : pa - mallocPhysCost sd.aliceBaseKey.length = pa1 := by simp [pa1, vecU8ClonePhysCost, ha0]
      have hs1 : sa - mallocSlotsCost sd.aliceBaseKey.length = sa1 := by simp [sa1, vecU8CloneSlotsCost, ha0]
      have hc := clonedVecParts_nonempty (block := m.Block) (outBuf := oAlice) ha0 (by omega) hoANe hoABnd
      sym_branch hbr_pq
      · exit_dec_sub pl ctx 0x588#64; sym_bind_regs r1
        have hpq_z := (ofNat64_eq_zero_iff (n := sd.pqRatchetState.length) (by omega)).mp hbr_pq
        rw [show (0x588#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [hpq_z]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
        sep_rw [hc]
        exact Reaches.mono_pre (by rw [hp1, hs1]; dsimp only [ptsToU64]; sep_cancel)
          (hpq_step r1 oAlice rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_c (simdV10To15Eq_upd hsC))
      · exit_dec_sub pl ctx 0x4e0#64; sym_bind_regs r1
        have hpq_nz : sd.pqRatchetState.length ≠ 0 := by intro hz; simp [hz] at hbr_pq
        rw [show (0x4e0#64 : BitVec 64) = if sd.pqRatchetState.length = 0 then 0x588#64 else 0x4e0#64 by simp [hpq_nz]]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 480#64) .full (BitVec.ofNat 64 sd.pqRatchetState.length)) (RustVecU8Own m.Block (spF + 464#64) .full sd.pqRatchetState)]
        sep_rw [sepImp_mp_swap (ptsToU64 (spF + 448#64) .full bAlice ∗ ptsTo bAlice .full sd.aliceBaseKey) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
        sep_rw [hc]
        exact Reaches.mono_pre (by rw [hp1, hs1]; dsimp only [ptsToU64]; sep_cancel)
          (hpq_step r1 oAlice rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hd8_c (simdV10To15Eq_upd hsC))

end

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
    have hne : ((BitVec.ofNat 64 c + 1#64 = 0#64) ↔ some pk = none) := by
      have hc := hv.2.2.1; refine ⟨fun hz => ?_, fun h => by cases h⟩
      have htn : (BitVec.ofNat 64 c + 1#64).toNat = c + 1 := by
        rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h0 := congrArg BitVec.toNat hz; rw [htn] at h0; simp at h0
    rw [pure_eq_emp hne, emp_sepConj]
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
    have hne : ((BitVec.ofNat 64 c + 1#64 = 0#64) ↔ some ppk = none) := by
      have hc := hv.2.2.1; refine ⟨fun hz => ?_, fun h => by cases h⟩
      have htn : (BitVec.ofNat 64 c + 1#64).toNat = c + 1 := by
        rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h0 := congrArg BitVec.toNat hz; rw [htn] at h0; simp at h0
    rw [pure_eq_emp hne, emp_sepConj]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p1); rw [pure_eq_emp hp, emp_sepConj]
    rw [sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ c); rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ b); rw [sepConj_assoc, pure_eq_emp hv, emp_sepConj]; sep_perm

section
attribute [local irreducible] RustVecU8Own

private theorem optPpk_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block ptr .full (some ppk) ⊢
      ∃ₛ padOpt padEnd : List (BitVec 8),
        ⌜ptr.toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧ padOpt.length = 4⌝ ∗
        RustVecU8Own block ptr .full ppk.baseKey ∗ ptsToU32 (ptr + 24#64) .full (ppkIdTag ppk.preKeyId) ∗
        ptsToU32 (ptr + 28#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
        ptsToU64 (ptr + 32#64) .full ppk.timestamp ∗ ptsToU32 (ptr + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (ptr + 44#64) .full padEnd := by
  dsimp only [OptPendingPreKeyOwn]; refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hp48, hpEnd⟩ => ?_
  cases ppk.preKeyId with
  | none =>
    rw [← sepConj_assoc, sepConj_comm (RustVecU8Own _ _ _ _), sepConj_assoc, sepExists_sepConj_left]
    refine sepExists_elim fun padOpt => ?_; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hpOpt => Entails.trans ?_ (sepExists_intro _ padOpt)
    refine Entails.trans ?_ (sepExists_intro _ padEnd); rw [pure_eq_emp ⟨hp48, hpEnd, hpOpt⟩, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal, ptsToU32]; rw [leBytes32_word32_exact hpOpt]; sep_perm
  | some id =>
    refine Entails.trans ?_ (sepExists_intro _ [0#8, 0#8, 0#8, 0#8]); refine Entails.trans ?_ (sepExists_intro _ padEnd)
    rw [pure_eq_emp ⟨hp48, hpEnd, (rfl : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4)⟩, emp_sepConj]
    dsimp only [ppkIdTag, ppkIdVal]; sep_perm

private theorem optPpk_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (ppk : ProtoPendingPreKeyData)
    {padOpt padEnd : List (BitVec 8)} (hp48 : (spF + 0x250#64).toNat + 48 ≤ 2 ^ 64) (hpEnd : padEnd.length = 4)
    (hpOpt : padOpt.length = 4) :
    (RustVecU8Own block (spF + 592#64) .full ppk.baseKey ∗
      ptsToU32 (spF + 616#64) .full (ppkIdTag ppk.preKeyId) ∗
      ptsToU32 (spF + 620#64) .full (ppkIdVal ppk.preKeyId padOpt) ∗
      ptsToU64 (spF + 624#64) .full ppk.timestamp ∗ ptsToU32 (spF + 632#64) .full ppk.signedPreKeyId ∗ ptsTo (spF + 636#64) .full padEnd) ⊢
    OptPendingPreKeyOwn block (spF + 592#64) .full (some ppk) := by
  dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ padEnd)
  rw [pure_eq_emp ⟨hp48, hpEnd⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hid := ppkIdField_pack (spF + 616#64) ppk.preKeyId padOpt hpOpt
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid; sep_rw [hid]
  cases ppk.preKeyId <;> dsimp only <;> sep_perm

private theorem optKyber_some_unpack (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pk : ProtoPendingKyberData) :
    OptPendingKyberOwn block ptr .full (some pk) ⊢
      ∃ₛ padKyb : List (BitVec 8), ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ padKyb.length = 4⌝ ∗
        RustVecU8Own block ptr .full pk.ciphertext ∗
        ptsToU32 (ptr + 24#64) .full pk.preKeyId ∗ ptsTo (ptr + 28#64) .full padKyb := by
  dsimp only [OptPendingKyberOwn]
  refine sepExists_elim fun padKyb => Entails.trans ?_ (sepExists_intro _ padKyb)
  refine pure_sepConj_elim_left fun h => ?_; rw [pure_eq_emp h, emp_sepConj]; sep_perm

private theorem optKyber_some_pack (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64) (pk : ProtoPendingKyberData)
    {padKyb : List (BitVec 8)} (hp32 : (spF + 0x280#64).toNat + 32 ≤ 2 ^ 64) (hpKyb : padKyb.length = 4) :
    (RustVecU8Own block (spF + 640#64) .full pk.ciphertext ∗
      ptsToU32 (spF + 664#64) .full pk.preKeyId ∗ ptsTo (spF + 668#64) .full padKyb) ⊢
    OptPendingKyberOwn block (spF + 640#64) .full (some pk) := by
  dsimp only [OptPendingKyberOwn]; refine Entails.trans ?_ (sepExists_intro _ padKyb)
  rw [pure_eq_emp ⟨hp32, hpKyb⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

attribute [local irreducible] OptPendingPreKeyOwn OptPendingKyberOwn

set_option maxHeartbeats 400000 in
private theorem dec_clone_stage2_kyb {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (rb0 r1 : MachineRegs) (spF w10 ppkWCap ppkWTs rcOut : BitVec 64) (w1c ppkWOpt1 : BitVec 32)
    (rem pa1 sa1 : Nat) (sd : ProtoSessionData) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hstk : 208 + m.mallocStackNeed ≤ rem)
    (hkyb_bnd : match sd.pendingKyberPreKey with | none => True | some pk => pk.ciphertext.length ≤ MAX_MALLOC_REQ)
    (ha_max : sd.aliceBaseKey.length ≤ MAX_MALLOC_REQ)
    (hpa1 : optPendingKyberClonePhysCost sd.pendingKyberPreKey ≤ pa1)
    (hsa1 : optPendingKyberCloneSlotsCost sd.pendingKyberPreKey ≤ sa1)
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
      have ha_nz : sd.aliceBaseKey.length ≠ 0 := by intro hz; simp [hz] at hbr_a
      rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_nz]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
      refine Reaches.mono_pre ?_ (hvecs_cont r2 vecNoneNicheWord w10 w1c rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
      rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel
    · exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
      have ha_z := (ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_a))
      rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_z]]
      sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
      refine Reaches.mono_pre ?_ (hvecs_cont r2 vecNoneNicheWord w10 w1c rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
      rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel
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
          have ha_nz : sd.aliceBaseKey.length ≠ 0 := by intro hz; simp [hz] at hbr_a
          rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_nz]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length)) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
          sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]
          refine Reaches.mono_pre ?_ (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
          rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel
        · sym_steps 1; exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
          have ha_z := (ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp (beq_iff_eq.mpr (bne_eq_false_iff_eq.mp hbr_a))
          rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_z]]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
          sep_rw [sepImp_mp_swap (ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length)) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
          sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]
          refine Reaches.mono_pre ?_ (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) 1#64 pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hs1))
          rw [← emp_sepConj (PoolHeap pa1 sa1), hp2, hs2_eq]; sep_rw [hc_kyb]; dsimp only [ptsToU64, ptsToU32]; sep_cancel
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
          sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_hrm .full pk.ciphertext hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC; sym_steps 2
          have hp2 : pa1 - mallocPhysCost pk.ciphertext.length = pa1 - optPendingKyberClonePhysCost (some pk) := by simp [optPendingKyberClonePhysCost, vecU8ClonePhysCost, hk0]
          have hs2_eq : sa1 - mallocSlotsCost pk.ciphertext.length = sa1 - optPendingKyberCloneSlotsCost (some pk) := by simp [optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hk0]
          have hc_kyb : (ptsTo oKyb .full pk.ciphertext ∗ m.Block oKyb pk.ciphertext.length) ⊢
              ClonedOptKyberParts m.Block (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId (some pk) := by
            dsimp only [ClonedOptKyberParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
            exact clonedVecParts_nonempty (block := m.Block) (outBuf := oKyb) hk0 (by omega) hoKNe hoKBnd
          sym_branch hbr_a
          · exit_dec_sub pl ctx 0x578#64; sym_bind_regs r2
            have ha_z := (ofNat64_eq_zero_iff (n := sd.aliceBaseKey.length) (by omega)).mp hbr_a
            rw [show (0x578#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_z]]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗ ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length) ∗ ptsTo bKyb .full pk.ciphertext) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
            sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]; sep_rw [hc_kyb]
            exact Reaches.mono_pre (by rw [hp2, hs2_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hsC))
          · exit_dec_sub pl ctx 0x4ac#64; sym_bind_regs r2
            have ha_nz : sd.aliceBaseKey.length ≠ 0 := by intro hz; simp [hz] at hbr_a
            rw [show (0x4ac#64 : BitVec 64) = if sd.aliceBaseKey.length = 0 then 0x578#64 else 0x4ac#64 by simp [ha_nz]]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 456#64) .full (BitVec.ofNat 64 sd.aliceBaseKey.length)) (RustVecU8Own m.Block (spF + 440#64) .full sd.aliceBaseKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 648#64) .full bKyb ∗ ptsToU64 (spF + 656#64) .full (BitVec.ofNat 64 pk.ciphertext.length) ∗ ptsTo bKyb .full pk.ciphertext) (RustVecU8Own m.Block (spF + 640#64) .full pk.ciphertext)]
            sep_rw [optKyber_some_pack m.Block spF pk h280_32 hpadKyb]; sep_rw [hc_kyb]
            exact Reaches.mono_pre (by rw [hp2, hs2_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hvecs_cont r2 (BitVec.ofNat 64 pk.ciphertext.length) oKyb pk.preKeyId rfl rfl rfl rfl s_23 rfl rfl rfl rfl (zext128_trunc64 _) (simdV10To15Eq_upd hsC))

set_option maxHeartbeats 400000 in
theorem dec_clone_stage2 {PoolHeap : Nat → Nat → SepProp}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPoolFor PoolHeap onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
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
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x38 =
      (ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗ ptsToUninit (spF + 0x18#64) 4 ∗
        ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ ptsToUninit (spF + 0x28#64) 4 ∗
        ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 8) := by
    rw [uninit_split _ 8 48, uninit_split _ 8 40, uninit_split _ 4 36, uninit_split _ 4 32,
        uninit_split _ 8 24, uninit_split _ 4 20, uninit_split _ 4 16, uninit_split _ 8 8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h08_sp]
  refine reaches_materialize_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun bs10 hbs10 =>
    reaches_materialize_uninit (spF + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) fun bs1c hbs1c =>
    reaches_materialize_uninit (spF + 0x20#64) 8 (by sep_frame; exact Entails.rfl) fun bs20 hbs20 =>
    reaches_materialize_uninit (spF + 0x28#64) 4 (by sep_frame; exact Entails.rfl) fun bs28a hbs28a =>
    reaches_materialize_uninit (spF + 0x2c#64) 4 (by sep_frame; exact Entails.rfl) fun bs28b hbs28b => ?_
  have hm10 : ptsTo (spF + 0x10#64) .full bs10 = ptsToU64 (spF + 0x10#64) .full (word64OfBytesLE bs10 0) := by
    rw [split_ptsTo_word64 (spF + 0x10#64) (n := 0) hbs10, show bs10.drop 8 = [] by simp [hbs10], Carbon.ptsTo_nil, sepConj_emp]
  have hm1c : ptsTo (spF + 0x1c#64) .full bs1c = ptsToU32 (spF + 0x1c#64) .full (word32OfBytesLE bs1c 0) := by dsimp only [ptsToU32]; rw [leBytes32_word32_exact hbs1c]
  have hm20 : ptsTo (spF + 0x20#64) .full bs20 = ptsToU64 (spF + 0x20#64) .full (word64OfBytesLE bs20 0) := by
    rw [split_ptsTo_word64 (spF + 0x20#64) (n := 0) hbs20, show bs20.drop 8 = [] by simp [hbs20], Carbon.ptsTo_nil, sepConj_emp]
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
          ptsToU32 (spF + 0x2a8#64) .full sd.remoteRegistrationId ∗
          ptsToU32 (spF + 0x2ac#64) .full sd.localRegistrationId ∗ PoolHeap pa sa ∗ InvMid) post := by
    intro r0 e_sp e_24 e_25 e_26 e_28 hs0
    dsimp only [InvMid] at hkyb_step ⊢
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
        have hsome : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x468#64 := by
          cases hkyb : sd.pendingKyberPreKey; · exfalso; simp [hkw0.mpr hkyb] at hbr_k
          · rfl
        rw [← hsome]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
        exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
          (hkyb_step r1 vecNoneNicheWord (word64OfBytesLE bs20 0) r0.x19 (word32OfBytesLE bs28b 0) (r0.x23.truncate 32) (word32OfBytesLE bs28a 0) rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs0))
      · exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
        have hnone : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x568#64 := by
          rw [hkw0.mp (bne_eq_false_iff_eq.mp hbr_k)]
        rw [← hnone]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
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
            have hsome : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x468#64 := by
              cases hkyb : sd.pendingKyberPreKey; · exfalso; simp [hkw0.mpr hkyb] at hbr_k
              · rfl
            rw [← hsome]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
            sep_rw [sepImp_mp_swap (ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length)) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
            sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]
            exact Reaches.mono_pre (by rw [hp1, hs1_eq, ← emp_sepConj (PoolHeap pa1 sa1)]; sep_rw [hc_ppk]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
              (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hs0))
          · sym_steps 1; exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
            have hnone : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x568#64 := by
              rw [hkw0.mp (bne_eq_false_iff_eq.mp hbr_k)]
            rw [← hnone]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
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
            sym_call (liftDecSymOk decWin0200Atom 0x0200 (memcpy_in_hrm .full ppk.baseKey hpl hctx))
            have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
            sym_steps 4
            have hp1 : pa - mallocPhysCost ppk.baseKey.length = pa1 := by simp [pa1, hppk_eq, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hp0]
            have hs1_eq : sa - mallocSlotsCost ppk.baseKey.length = sa1 := by simp [sa1, hppk_eq, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hp0]
            have hc_ppk : (ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length) ⊢
                ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId (some ppk) := by
              dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt)
              rw [pure_eq_emp ⟨hpadOpt, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]; exact clonedVecParts_nonempty (block := m.Block) (outBuf := oPpk) hp0 (by omega) hoPNe hoPBnd
            sym_branch hbr_k
            · exit_dec_sub pl ctx 0x568#64; sym_bind_regs r1
              have hnone : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x568#64 := by rw [hkw0.mp (beq_iff_eq.mp hbr_k)]
              rw [← hnone]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
              sep_rw [sepImp_mp_swap (ptsToU64 (spF + 600#64) .full bPpk ∗ ptsToU64 (spF + 608#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsTo bPpk .full ppk.baseKey) (RustVecU8Own m.Block (spF + 592#64) .full ppk.baseKey)]
              sep_rw [optPpk_some_pack m.Block spF ppk h250_48 hpadEnd hpadOpt]; sep_rw [hc_ppk]
              exact Reaches.mono_pre (by rw [hp1, hs1_eq]; dsimp only [ptsToU64, ptsToU32]; sep_cancel)
                (hkyb_step r1 (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId rfl rfl rfl hx23_tr rfl rfl rfl (simdV10To15Eq_upd hsC))
            · exit_dec_sub pl ctx 0x468#64; sym_bind_regs r1
              have hsome : (match sd.pendingKyberPreKey with | none => (0x568#64 : BitVec 64) | some _ => 0x468#64) = 0x468#64 := by
                cases hkyb : sd.pendingKyberPreKey; · exfalso; simp [hkw0.mpr hkyb] at hbr_k
                · rfl
              rw [← hsome]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 640#64) .full kw0) (OptPendingKyberOwn m.Block (spF + 640#64) .full sd.pendingKyberPreKey)]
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
      have hs : (match sd.pendingPreKey with | none => (0x554#64 : BitVec 64) | some _ => 0x414#64) = 0x414#64 := by
        cases hppk : sd.pendingPreKey; · exfalso; simp [hpw0.mpr hppk] at hbr_p
        · rfl
      rw [← hs]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x554#64; sym_bind_regs r0
      have hn : (match sd.pendingPreKey with | none => (0x554#64 : BitVec 64) | some _ => 0x414#64) = 0x554#64 := by rw [hpw0.mp (bne_eq_false_iff_eq.mp hbr_p)]
      rw [← hn]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
  · rw [ite_false_of hrc0]
    refine reaches_with_decSub decWin0200Atom 0x0200 0x208 hpl hctx decWin0200Atom_ok rfl fun hsub _ => ?_
    have _ := hsub; rw [hr4]; sym_steps 2; sym_branch hbr_p
    · exit_dec_sub pl ctx 0x554#64; sym_bind_regs r0
      have hn : (match sd.pendingPreKey with | none => (0x554#64 : BitVec 64) | some _ => 0x414#64) = 0x554#64 := by rw [hpw0.mp (beq_iff_eq.mp hbr_p)]
      rw [← hn]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · exit_dec_sub pl ctx 0x414#64; sym_bind_regs r0
      have hs : (match sd.pendingPreKey with | none => (0x554#64 : BitVec 64) | some _ => 0x414#64) = 0x414#64 := by
        cases hppk : sd.pendingPreKey; · exfalso; simp [hpw0.mpr hppk] at hbr_p
        · rfl
      rw [← hs]; sep_rw [sepImp_mp_swap (ptsToU64 (spF + 592#64) .full pw0) (OptPendingPreKeyOwn m.Block (spF + 592#64) .full sd.pendingPreKey)]
      exact Reaches.mono_pre (by sep_cancel) (hppk_body r0 rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimd))

end

/-! ## 2. Full Slab-Amortized Inline `SessionStructure::clone` (`+0x0200..+0x0690 / +0x07e0`) -/

attribute [local irreducible] RustVecU8Own OptPendingPreKeyOwn OptPendingKyberOwn ClonedOptPpkParts ClonedOptKyberParts

set_option maxHeartbeats 400000 in
theorem dec_inline_session_clone
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : RatchetSmallPool onExit pl ctx m)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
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
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x50 = (ptsToUninit (spF + 0x08#64) 0x38 ∗ ptsToUninit (spF + 0x40#64) 8 ∗
      ptsToUninit (spF + 0x48#64) 8 ∗ ptsToUninit (spF + 0x50#64) 4 ∗ ptsToUninit (spF + 0x54#64) 4) := by
    rw [uninit_split (spF + 0x08#64) 0x38 24, uninit_split _ 8 16, uninit_split _ 8 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [uninit_split (spF + 80#64) 4 4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h08_sp]; dsimp only [SessionStructureOwn]; sym_open_inv as ⟨h158_344⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
