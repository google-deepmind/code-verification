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
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `message_decrypt_prekey` Stage B Part 1d: `SessionStructure::clone` Stage 2 Fields (`Cli.HandshakeDecryptPrekey2d`)

Proves `mdp_clone_stage2_opts` (`+0x1a1c..+0x1ae0`: `pendingPreKey` and `pendingKyberPreKey`) and
`mdp_clone_stage2_vecs` (`+0x1ae0..+0x1b64`: `aliceBaseKey`, `pqRatchetState`, and `d8 := regIdWord sd`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  Reaches ReachesAt StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_mono_right
  pure_sepConj_elim_left sepExists_intro sepExists_elim sepImp_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.RatchetDefs (vecU8ClonePhysCost vecU8CloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost
  optPendingKyberCloneSlotsCost SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (memcpy_in_hrm)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub ss_cap_ne_neg1)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_contradict_false reaches_mat_uninit
  ofNat64_toNat ofNat64_eq_zero_iff reaches_strip_alloc_pure ClonedVecParts max_malloc_req_lt_pow63
  clonedVecParts_empty clonedVecParts_nonempty pack_rustVecU8Src
  alloc_u8_pure memcpy_u8_pure)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq simdV10To15Eq_step)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  sepImp_mp_swap split_ptsTo_word32 zext128_trunc64 liftMdpSymOk reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPoolFor
  mdpWin189cAtom mdpWin189cAtom_ok
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  ptsToU32_pair_eq regIdWord ptsToU32_regIds_eq uninit_merge reaches_exit_sub
  peek_rustVecU8_len peek_rustVecU8_cap_len
  repack_vec_empty unpack_rustVecU8_nonempty repack_vec_nonempty
  ppkIdBytes ppkIdField_eq_u32_pair ClonedOptPpkParts ClonedOptPkpParts)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4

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
  refine sepExists_elim fun cap => sepExists_elim fun buf => pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbnd⟩ => ?_
  have hcap_ne : cap ≠ 0 := by omega
  simp only [hcap_ne, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hc63, by omega⟩, emp_sepConj]
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      ptsToU64 p .full _ ∗ ptsToU64 (p + 8#64) .full buf ∗ ptsToU64 (p + 16#64) .full _ ∗ ptsTo buf .full bs ∗ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
  have hpack := pack_rustVecU8Src (block := block) (ptr := p) (bufPtr := buf) (dq := .full) (cap := cap) (bs := bs)
    ⟨hp24, hle, hc63, hne, hbnd⟩
  simp only [hcap_ne, ↓reduceIte] at hpack; refine Entails.trans ?_ hpack; sep_perm

private theorem word_self_bytes64 {p : BitVec 64} (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  rw [split_ptsTo_word64 p (n := 0) h, show bs.drop 8 = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

private theorem word_self_bytes32 {p : BitVec 64} (bs : List (BitVec 8)) (h : bs.length = 4) :
    ptsTo p .full bs = ptsToU32 p .full (word32OfBytesLE bs 0) := by
  rw [split_ptsTo_word32 p (n := 0) h, show bs.drop 4 = [] by simp [h], AtomSep.ptsTo_nil, sepConj_emp]

/-! ## 1. Stage 2 Options (`+0x1a1c..+0x1ae0`) -/

@[expose] def stage2OptsPhys (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey

@[expose] def stage2OptsSlots (sd : ProtoSessionData) : Nat :=
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey

@[expose] def stage2VecsPhys (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState

@[expose] def stage2VecsSlots (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState

set_option maxHeartbeats 400000 in
private theorem mdp_clone_stage2_ppk {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF rcOut : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : optPendingPreKeyClonePhysCost sd.pendingPreKey ≤ pa)
    (hsa : optPendingPreKeyCloneSlotsCost sd.pendingPreKey ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx25 : rb.x25 = rcOut) (hx27 : rb.x27 = spF + 0x220#64)
    (hx28 : rb.x28 = BitVec.ofNat 64 sd.receiverChains.length) (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a1c#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ PoolHeap pa sa)
      (∃ₛ (r1 : MachineRegs) (ppkWCap ppkWBuf ppkWTs : BitVec 64) (ppkWOpt0 ppkWOpt1 ppkWSpk : BitVec 32),
        ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧ r1.x25 = rcOut ∧
          r1.x26 = ppkWCap ∧ r1.x27 = spF + 0x220#64 ∧
          r1.x28 = BitVec.ofNat 64 sd.receiverChains.length ∧ r1.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        ptsToU64 (spF + 0x08#64) .full ppkWTs ∗ ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗
        ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        PoolHeap (pa - optPendingPreKeyClonePhysCost sd.pendingPreKey)
          (sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨_, _, _, _, _, _, hppk_bnd, _, _, _⟩
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let pa1 := pa - optPendingPreKeyClonePhysCost sd.pendingPreKey
  let sa1 := sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  have hr0 : rb = { rb with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := rcOut,
      x27 := spF + 0x220#64, x28 := BitVec.ofNat 64 sd.receiverChains.length } := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx25, hx27, hx28]
  cases hppk_eq : sd.pendingPreKey with
  | none =>
    have hunpack : OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none ⊢
        ∃ₛ t : List (BitVec 8), ⌜(a.futPtr + 0x1f0#64).toNat + 48 ≤ 2 ^ 64 ∧ t.length = 40⌝ ∗
          ptsToU64 (a.futPtr + 0x1f0#64) .full vecNoneNicheWord ∗ ptsTo ((a.futPtr + 0x1f0#64) + 8#64) .full t := by
      dsimp only [OptPendingPreKeyOwn]; exact Entails.rfl
    sep_rw [hunpack, ← uninit_merge (spF + 0x20#64) 4 4 8]
    sym_open_inv as ⟨tSrc, h1f0_48, ht40⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (spF + 0x08#64) 8 (by sep_frame; exact Entails.rfl) fun bs08 hbs08 =>
      reaches_mat_uninit (spF + 0x10#64) 8 (by sep_frame; exact Entails.rfl) fun bs10 hbs10 =>
      reaches_mat_uninit (spF + 0x1c#64) 4 (by sep_frame; exact Entails.rfl) fun bs1c hbs1c =>
      reaches_mat_uninit (spF + 0x20#64) 4 (by sep_frame; exact Entails.rfl) fun bs20a hbs20a =>
      reaches_mat_uninit (spF + 0x24#64) 4 (by sep_frame; exact Entails.rfl) fun bs20b hbs20b => ?_
    rw [word_self_bytes64 bs08 hbs08, word_self_bytes64 bs10 hbs10, word_self_bytes32 bs1c hbs1c,
        word_self_bytes32 bs20a hbs20a, word_self_bytes32 bs20b hbs20b]
    have hm20 := ptsToU32_pair_eq (spF + 0x20#64) (word32OfBytesLE bs20a 0) (word32OfBytesLE bs20b 0)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm20
    sep_rw [Entails.of_eq hm20]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x180 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub; rw [hr0]; sym_steps to 0x1ec; refine reaches_exit_sub pl ctx 0x1a88#64 ?_; sym_bind_regs r1
    have hpack_src : (ptsToU64 (a.futPtr + 496#64) .full vecNoneNicheWord ∗ ptsTo (a.futPtr + 504#64) .full tSrc) ⊢
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full none := by
      dsimp only [OptPendingPreKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ tSrc); rw [pure_eq_emp ⟨h1f0_48, ht40⟩, emp_sepConj]; exact Entails.rfl
    have hc_ppk : emp ⊢ ClonedOptPpkParts m.Block vecNoneNicheWord (word64OfBytesLE bs10 0) (word64OfBytesLE bs08 0)
        (word32OfBytesLE bs20a 0) (word32OfBytesLE bs20b 0) (word32OfBytesLE bs1c 0) none := by
      dsimp only [ClonedOptPpkParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    refine reaches_apply_sub hpack_src (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost, ptsToU64, ptsToU32]
          simp only [Nat.sub_zero]; rw [← emp_sepConj (PoolHeap pa sa)]; sep_rw [hc_ppk]
          refine Entails.trans ?_ (sepExists_intro _ r1)
          refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
          refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs10 0))
          refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs08 0))
          refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE bs20a 0))
          refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE bs20b 0))
          refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE bs1c 0))
          rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩, emp_sepConj]; sep_cancel)
      (Reaches.refl _ _ _)
  | some ppk =>
    rw [hppk_eq] at hppk_bnd
    have hunpack : OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) ⊢
        ∃ₛ (padOpt padEnd : List (BitVec 8)),
          ⌜(a.futPtr + 0x1f0#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4 ∧
            Option.elim ppk.preKeyId (padOpt.length = 4) (fun _ => True)⌝ ∗
          RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full ppk.baseKey ∗
          ptsToU32 (a.futPtr + 0x208#64) .full (word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0) ∗
          ptsToU32 (a.futPtr + 0x20c#64) .full (word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0) ∗
          ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗
          ptsToU32 (a.futPtr + 0x218#64) .full ppk.signedPreKeyId ∗
          ptsTo (a.futPtr + 0x21c#64) .full padEnd := by
      conv => lhs; unfold OptPendingPreKeyOwn
      refine sepExists_elim fun padEnd => pure_sepConj_elim_left fun ⟨hb48, hpE⟩ => ?_
      rcases hpk : ppk.preKeyId with _ | id
      · simp only [Option.elim]
        rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
        refine sepExists_elim fun padId => ?_
        refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜padId.length = 4⌝ ∗ _)
          (pure_sepConj_elim_left fun hpI => ?_)
        refine Entails.trans ?_ (sepExists_intro _ padId); refine Entails.trans ?_ (sepExists_intro _ padEnd)
        rw [pure_eq_emp ⟨hb48, hpE, hpI⟩, emp_sepConj]
        have hid := ppkIdField_eq_u32_pair (a.futPtr + 0x208#64) none padId (by bv_omega) hpI
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢; sep_rw [Entails.of_eq hid]; sep_perm
      · simp only [Option.elim]
        refine Entails.trans ?_ (sepExists_intro _ []); refine Entails.trans ?_ (sepExists_intro _ padEnd)
        rw [pure_eq_emp ⟨hb48, hpE, trivial⟩, emp_sepConj]
        have hid := ppkIdField_eq_u32_pair (a.futPtr + 0x208#64) (some id) [] (by bv_omega) trivial
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢; sep_rw [Entails.of_eq hid]; sep_perm
    sep_rw [hunpack]; sym_open_inv as ⟨padOpt, padEnd, h1f0_48, hpE, hpO⟩
    let wOpt0 := word32OfBytesLE (ppkIdBytes ppk.preKeyId padOpt) 0
    let wOpt1 := word32OfBytesLE ((ppkIdBytes ppk.preKeyId padOpt).drop 4) 0
    have hpO_match : match ppk.preKeyId with | none => padOpt.length = 4 | some _ => True := by
      revert hpO; cases ppk.preKeyId <;> exact id
    have hpack_ppk_hdr : (RustVecU8Own m.Block (a.futPtr + 0x1f0#64) .full ppk.baseKey ∗
        ptsToU32 (a.futPtr + 0x208#64) .full wOpt0 ∗ ptsToU32 (a.futPtr + 0x20c#64) .full wOpt1 ∗
        ptsToU64 (a.futPtr + 0x210#64) .full ppk.timestamp ∗ ptsToU32 (a.futPtr + 0x218#64) .full ppk.signedPreKeyId ∗
        ptsTo (a.futPtr + 0x21c#64) .full padEnd) ⊢ OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full (some ppk) := by
      unfold OptPendingPreKeyOwn
      refine Entails.trans ?_ (sepExists_intro _ padEnd)
      rw [pure_eq_emp ⟨h1f0_48, hpE⟩, emp_sepConj]
      rcases hpk : ppk.preKeyId with _ | id
      · have hid := (ppkIdField_eq_u32_pair (a.futPtr + 0x208#64) none padOpt (by bv_omega) (by simpa [hpk, Option.elim] using hpO)).symm
        dsimp only [wOpt0, wOpt1]; simp only [hpk, BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
        sep_rw [Entails.of_eq hid]
        have hex : (ptsToU32 (a.futPtr + 520#64) .full 0#32 ∗ ptsTo (a.futPtr + 524#64) .full padOpt) ⊢
            ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (a.futPtr + 520#64) .full 0#32 ∗ ptsTo (a.futPtr + 524#64) .full padId := by
          refine Entails.trans ?_ (sepExists_intro _ padOpt); rw [pure_eq_emp (by simpa [hpk] using hpO_match), emp_sepConj]; exact Entails.rfl
        sep_rw [hex]; sep_perm
      · have hid := (ppkIdField_eq_u32_pair (a.futPtr + 0x208#64) (some id) padOpt (by bv_omega) trivial).symm
        dsimp only [wOpt0, wOpt1]; simp only [hpk, BitVec.add_assoc, BitVec.reduceAdd] at hid ⊢
        sep_rw [Entails.of_eq hid]; sep_perm
    by_cases hp0 : ppk.baseKey.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hp0
      sep_rw [peek_rustVecU8_cap_len m.Block (a.futPtr + 0x1f0#64) ppk.baseKey]
      sym_open_inv as ⟨pCap, hpCap63⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x180 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr0]; sym_steps; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hpCap63 (beq_iff_eq.mp hcmn))
      · sym_steps; sym_branch hcbz
        · sym_steps to 0x1ec; refine reaches_exit_sub pl ctx 0x1a88#64 ?_; sym_bind_regs r1
          have hc_ppk : emp ⊢ ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) 1#64 ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId (some ppk) := by
            dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt)
            rw [pure_eq_emp ⟨hpO_match, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]; exact hnil ▸ clonedVecParts_empty m.Block
          refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 496#64) .full (BitVec.ofNat 64 pCap) ∗
              ptsToU64 (a.futPtr + 512#64) .full (BitVec.ofNat 64 ppk.baseKey.length))
              (RustVecU8Own m.Block (a.futPtr + 496#64) .full ppk.baseKey))
            (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          refine reaches_apply_sub hpack_ppk_hdr
            (by dsimp only [wOpt0, wOpt1, ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre
            (by simp only [optPendingPreKeyClonePhysCost, optPendingPreKeyCloneSlotsCost,
                  vecU8ClonePhysCost, vecU8CloneSlotsCost, hp0, ↓reduceIte, Nat.sub_zero]
                dsimp only [wOpt0, wOpt1, ptsToU32, ptsToU64]
                rw [← emp_sepConj (PoolHeap pa sa)]; sep_rw [hc_ppk]
                refine Entails.trans ?_ (sepExists_intro _ r1)
                refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 ppk.baseKey.length))
                refine Entails.trans ?_ (sepExists_intro _ 1#64)
                refine Entails.trans ?_ (sepExists_intro _ ppk.timestamp)
                refine Entails.trans ?_ (sepExists_intro _ wOpt0)
                refine Entails.trans ?_ (sepExists_intro _ wOpt1)
                refine Entails.trans ?_ (sepExists_intro _ ppk.signedPreKeyId)
                rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩, emp_sepConj]; sep_cancel)
            (Reaches.refl _ _ _)
        · exfalso; simp [hp0] at hcbz
    · sep_rw [unpack_rustVecU8_full m.Block (a.futPtr + 0x1f0#64) ppk.baseKey hp0]
      sym_open_inv as ⟨pCap, bPpk, hpCap63, hbndP⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x180 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0x1ac; have _ := hven mdpWin189cAtom.id 0x1b8; have _ := hven mdpWin189cAtom.id 0x1cc
      have _ := hsp_al; have _ := hrem; rw [hr0]; sym_steps; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hpCap63 (beq_iff_eq.mp hcmn))
      · sym_steps; sym_branch hcbz
        · exfalso; exact hp0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
        · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
          have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsA; sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) hppk_bnd
            (by rw [hppk_eq] at hpa; dsimp only [optPendingPreKeyClonePhysCost, vecU8ClonePhysCost] at hpa; simp only [hp0, ↓reduceIte] at hpa; omega)
            (by rw [hppk_eq] at hsa; dsimp only [optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost] at hsa; simp only [hp0, ↓reduceIte] at hsa; omega)
          sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa sa))
          have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
          · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
          · let oPpk := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := oPpk) (n := ppk.baseKey.length) (by sep_frame; exact Entails.rfl) fun hoPNe _ hoPBnd => ?_
            sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hppk_bnd hoPBnd hbndP
            sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full ppk.baseKey hpl hctx))
            have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
            sym_steps to 0x1ec; refine reaches_exit_sub pl ctx 0x1a88#64 ?_; sym_bind_regs r1
            have hp1 : pa - mallocPhysCost ppk.baseKey.length = pa1 := by simp [pa1, hppk_eq, optPendingPreKeyClonePhysCost, vecU8ClonePhysCost, hp0]
            have hs1 : sa - mallocSlotsCost ppk.baseKey.length = sa1 := by simp [sa1, hppk_eq, optPendingPreKeyCloneSlotsCost, vecU8CloneSlotsCost, hp0]
            have hc_ppk : (ptsTo oPpk .full ppk.baseKey ∗ m.Block oPpk ppk.baseKey.length) ⊢
                ClonedOptPpkParts m.Block (BitVec.ofNat 64 ppk.baseKey.length) oPpk ppk.timestamp wOpt0 wOpt1 ppk.signedPreKeyId (some ppk) := by
              dsimp only [ClonedOptPpkParts]; refine Entails.trans ?_ (sepExists_intro _ padOpt)
              rw [pure_eq_emp ⟨hpO_match, rfl, rfl, rfl, rfl, rfl⟩, emp_sepConj]
              exact clonedVecParts_nonempty hp0 (by omega) hoPNe hoPBnd
            refine reaches_apply_sub (sepImp_mp_swap
                (ptsToU64 (a.futPtr + 496#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (a.futPtr + 504#64) .full bPpk ∗
                  ptsToU64 (a.futPtr + 512#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ ptsTo bPpk .full ppk.baseKey)
                (RustVecU8Own m.Block (a.futPtr + 496#64) .full ppk.baseKey))
              (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hpack_ppk_hdr
              (by dsimp only [wOpt0, wOpt1, ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hc_ppk (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre
              (by rw [hp1, hs1]; dsimp only [pa1, sa1, wOpt0, wOpt1, ptsToU32, ptsToU64]; rw [hppk_eq]
                  refine Entails.trans ?_ (sepExists_intro _ r1)
                  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 ppk.baseKey.length))
                  refine Entails.trans ?_ (sepExists_intro _ oPpk)
                  refine Entails.trans ?_ (sepExists_intro _ ppk.timestamp)
                  refine Entails.trans ?_ (sepExists_intro _ wOpt0)
                  refine Entails.trans ?_ (sepExists_intro _ wOpt1)
                  refine Entails.trans ?_ (sepExists_intro _ ppk.signedPreKeyId)
                  rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (rfl : r1.x29 = rb.x29), simdV10To15Eq_upd hsC⟩, emp_sepConj]; sep_cancel)
              (Reaches.refl _ _ _)

set_option maxHeartbeats 400000 in
theorem mdp_clone_stage2_opts {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF rcOut : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage2OptsPhys sd ≤ pa) (hsa : stage2OptsSlots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx25 : rb.x25 = rcOut) (hx27 : rb.x27 = spF + 0x220#64)
    (hx28 : rb.x28 = BitVec.ofNat 64 sd.receiverChains.length) (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1a1c#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1ae0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x10#64) 8 ∗
        ptsToUninit (spF + 0x18#64) 4 ∗ ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 8 ∗
        PoolHeap pa sa)
      (∃ₛ (rb' : MachineRegs) (ppkWCap ppkWBuf ppkWTs pkpWCap pkpWBuf : BitVec 64)
          (ppkWOpt0 ppkWOpt1 ppkWSpk pkpWId : BitVec 32),
        ⌜rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧ rb'.x22 = pkpWCap ∧
          rb'.x25 = rcOut ∧ rb'.x26 = ppkWCap ∧ rb'.x27 = spF + 0x220#64 ∧
          rb'.x28 = BitVec.ofNat 64 sd.receiverChains.length ∧ rb'.x29 = rb.x29 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF rem ∗
        OptPendingPreKeyOwn m.Block (a.futPtr + 0x1f0#64) .full sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full sd.pendingKyberPreKey ∗
        ptsToU64 spF .full pkpWBuf ∗ ptsToU64 (spF + 0x08#64) .full ppkWTs ∗
        ptsToU64 (spF + 0x10#64) .full ppkWBuf ∗ ptsToU32 (spF + 0x18#64) .full pkpWId ∗
        ptsToU32 (spF + 0x1c#64) .full ppkWSpk ∗
        ptsTo (spF + 0x20#64) .full (leBytes32 ppkWOpt0 ++ leBytes32 ppkWOpt1) ∗
        ClonedOptPpkParts m.Block ppkWCap ppkWBuf ppkWTs ppkWOpt0 ppkWOpt1 ppkWSpk sd.pendingPreKey ∗
        ClonedOptPkpParts m.Block pkpWCap pkpWBuf pkpWId sd.pendingKyberPreKey ∗
        PoolHeap (pa - stage2OptsPhys sd) (sa - stage2OptsSlots sd)) := by
  unfold ReachesAt
  have hpkp_bnd := hcl_bnd.2.2.2.2.2.2.2.1
  dsimp only [stage2OptsPhys, stage2OptsSlots] at hpa hsa
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let pa1 := pa - optPendingPreKeyClonePhysCost sd.pendingPreKey
  let sa1 := sa - optPendingPreKeyCloneSlotsCost sd.pendingPreKey
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_clone_stage2_ppk m a hpool hpl hctx hrt ha hsp_al hsp_bnd hrem hcl_bnd (by omega) (by omega)
      hsp hx19 hx20 hx25 hx27 hx28 hsimd) ?_
  sym_open_inv as ⟨r1, ppkWCap, ppkWBuf, ppkWTs, ppkWOpt0, ppkWOpt1, ppkWSpk, s_sp, s_19, s_20, s_25, s_26, s_27, s_28, s_29, hs1⟩
  have hr1 : r1 = { r1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x25 := rcOut,
      x26 := ppkWCap, x27 := spF + 0x220#64, x28 := BitVec.ofNat 64 sd.receiverChains.length } := by
    cases r1; dsimp only at s_sp s_19 s_20 s_25 s_26 s_27 s_28 ⊢
    rw [s_sp, s_19, s_20, s_25, s_26, s_27, s_28]
  have hp_end : pa1 - optPendingKyberClonePhysCost sd.pendingKyberPreKey =
      pa - (optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey) := by
    dsimp only [pa1]; omega
  have hs_end : sa1 - optPendingKyberCloneSlotsCost sd.pendingKyberPreKey =
      sa - (optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) := by
    dsimp only [sa1]; omega
  cases hpkp_eq : sd.pendingKyberPreKey with
  | none =>
    have hunpack : OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none ⊢
        ∃ₛ t : List (BitVec 8), ⌜(a.futPtr + 0x220#64).toNat + 32 ≤ 2 ^ 64 ∧ t.length = 24⌝ ∗
          ptsToU64 (a.futPtr + 0x220#64) .full vecNoneNicheWord ∗ ptsTo ((a.futPtr + 0x220#64) + 8#64) .full t := by
      dsimp only [OptPendingKyberOwn]; exact Entails.rfl
    sep_rw [hunpack]; sym_open_inv as ⟨tKyb, h220_32, ht24⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit spF 8 (by sep_frame; exact Entails.rfl) fun bs00 hbs00 =>
      reaches_mat_uninit (spF + 0x18#64) 4 (by sep_frame; exact Entails.rfl) fun bs18 hbs18 => ?_
    rw [word_self_bytes64 bs00 hbs00, word_self_bytes32 bs18 hbs18]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x1ec hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub; rw [hr1]; sym_steps to 0x244; refine reaches_exit_sub pl ctx 0x1ae0#64 ?_; sym_bind_regs r2
    have hp2 : pa1 = pa - (optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey) := by
      rw [← hp_end]; simp [hpkp_eq, optPendingKyberClonePhysCost]
    have hs2 : sa1 = sa - (optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) := by
      rw [← hs_end]; simp [hpkp_eq, optPendingKyberCloneSlotsCost]
    have hpack_src : (ptsToU64 (a.futPtr + 544#64) .full vecNoneNicheWord ∗ ptsTo (a.futPtr + 552#64) .full tKyb) ⊢
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full none := by
      dsimp only [OptPendingKyberOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ tKyb); rw [pure_eq_emp ⟨h220_32, ht24⟩, emp_sepConj]; exact Entails.rfl
    have hc_pkp : emp ⊢ ClonedOptPkpParts m.Block vecNoneNicheWord (word64OfBytesLE bs00 0) (word32OfBytesLE bs18 0) none := by
      dsimp only [ClonedOptPkpParts]; rw [pure_eq_emp rfl]; exact Entails.rfl
    refine reaches_apply_sub hpack_src (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [pa1, sa1] at hp2 hs2 ⊢; rw [hp2, hs2, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hc_pkp]
          dsimp only [stage2OptsPhys, stage2OptsSlots, ptsToU32, ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ r2)
          refine Entails.trans ?_ (sepExists_intro _ ppkWCap); refine Entails.trans ?_ (sepExists_intro _ ppkWBuf)
          refine Entails.trans ?_ (sepExists_intro _ ppkWTs); refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
          refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs00 0))
          refine Entails.trans ?_ (sepExists_intro _ ppkWOpt0); refine Entails.trans ?_ (sepExists_intro _ ppkWOpt1)
          refine Entails.trans ?_ (sepExists_intro _ ppkWSpk); refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE bs18 0))
          rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, s_29, simdV10To15Eq_upd hs1⟩, emp_sepConj]; sep_cancel)
      (Reaches.refl _ _ _)
  | some pkp =>
    rw [hpkp_eq] at hpkp_bnd
    have hunpack : OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) ⊢
        ∃ₛ padKyb : List (BitVec 8), ⌜(a.futPtr + 0x220#64).toNat + 32 ≤ 2 ^ 64 ∧ padKyb.length = 4⌝ ∗
          RustVecU8Own m.Block (a.futPtr + 0x220#64) .full pkp.ciphertext ∗
          ptsToU32 (a.futPtr + 0x238#64) .full pkp.preKeyId ∗ ptsTo (a.futPtr + 0x23c#64) .full padKyb := by
      conv => lhs; unfold OptPendingKyberOwn
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    sep_rw [hunpack]; sym_open_inv as ⟨padKyb, h220_32, hpadK⟩
    have hpack_pkp_hdr : (RustVecU8Own m.Block (a.futPtr + 0x220#64) .full pkp.ciphertext ∗
        ptsToU32 (a.futPtr + 0x238#64) .full pkp.preKeyId ∗ ptsTo (a.futPtr + 0x23c#64) .full padKyb) ⊢
        OptPendingKyberOwn m.Block (a.futPtr + 0x220#64) .full (some pkp) := by
      unfold OptPendingKyberOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ padKyb); rw [pure_eq_emp ⟨h220_32, hpadK⟩, emp_sepConj]; sep_perm
    by_cases hk0 : pkp.ciphertext.length = 0
    · have hnil := List.eq_nil_of_length_eq_zero hk0
      sep_rw [peek_rustVecU8_cap_len m.Block (a.futPtr + 0x220#64) pkp.ciphertext]
      sym_open_inv as ⟨kCap, hkCap63⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x1ec hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr1]; sym_steps; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hkCap63 (beq_iff_eq.mp hcmn))
      · sym_steps; sym_branch hcbz
        · sym_steps to 0x244; refine reaches_exit_sub pl ctx 0x1ae0#64 ?_; sym_bind_regs r2
          have hp2 : pa1 = pa - (optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey) := by
            rw [← hp_end]; simp [hpkp_eq, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hk0]
          have hs2 : sa1 = sa - (optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) := by
            rw [← hs_end]; simp [hpkp_eq, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hk0]
          have hc_pkp : emp ⊢ ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) 1#64 pkp.preKeyId (some pkp) := by
            dsimp only [ClonedOptPkpParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]; exact hnil ▸ clonedVecParts_empty m.Block
          refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (a.futPtr + 544#64) .full (BitVec.ofNat 64 kCap) ∗
              ptsToU64 (a.futPtr + 560#64) .full (BitVec.ofNat 64 pkp.ciphertext.length))
              (RustVecU8Own m.Block (a.futPtr + 544#64) .full pkp.ciphertext))
            (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
          refine reaches_apply_sub hpack_pkp_hdr
            (by dsimp only [ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre
            (by dsimp only [pa1, sa1] at hp2 hs2 ⊢; rw [hp2, hs2, ← emp_sepConj (PoolHeap _ _)]; sep_rw [hc_pkp]
                dsimp only [stage2OptsPhys, stage2OptsSlots, ptsToU32, ptsToU64]
                refine Entails.trans ?_ (sepExists_intro _ r2)
                refine Entails.trans ?_ (sepExists_intro _ ppkWCap); refine Entails.trans ?_ (sepExists_intro _ ppkWBuf)
                refine Entails.trans ?_ (sepExists_intro _ ppkWTs)
                refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 pkp.ciphertext.length))
                refine Entails.trans ?_ (sepExists_intro _ 1#64)
                refine Entails.trans ?_ (sepExists_intro _ ppkWOpt0); refine Entails.trans ?_ (sepExists_intro _ ppkWOpt1)
                refine Entails.trans ?_ (sepExists_intro _ ppkWSpk); refine Entails.trans ?_ (sepExists_intro _ pkp.preKeyId)
                rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, s_29, simdV10To15Eq_upd hs1⟩, emp_sepConj]; sep_cancel)
            (Reaches.refl _ _ _)
        · exfalso; simp [hk0] at hcbz
    · sep_rw [unpack_rustVecU8_full m.Block (a.futPtr + 0x220#64) pkp.ciphertext hk0]
      sym_open_inv as ⟨kCap, bPkp, hkCap63, hbndK⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x1ec hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0x20c; have _ := hven mdpWin189cAtom.id 0x218; have _ := hven mdpWin189cAtom.id 0x22c
      have _ := hsp_al; have _ := hrem; rw [hr1]; sym_steps; sym_branch hcmn
      · exact False.elim (ss_cap_ne_neg1 hkCap63 (beq_iff_eq.mp hcmn))
      · sym_steps; sym_branch hcbz
        · exfalso; exact hk0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
        · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
          have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs1) hcsA; sym_steps
          obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hpkp_bnd
            (by rw [hpkp_eq] at hpa; dsimp only [pa1, optPendingKyberClonePhysCost, vecU8ClonePhysCost] at hpa ⊢; simp only [hk0, ↓reduceIte] at hpa; omega)
            (by rw [hpkp_eq] at hsa; dsimp only [sa1, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost] at hsa ⊢; simp only [hk0, ↓reduceIte] at hsa; omega)
          sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa1 sa1))
          have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
          · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
          · let oPkp := rb_ret.x0; rw [ofNat64_toNat (by omega)]
            refine reaches_strip_alloc_pure (o := oPkp) (n := pkp.ciphertext.length) (by sep_frame; exact Entails.rfl) fun hoKNe _ hoKBnd => ?_
            sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpkp_bnd hoKBnd hbndK
            sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full pkp.ciphertext hpl hctx))
            have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
            sym_steps to 0x244; refine reaches_exit_sub pl ctx 0x1ae0#64 ?_; sym_bind_regs r2
            have hp2 : pa1 - mallocPhysCost pkp.ciphertext.length = pa - (optPendingPreKeyClonePhysCost sd.pendingPreKey + optPendingKyberClonePhysCost sd.pendingKyberPreKey) := by
              rw [← hp_end]; simp [hpkp_eq, optPendingKyberClonePhysCost, vecU8ClonePhysCost, hk0]
            have hs2 : sa1 - mallocSlotsCost pkp.ciphertext.length = sa - (optPendingPreKeyCloneSlotsCost sd.pendingPreKey + optPendingKyberCloneSlotsCost sd.pendingKyberPreKey) := by
              rw [← hs_end]; simp [hpkp_eq, optPendingKyberCloneSlotsCost, vecU8CloneSlotsCost, hk0]
            have hc_pkp : (ptsTo oPkp .full pkp.ciphertext ∗ m.Block oPkp pkp.ciphertext.length) ⊢
                ClonedOptPkpParts m.Block (BitVec.ofNat 64 pkp.ciphertext.length) oPkp pkp.preKeyId (some pkp) := by
              dsimp only [ClonedOptPkpParts]; rw [pure_eq_emp ⟨rfl, rfl⟩, emp_sepConj]
              exact clonedVecParts_nonempty hk0 (by omega) hoKNe hoKBnd
            refine reaches_apply_sub (sepImp_mp_swap
                (ptsToU64 (a.futPtr + 544#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (a.futPtr + 552#64) .full bPkp ∗
                  ptsToU64 (a.futPtr + 560#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗ ptsTo bPkp .full pkp.ciphertext)
                (RustVecU8Own m.Block (a.futPtr + 544#64) .full pkp.ciphertext))
              (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hpack_pkp_hdr
              (by dsimp only [ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
            refine reaches_apply_sub hc_pkp (by sep_frame; exact Entails.rfl) ?_
            exact Reaches.mono_pre
              (by dsimp only [pa1, sa1] at hp2 hs2 ⊢; rw [hp2, hs2]
                  dsimp only [stage2OptsPhys, stage2OptsSlots, ptsToU32, ptsToU64]
                  refine Entails.trans ?_ (sepExists_intro _ r2)
                  refine Entails.trans ?_ (sepExists_intro _ ppkWCap); refine Entails.trans ?_ (sepExists_intro _ ppkWBuf)
                  refine Entails.trans ?_ (sepExists_intro _ ppkWTs)
                  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 pkp.ciphertext.length))
                  refine Entails.trans ?_ (sepExists_intro _ oPkp)
                  refine Entails.trans ?_ (sepExists_intro _ ppkWOpt0); refine Entails.trans ?_ (sepExists_intro _ ppkWOpt1)
                  refine Entails.trans ?_ (sepExists_intro _ ppkWSpk); refine Entails.trans ?_ (sepExists_intro _ pkp.preKeyId)
                  rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (s_29 : r2.x29 = rb.x29), simdV10To15Eq_upd hsC⟩, emp_sepConj]; sep_cancel)
              (Reaches.refl _ _ _)

/-! ## 2. Stage 2 Vectors (`+0x1ae0..+0x1b64`) -/

set_option maxHeartbeats 400000 in
theorem mdp_clone_stage2_vecs {PoolHeap : Nat → Nat → SepProp} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    (hpool : HandshakeSmallPoolFor PoolHeap onExit pl ctx m) {rb0 rb : MachineRegs}
    {spF rcOut ppkWCap pkpWCap : BitVec 64} {rem pa sa : Nat} {sd : ProtoSessionData}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ha : MdpArgsValid a) (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hrem : 208 + m.mallocStackNeed ≤ rem) (hcl_bnd : SessionStructureCloneBounded sd)
    (hpa : stage2VecsPhys sd ≤ pa) (hsa : stage2VecsSlots sd ≤ sa)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hx22 : rb.x22 = pkpWCap) (hx25 : rb.x25 = rcOut) (hx26 : rb.x26 = ppkWCap)
    (hx27 : rb.x27 = spF + 0x220#64) (hx28 : rb.x28 = BitVec.ofNat 64 sd.receiverChains.length)
    (hsimd : SimdV10To15Eq rb0 rb) :
    ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1ae0#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToUninit (spF + 0x28#64) 8 ∗ PoolHeap pa sa)
      (∃ₛ (rb' : MachineRegs) (oAlice oPq : BitVec 64),
        ⌜rb'.sp = spF ∧ rb'.x19 = a.futPtr ∧ rb'.x20 = a.pollSretPtr ∧ rb'.x21 = oPq ∧
          rb'.x22 = pkpWCap ∧ rb'.x23 = oAlice ∧ rb'.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length ∧
          rb'.x25 = rcOut ∧ rb'.x26 = BitVec.ofNat 64 sd.pqRatchetState.length ∧
          rb'.x27 = spF + 0x220#64 ∧ rb'.x28 = ppkWCap ∧
          rb'.simd.v8.truncate 64 = regIdWord sd ∧ rb'.x29 = rb.x29 ∧ SimdV10To15Eq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        RustVecU8Own m.Block (a.futPtr + 0x170#64) .full sd.pqRatchetState ∗
        ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
        ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗
        ClonedVecParts m.Block oPq sd.pqRatchetState ∗
        PoolHeap (pa - stage2VecsPhys sd) (sa - stage2VecsSlots sd)) := by
  unfold ReachesAt
  rcases hcl_bnd with ⟨_, _, _, _, _, _, _, _, ha_max, hpq_max⟩
  dsimp only [stage2VecsPhys, stage2VecsSlots] at hpa hsa
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hlt63 := max_malloc_req_lt_pow63
  have _ := hfut_bnd; have _ := hsp_bnd; have _ := hlt63
  have hshim0 := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  let pa1 := pa - vecU8ClonePhysCost sd.aliceBaseKey
  let sa1 := sa - vecU8CloneSlotsCost sd.aliceBaseKey
  have hreg_eq : (ptsToU32 (a.futPtr + 0x248#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (a.futPtr + 0x24c#64) .full sd.localRegistrationId) =
      ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU32_regIds_eq (a.futPtr + 0x248#64) sd
  -- Step 2.3: `aliceBaseKey` (`0x1ae0 -> 0x1b28`)
  have hs_al : ReachesAt onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1ae0#64)
      (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1b28#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) ∗
        ptsToUninit (spF + 0x28#64) 8 ∗ PoolHeap pa sa)
      (∃ₛ (r1 : MachineRegs) (oAlice : BitVec 64),
        ⌜r1.sp = spF ∧ r1.x19 = a.futPtr ∧ r1.x20 = a.pollSretPtr ∧ r1.x22 = pkpWCap ∧
          r1.x23 = oAlice ∧ r1.x24 = BitVec.ofNat 64 sd.aliceBaseKey.length ∧ r1.x25 = rcOut ∧
          r1.x27 = spF + 0x220#64 ∧ r1.x28 = ppkWCap ∧
          r1.simd.v8.truncate 64 = regIdWord sd ∧ r1.x29 = rb.x29 ∧ SimdV10To15Eq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗
        RustVecU8Own m.Block (a.futPtr + 0x158#64) .full sd.aliceBaseKey ∗
        ptsToU64 (a.futPtr + 0x248#64) .full (regIdWord sd) ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
        ClonedVecParts m.Block oAlice sd.aliceBaseKey ∗ PoolHeap pa1 sa1) := by
    unfold ReachesAt
    have hr0 : rb = { rb with
        sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := pkpWCap,
        x25 := rcOut, x26 := ppkWCap, x27 := spF + 0x220#64, x28 := BitVec.ofNat 64 sd.receiverChains.length } := by
      cases rb; dsimp only at hsp hx19 hx20 hx22 hx25 hx26 hx27 hx28 ⊢
      rw [hsp, hx19, hx20, hx22, hx25, hx26, hx27, hx28]
    by_cases ha0 : sd.aliceBaseKey.length = 0
    · sep_rw [peek_rustVecU8_len m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x244 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
      have _ := hsub; rw [hr0]; sym_steps; sym_branch hbr
      · sym_steps to 0x28c; refine reaches_exit_sub pl ctx 0x1b28#64 ?_; sym_bind_regs r1
        have hp1 : pa = pa1 := by simp [pa1, vecU8ClonePhysCost, ha0]
        have hs1 : sa = sa1 := by simp [sa1, vecU8CloneSlotsCost, ha0]
        refine reaches_apply_sub (repack_vec_empty m.Block (a.futPtr + 0x158#64) ha0)
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by rw [hp1, hs1]; dsimp only [ptsToU64]
              refine Entails.trans ?_ (sepExists_intro _ r1); refine Entails.trans ?_ (sepExists_intro _ 1#64)
              rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, zext128_trunc64 _, rfl, simdV10To15Eq_upd hsimd⟩, emp_sepConj]
              sep_cancel)
          (Reaches.refl _ _ _)
      · exfalso; simp [ha0] at hbr
    · sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x158#64) sd.aliceBaseKey ha0]
      sym_open_inv as ⟨bAl, hbndA⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x244 hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
      have _ := hsub; have _ := hven mdpWin189cAtom.id 0x258; have _ := hven mdpWin189cAtom.id 0x264; have _ := hven mdpWin189cAtom.id 0x27c
      have _ := hsp_al; have _ := hrem; rw [hr0]; sym_steps; sym_branch hbr
      · exfalso; exact ha0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
      · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
        have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsA; sym_steps
        obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa) (sa := sa) (by omega) ha_max
          (by dsimp only [vecU8ClonePhysCost] at hpa; simp only [ha0, ↓reduceIte] at hpa; omega)
          (by dsimp only [vecU8CloneSlotsCost] at hsa; simp only [ha0, ↓reduceIte] at hsa; omega)
        sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa sa))
        have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
        · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
        · let oAlice := rb_ret.x0; rw [ofNat64_toNat (by omega)]
          refine reaches_strip_alloc_pure (o := oAlice) (n := sd.aliceBaseKey.length) (by sep_frame; exact Entails.rfl) fun hoANe _ hoABnd => ?_
          sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure ha_max hoABnd hbndA
          sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full sd.aliceBaseKey hpl hctx))
          have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
          sym_steps to 0x28c; refine reaches_exit_sub pl ctx 0x1b28#64 ?_; sym_bind_regs r1
          have hp1 : pa - mallocPhysCost sd.aliceBaseKey.length = pa1 := by simp [pa1, vecU8ClonePhysCost, ha0]
          have hs1 : sa - mallocSlotsCost sd.aliceBaseKey.length = sa1 := by simp [sa1, vecU8CloneSlotsCost, ha0]
          have hd8_c : r1.simd.v8.truncate 64 = regIdWord sd := by
            dsimp only [r1]; rw [hcsC.d8_eq, hcsB.d8_eq, hcsA.d8_eq]; exact zext128_trunc64 _
          refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x158#64) bAl oAlice ha0 (by omega) hoANe hoABnd)
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre
            (by rw [hp1, hs1]; dsimp only [ptsToU64]
                refine Entails.trans ?_ (sepExists_intro _ r1); refine Entails.trans ?_ (sepExists_intro _ oAlice)
                rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8_c, (rfl : r1.x29 = rb.x29), simdV10To15Eq_upd hsC⟩, emp_sepConj]
                sep_cancel)
            (Reaches.refl _ _ _)
  sep_rw [Entails.of_eq hreg_eq]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs_al ?_
  sym_open_inv as ⟨r1, oAlice, p_sp, p_19, p_20, p_22, p_23, p_24, p_25, p_27, p_28, pd8, p_29, hs1⟩
  -- Step 2.4: `pqRatchetState` (`0x1b28 -> 0x1b64`)
  have hr1 : r1 = { r1 with
      sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x22 := pkpWCap,
      x23 := oAlice, x24 := BitVec.ofNat 64 sd.aliceBaseKey.length,
      x25 := rcOut, x27 := spF + 0x220#64, x28 := ppkWCap } := by
    cases r1; dsimp only at p_sp p_19 p_20 p_22 p_23 p_24 p_25 p_27 p_28 ⊢
    rw [p_sp, p_19, p_20, p_22, p_23, p_24, p_25, p_27, p_28]
  have hp_end : pa1 - vecU8ClonePhysCost sd.pqRatchetState =
      pa - (vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState) := by
    dsimp only [pa1]; omega
  have hs_end : sa1 - vecU8CloneSlotsCost sd.pqRatchetState =
      sa - (vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState) := by
    dsimp only [sa1]; omega
  by_cases hpq0 : sd.pqRatchetState.length = 0
  · sep_rw [peek_rustVecU8_len m.Block (a.futPtr + 0x170#64) sd.pqRatchetState]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x28c hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
    have _ := hsub; rw [hr1]; sym_steps; sym_branch hbr
    · sym_steps to 0x2c8; refine reaches_exit_sub pl ctx 0x1b64#64 ?_; sym_bind_regs r2
      have hp2 : pa1 = pa - (vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState) := by
        rw [← hp_end]; simp [vecU8ClonePhysCost, hpq0]
      have hs2 : sa1 = sa - (vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState) := by
        rw [← hs_end]; simp [vecU8CloneSlotsCost, hpq0]
      refine reaches_apply_sub (repack_vec_empty m.Block (a.futPtr + 0x170#64) hpq0)
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub (Entails.of_eq hreg_eq.symm)
        (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre
        (by rw [hp2, hs2]; dsimp only [stage2VecsPhys, stage2VecsSlots]
            refine Entails.trans ?_ (sepExists_intro _ r2); refine Entails.trans ?_ (sepExists_intro _ oAlice)
            refine Entails.trans ?_ (sepExists_intro _ 1#64)
            rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, pd8, p_29, simdV10To15Eq_upd hs1⟩, emp_sepConj]
            sep_cancel)
        (Reaches.refl _ _ _)
    · exfalso; simp [hpq0] at hbr
  · sep_rw [unpack_rustVecU8_nonempty m.Block (a.futPtr + 0x170#64) sd.pqRatchetState hpq0]
    sym_open_inv as ⟨bPq, hbndPq⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_with_mdpSub mdpWin189cAtom 0x189c 0x28c hpl hctx mdpWin189cAtom_ok rfl (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven mdpWin189cAtom.id 0x298; have _ := hven mdpWin189cAtom.id 0x2a4; have _ := hven mdpWin189cAtom.id 0x2b8
    have _ := hsp_al; have _ := hrem; rw [hr1]; sym_steps; sym_branch hbr
    · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hbr)
    · sym_steps; sym_call (liftMdpSymOk mdpWin189cAtom 0x189c hshim0)
      have hcsA := ‹CalleeSavedPreserved _ _›; have hsA := simdV10To15Eq_step (simdV10To15Eq_upd hs1) hcsA; sym_steps
      obtain ⟨_, _, _, _, _, _⟩ := alloc_u8_pure (pa := pa1) (sa := sa1) (by omega) hpq_max
        (by dsimp only [pa1, vecU8ClonePhysCost] at hpa ⊢; simp only [hpq0, ↓reduceIte] at hpa ⊢; omega)
        (by dsimp only [sa1, vecU8CloneSlotsCost] at hsa ⊢; simp only [hpq0, ↓reduceIte] at hsa ⊢; omega)
      sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (hpool.alloc_std_ok pa1 sa1))
      have hcsB := ‹CalleeSavedPreserved _ _›; have hsB := simdV10To15Eq_step hsA hcsB; sym_branch hbr_oom
      · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
      · let oPq := rb_ret.x0; rw [ofNat64_toNat (by omega)]
        refine reaches_strip_alloc_pure (o := oPq) (n := sd.pqRatchetState.length) (by sep_frame; exact Entails.rfl) fun hoPqNe _ hoPqBnd => ?_
        sym_steps; obtain ⟨_, _, _⟩ := memcpy_u8_pure hpq_max hoPqBnd hbndPq
        sym_call (liftMdpSymOk mdpWin189cAtom 0x189c (memcpy_in_hrm .full sd.pqRatchetState hpl hctx))
        have hcsC := ‹CalleeSavedPreserved _ _›; have hsC := simdV10To15Eq_step hsB hcsC
        sym_steps to 0x2c8; refine reaches_exit_sub pl ctx 0x1b64#64 ?_; sym_bind_regs r2
        have hp2 : pa1 - mallocPhysCost sd.pqRatchetState.length = pa - (vecU8ClonePhysCost sd.aliceBaseKey + vecU8ClonePhysCost sd.pqRatchetState) := by
          rw [← hp_end]; simp [vecU8ClonePhysCost, hpq0]
        have hs2 : sa1 - mallocSlotsCost sd.pqRatchetState.length = sa - (vecU8CloneSlotsCost sd.aliceBaseKey + vecU8CloneSlotsCost sd.pqRatchetState) := by
          rw [← hs_end]; simp [vecU8CloneSlotsCost, hpq0]
        have hd8_c : r2.simd.v8.truncate 64 = regIdWord sd := by
          dsimp only [r2]; rw [hcsC.d8_eq, hcsB.d8_eq, hcsA.d8_eq]; exact pd8
        refine reaches_apply_sub (repack_vec_nonempty m.Block (a.futPtr + 0x170#64) bPq oPq hpq0 (by omega) hoPqNe hoPqBnd)
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub (Entails.of_eq hreg_eq.symm)
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by rw [hp2, hs2]; dsimp only [stage2VecsPhys, stage2VecsSlots]
              refine Entails.trans ?_ (sepExists_intro _ r2); refine Entails.trans ?_ (sepExists_intro _ oAlice)
              refine Entails.trans ?_ (sepExists_intro _ oPq)
              rw [pure_eq_emp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8_c, (p_29 : r2.x29 = rb.x29), simdV10To15Eq_upd hsC⟩, emp_sepConj]
              sep_cancel)
          (Reaches.refl _ _ _)

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2d
