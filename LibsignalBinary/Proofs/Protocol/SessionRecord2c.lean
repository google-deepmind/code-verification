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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionRecord2b

/-!
# `SessionRecord::archive_current_state_inner` Top-Level Contract (`P065`, `Protocol.SessionRecord2c`)

Proves `SessionTail320Own` relocation and the top-level `0-sorry` contract
`archive_current_state_inner_atom_ok` (`P065`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord2c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac CalleeSavedPreserved StackBelow
  SepProp SepPersistent Entails Reaches
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  ptsToUninit_add sepImp_mp_symm emp_sepConj sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_merge_uninit
  ptsToU64_pair_eq ofNat64_add_one_ne_zero
  RelocAt reloc_ptsTo reloc_pair reloc_congr
  reloc_vecU8 reloc_vecChain reloc_optChain reloc_optPendingPreKey reloc_optPendingKyber
  pack_rustVecU8Src
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  archiveCurrentStateInnerAtom clearPending promotePrev ProtocolSessionRecordCodecs
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed archiveCurrentStateInnerSpec
  csP065_refl csP065_call csP065_merge
  p065_pop_prev_step p065_clear_pending_step p065_encode_step
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (
  p065_grow_if_full p065_shift_write_drop
)

/-! ## 1. `320`-Byte `SessionStructure` Tail Relocation & Top-Level `P065` Contract -/

@[expose] def SessionTail320Own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block p dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (p + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (p + 0x48#64) dq sd.aliceBaseKey ∗
  RustVecU8Own block (p + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (p + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (p + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (p + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x130#64) dq sd.sessionVersion ∗
  ptsToU32 (p + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (p + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x13c#64) dq sd.localRegistrationId

theorem reloc_sessionTail320 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (sd : ProtoSessionData) :
    RelocAt (fun p => SessionTail320Own block p dq sd) dq 320 := by
  dsimp only [SessionTail320Own]
  have hl32 : ∀ w, (leBytes32 w).length = 4 := fun _ => by simp
  have h1 := reloc_pair (reloc_vecU8 block dq sd.remoteIdentityPublic) (reloc_vecU8 block dq sd.rootKey)
  have h2 := reloc_pair (reloc_pair h1 (reloc_vecChain block dq sd.receiverChains))
    (reloc_vecU8 block dq sd.aliceBaseKey)
  have h3 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h2 (reloc_vecU8 block dq sd.pqRatchetState))
    (reloc_optChain block dq sd.senderChain)) (reloc_optPendingPreKey block dq sd.pendingPreKey))
    (reloc_optPendingKyber block dq sd.pendingKyberPreKey)
  have h4 := reloc_pair (reloc_pair (reloc_pair (reloc_pair h3
    (reloc_ptsTo dq (leBytes32 sd.sessionVersion)))
    (reloc_ptsTo dq (leBytes32 sd.previousCounter)))
    (reloc_ptsTo dq (leBytes32 sd.remoteRegistrationId)))
    (reloc_ptsTo dq (leBytes32 sd.localRegistrationId))
  refine reloc_congr (fun p => ?_) h4
  simp only [hl32, Nat.reduceAdd, sepConj_assoc]; rfl

theorem sessionStructure_eq_head_tail320 (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionStructureOwn block p dq sd =
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own block p dq sd.localIdentityPublic ∗
        SessionTail320Own block (p + 0x18#64) dq sd) := by
  dsimp only [SessionStructureOwn, SessionTail320Own]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- Top-level `0-sorry` contract for `P065` `SessionRecord::archive_current_state_inner`. -/
theorem archive_current_state_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (recPtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr archiveCurrentStateInnerAtom.id) ctx
      (archiveCurrentStateInnerSpec m recPtr prev curr physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded archiveCurrentStateInnerAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_mc := hpl.no_veneers archiveCurrentStateInnerAtom.id 0x044
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [archiveCurrentStateInnerSpec, archiveStackNeed, SessionRecordRawOwn]
  refine reaches_pure_4th fun ⟨hx0, hbnd_curr, hpa_in, hsa_in⟩ => ?_
  subst hx0
  let stRem := Nat.max 320
    (Nat.max (128 + m.freeStackNeed)
      (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)))
  have hp_rec : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (464 + stRem) ∗
      (⌜rb0.x0.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗
        OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr) ∗
      m.Heap physAvail slotsAvail) =
      (⌜rb0.x0.toNat + 368 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (464 + stRem) ∗
          RustVecVecU8Own m.Block rb0.x0 .full prev ∗
          OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr ∗
          m.Heap physAvail slotsAvail)) := by sep_perm
  rw [hp_rec]
  refine Reaches.pure_left fun hrec368 => ?_
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, archiveCurrPhys, archiveCurrSlots, promotePrev, Option.isSome]
    sym_open_inv as ⟨tail336, hnone344, htail336⟩
    sym_stack_alloc 464
    sym_steps to 0x028; sym_branch heq_niche
    sym_steps to 0x198
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_stack_free; sym_ret
    sym_pack_post [physAvail, slotsAvail, tail336]
  | some sd =>
    dsimp only [OptSessionStructureOwn, ArchiveCurrBounded, archiveCurrPhys, archiveCurrSlots,
      promotePrev, Option.isSome] at hbnd_curr hpa_in hsa_in ⊢
    rw [sessionStructure_eq_head_tail320]
    sym_open_inv [RustVecU8Own]
    have hli63 : cap < 2 ^ 63 := ‹_›
    sym_stack_alloc 464
    have hsp_al : (rb0.sp - 464#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 464 ≤ rb0.sp.toNat; omega)]
      change (rb0.sp.toNat - 464) % 16 = 0; omega
    have hf464 : (rb0.sp - 464#64).toNat + 464 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 464 ≤ rb0.sp.toNat; omega)]
      have := rb0.sp.isLt; change (rb0.sp.toNat - 464) + 464 ≤ 2 ^ 64; omega
    have hsd_sp : (rb0.sp - 464#64 + 8#64).toNat + 344 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 464 + stRem - 464 = stRem by omega]
    have hrel336 := reloc_pair
      (reloc_ptsTo .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
      (reloc_sessionTail320 m.Block .full sd) ((rb0.x0 + 0x18#64) + 8#64) (rb0.sp - 464#64 + 16#64)
      (by rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
          simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd]; omega)
    dsimp only at hrel336
    simp only [List.length_append, Carbon.length_leBytes64, Nat.reduceAdd] at hrel336
    rw [show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl,
      show ((rb0.x0 + 0x18#64) + 8#64) + 16#64 = (rb0.x0 + 0x18#64) + 0x18#64 by bv_omega,
      show (rb0.sp - 464#64 + 16#64) + 16#64 = (rb0.sp - 464#64 + 8#64) + 0x18#64 by bv_omega] at hrel336
    have hp_pair : (ptsToU64 (rb0.x0 + 0x18#64 + 8#64) .full bufPtr ∗
        ptsToU64 (rb0.x0 + 0x18#64 + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length)) =
        ptsTo ((rb0.x0 + 0x18#64) + 8#64) .full
          (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) := by
      rw [show rb0.x0 + 0x18#64 + 16#64 = ((rb0.x0 + 0x18#64) + 8#64) + 8#64 by bv_omega]
      exact ptsToU64_pair_eq _ _ _
    sep_rw [Entails.of_eq hp_pair]; sep_rw [hrel336]
    sym_open_inv as ⟨tail336, htail336_len⟩
    rw [show ptsToUninit (rb0.sp - 464#64) 464 =
          ptsToUninit (rb0.sp - 464#64) 400 ∗ ptsToUninit (rb0.sp - 464#64 + 400#64) 64 from
          ptsToUninit_add (addr := rb0.sp - 464#64) (m := 400) (n := 64) (by decide),
      show ptsToUninit (rb0.sp - 464#64) 400 =
          ptsToUninit (rb0.sp - 464#64) 8 ∗ ptsToUninit (rb0.sp - 464#64 + 8#64) 392 from
          ptsToUninit_add (addr := rb0.sp - 464#64) (m := 8) (n := 392) (by decide),
      show (392 : Nat) = 8 + 384 from rfl,
      ptsToUninit_add (addr := rb0.sp - 464#64 + 8#64) (m := 8) (n := 384) (by decide),
      show (384 : Nat) = 336 + 48 from rfl,
      ptsToUninit_add (addr := (rb0.sp - 464#64 + 8#64) + 8#64) (m := 336) (n := 48) (by decide),
      show (48 : Nat) = 24 + 24 from rfl,
      ptsToUninit_add (addr := ((rb0.sp - 464#64 + 8#64) + 8#64) + 336#64) (m := 24) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
    sym_steps to 0x028; sym_branch heq_niche
    · exfalso; rw [ofNat64_add_one_ne_zero hli63] at heq_niche; cases heq_niche
    · sym_steps to 0x044
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full tail336) :=
        AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
          (memcpy_uninit_sym_ok .full tail336 hpl.runtime.sym_memcpy)
      have hpure_mc : tail336.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ∧
          (rb0.sp - 464#64 + 16#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 ∧
          (rb0.x0 + 32#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 336#64)).toNat ≤ 2 ^ 64 := by
        change tail336.length = 336 ∧ (rb0.sp - 464#64 + 16#64).toNat + 336 ≤ 2 ^ 64 ∧
          (rb0.x0 + 32#64).toNat + 336 ≤ 2 ^ 64
        refine ⟨htail336_len, ?_, ?_⟩
        · rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      sym_call hmemcpy
      have hcs0 := csP065_call (csP065_refl _) (csP065_refl _) ‹CalleeSavedPreserved _ rb_ret›
      have hwand_sp : (ptsTo (rb0.sp - 464#64 + 16#64) .full tail336 ∗
          (ptsTo (rb0.sp - 464#64 + 16#64) .full tail336 -∗
            (ptsTo (rb0.sp - 464#64 + 16#64) .full
                (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
              SessionTail320Own m.Block (rb0.sp - 464#64 + 32#64) .full sd))) ⊢
          (ptsToU64 ((rb0.sp - 464#64 + 8#64) + 8#64) .full bufPtr ∗
            ptsToU64 ((rb0.sp - 464#64 + 8#64) + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗
            SessionTail320Own m.Block (rb0.sp - 464#64 + 32#64) .full sd) := by
        refine Entails.trans (sepImp_mp_symm _ _) ?_
        rw [← ptsToU64_pair_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; exact Entails.rfl
      sep_rw [hwand_sp]
      rw [show ptsTo (rb0.sp - 464#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 cap)) =
        ptsToU64 (rb0.sp - 464#64 + 8#64) .full (BitVec.ofNat 64 cap) from rfl]
      have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := rb0.sp - 464#64 + 8#64) (bufPtr := bufPtr)
        (dq := .full) (cap := cap) (bs := sd.localIdentityPublic)
        ⟨by omega, ‹_›, hli63, ‹_›, ‹_›⟩
      simp only [↓reduceIte] at hpack_li
      sep_rw [hpack_li]
      have hst320 : 320 ≤ stRem := Nat.le_max_left _ _
      have hst_free128 : 128 + m.freeStackNeed ≤ stRem :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hst_alloc : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stRem :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hst_free : m.freeStackNeed ≤ stRem := by omega
      have hst_enc : Nat.max 320 m.mallocStackNeed ≤ stRem :=
        Nat.max_le.mpr ⟨hst320,
          Nat.le_trans (Nat.le_max_left m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
            (Nat.le_trans (Nat.le_add_left _ 112) hst_alloc)⟩
      sym_bind_regs rbPre1
      have hs1 := p065_pop_prev_step m physAvail slotsAvail stRem hpl hcode hrt hm
        (rb0.sp - 464#64) rb0.x0 rb0 rbPre1 hsp_al hst_free prev rfl rfl
        (csP065_merge (csP065_refl _) hcs0)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
      sym_open_inv as ⟨rb1, hsp1, hx29_1, hx19_1, hx22_1, hx23_1, hx28_1, hcs1⟩
      dsimp only [SessionTail320Own]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hs2 := p065_clear_pending_step m physAvail slotsAvail stRem hpl hcode hrt hm
        (rb0.sp - 464#64) rb0 rb1 hsp_al hst_free hsd_sp sd.pendingPreKey sd.pendingKyberPreKey
        hsp1 hcs1
      refine reaches_bind_framed
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) hs2 ?_
      sym_open_inv as ⟨rb2, hsp2, hx29_2, hx19_2, hx22_2, hx23_2, hx28_2, hx0_2, hcs2⟩
      have hfold_sd1 :
          (RustVecU8Own m.Block (rb0.sp - 464#64 + 8#64) .full sd.localIdentityPublic ∗
            RustVecU8Own m.Block (rb0.sp - 464#64 + 32#64) .full sd.remoteIdentityPublic ∗
            RustVecU8Own m.Block (rb0.sp - 464#64 + 56#64) .full sd.rootKey ∗
            VecProtoChainOwn m.Block (rb0.sp - 464#64 + 80#64) .full sd.receiverChains ∗
            RustVecU8Own m.Block (rb0.sp - 464#64 + 104#64) .full sd.aliceBaseKey ∗
            RustVecU8Own m.Block (rb0.sp - 464#64 + 128#64) .full sd.pqRatchetState ∗
            OptProtoChainOwn m.Block (rb0.sp - 464#64 + 152#64) .full sd.senderChain ∗
            OptPendingPreKeyOwn m.Block ((rb0.sp - 464#64 + 8#64) + 0xf8#64) .full none ∗
            OptPendingKyberOwn m.Block ((rb0.sp - 464#64 + 8#64) + 0x128#64) .full none ∗
            ptsToU32 (rb0.sp - 464#64 + 336#64) .full sd.sessionVersion ∗
            ptsToU32 (rb0.sp - 464#64 + 340#64) .full sd.previousCounter ∗
            ptsToU32 (rb0.sp - 464#64 + 344#64) .full sd.remoteRegistrationId ∗
            ptsToU32 (rb0.sp - 464#64 + 348#64) .full sd.localRegistrationId) ⊢
          SessionStructureOwn m.Block (rb0.sp - 464#64 + 8#64) .full (clearPending sd) := by
        dsimp only [SessionStructureOwn, clearPending]
        rw [pure_eq_emp hsd_sp, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
      sep_rw [hfold_sd1]
      have hx29_eq : rb2.x29 = rb0.sp - 464#64 + 400#64 := hx29_2.trans hx29_1
      have hs3 := p065_encode_step m codecs physAvail slotsAvail stRem hpl hcode hsess hrt hm
        (rb0.sp - 464#64) rb0 rb2 hsp_al hst_enc (by omega)
        (clearPending sd) rfl hbnd_curr (by omega) (by omega)
        hsp2 hx29_eq hx0_2 hcs2
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
      sym_open_inv as ⟨rb3, encCap, encBuf, pa1, sa1,
        hsp3, hx29_3, hx19_3, hx21_3, hx22_3, hx23_3, hx28_3, hcs3, hpa1, hsa1⟩
      let prev1 := if 40 ≤ prev.length then prev.dropLast else prev
      have hx19_eq : rb3.x19 = rb0.x0 := hx19_3.trans (hx19_2.trans hx19_1)
      have hx23_eq : rb3.x23 = BitVec.ofNat 64 prev1.length := hx23_3.trans (hx23_2.trans hx23_1)
      have hs4a := p065_grow_if_full m pa1 sa1 stRem hpl hcode hrt hm
        (rb0.sp - 464#64) rb0.x0 rb0 rb3 hsp_al hst_alloc (by omega)
        hrec_nz hrec_al prev1 encCap (encodeSessionStructure (clearPending sd)).length encBuf
        (by omega) (by omega) hsp3 hx29_3 hx19_eq hx21_3 hx23_eq hcs3
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs4a ?_
      sym_open_inv as ⟨rb4, newCap, newBuf, pa2, sa2,
        hsp4, hx29_4, hx19_4, hx21_4, hx22_4, hx23_4, hx28_4, hcs4,
        hhdr24, hlt_cap, hnew63, hnew24_63, hnewNe, hnewAl, hnewBnd, hpa2, hsa2⟩
      have hs4b := p065_shift_write_drop m hmemmove pa2 sa2 stRem hpl hcode halloc hrt hm
        (rb0.sp - 464#64) rb0.x0 newBuf rb0 rb4 hsp_al hst_free128 (by omega)
        prev1 newCap encCap encBuf (clearPending sd)
        hhdr24 hlt_cap hnew63 hnew24_63 hnewNe hnewAl hnewBnd
        hsp4 hx29_4 hx19_4 hx21_4 hx23_4 hcs4
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs4b ?_
      sym_open_inv as ⟨rb5, hsp5, hx29_5, hx22_5, hx28_5, hcs5⟩
      have hx22_eq : rb5.x22 = BitVec.ofNat 64 cap :=
        hx22_5.trans (hx22_4.trans (hx22_3.trans (hx22_2.trans hx22_1)))
      have hx28_eq : rb5.x28 = rb0.x28 :=
        hx28_5.trans (hx28_4.trans (hx28_3.trans (hx28_2.trans hx28_1)))
      have hr5 : rb5 = { rb5 with
          sp := rb0.sp - 464#64, x29 := rb0.sp - 464#64 + 400#64,
          x22 := BitVec.ofNat 64 cap, x28 := rb0.x28 } := by
        cases rb5; dsimp only at *; rw [hsp5, hx29_5, hx22_eq, hx28_eq]
      rw [hr5]
      rcases hcs5 with ⟨hx24, hx25, hx26, hx27, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      sym_steps to 0x198
      refine reaches_merge_uninit (rb0.sp - 464#64) 8 344 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.sp - 464#64) 352 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.sp - 464#64) 376 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      rw [show stRem = 464 + stRem - 464 by omega]
      sym_stack_free; sym_ret
      have hnone344 : (rb0.x0 + 24#64).toNat + 344 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      sym_pack_post [pa2, sa2, tail336]

end LibsignalBinary.Proofs.Protocol.SessionRecord2c
