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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChain1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup

/-!
# `spqr::send::<Coins>` Chain Stage 1b: `Chain::from_pb`, `VN` Join, & `0x0d1c..0x0d60` (`Cli.SpqrSendChain2`)

Proves `0-sorry` Stage 1b Arm A (`0x0c84..0x0d60`: `Chain::from_pb` + `0x0d1c..0x0d60` join) and the
`chain_from_version_negotiation` `Ok(ch0)` continuation (`0x0e1c..0x0d60`) of `spqrSendCoinsAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChain2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU32 ptsToU64
  ptsToUninit regsOwn StackBelow Reaches ptsTo_append sepConj_assoc sepConj_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version Chain ChainPB VersionNegotiationPB
  PqRatchetState V1Send spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith
  pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates send)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ChainEpochSliceOwn VecDequeChainEpochOwn
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  MessageOwn SpqrErrorOwn ChainResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter
  optAllocPhysCost optAllocSlotsCost chainFromPbSpec_frameX16 chainFromPbSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_ptsTo relocatable_ptsToU32
  relocatable_ptsToU64 relocatable_spqrByteVecOwn relocatable_optChainPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk reaches_forget_ptsTo reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved SavedCalleeRegsOwn
  ChainSlotAt0x60 SendExitPost SendDropExitAt11fc)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (Chain0Reached sendAfterStates_chainFromPb_err
  chainFromVn_links_len sendAfterChain0Cost sendChainPhysNeed sendChainSlotsNeed
  sendChainCalleeStack sendChainCalleeStack_bounds ofNat64_ne_niche)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code leBytes64_word64_exact
  leBytes128_word128_exact spqrErrorOwn_to_raw24 OptEsMovedRest reaches_forget_messageOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_to_ctx_regs reaches_entails_at
  simdCalleeSaved_step cleanup_0f14_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendChain1 (SendChainAt0d60 chainSub0c80Atom chainSub0c80Atom_ok
  regsOwn_set_sp_x25_x26 reaches_to_subCtx reaches_sub_pull reaches_sub_entails reaches_exit_sub
  add_one_eq_zero_iff_niche merge_5x16_eq split_80_into_5x16 split_24_into_16_8 split_80_chain_src
  reshuffle_56_at leBytes128_readSlice_drop_eq leBytes128_readSlice_exact leBytes64_readSlice_exact)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (checkSubCodeAtom shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers liftSymOk reaches_with_subAtom)

attribute [local irreducible]
  CliSpqrSendLoadedCtx coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter
  send sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

attribute [local simp] chainFromPbSpec_frameX16 chainFromPbSpec_frameX30

/-! ## 1. Unpackers & Sub-Atom `0x1240..0x124c` -/

@[expose] def chainSub1240Atom : CodeAtom :=
  { id := { unit := "__spqr_send_chain_sub", idx := 0x1240 }, align := 4,
    bytes := [0xe0#8, 0x67#8, 0xc1#8, 0x3d#8, 0xe8#8, 0xd3#8, 0x42#8, 0xf9#8, 0x33#8, 0xff#8, 0xff#8, 0x17#8],
    relocs := [] }

theorem chainSub1240Atom_ok : checkSubCodeAtom spqrSendCoinsAtom chainSub1240Atom 0x1240 = true := by decide

theorem reaches_peek_optVn_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option VersionNegotiationPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptVersionNegotiationPBOwn block p .full opt ∗ R)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w = vecNoneNicheWord ↔ opt = none) →
      (ptsToU64 p .full w ∗ rest ⊢ OptVersionNegotiationPBOwn block p .full opt) →
      Reaches onExit pc ((ptsToU64 p .full w ∗ rest) ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbd => ?_
    refine Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord (ptsTo (p + 8#64) .full tail) ⟨fun _ => rfl, fun _ => rfl⟩ ?_)
    dsimp only [OptVersionNegotiationPBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hbd (by sep_perm)
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn]; unfold VersionNegotiationPBOwn SpqrByteVecOwn RustVecU8Own
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hvn_bd => ?_
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ cap bufPtr, _) ∗ _) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hv_bd => ?_
    have hne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche hv_bd.2.2.1
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (hk (BitVec.ofNat 64 cap) _
      ⟨fun h => False.elim (hne h), fun h => by cases h⟩ ?_)
    dsimp only [OptVersionNegotiationPBOwn]; unfold VersionNegotiationPBOwn SpqrByteVecOwn RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left hvn_bd ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ _) ∗ _) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hv_bd (by sep_perm)

theorem chainOwn_unpack_word0_and_80 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ch : Chain) (_hbnd : ptr.toNat + 0x58 ≤ 2 ^ 64) :
    ChainOwn block ptr .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (bs80 : List (BitVec 8)) (H : SepProp),
        ⌜w0 ≠ vecNoneNicheWord ∧ bs80.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ H) ⊢ ChainOwn block dst .full ch)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bs80 ∗ H := by
  unfold ChainOwn VecDequeChainEpochOwn
  apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro ⟨_, hpad⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap'
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head'
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr'
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hvd'
  have hne' : BitVec.ofNat 64 cap' ≠ vecNoneNicheWord := ofNat64_ne_niche (by have := hvd'.2.2.1; omega)
  have hr80 : Relocatable 80 (fun q =>
      ptsToU64 q .full bufPtr' ∗ ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 head') ∗
      ptsToU64 (q + 16#64) .full (BitVec.ofNat 64 ch.links.length) ∗
      SpqrByteVecOwn block (q + 24#64) .full ch.nextRoot ∗
      ptsToU64 (q + 48#64) .full ch.currentEpoch ∗ ptsToU64 (q + 56#64) .full ch.sendEpoch ∗
      ptsToU32 (q + 64#64) .full ch.params.maxJump ∗ ptsToU32 (q + 68#64) .full ch.params.maxOooKeys ∗
      ptsToU32 (q + 72#64) .full ch.dir.toI32 ∗ ptsTo (q + 76#64) .full pad) := by
    have r := (relocatable_ptsToU64 bufPtr').seq ((relocatable_ptsToU64 (BitVec.ofNat 64 head')).seq
      ((relocatable_ptsToU64 (BitVec.ofNat 64 ch.links.length)).seq
      ((relocatable_spqrByteVecOwn block ch.nextRoot).seq ((relocatable_ptsToU64 ch.currentEpoch).seq
      ((relocatable_ptsToU64 ch.sendEpoch).seq ((relocatable_ptsToU32 ch.params.maxJump).seq
      ((relocatable_ptsToU32 ch.params.maxOooKeys).seq ((relocatable_ptsToU32 ch.dir.toI32).seq
       (relocatable_ptsTo pad hpad)))))))))
    refine Relocatable.congr (fun q _ => ⟨?_, ?_⟩) r <;> { refine Entails.of_eq ?_; simp only [BitVec.add_assoc]; rfl }
  let Hbuf :=
    if cap' = 0 then emp
    else if head' + ch.links.length ≤ cap' then
      ChainEpochSliceOwn block (bufPtr' + BitVec.ofNat 64 (head' * 112)) .full ch.links ∗
      (if Dfrac.full = .full then ptsToUninit bufPtr' (head' * 112) ∗
         ptsToUninit (bufPtr' + BitVec.ofNat 64 ((head' + ch.links.length) * 112))
           ((cap' - (head' + ch.links.length)) * 112) ∗ block bufPtr' (cap' * 112) else emp)
    else
      let firstLen := cap' - head'; let wrapLen := ch.links.length - firstLen
      ChainEpochSliceOwn block (bufPtr' + BitVec.ofNat 64 (head' * 112)) .full (ch.links.take firstLen) ∗
      ChainEpochSliceOwn block bufPtr' .full (ch.links.drop firstLen) ∗
      (if Dfrac.full = .full then
         ptsToUninit (bufPtr' + BitVec.ofNat 64 (wrapLen * 112)) ((head' - wrapLen) * 112) ∗
         block bufPtr' (cap' * 112) else emp)
  have h80_at := hr80 (ptr + 8#64) (by bv_omega); dsimp only at h80_at; simp only [BitVec.add_assoc] at h80_at
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ptr + 8#64) .full bufPtr' ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 head') ∗
     ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 ch.links.length) ∗ SpqrByteVecOwn block (ptr + 32#64) .full ch.nextRoot ∗
     ptsToU64 (ptr + 56#64) .full ch.currentEpoch ∗ ptsToU64 (ptr + 64#64) .full ch.sendEpoch ∗
     ptsToU32 (ptr + 72#64) .full ch.params.maxJump ∗ ptsToU32 (ptr + 76#64) .full ch.params.maxOooKeys ∗
     ptsToU32 (ptr + 80#64) .full ch.dir.toI32 ∗ ptsTo (ptr + 84#64) .full pad) ∗
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap') ∗ Hbuf)) (Entails.trans (sepConj_mono_left _ h80_at) ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs80
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro Ht
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨hbs80, hpack80⟩
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap'))
  refine Entails.trans ?_ (sepExists_intro _ bs80); refine Entails.trans ?_ (sepExists_intro _ (Ht ∗ Hbuf))
  refine pure_sepConj_intro_left ⟨hne', hbs80, ?_⟩ (by sep_perm)
  intro dst hdst
  have hdst80 := hpack80 (dst + 8#64) (by bv_omega); simp only [BitVec.add_assoc] at hdst80
  refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap') ∗
    ((ptsTo (dst + 8#64) .full bs80 ∗ Ht) ∗ Hbuf))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdst80)) ?_)
  dsimp only [Hbuf]
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 dst .full (BitVec.ofNat 64 cap') ∗
    ptsToU64 (dst + 8#64) .full bufPtr' ∗ ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 head') ∗
    ptsToU64 (dst + 24#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Hbuf) ∗ _) (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap'); refine Entails.trans ?_ (sepExists_intro _ head')
  refine Entails.trans ?_ (sepExists_intro _ bufPtr')
  exact pure_sepConj_intro_left ⟨by bv_omega, hvd'.2⟩ (by dsimp only [Hbuf]; sep_perm)

private theorem cset_eq_x21_or_x20 (x21 : BitVec 64) :
    x21 = vecNoneNicheWord ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (x21 + 1#64 != 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
         else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := by
  by_cases h : x21 = vecNoneNicheWord
  · exact Or.inl h
  · right; have hne : (x21 + 1#64 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq; exact h ((add_one_eq_zero_iff_niche x21).mp (beq_iff_eq.mpr heq))
    simp [hne]

/-! ## 2. Shared `0x0d1c..0x0d60` Join Block (`step_0d1c_to_0d60_ok`) -/

private theorem split_uninit_0d1c (sp : BitVec 64) :
    ptsToUninit (sp + 0x530#64) (0xe20 - 0x530) =
      (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 8 ∗ ptsToUninit (sp + 0x598#64) 16 ∗
       ptsToUninit (sp + 0x5a8#64) 16 ∗ ptsToUninit (sp + 0x5b8#64) 16 ∗ ptsToUninit (sp + 0x5c8#64) 16 ∗
       ptsToUninit (sp + 0x5d8#64) 16 ∗ ptsToUninit (sp + 0x5e8#64) (0xde0 - 0x5e8) ∗ ptsToUninit (sp + 0xde0#64) 16 ∗
       ptsToUninit (sp + 0xdf0#64) 16 ∗ ptsToUninit (sp + 0xe00#64) 16 ∗ ptsToUninit (sp + 0xe10#64) 16) := by
  rw [show (0xe20 - 0x530 : Nat) = 0x60 + (8 + (16 + (16 + (16 + (16 + (16 + ((0xde0 - 0x5e8) + (16 + (16 + (16 + 16)))))))))) from rfl]
  (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem merge_uninit_0d60 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x5e8#64) (0xde0 - 0x5e8) ∗ ptsToUninit (sp + 0xde0#64) 16 ∗ ptsToUninit (sp + 0xdf0#64) 16 ∗
     ptsToUninit (sp + 0xe00#64) 16 ∗ ptsToUninit (sp + 0xe10#64) 16 ∗ ptsToUninit (sp + 0xe20#64) 16 ∗
     ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30)) = ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) := by
  symm; rw [show (0x1bc0 - 0x5e8 : Nat) = (0xde0 - 0x5e8) + (16 + (16 + (16 + (16 + (16 + (0x1bc0 - 0xe30)))))) from rfl]
  (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 400000 in
theorem step_0d1c_to_0d60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape esBs16 bs80 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa0 sa0 : Nat}
    {rb0 rJ : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {ch0 : Chain} {w0 : BitVec 64} {Hch : SepProp} {post : BitVec 64 → SepProp}
    (hsp_eq : rJ.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rJ)
    (hx19 : rJ.x19 = sretPtr) (hx22 : rJ.x22 = sOut.msg.epoch)
    (hx25 : rJ.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rJ.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rJ.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rJ.x29 = rb0.sp - 0x60#64)
    (hx8 : rJ.x8 = w0) (hbs80 : bs80.length = 80)
    (hq0 : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0))
    (hq1 : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16))
    (hq3 : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32))
    (hq2 : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48))
    (hpackCh : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bs80 ∗ Hch) ⊢ ChainOwn m.Block dst .full ch0)
    (hes16 : esBs16.length = 16) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hch0 : Chain0Reached F stPb ch0) (hmax : 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hpa0_le : sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
      (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 ≤ pa0)
    (hsa0_le : sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
      (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 ≤ sa0)
    (hpa0_rem : physAvail - physNeed ≤ pa0 - sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys
      optAllocPhysCost (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0)
    (hsa0_rem : slotsAvail - slotsNeed ≤ sa0 - sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots
      optAllocSlotsCost (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0)
    (hk : ∀ (rbOut : MachineRegs) (ch : Chain), Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rbOut stPb sOut ch) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d1c#64)
      (ctx ∗ regsOwn rJ ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rJ.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) (0xe20 - 0x530) ∗
        ptsTo (sp + 0xe20#64) .full (leBytes128 (word128OfBytesLE bs80 64)) ∗
        ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) ∗ Hch ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
        OptEsMovedRest m.Block rJ.x21 rJ.x27 esBs16 sOut.key ∗
        ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa0 sa0) post := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrJ : regsOwn rJ = regsOwn { rJ with sp := sp, x8 := w0, x25 := sp + 0x550#64 } := by
    congr 1; cases rJ; dsimp only at hsp_eq hx8 hx25 ⊢; subst hsp_eq hx8 hx25; rfl
  rw [hrJ, split_uninit_0d1c sp]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x9c hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0xe0
  refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d60#64
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rbOut
  refine reaches_forget_ptsTo (sp + 0xde0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xdf0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe00#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe10#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xe20#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  have hm_ch :
      (ptsTo (sp + 0x590#64) .full (leBytes64 w0) ∗ ptsTo (sp + 0x598#64) .full (leBytes128 (word128OfBytesLE bs80 0)) ∗
       ptsTo (sp + 0x5a8#64) .full (leBytes128 (word128OfBytesLE bs80 16)) ∗ ptsTo (sp + 0x5b8#64) .full (leBytes128 (word128OfBytesLE bs80 32)) ∗
       ptsTo (sp + 0x5c8#64) .full (leBytes128 (word128OfBytesLE bs80 48)) ∗ ptsTo (sp + 0x5d8#64) .full (leBytes128 (word128OfBytesLE bs80 64)) ∗ Hch) ⊢
      ChainOwn m.Block (sp + 0x590#64) .full ch0 := by
    have m5 := merge_5x16_eq (sp + 0x598#64) hbs80; simp only [BitVec.add_assoc] at m5
    have hdst := hpackCh (sp + 0x590#64) (by dsimp [sp]; bv_omega)
    rw [show (sp + 0x590#64) + 8#64 = sp + 0x598#64 by bv_omega] at hdst
    change (ptsToU64 (sp + 0x590#64) .full w0 ∗ _) ⊢ _; exact Entails.trans (by sep_rw [Entails.of_eq m5]; sep_perm) hdst
  have h5e8 := Entails.of_eq (merge_uninit_0d60 sp)
  refine Reaches.mono_pre ?_ (hk rbOut ch0)
  dsimp only [SendChainAt0d60, rbOut]; simp only [hq0, hq1, hq2, hq3]; refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ pa0); refine Entails.trans ?_ (sepExists_intro _ sa0)
  refine pure_sepConj_intro_left ⟨rfl, hsp0_al, hsp0_bnd, hsimd, hx19, hx22, hx26, hx28, hx29, trivial,
    cset_eq_x21_or_x20 rJ.x21, hes16, hsret_al, hsret_bnd, hch0, hmax, heq_send, hnp, hpa0_le, hsa0_le, hpa0_rem, hsa0_rem⟩ ?_
  dsimp only [sp] at hm_ch h5e8 ⊢; sep_rw [hm_ch, h5e8]; sep_perm

/-! ## 3. Arm A (`0x0c84..0x0d60`: `stPb.chain = some cPb`) -/

private theorem split_uninit_0c84 (sp : BitVec 64) :
    ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) =
      (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
       ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗
       ptsToUninit (sp + 0x5e0#64) (0x1060 - 0x5e0) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗
       ptsToUninit (sp + 0x1078#64) (0x1260 - 0x1078) ∗ ptsToUninit (sp + 0x1260#64) 0x58 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
  rw [show (0x1bc0 - 0x530 : Nat) = 0x60 + (16 + (16 + (16 + (16 + (16 + ((0x1060 - 0x5e0) + (16 + (8 + ((0x1260 - 0x1078) + (0x58 + (0x1bc0 - 0x12b8))))))))))) from rfl]
  (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

private theorem split_uninit_0cd4 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 80 ∗ ptsToUninit (sp + 0x5e0#64) (0x1060 - 0x5e0)) =
    (ptsToUninit (sp + 0x530#64) (0xd40 - 0x530) ∗ ptsToUninit (sp + 0xd40#64) 16 ∗ ptsToUninit (sp + 0xd50#64) 8 ∗
     ptsToUninit (sp + 0xd58#64) 16 ∗ ptsToUninit (sp + 0xd68#64) 16 ∗ ptsToUninit (sp + 0xd78#64) 16 ∗ ptsToUninit (sp + 0xd88#64) 8 ∗
     ptsToUninit (sp + 0xd90#64) (0xe20 - 0xd90) ∗ ptsToUninit (sp + 0xe20#64) 16 ∗ ptsToUninit (sp + 0xe30#64) (0x1060 - 0xe30)) := by
  trans ptsToUninit (sp + 0x530#64) (0x1060 - 0x530)
  · symm; rw [show (0x1060 - 0x530 : Nat) = 0x60 + (80 + (0x1060 - 0x5e0)) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  · rw [show (0x1060 - 0x530 : Nat) = (0xd40 - 0x530) + (16 + (8 + (16 + (16 + (16 + (8 + ((0xe20 - 0xd90) + (16 + (0x1060 - 0xe30))))))))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 400000 in
theorem step_chain_from_pb_0c84_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape esBs16 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack physMid slotsMid : Nat}
    {rb0 rb1 : MachineRegs} {stPb : PqRatchetState} {cPb : ChainPB} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hsp_eq : rb1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb1)
    (hx19 : rb1.x19 = sretPtr) (hx22 : rb1.x22 = sOut.msg.epoch)
    (hx25 : rb1.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb1.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb1.x29 = rb0.sp - 0x60#64)
    (hx23_ne : rb1.x23 ≠ vecNoneNicheWord) (hch_some : stPb.chain = some cPb) (hes16 : esBs16.length = 16)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
    (hch_max : ∀ ch0, Chain.fromPb cPb = .ok ch0 → 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hcp_le : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ physMid)
    (hcs_le : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ slotsMid)
    (hpa_rem : physAvail - physNeed ≤ physMid - sendChainPhysNeed F B encodePhysNeed stPb sOut)
    (hsa_rem : slotsAvail - slotsNeed ≤ slotsMid - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut)
    (hdrop_exit : ∀ rbExit : MachineRegs, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
      (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hk : ∀ (rbOut : MachineRegs) (ch0 : Chain), Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rbOut stPb sOut ch0)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c84#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) ∗
        ptsTo (sp + 0x1bc0#64) .full esBs16 ∗ OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 sOut.key ∗
        ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap physMid slotsMid)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven34 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x34
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsn := sendChainCalleeStack_bounds hcal_sn
  have hfp_sn : 256 + m.freeStackNeed ≤ calleeStack := hsn.1
  have h1260_bnd : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [hch_some]
  refine reaches_entails_at (OptChainPBOwn m.Block (sp + 0x60#64) .full (some cPb)) _
    (by sep_frame; exact Entails.rfl)
    (relocatable_optChainPBOwn m.Block (some cPb) (sp + 0x60#64) (by dsimp [sp]; bv_omega)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bsCpb => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hcpb => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbsCpb80, hpackCpb⟩ => ?_
  rw [split_80_into_5x16 (sp + 0x60#64) hbsCpb80, split_uninit_0c84 sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrb1 : regsOwn rb1 = regsOwn { rb1 with sp := sp } := by
    congr 1; cases rb1; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb1]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x04 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x34
  have hm590 :
      (ptsTo (sp + 0x590#64) .full (leBytes128 (word128OfBytesLE bsCpb 0)) ∗
       ptsTo (sp + 0x5a0#64) .full (leBytes128 (word128OfBytesLE bsCpb 16)) ∗
       ptsTo (sp + 0x5b0#64) .full (leBytes128 (word128OfBytesLE bsCpb 32)) ∗
       ptsTo (sp + 0x5c0#64) .full (leBytes128 (word128OfBytesLE bsCpb 48)) ∗
       ptsTo (sp + 0x5d0#64) .full (leBytes128 (word128OfBytesLE bsCpb 64)) ∗ Hcpb) ⊢
      ChainPBOwn m.Block (sp + 0x590#64) .full cPb := by
    have m5 := merge_5x16_eq (sp + 0x590#64) hbsCpb80; simp only [BitVec.add_assoc] at m5
    exact Entails.trans (by sep_rw [Entails.of_eq m5]; sep_perm) (hpackCpb (sp + 0x590#64) (by dsimp [sp]; bv_omega))
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hm590 ?_
  refine reaches_forget_ptsTo (sp + 0x60#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x70#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x80#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0x90#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
    (reaches_forget_ptsTo (sp + 0xa0#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_))))
  have hslot60 : (ptsToUninit (sp + 0x60#64) 16 ∗ ptsToUninit (sp + 0x70#64) 16 ∗ ptsToUninit (sp + 0x80#64) 16 ∗
      ptsToUninit (sp + 0x90#64) 16 ∗ ptsToUninit (sp + 0xa0#64) 16) = ChainSlotAt0x60 m.Block sp rb1.x23 := by
    dsimp only [ChainSlotAt0x60]; simp only [hx23_ne, ↓reduceIte]; symm
    rw [show (0x50 : Nat) = 16 + (16 + (16 + (16 + 16))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  refine reaches_entails_at _ (ChainSlotAt0x60 m.Block sp rb1.x23) (by sep_frame; exact Entails.rfl) (Entails.of_eq hslot60) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_from_pb_ok (sp + 0x590#64) (sp + 0x1260#64) cPb physMid slotsMid))
  have hsimd2 := simdCalleeSaved_step hsimd ‹Carbon.CalleeSavedPreserved _ _›
  sym_bind_regs rFp
  rw [regsOwn_set_sp_x25_x26 rFp sp (sp + 0x550#64) (sp + 0x1260#64) (by dsimp [rFp])
    (by dsimp [rFp]; exact hx25) (by dsimp [rFp]; exact hx26)]
  cases hfp : Chain.fromPb cPb with
  | error err =>
    refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (ChainResultOwn m.Block (sp + 0x1260#64) .full (.error err))
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    dsimp only [ChainResultOwn]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail56 => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, htail56⟩ => ?_
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (spqrErrorOwn_to_raw24 ((sp + 0x1260#64) + 8#64) err) ?_
    refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ bs, _)
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun errBs => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun herr24 => ?_
    rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
        show (sp + 0x1260#64) + 0x20#64 = sp + 0x1280#64 by bv_omega,
        split_24_into_16_8 (sp + 0x1268#64) herr24,
        show (sp + 0x1268#64) + 0x10#64 = sp + 0x1278#64 by bv_omega]
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x50; sym_branch _hbr; sym_steps to 0x294
    refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0f14#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    sym_bind_regs rErr
    refine reaches_forget_u64 (sp + 0x1260#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [herr24])
      (reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [herr24])
      (reaches_forget_ptsTo (sp + 0x1280#64) 56 (by sep_frame; exact Entails.rfl) htail56
      (reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0x1070#64) 8 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16
      (reaches_forget_messageOwn (sp + 0x1d70#64) sOut.msg (by sep_frame; exact Entails.rfl) ?_)))))))
    have hm530 : ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) =
        (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 80 ∗ ptsToUninit (sp + 0x5e0#64) (0x1060 - 0x5e0) ∗
         ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗ ptsToUninit (sp + 0x1078#64) (0x1260 - 0x1078) ∗
         ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗ ptsToUninit (sp + 0x1278#64) 8 ∗
         ptsToUninit (sp + 0x1280#64) 56 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 0x30 ∗ ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
      rw [show (0x1f20 - 0x530 : Nat) = 0x60 + (80 + ((0x1060 - 0x5e0) + (16 + (8 + ((0x1260 - 0x1078) + (8 + (16 + (8 + (56 +
            ((0x1bc0 - 0x12b8) + (16 + ((0x1d70 - 0x1bd0) + (0x30 + (0x1f20 - 0x1da0)))))))))))))) from rfl]
      (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hq0_err : leBytes128 rErr.simd.v0 = errBs.take 16 := by dsimp [rErr]; exact leBytes128_readSlice_exact (by simp [herr24])
    have hx8_err : leBytes64 rErr.x8 = errBs.drop 16 := by dsimp [rErr]; exact leBytes64_readSlice_exact (by simp [herr24])
    have hres_err := heq_send.trans (sendAfterStates_chainFromPb_err hch_some hfp)
    have hcost0 : sendChainPhysNeed F B encodePhysNeed stPb sOut = 0 ∧
        sendChainSlotsNeed F B encodeSlotsNeed stPb sOut = 0 := by simp [sendChainPhysNeed, sendChainSlotsNeed, hch_some, hfp]
    refine Reaches.mono_pre ?_
      (cleanup_0f14_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 errBs physAvail slotsAvail physNeed slotsNeed calleeStack physMid slotsMid
        rb0 rErr stPb sOut.state sOut.key err rfl hsp0_al hsp0_bnd
        (by dsimp [rErr]; exact hsimd2) (by dsimp [rErr, rFp]; exact hx19) hsret_bnd
        herr24 hq0_err hx8_err hres_err (by omega) (by omega) hsn.2.2.1 hdrop_exit)
    dsimp only [rErr, rFp, sp] at hm530 ⊢; rw [hm530]; sep_perm
  | ok ch0 =>
    dsimp only [ChainResultOwn]
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (chainOwn_unpack_word0_and_80 m.Block (sp + 0x1260#64) ch0 h1260_bnd) ?_
    refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ w0 bs80 H, _)
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs80 => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hch => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hw0_ne, hbs80, hpackCh⟩ => ?_
    rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega, split_80_chain_src (sp + 0x1268#64) hbs80]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (Entails.of_eq (split_uninit_0cd4 sp)) ?_
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x50; sym_branch hbeq
    · exfalso; exact hw0_ne ((add_one_eq_zero_iff_niche w0).mp (by simpa using hbeq))
    · sym_steps to 0x80
      have h56_eq :
          (ptsTo (sp + 0xd58#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 24).take 16) 0 16) 0)) ∗
           ptsTo (sp + 0xd68#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 40).take 16) 0 16) 0)) ∗
           ptsTo (sp + 0xd78#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 56).take 16) 0 16) 0)) ∗
           ptsTo (sp + 0xd88#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (bs80.drop 72) 0 8) 0))) =
          (ptsTo (sp + 0xd58#64) .full ((bs80.drop 24).take 8) ∗ ptsTo (sp + 0xd60#64) .full ((bs80.drop 32).take 16) ∗
           ptsTo (sp + 0xd70#64) .full ((bs80.drop 48).take 16) ∗ ptsTo (sp + 0xd80#64) .full (bs80.drop 64)) := by
        rw [leBytes128_readSlice_exact (by simp [hbs80]), leBytes128_readSlice_exact (by simp [hbs80]),
            leBytes128_readSlice_exact (by simp [hbs80]), leBytes64_readSlice_exact (by simp [hbs80])]
        simpa only [BitVec.add_assoc, BitVec.reduceAdd] using reshuffle_56_at (sp + 0xd58#64) hbs80
      refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (Entails.of_eq h56_eq) ?_
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x98
      have hd50_merge :
          (ptsTo (sp + 0xd50#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 16).take 8) 0 8) 0)) ∗
           ptsTo (sp + 0xd58#64) .full ((bs80.drop 24).take 8)) =
          ptsTo (sp + 0xd50#64) .full ((bs80.drop 16).take 16) := by
        rw [leBytes64_readSlice_exact (by simp [hbs80])]
        have hc : (bs80.drop 16).take 16 = (bs80.drop 16).take 8 ++ (bs80.drop 24).take 8 := by
          (conv_lhs => rw [← List.take_append_drop 8 ((bs80.drop 16).take 16)])
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
        rw [hc]
        have ha := (ptsTo_append (addr := sp + 0xd50#64) (dq := .full)
          (bs1 := (bs80.drop 16).take 8) (bs2 := (bs80.drop 24).take 8) (by simp [hbs80])).symm
        rwa [show ((bs80.drop 16).take 8).length = 8 by simp [hbs80], show (sp + 0xd50#64) + 8#64 = sp + 0xd58#64 by bv_omega] at ha
      refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (Entails.of_eq hd50_merge) ?_
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x9c
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d1c#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      sym_bind_regs rJ
      refine reaches_forget_ptsTo (sp + 0xd40#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
        (reaches_forget_ptsTo (sp + 0xd50#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0xd60#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0xd70#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0xd80#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x1060#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
        (reaches_forget_ptsTo (sp + 0x1070#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_))))))
      refine reaches_forget_u64 (sp + 0x1260#64) w0 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
        (reaches_forget_ptsTo (sp + 0x12b0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
      have hm_lo : ptsToUninit (sp + 0x530#64) (0xe20 - 0x530) =
          (ptsToUninit (sp + 0x530#64) (0xd40 - 0x530) ∗ ptsToUninit (sp + 0xd40#64) 16 ∗ ptsToUninit (sp + 0xd50#64) 16 ∗
           ptsToUninit (sp + 0xd60#64) 16 ∗ ptsToUninit (sp + 0xd70#64) 16 ∗ ptsToUninit (sp + 0xd80#64) 16 ∗
           ptsToUninit (sp + 0xd90#64) (0xe20 - 0xd90)) := by
        rw [show (0xe20 - 0x530 : Nat) = (0xd40 - 0x530) + (16 + (16 + (16 + (16 + (16 + (0xe20 - 0xd90)))))) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      have hm_hi : ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) =
          (ptsToUninit (sp + 0xe30#64) (0x1060 - 0xe30) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗
           ptsToUninit (sp + 0x1078#64) (0x1260 - 0x1078) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗
           ptsToUninit (sp + 0x1278#64) 8 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗
           ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
        rw [show (0x1bc0 - 0xe30 : Nat) = (0x1060 - 0xe30) + (16 + (8 + ((0x1260 - 0x1078) + (8 + (16 + (8 + (16 + (16 + (16 + (8 + (0x1bc0 - 0x12b8))))))))))) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      have he20_eq : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (bs80.drop 64) 0 16) 0) =
          leBytes128 (word128OfBytesLE bs80 64) := by
        rw [leBytes128_readSlice_exact (by simp [hbs80]),
            Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hbs80])]
      have hq0J : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0) := by dsimp [rJ]; simpa using leBytes128_readSlice_drop_eq 0 (by omega)
      have hq1J : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 16 (by omega)
      have hq3J : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 32 (by omega)
      have hq2J : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 48 (by omega)
      have hcost_eq : sendChainPhysNeed F B encodePhysNeed stPb sOut =
            sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
              (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 ∧
          sendChainSlotsNeed F B encodeSlotsNeed stPb sOut =
            sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
              (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 := by
        simp [sendChainPhysNeed, sendChainSlotsNeed, hch_some, hfp]
      rw [he20_eq]
      refine Reaches.mono_pre ?_
        (step_0d1c_to_0d60_ok (pa0 := physMid) (sa0 := slotsMid) hctx rfl hsp0_al hsp0_bnd (by dsimp [rJ]; exact hsimd2)
          (by dsimp [rJ, rFp]; exact hx19) (by dsimp [rJ, rFp]; exact hx22)
          rfl rfl (by dsimp [rJ, rFp]; exact hx28) (by dsimp [rJ, rFp]; exact hx29) rfl hbs80
          hq0J hq1J hq3J hq2J hpackCh hes16 hsret_al hsret_bnd
          (Or.inl ⟨cPb, hch_some, hfp⟩) (hch_max ch0 hfp) heq_send hnp
          (by omega) (by omega) (by omega) (by omega) hk)
      dsimp only [rJ, rFp, sp] at hm_lo hm_hi ⊢; rw [hm_lo, hm_hi]; sep_perm

/-! ## 4. Arm B `Ok(ch0)` Continuation (`0x0e1c..0x0d60`, `step_vn_ok_0e1c_to_0d60_ok`) -/

private theorem split_uninit_0e38 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8)) =
    (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x5a8#64) (0xcf0 - 0x5a8) ∗
     ptsToUninit (sp + 0xcf0#64) 16 ∗ ptsToUninit (sp + 0xd00#64) 8 ∗
     ptsToUninit (sp + 0xd08#64) 16 ∗ ptsToUninit (sp + 0xd18#64) 16 ∗
     ptsToUninit (sp + 0xd28#64) 16 ∗ ptsToUninit (sp + 0xd38#64) 8 ∗
     ptsToUninit (sp + 0xd40#64) (0xe20 - 0xd40) ∗ ptsToUninit (sp + 0xe20#64) 16 ∗
     ptsToUninit (sp + 0xe30#64) (0x1260 - 0xe30)) := by
  refine congrArg (ptsToUninit (sp + 0x530#64) 0x60 ∗ ·) ?_
  rw [show (0x1260 - 0x5a8 : Nat) = (0xcf0 - 0x5a8) + (16 + (8 + (16 + (16 + (16 + (8 +
        ((0xe20 - 0xd40) + (16 + (0x1260 - 0xe30))))))))) from rfl]
  (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl

set_option maxHeartbeats 400000 in
theorem step_vn_ok_0e1c_to_0d60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape esBs16 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack physMid slotsMid pa1 sa1 : Nat}
    {rb0 rVn : MachineRegs} {stPb : PqRatchetState} {vn : VersionNegotiationPB}
    {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    (hsp_eq : rVn.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rVn)
    (hx19 : rVn.x19 = sretPtr) (hx22 : rVn.x22 = sOut.msg.epoch)
    (hx25 : rVn.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rVn.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rVn.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rVn.x29 = rb0.sp - 0x60#64)
    (hch_none : stPb.chain = none) (hvn : stPb.versionNegotiation = some vn)
    (hslt_true : Version.v0.toI32.slt vn.minVersion = true)
    (hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch0)
    (hes16 : esBs16.length = 16) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hcp_le : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ physMid)
    (hcs_le : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ slotsMid)
    (hpa_rem : physAvail - physNeed ≤ physMid - sendChainPhysNeed F B encodePhysNeed stPb sOut)
    (hsa_rem : slotsAvail - slotsNeed ≤ slotsMid - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut)
    (hpa1 : physMid - B.chainFromVnPhys ≤ pa1) (hsa1 : slotsMid - B.chainFromVnSlots ≤ sa1)
    (hk : ∀ (rbOut : MachineRegs) (ch : Chain), Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rbOut stPb sOut ch)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0e1c#64)
      (ctx ∗ regsOwn rVn ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rVn.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗
        ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗
        ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8) ∗ ChainOwn m.Block (sp + 0x1260#64) .full ch0 ∗
        ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8) ∗ ptsTo (sp + 0x1bc0#64) .full esBs16 ∗
        OptEsMovedRest m.Block rVn.x21 rVn.x27 esBs16 sOut.key ∗
        ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa1 sa1)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h1260_bnd : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp_x25_x26 rVn sp (sp + 0x550#64) (sp + 0x1260#64) hsp_eq hx25 hx26]
  refine reaches_entails_at (ChainOwn m.Block (sp + 0x1260#64) .full ch0) _ (by sep_frame; exact Entails.rfl)
    (chainOwn_unpack_word0_and_80 m.Block (sp + 0x1260#64) ch0 h1260_bnd) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bs80 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hch => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hw0_ne, hbs80, hpackCh⟩ => ?_
  rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega, split_80_chain_src (sp + 0x1268#64) hbs80]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) (Entails.of_eq (split_uninit_0e38 sp)) ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x19c hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x1b4; sym_branch hbeq
  · exfalso; exact hw0_ne ((add_one_eq_zero_iff_niche w0).mp (by simpa using hbeq))
  · sym_steps to 0x1e4
    have h56_eq :
        (ptsTo (sp + 0xd08#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 24).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd18#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 40).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd28#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 56).take 16) 0 16) 0)) ∗
         ptsTo (sp + 0xd38#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (bs80.drop 72) 0 8) 0))) =
        (ptsTo (sp + 0xd08#64) .full ((bs80.drop 24).take 8) ∗ ptsTo (sp + 0xd10#64) .full ((bs80.drop 32).take 16) ∗
         ptsTo (sp + 0xd20#64) .full ((bs80.drop 48).take 16) ∗ ptsTo (sp + 0xd30#64) .full (bs80.drop 64)) := by
      rw [leBytes128_readSlice_exact (by simp [hbs80]), leBytes128_readSlice_exact (by simp [hbs80]),
          leBytes128_readSlice_exact (by simp [hbs80]), leBytes64_readSlice_exact (by simp [hbs80])]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using reshuffle_56_at (sp + 0xd08#64) hbs80
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (Entails.of_eq h56_eq) ?_
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1fc
    have hd00_merge :
        (ptsTo (sp + 0xd00#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice ((bs80.drop 16).take 8) 0 8) 0)) ∗
         ptsTo (sp + 0xd08#64) .full ((bs80.drop 24).take 8)) =
        ptsTo (sp + 0xd00#64) .full ((bs80.drop 16).take 16) := by
      rw [leBytes64_readSlice_exact (by simp [hbs80])]
      have hc : (bs80.drop 16).take 16 = (bs80.drop 16).take 8 ++ (bs80.drop 24).take 8 := by
        (conv_lhs => rw [← List.take_append_drop 8 ((bs80.drop 16).take 16)])
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
      rw [hc]
      have ha := (ptsTo_append (addr := sp + 0xd00#64) (dq := .full)
        (bs1 := (bs80.drop 16).take 8) (bs2 := (bs80.drop 24).take 8) (by simp [hbs80])).symm
      rwa [show ((bs80.drop 16).take 8).length = 8 by simp [hbs80], show (sp + 0xd00#64) + 8#64 = sp + 0xd08#64 by bv_omega] at ha
    refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (Entails.of_eq hd00_merge) ?_
    refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x9c
    refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d1c#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    sym_bind_regs rJ
    refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0xcf0#64) 16 (by sep_frame; exact Entails.rfl) (by simp)
      (reaches_forget_ptsTo (sp + 0xd00#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd10#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd20#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0xd30#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
    refine reaches_forget_u64 (sp + 0x1260#64) w0 (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1280#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x1290#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x12a0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hbs80])
      (reaches_forget_ptsTo (sp + 0x12b0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hbs80]) ?_))))))
    have hm_lo : ptsToUninit (sp + 0x530#64) (0xe20 - 0x530) =
        (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 8 ∗
         ptsToUninit (sp + 0x5a8#64) (0xcf0 - 0x5a8) ∗ ptsToUninit (sp + 0xcf0#64) 16 ∗ ptsToUninit (sp + 0xd00#64) 16 ∗
         ptsToUninit (sp + 0xd10#64) 16 ∗ ptsToUninit (sp + 0xd20#64) 16 ∗ ptsToUninit (sp + 0xd30#64) 16 ∗
         ptsToUninit (sp + 0xd40#64) (0xe20 - 0xd40)) := by
      rw [show (0xe20 - 0x530 : Nat) = 0x60 + (16 + (8 + ((0xcf0 - 0x5a8) + (16 + (16 + (16 + (16 + (16 + (0xe20 - 0xd40))))))))) from rfl]
      (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hm_hi : ptsToUninit (sp + 0xe30#64) (0x1bc0 - 0xe30) =
        (ptsToUninit (sp + 0xe30#64) (0x1260 - 0xe30) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗
         ptsToUninit (sp + 0x1278#64) 8 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗
         ptsToUninit (sp + 0x12a0#64) 16 ∗ ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
      rw [show (0x1bc0 - 0xe30 : Nat) = (0x1260 - 0xe30) + (8 + (16 + (8 + (16 + (16 + (16 + (8 + (0x1bc0 - 0x12b8)))))))) from rfl]
      (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have he20_eq : leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (bs80.drop 64) 0 16) 0) =
        leBytes128 (word128OfBytesLE bs80 64) := by
      rw [leBytes128_readSlice_exact (by simp [hbs80]),
          Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.take_of_length_le (by simp [hbs80])]
    have hq0J : leBytes128 rJ.simd.v0 = leBytes128 (word128OfBytesLE bs80 0) := by dsimp [rJ]; simpa using leBytes128_readSlice_drop_eq 0 (by omega)
    have hq1J : leBytes128 rJ.simd.v1 = leBytes128 (word128OfBytesLE bs80 16) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 16 (by omega)
    have hq3J : leBytes128 rJ.simd.v3 = leBytes128 (word128OfBytesLE bs80 32) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 32 (by omega)
    have hq2J : leBytes128 rJ.simd.v2 = leBytes128 (word128OfBytesLE bs80 48) := by dsimp [rJ]; exact leBytes128_readSlice_drop_eq 48 (by omega)
    have hmax1 : 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
      rw [chainFromVn_links_len hcv]; unfold MAX_MALLOC_REQ; decide
    have hcost_eq : sendChainPhysNeed F B encodePhysNeed stPb sOut =
          B.chainFromVnPhys + sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys
            optAllocPhysCost (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 ∧
        sendChainSlotsNeed F B encodeSlotsNeed stPb sOut =
          B.chainFromVnSlots + sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots
            optAllocSlotsCost (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 := by
      simp [sendChainPhysNeed, sendChainSlotsNeed, hch_none, hvn, hslt_true, hcv]
    rw [he20_eq]
    refine Reaches.mono_pre ?_
      (step_0d1c_to_0d60_ok (pa0 := pa1) (sa0 := sa1) hctx rfl hsp0_al hsp0_bnd (by dsimp [rJ]; exact hsimd)
        (by dsimp [rJ]; exact hx19) (by dsimp [rJ]; exact hx22)
        rfl rfl (by dsimp [rJ]; exact hx28) (by dsimp [rJ]; exact hx29) rfl hbs80
        hq0J hq1J hq3J hq2J hpackCh hes16 hsret_al hsret_bnd
        (Or.inr ⟨hch_none, vn, hvn, hslt_true, hcv⟩) hmax1 heq_send hnp
        (by omega) (by omega) (by omega) (by omega) hk)
    dsimp only [rJ, sp] at hm_lo hm_hi ⊢; rw [hm_lo, hm_hi]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendChain2
