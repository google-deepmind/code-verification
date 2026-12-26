/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantAtoms
public meta import GeneratedLean.BugInjectionMutant
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import BugInjection.Proofs.Computational.NatTail.Bug37Witness
public import BugInjection.Proofs.Computational.NatTail.AnyBannerAbort
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Runtime.Defs

/-!
# Mutated `RatchetState::consume_message_key` Panic Proof for `Natural/Bug37` (`NatTail.Bug37ConsumeMk`)

Verifies the 18-instruction checked-subtraction underflow panic path of `Natural/Bug37`'s
mutated `libsignal_protocol::double_ratchet::RatchetState::consume_message_key`
(`+0x00..+0x38 → b.lo +0x9e4..+0x9ec → bl panic_const_sub_overflow`):
whenever `counter.toNat < ck.index.toNat`, the mutated function unconditionally calls
`core::panicking::panic_const::panic_const_sub_overflow` with location
`vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20` (`lanon_..._290Atom`),
terminating with `SIGABRT` and stderr `nat37PanicBanner`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (
  AbiCallOk Dfrac Entails Reaches SepPersistent SepProp StackBelow emp ptsTo ptsToU32
  ptsToUninit ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_mono_left stackBelow_shrink
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator MessageType PublicKey RatchetState ShaCompress
  SignalProtocolError
)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Runtime.Defs (panicConstSubSym)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PANIC_HOOK_STACK PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt messageTypeByte)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicLocationAt_of_roAtoms)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (ratchetConsumeMessageKeySpec)
open LibsignalBinary.Proofs.Cli.LinkPanicHook1 (
  bv_add_add_c reaches_ent_sub reaches_with_pers sp_sub_al8 sp_sub_off_al8
)
open BugInjection.Proofs.Computational.NatTail.Bug37Witness (nat37PanicBanner)
open BugInjection.Proofs.Computational.NatTail.AnyBannerAbort (
  anyBannerPanicConstSubSpec
)
open CryptoVerification.BugInjection.MutantAtoms (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
  str1_1_off4dAtom
)

#guard CryptoVerification.BugInjection.mutant ==
  "natural-37-consume-message-key-unsigned-jump-underflow"

/-- Exact 52-byte filename slice `"vendor/libsignal/rust/protocol/src/double_ratchet.rs"`. -/
@[expose] def bug37FileBytes : List (BitVec 8) :=
  str1_1_off4dAtom.bytes.take 52

/-- The banner produced from `bug37FileBytes`, line `213`, col `20`, and
`"attempt to subtract with overflow"` equals `nat37PanicBanner` verbatim. -/
theorem bug37_panicBanner_eq :
    panicBannerBytes bug37FileBytes 213#32 20#32
      (bytesOfString "attempt to subtract with overflow") = nat37PanicBanner := by
  have hfile : bug37FileBytes =
      bytesOfString "vendor/libsignal/rust/protocol/src/double_ratchet.rs" := by decide
  have h213 : Arm64.formatDecimalNat (213#32).toNat = bytesOfString "213" := by decide
  have h20 : Arm64.formatDecimalNat (20#32).toNat = bytesOfString "20" := by decide
  have hcolon : ([0x3a#8] : List (BitVec 8)) = bytesOfString ":" := by decide
  have hcat : ∀ a b : String, bytesOfString a ++ bytesOfString b = bytesOfString (a ++ b) := by
    intro a b; simp [bytesOfString, String.toList_append, List.map_append]
  unfold panicBannerBytes nat37PanicBanner CryptoVerification.SignalSession.rustPanicBanner
  rw [hfile, h213, h20, hcolon]
  simp only [hcat]
  rfl

/-- Mutated evaluation function for `Natural/Bug37`: panics whenever `counter < ck.index`. -/
@[expose] def bug37ConsumeMkEval (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter.toNat < ck.index.toNat then (.error .panic, rs)
  else RatchetState.consumeMessageKey F theirEk ck counter msgType rs

/-- Domain predicate restricting `bug37ConsumeMkEval` to the underflow panic trigger. -/
@[expose] def bug37ConsumeMkDom (_theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (_msgType : MessageType) (_rs : RatchetState) : Prop :=
  counter.toNat < ck.index.toNat

/-- Loaded context for Bug37's mutated `consume_message_key` + its panic location `.rodata`. -/
@[expose] def Bug37ConsumeMkCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom pl ∗
  RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom pl ∗
  RODataAtomLoaded str1_1_off4dAtom pl

instance instSepPersistentBug37ConsumeMkCtx (pl : LinkPlacement) :
    SepPersistent (Bug37ConsumeMkCtx pl) := by
  unfold Bug37ConsumeMkCtx; infer_instance

private theorem split_cmk_448 (s : BitVec 64) :
    ptsToUninit s 448 =
      (ptsToUninit s 0x50 ∗ ptsToUninit (s + 0x50#64) 8 ∗ ptsToUninit (s + 0x58#64) 4 ∗
       ptsToUninit (s + 0x5c#64) 4 ∗ ptsToUninit (s + 0x60#64) 16 ∗
       ptsToUninit (s + 0x70#64) 4 ∗ ptsToUninit (s + 0x74#64) 4 ∗
       ptsToUninit (s + 0x78#64) 0xe8 ∗ ptsToUninit (s + 0x160#64) 16 ∗
       ptsToUninit (s + 0x170#64) 16 ∗ ptsToUninit (s + 0x180#64) 16 ∗
       ptsToUninit (s + 0x190#64) 16 ∗ ptsToUninit (s + 0x1a0#64) 16 ∗
       ptsToUninit (s + 0x1b0#64) 16) := by
  rw [ptsToUninit_add (addr := s) (m := 0x50) (n := 0x170) (by omega),
      ptsToUninit_add (addr := s + 0x50#64) (m := 8) (n := 0x168) (by omega),
      bv_add_add_c s 0x50#64 8#64 0x58#64,
      ptsToUninit_add (addr := s + 0x58#64) (m := 4) (n := 0x164) (by omega),
      bv_add_add_c s 0x58#64 4#64 0x5c#64,
      ptsToUninit_add (addr := s + 0x5c#64) (m := 4) (n := 0x160) (by omega),
      bv_add_add_c s 0x5c#64 4#64 0x60#64,
      ptsToUninit_add (addr := s + 0x60#64) (m := 16) (n := 0x150) (by omega),
      bv_add_add_c s 0x60#64 16#64 0x70#64,
      ptsToUninit_add (addr := s + 0x70#64) (m := 4) (n := 0x14c) (by omega),
      bv_add_add_c s 0x70#64 4#64 0x74#64,
      ptsToUninit_add (addr := s + 0x74#64) (m := 4) (n := 0x148) (by omega),
      bv_add_add_c s 0x74#64 4#64 0x78#64,
      ptsToUninit_add (addr := s + 0x78#64) (m := 0xe8) (n := 0x60) (by omega),
      bv_add_add_c s 0x78#64 0xe8#64 0x160#64,
      ptsToUninit_add (addr := s + 0x160#64) (m := 16) (n := 0x50) (by omega),
      bv_add_add_c s 0x160#64 16#64 0x170#64,
      ptsToUninit_add (addr := s + 0x170#64) (m := 16) (n := 0x40) (by omega),
      bv_add_add_c s 0x170#64 16#64 0x180#64,
      ptsToUninit_add (addr := s + 0x180#64) (m := 16) (n := 0x30) (by omega),
      bv_add_add_c s 0x180#64 16#64 0x190#64,
      ptsToUninit_add (addr := s + 0x190#64) (m := 16) (n := 0x20) (by omega),
      bv_add_add_c s 0x190#64 16#64 0x1a0#64,
      ptsToUninit_add (addr := s + 0x1a0#64) (m := 16) (n := 0x10) (by omega),
      bv_add_add_c s 0x1a0#64 16#64 0x1b0#64]

/-- Direct 18-instruction machine-code proof that Bug37's mutated
`RatchetState::consume_message_key` satisfies `ratchetConsumeMessageKeySpec` with
`bug37ConsumeMkEval` and `bug37ConsumeMkDom` (`counter.toNat < ck.index.toNat`). -/
theorem bug37_consume_message_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstk : 448 + PANIC_HOOK_STACK ≤ stackNeed)
    (hsym : pl.symAddr "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" =
      pl.atomAddr rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id)
    (hven : pl.veneerAt rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom.id 0x9ec = none)
    (h290_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id ≠ 0#64)
    (h4d_nz : pl.atomAddr str1_1_off4dAtom.id ≠ 0#64)
    (hctx : ctx ⊢ Bug37ConsumeMkCtx pl)
    (hsub : AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx
      (anyBannerPanicConstSubSpec PANIC_HOOK_STACK
        (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id)
        bug37FileBytes 213#32 20#32 abortPre)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key")
      ctx
      (ratchetConsumeMessageKeySpec F heap block abortPre
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        physNeed slotsNeed stackNeed bug37ConsumeMkEval bug37ConsumeMkDom) := by
  rw [hsym]
  have hcode : ctx ⊢
      CodeAtomLoaded rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom pl :=
    Entails.trans hctx (by unfold Bug37ConsumeMkCtx; sep_cancel)
  have hro290 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom pl :=
    Entails.trans hctx (by unfold Bug37ConsumeMkCtx; sep_cancel)
  have hro4d : ctx ⊢ RODataAtomLoaded str1_1_off4dAtom pl :=
    Entails.trans hctx (by unfold Bug37ConsumeMkCtx; sep_cancel)
  have hloc : ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id)
      bug37FileBytes 213#32 20#32 :=
    panicLocationAt_of_roAtoms lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom str1_1_off4dAtom
      52 213#32 20#32 hro290 hro4d h290_nz h4d_nz
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ratchetConsumeMessageKeySpec]
  apply Reaches.assert_pure (φ := rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧
    rb.x2 = ckPtr ∧ rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
    rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
    sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
    addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
    dqCk = .full ∧ ChainsOk rs ∧ rs.maxForwardJumps ≤ 25000 ∧
    bug37ConsumeMkDom theirEk ck counter msgType rs ∧
    physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail) (by sep_frame)
  rintro ⟨_, _, _, hx2, hw3, _, _, _, _, _, _, _, _, _, _, hlt, _, _⟩
  have heval : (bug37ConsumeMkEval F theirEk ck counter msgType rs).1 = .error .panic := by
    unfold bug37ConsumeMkEval; unfold bug37ConsumeMkDom at hlt; simp [hlt]
  simp only [heval, ↓reduceIte]
  unfold ChainKeyAt
  apply Reaches.assert_pure (φ := ckPtr.toNat + 36 ≤ 2 ^ 64) (by sep_frame)
  intro hck_bnd
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl)
    (stackBelow_shrink (need := 448 + PANIC_HOOK_STACK) hstk) ?_
  sym_stack_alloc 448
  have hs50_al := sp_sub_off_al8 448 0x50 hsp hsp_bound rfl rfl (by decide)
  have hs5c_al : ((rb.sp - 448#64) + 0x5c#64).toNat % 4 = 0 := by
    have := sp_sub_al8 448 hsp hsp_bound rfl; bv_omega
  have hs60_al := sp_sub_off_al8 448 0x60 hsp hsp_bound rfl rfl (by decide)
  have hs74_al : ((rb.sp - 448#64) + 0x74#64).toNat % 4 = 0 := by
    have := sp_sub_al8 448 hsp hsp_bound rfl; bv_omega
  have hs160_al := sp_sub_off_al8 448 0x160 hsp hsp_bound rfl rfl (by decide)
  have hs170_al := sp_sub_off_al8 448 0x170 hsp hsp_bound rfl rfl (by decide)
  have hs180_al := sp_sub_off_al8 448 0x180 hsp hsp_bound rfl rfl (by decide)
  have hs190_al := sp_sub_off_al8 448 0x190 hsp hsp_bound rfl rfl (by decide)
  have hs1a0_al := sp_sub_off_al8 448 0x1a0 hsp hsp_bound rfl rfl (by decide)
  have hs1b0_al := sp_sub_off_al8 448 0x1b0 hsp hsp_bound rfl rfl (by decide)
  (conv => arg 3; rw [split_cmk_448 (rb.sp - 448#64)])
  dsimp only [ptsToU32]
  sym_steps 8
  rw [hx2]
  sym_steps 6
  rw [hw3]
  sym_branch hblo
  · sym_steps 2
    refine reaches_with_pers hloc ?_
    dsimp only [anyBannerPanicConstSubSpec] at hsub
    have hsub' := AbiCallOk.mono_ctx
      (ctx' := ctx ∗ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id)
        bug37FileBytes 213#32 20#32) (sepConj_elim_left ctx _) hsub
    have hcode' :
        (ctx ∗ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_290Atom.id)
          bug37FileBytes 213#32 20#32) ⊢
        CodeAtomLoaded
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
          pl :=
      Entails.trans (sepConj_elim_left ctx _) hcode
    have _ := hcode'
    sym_call hsub'
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  · exfalso
    unfold bug37ConsumeMkDom at hlt
    simp only [decide_eq_false_iff_not] at hblo
    bv_omega

end BugInjection.Proofs.Computational.NatTail.Bug37ConsumeMk
