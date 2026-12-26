/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.NatTail.Nat39CliRun
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDir2

/-!
# Mutated `SignalMessage::try_from` Early-Error Contract for `Natural/Bug39` (`NatTail.Bug39TryFrom`)

Proves the layout-generic `0-sorry` `AbiCallOk` contract `bug39_signal_message_try_from_err_ok`
for the patched `SignalMessage::try_from` machine code atom (`BugInjectionMutantAtoms`) compiled
under `natural-39-signal-message-version-low-nibble-mask`, where `value[0] & 0x0F` is checked
against `3` instead of `value[0] >> 4`. Matches `Nat39CliRun.nat39SmTryFromErrSpec` with zero
callee invocations and zero heap allocations.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.Bug39TryFrom

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails Reaches
  CodeAtomLoaded RODataAtomLoaded StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement realizeRODataBytes roDataAtomLoaded_realizes_bytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.StoresDir2 (reaches_mat_uninit)
open BugInjection.Proofs.Computational.NatTail.Nat39CliRun (nat39SmTryFromErrSpec)

abbrev bug39SmTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug39Cst510Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off510Atom

private def ro510Bytes : List (BitVec 8) :=
  leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 4#64)

private theorem ro510_bytes_eq (pl : LinkPlacement) :
    realizeRODataBytes bug39Cst510Atom pl = ro510Bytes := by
  change bug39Cst510Atom.bytes = ro510Bytes
  decide

private theorem ro510_as_u128 (addr : BitVec 64) :
    ptsTo addr .discarded ro510Bytes =
      ptsToU128 addr .discarded (Arm64.word128OfBytesLE ro510Bytes 0) := by
  dsimp only [ptsToU128]
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ro510Bytes) (off := 0) (by decide)
  rw [List.drop_zero, List.take_of_length_le (by decide)] at h
  rw [h]

private theorem ro510_le128_eq :
    Arm64.leBytes128 (Arm64.word128OfBytesLE ro510Bytes 0) = ro510Bytes := by
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ro510Bytes) (off := 0) (by decide)
  rw [List.drop_zero, List.take_of_length_le (by decide)] at h
  exact h

private theorem ptsTo_cons_u8 (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : 1 + bs.length ≤ 2 ^ 64) :
    ptsTo p dq (b :: bs) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq bs) := by
  have h' := ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := bs) (by simpa using h)
  simpa [ptsToU8] using h'

private theorem sret120_split (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
       ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 64) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 1) (n := 103) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 1#64) (m := 39) (n := 64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_err_legacy {block : BitVec 64 → Nat → SepProp}
    {sretPtr : BitVec 64} {v : BitVec 8} {t39 t64 : List (BitVec 8)}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (ht39 : t39.length = 39) (ht64 : t64.length = 64) :
    (ptsToU128 sretPtr .full (Arm64.word128OfBytesLE ro510Bytes 0) ∗
      ptsToU8 (sretPtr + 0x10#64) .full v ∗
      ptsTo (sretPtr + 0x11#64) .full t39 ∗
      ptsTo (sretPtr + 0x38#64) .full t64) ⊢
      (∃ₛ tail64 : List (BitVec 8),
        ⌜tail64.length = 64⌝ ∗
        ptsToU64 sretPtr .full vecNoneNicheWord ∗
        SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
        ptsTo (sretPtr + 0x38#64) .full tail64) := by
  have h16 : ptsToU128 sretPtr .full (Arm64.word128OfBytesLE ro510Bytes 0) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
       ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 4#64)) := by
    dsimp only [ptsToU128, ptsToU64]
    rw [ro510_le128_eq]
    unfold ro510Bytes
    rw [ptsTo_append (by decide)]
    rfl
  have h40 : (ptsToU8 (sretPtr + 0x10#64) .full v ∗ ptsTo (sretPtr + 0x11#64) .full t39) =
      ptsTo (sretPtr + 0x10#64) .full (v :: t39) := by
    rw [ptsTo_cons_u8 (h := by omega), show (sretPtr + 0x10#64) + 1#64 = sretPtr + 0x11#64 by bv_omega]
  have hsret8 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hadd16 : (sretPtr + 8#64) + 8#64 = sretPtr + 0x10#64 := by bv_omega
  have hspe : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 4#64) ∗
      ptsTo (sretPtr + 0x10#64) .full (v :: t39)) ⊢
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full := by
    unfold SignalProtocolErrorAnyOwn
    refine Entails.trans ?_ (sepExists_intro _ (SpeRuntimeVal.copy 4 (v :: t39)))
    dsimp only [SignalProtocolErrorValOwn]
    rw [hadd16]
    exact pure_sepConj_intro_left ⟨hsret8, by decide, by simp [ht39]⟩ Entails.rfl
  rw [h16]
  refine Entails.trans ?_ (sepExists_intro _ t64)
  refine pure_sepConj_intro_left ht64 ?_
  sep_rw [Entails.of_eq h40, hspe]
  sep_frame

private theorem bug39_hs_false (b : BitVec 8) (h : (b &&& 0x0f#8) < 3#8) :
    decide (BitVec.truncate 32 3#64 ≤
      BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 64424509455#64)) = false := by
  revert b h; decide

private theorem bug39_trunc8_mask (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 64424509455#64))) = b &&& 0x0f#8 := by
  revert b; decide

set_option maxHeartbeats 400000 in
/-- Layout-generic `0-sorry` early-error contract for `Natural/Bug39`'s mutated
`SignalMessage::try_from` matching `nat39SmTryFromErrSpec`. -/
theorem bug39_signal_message_try_from_err_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug39SmTryFromAtom pl)
    (hro510 : ctx ⊢ RODataAtomLoaded bug39Cst510Atom pl) :
    AbiCallOk onExit (pl.atomAddr bug39SmTryFromAtom.id) ctx
      (nat39SmTryFromErrSpec block sretPtr slicePtr dqSlice bs) := by
  have hro_pts : ctx ⊢ ptsTo (pl.atomAddr bug39Cst510Atom.id) .discarded ro510Bytes :=
    ro510_bytes_eq pl ▸ Entails.trans hro510 (roDataAtomLoaded_realizes_bytes bug39Cst510Atom pl)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [nat39SmTryFromErrSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, h9, hle, hlow, _hsretAl, hsret120, _hslice⟩ => ?_
  cases bs with
  | nil => simp at h9
  | cons b0 bsTail =>
    have hlow' : (b0 &&& 0x0f#8) < 3#8 := hlow
    have hlen_bnd : 1 + bsTail.length ≤ 2 ^ 64 := by simp at hle; omega
    apply Reaches.with_ctx_ptsTo_discarded hro_pts
    rw [sret120_split sretPtr, ptsTo_cons_u8 slicePtr dqSlice b0 bsTail hlen_bnd,
        ro510_as_u128 (pl.atomAddr bug39Cst510Atom.id)]
    refine reaches_mat_uninit (sretPtr + 0x11#64) 39 (by sep_frame; exact Entails.rfl) fun t39 ht39 => ?_
    refine reaches_mat_uninit (sretPtr + 0x38#64) 64 (by sep_frame; exact Entails.rfl) fun t64 ht64 => ?_
    sym_stack_alloc 432
    stack_frame split (rb0.sp - 432#64) [320, 8, 8, 16, 16, 16, 16, 16, 16]
    -- `+0x000..+0x030`: prologue + `cmp x1, #8; mov x19, x8; b.hi +0x44`
    sym_steps
    sym_branch hbr_hi
    · -- Taken (`9 ≤ bs.length`): `+0x044..+0x054`: `ldrb; mov; and #0xf; cmp #3; b.hs +0x64`
      rw [hx0]; sym_steps
      sym_branch hbr_hs
      · exfalso
        rw [bug39_hs_false b0 hlow'] at hbr_hs; cases hbr_hs
      · -- Not taken (`(b0 &&& 0xf) < 3`): `+0x058..+0x060 -> +0x074..+0x078 -> +0x448..+0x46c`
        rw [hx8]; sym_steps
        stack_frame join (rb0.sp - 432#64); sym_stack_free
        sym_ret
        have hdrop_ro :
            ptsToU128 (pl.atomAddr bug39Cst510Atom.id) .discarded
              (Arm64.word128OfBytesLE ro510Bytes 0) ∗
            (ptsToU128 sretPtr .full (Arm64.word128OfBytesLE ro510Bytes 0) ∗
              ptsToU8 (sretPtr + 0x10#64) .full (b0 &&& 0x0f#8) ∗
              ptsTo (sretPtr + 0x11#64) .full t39 ∗
              ptsTo (sretPtr + 0x38#64) .full t64) ⊢
            (∃ₛ tail64 : List (BitVec 8),
              ⌜tail64.length = 64⌝ ∗
              ptsToU64 sretPtr .full vecNoneNicheWord ∗
              SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
              ptsTo (sretPtr + 0x38#64) .full tail64) := by
          refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
          exact pack_err_legacy (block := block) (v := b0 &&& 0x0f#8) hsret120 ht39 ht64
        simp only [bug39_trunc8_mask]
        dsimp only [ptsToU128, ptsToU8] at hdrop_ro ⊢
        sep_rw [hdrop_ro]
        sep_frame
    · exfalso
      rw [hx1] at hbr_hi
      simp at hbr_hi h9 hle; omega

end BugInjection.Proofs.Computational.NatTail.Bug39TryFrom
