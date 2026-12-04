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
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeDrops2

/-!
# `try_decrypt_with_state<Coins>` Error Cleanup & Return Epilogues (`Cli.HandshakeTryDecrypt1`)

Proves shared error-word unpacking (`speValOwn_word0_ne_neg2`), return epilogue
(`+0x38c..+0x3a8`), and error cleanup epilogue (`+0x304..+0x3a8`) for `tryDecryptWithStateAtom` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right sepImp_intro sepImp_mp ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  RustVecU8Own ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliHandshakeDataCtxPart2
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_vecHdr24
  ofNat64_sub_one
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom
  hrm_ctx_try_decrypt_state hrm_ctx_drop_chain hrm_ctx_memcpy hrm_ctx_memmove
  hrm_ctx_coins hrm_ctx_hs_data2 pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  ptsToU64_pair_eq ofNat64_eq_zero_iff SimdCsEq simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
  RelocAt reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  mul104_bv_eq dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30
  handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_5Atom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueChainSpec_frameX16 dropGlueChainSpec_frameX30

/-! ## 0. Narrow 6-Atom Loaded Context (`TryDecryptLoadedCtx`) -/

/-- Minimal 6-atom persistent loaded context consumed by `HandshakeTryDecrypt*`:
`tryDecryptWithStateAtom`, `handshakeDropGlueChainAtom`, `memcpyAtom`, `memmoveAtom`,
`CoinsCodeCtx`, and the 23-byte `"invalid message padding"` `.rodata` atom. -/
@[expose] def TryDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded tryDecryptWithStateAtom pl ∗
  CodeAtomLoaded handshakeDropGlueChainAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CoinsCodeCtx pl ∗
  RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom pl

instance instSepPersistentTryDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (TryDecryptLoadedCtx pl) := by
  unfold TryDecryptLoadedCtx; infer_instance

theorem hrm_ctx_try_decrypt_loaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) : ctx ⊢ TryDecryptLoadedCtx pl := by
  unfold TryDecryptLoadedCtx
  exact pers_pair (hrm_ctx_try_decrypt_state hctx)
    (pers_pair (hrm_ctx_drop_chain hctx)
      (pers_pair (hrm_ctx_memcpy hctx)
        (pers_pair (hrm_ctx_memmove hctx)
          (pers_pair (hrm_ctx_coins hctx)
            (Entails.trans (hrm_ctx_hs_data2 hctx) (by unfold CliHandshakeDataCtxPart2; sep_cancel))))))

theorem td_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_ctx_drop_chain {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_ctx_memcpy {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_ctx_memmove {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memmoveAtom pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_ctx_coins {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_ctx_rodata5 {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_f338034f43cf1bed19add95adef97012_5Atom pl :=
  Entails.trans hctx (by unfold TryDecryptLoadedCtx; sep_cancel)

theorem td_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (td_ctx_memcpy hctx) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)

/-! ## 1. `SignalProtocolError` Discriminant-Word Unpacker -/

/-- Unpacks any `SignalProtocolErrorValOwn` at `src` into its leading 64-bit discriminant word `w0`
(`w0 ≠ -2`) and 40-byte payload `tail40`, together with a wand re-packing
`SignalProtocolErrorAnyOwn` at any `dst` (`dst.toNat + 48 ≤ 2 ^ 64`). -/
theorem speValOwn_word0_ne_neg2 {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {rv : SpeRuntimeVal} (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorValOwn block src .full rv ⊢
      ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)),
        ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w0 ∗
        ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full) := by
  have hw_tag : ∀ (tag : Nat), tag ≤ 34 →
      speTagBaseWord + BitVec.ofNat 64 tag ≠ 0xfffffffffffffffe#64 := by
    intro tag _; unfold speTagBaseWord; bv_omega
  cases rv with
  | copy tag pl40 =>
    dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    have htag_le : tag ≤ 34 := by
      unfold isSpeCopyTag at htag
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
      exact htag.1.1.1
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    refine Entails.trans ?_
      (sepExists_intro (fun w0 => ∃ₛ tail40 : List (BitVec 8),
        ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full)) w)
    refine Entails.trans ?_
      (sepExists_intro (fun tail40 =>
        ⌜tail40.length = 40 ∧ w ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w ∗ ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full)) pl40)
    rw [pure_eq_emp ⟨hlen, hw_tag tag htag_le⟩, emp_sepConj]
    have hp : (ptsToU64 src .full w ∗ ptsTo (src + 8#64) .full pl40) =
        (ptsToU64 src .full w ∗ (ptsTo (src + 8#64) .full pl40 ∗ emp)) := by sep_perm
    rw [hp]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    rw [emp_sepConj]
    refine Entails.trans ?_
      (sepExists_intro (fun r => SignalProtocolErrorValOwn block dst .full r) (.copy tag pl40))
    dsimp only [SignalProtocolErrorValOwn]
    rw [pure_eq_emp ⟨hdst, htag, hlen⟩, emp_sepConj]; exact Entails.rfl
  | withString tag strBs tail16 =>
    dsimp only [SignalProtocolErrorValOwn]
    refine pure_sepConj_elim_left fun ⟨_, htag, hlen⟩ => ?_
    have htag_le : tag ≤ 34 := by
      unfold isSpeStringTag at htag
      simp only [Bool.or_eq_true, beq_iff_eq] at htag
      rcases htag with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega
    let w := speTagBaseWord + BitVec.ofNat 64 tag
    have hrt := reloc_ptsTo .full tail16
    rw [hlen] at hrt
    have h40 := reloc_pair (reloc_vecU8 block .full strBs) hrt (src + 8#64) (dst + 8#64) (by bv_omega)
    dsimp only at h40
    rw [show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at h40
    refine Entails.trans (sepConj_mono_right _ h40) ?_
    rw [sepExists_sepConj_right]; refine sepExists_elim fun rest40 => ?_
    have hp : (ptsToU64 src .full w ∗
        (⌜rest40.length = 40⌝ ∗ ptsTo (src + 8#64) .full rest40 ∗
          (ptsTo (dst + 8#64) .full rest40 -∗
            (RustVecU8Own block (dst + 8#64) .full strBs ∗ ptsTo (dst + 32#64) .full tail16)))) =
        (⌜rest40.length = 40⌝ ∗ ptsToU64 src .full w ∗ ptsTo (src + 8#64) .full rest40 ∗
          (ptsTo (dst + 8#64) .full rest40 -∗
            (RustVecU8Own block (dst + 8#64) .full strBs ∗ ptsTo (dst + 32#64) .full tail16))) := by
      sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hr40 => ?_
    refine Entails.trans ?_
      (sepExists_intro (fun w0 => ∃ₛ tail40 : List (BitVec 8),
        ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full)) w)
    refine Entails.trans ?_
      (sepExists_intro (fun tail40 =>
        ⌜tail40.length = 40 ∧ w ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w ∗ ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full)) rest40)
    rw [pure_eq_emp ⟨hr40, hw_tag tag htag_le⟩, emp_sepConj]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    have hp2 : ((ptsTo (dst + 8#64) .full rest40 -∗
        (RustVecU8Own block (dst + 8#64) .full strBs ∗ ptsTo (dst + 32#64) .full tail16)) ∗
        (ptsToU64 dst .full w ∗ ptsTo (dst + 8#64) .full rest40)) =
        (ptsToU64 dst .full w ∗
          ((ptsTo (dst + 8#64) .full rest40 -∗
            (RustVecU8Own block (dst + 8#64) .full strBs ∗ ptsTo (dst + 32#64) .full tail16)) ∗
            ptsTo (dst + 8#64) .full rest40)) := by sep_perm
    rw [hp2]
    refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
    refine Entails.trans ?_
      (sepExists_intro (fun r => SignalProtocolErrorValOwn block dst .full r) (.withString tag strBs tail16))
    dsimp only [SignalProtocolErrorValOwn]
    rw [pure_eq_emp ⟨hdst, htag, hlen⟩, emp_sepConj]; exact Entails.rfl
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]
      refine pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
      have hne : vecNoneNicheWord ≠ 0xfffffffffffffffe#64 := by decide
      refine Entails.trans ?_
        (sepExists_intro (fun w0 => ∃ₛ tail40 : List (BitVec 8),
          ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
          ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail40 ∗
          ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn block dst .full)) vecNoneNicheWord)
      refine Entails.trans ?_
        (sepExists_intro (fun tail40 =>
          ⌜tail40.length = 40 ∧ vecNoneNicheWord ≠ 0xfffffffffffffffe#64⌝ ∗
          ptsToU64 src .full vecNoneNicheWord ∗ ptsTo (src + 8#64) .full tail40 ∗
          ((ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn block dst .full)) tail)
      rw [pure_eq_emp ⟨hlen, hne⟩, emp_sepConj]
      have hp : (ptsToU64 src .full vecNoneNicheWord ∗ ptsTo (src + 8#64) .full tail) =
          (ptsToU64 src .full vecNoneNicheWord ∗ (ptsTo (src + 8#64) .full tail ∗ emp)) := by sep_perm
      rw [hp]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      rw [emp_sepConj]
      refine Entails.trans ?_
        (sepExists_intro (fun r => SignalProtocolErrorValOwn block dst .full r) (.sessionNotFound none tail))
      dsimp only [SignalProtocolErrorValOwn]
      rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]; exact Entails.rfl
    | some nameBs =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      refine pure_sepConj_elim_left fun ⟨hsrc, hlen⟩ => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      have hp0 : ∀ (P1 P2 : SepProp) (φ : Prop),
          ((⌜φ⌝ ∗ P1) ∗ P2) = (⌜φ⌝ ∗ (P1 ∗ P2)) := by intros; sep_perm
      rw [hp0]; refine pure_sepConj_elim_left fun ⟨_, hle, hcap, hbnz, hbbnd⟩ => ?_
      have hne : BitVec.ofNat 64 cap ≠ 0xfffffffffffffffe#64 := by bv_omega
      let tail40 := leBytes64 bufPtr ++ (leBytes64 (BitVec.ofNat 64 nameBs.length) ++ tail)
      have ht40 : tail40.length = 40 := by simp [tail40, leBytes64, hlen]
      have hl8 : ∀ v, (leBytes64 v).length = 8 := fun _ => by simp [leBytes64]
      have hs_b := (ptsTo_append (addr := src + 16#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 nameBs.length)) (bs2 := tail)
        (by simp only [hl8, hlen]; bv_omega)).symm
      have hs_a := (ptsTo_append (addr := src + 8#64) (dq := .full)
        (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 nameBs.length) ++ tail)
        (by simp only [List.length_append, hl8, hlen]; bv_omega)).symm
      have hd_a := ptsTo_append (addr := dst + 8#64) (dq := .full)
        (bs1 := leBytes64 bufPtr) (bs2 := leBytes64 (BitVec.ofNat 64 nameBs.length) ++ tail)
        (by simp only [List.length_append, hl8, hlen]; bv_omega)
      have hd_b := ptsTo_append (addr := dst + 16#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 nameBs.length)) (bs2 := tail)
        (by simp only [hl8, hlen]; bv_omega)
      rw [hl8, show (src + 16#64) + 8#64 = src + 24#64 by bv_omega] at hs_b
      rw [hl8, show (src + 8#64) + 8#64 = src + 16#64 by bv_omega] at hs_a
      rw [hl8, show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at hd_a
      rw [hl8, show (dst + 16#64) + 8#64 = dst + 24#64 by bv_omega] at hd_b
      refine Entails.trans ?_
        (sepExists_intro (fun w0 => ∃ₛ t40 : List (BitVec 8),
          ⌜t40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
          ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full t40 ∗
          ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full t40) -∗
            SignalProtocolErrorAnyOwn block dst .full)) (BitVec.ofNat 64 cap))
      refine Entails.trans ?_
        (sepExists_intro (fun t40 =>
          ⌜t40.length = 40 ∧ BitVec.ofNat 64 cap ≠ 0xfffffffffffffffe#64⌝ ∗
          ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full t40 ∗
          ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full t40) -∗
            SignalProtocolErrorAnyOwn block dst .full)) tail40)
      rw [pure_eq_emp ⟨ht40, hne⟩, emp_sepConj]
      have hsrc_perm : ∀ (Back : SepProp),
          ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (src + 8#64) .full bufPtr ∗
            ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗ Back) ∗
            ptsTo (src + 24#64) .full tail) =
          (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsTo (src + 8#64) .full tail40 ∗ Back) := by
        intro Back; dsimp only [ptsToU64, tail40]
        have hp_l :
            ((ptsTo src .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
              ptsTo (src + 8#64) .full (leBytes64 bufPtr) ∗
              ptsTo (src + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗ Back) ∗
              ptsTo (src + 24#64) .full tail) =
            (ptsTo src .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
              (ptsTo (src + 8#64) .full (leBytes64 bufPtr) ∗
                (ptsTo (src + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗
                  ptsTo (src + 24#64) .full tail)) ∗ Back) := by sep_perm
        rw [hp_l, hs_b, hs_a]
      rw [hsrc_perm]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
      dsimp only [tail40]; rw [hd_a, hd_b]
      refine Entails.trans ?_
        (sepExists_intro (fun r => SignalProtocolErrorValOwn block dst .full r)
          (.sessionNotFound (some nameBs) tail))
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own, ptsToU64]
      rw [pure_eq_emp ⟨hdst, hlen⟩, emp_sepConj]
      have hdst24 : dst.toNat + 24 ≤ 2 ^ 64 := by omega
      have hpack : ∀ (Back : SepProp),
          (Back ∗ (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
            (ptsTo (dst + 8#64) .full (leBytes64 bufPtr) ∗
              (ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗
                ptsTo (dst + 24#64) .full tail)))) =
          ((ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
            ptsTo (dst + 8#64) .full (leBytes64 bufPtr) ∗
            ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗ Back) ∗
            ptsTo (dst + 24#64) .full tail) := by intro Back; sep_perm
      rw [hpack]
      refine sepConj_mono_left _ ?_
      refine Entails.trans ?_
        (sepExists_intro (fun c0 => ∃ₛ b0 : BitVec 64,
          ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ nameBs.length ≤ c0 ∧ c0 < 2 ^ 63 ∧
            b0 ≠ 0#64 ∧ b0.toNat + c0 ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full (leBytes64 (BitVec.ofNat 64 c0)) ∗
          ptsTo (dst + 8#64) .full (leBytes64 b0) ∗
          ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗
          (if c0 = 0 then emp
           else ptsTo b0 .full nameBs ∗
             (if Dfrac.full = Dfrac.full then
                ptsToUninit (b0 + BitVec.ofNat 64 nameBs.length) (c0 - nameBs.length) ∗
                block b0 c0
              else emp))) cap)
      refine Entails.trans ?_
        (sepExists_intro (fun b0 =>
          ⌜dst.toNat + 24 ≤ 2 ^ 64 ∧ nameBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
            b0 ≠ 0#64 ∧ b0.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (dst + 8#64) .full (leBytes64 b0) ∗
          ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 nameBs.length)) ∗
          (if cap = 0 then emp
           else ptsTo b0 .full nameBs ∗
             (if Dfrac.full = Dfrac.full then
                ptsToUninit (b0 + BitVec.ofNat 64 nameBs.length) (cap - nameBs.length) ∗
                block b0 cap
              else emp))) bufPtr)
      rw [pure_eq_emp ⟨hdst24, hle, hcap, hbnz, hbbnd⟩, emp_sepConj]; exact Entails.rfl

theorem speOwn_word0_ne_neg2 {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {err : SignalProtocolError} (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorOwn block src .full err ⊢
      ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)),
        ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w0 ∗
        ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full) :=
  sepExists_elim fun _ => pure_sepConj_elim_left fun _ => speValOwn_word0_ne_neg2 hdst

theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

/-! ## 2. Saved GPRs, Return Epilogue (`+0x38c..+0x3a8`), & Error Cleanup (`+0x304..+0x3a8`) -/

@[expose] def TryDecSavedGprs (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spF + 0x580#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x590#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 0x5a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 0x5b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x5c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0x5d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Shared return epilogue (`+0x38c..+0x3a8`: `add sp, sp, #0x580; ldp ...; ret`). -/
theorem try_decrypt_ret_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (rb0 rb : MachineRegs) (OutPayload : SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x38c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit spF 0x580 ∗ TryDecSavedGprs spF rb0 ∗ OutPayload)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗ OutPayload) := by
  intro spF innerNeed
  have _ := hsp_al
  have hr : rb = { rb with sp := spF } := by rcases rb with ⟨⟩; dsimp only at hsp ⊢; rw [hsp]
  have hneed_eq : innerNeed + 1504 = tryDecryptStackNeed m pops := by
    dsimp only [innerNeed, tryDecryptStackNeed]; omega
  have hgprs : TryDecSavedGprs spF rb0 =
      (ptsTo (spF + 0x580#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((spF + 0x580#64) + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((spF + 0x580#64) + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((spF + 0x580#64) + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((spF + 0x580#64) + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((spF + 0x580#64) + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) := by
    dsimp only [TryDecSavedGprs]
    rw [show (spF + 0x580#64) + 0x10#64 = spF + 0x590#64 by bv_omega,
        show (spF + 0x580#64) + 0x20#64 = spF + 0x5a0#64 by bv_omega,
        show (spF + 0x580#64) + 0x30#64 = spF + 0x5b0#64 by bv_omega,
        show (spF + 0x580#64) + 0x40#64 = spF + 0x5c0#64 by bv_omega,
        show (spF + 0x580#64) + 0x50#64 = spF + 0x5d0#64 by bv_omega]
  rw [hr, hgprs]; dsimp only [spF]
  sym_steps; sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  rw [hneed_eq]; sym_ret

/-- Receiver-chain drop loop (`+0x334..+0x348`) on error cleanup. -/
theorem try_decrypt_drop_chains_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pa sa stackCap : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spF baseBuf : BitVec 64) (rb0 : MachineRegs)
    (hsp_al : spF.toNat % 16 = 0) (hcap : 48 + m.freeStackNeed ≤ stackCap) :
    ∀ (ch : ProtoChainData) (rest : List ProtoChainData) (elemPtr : BitVec 64) (rb : MachineRegs),
      (ch :: rest).length < 2 ^ 63 →
      elemPtr.toNat + 104 * (ch :: rest).length ≤ 2 ^ 64 →
      rb.sp = spF → rb.x19 = elemPtr → rb.x20 = baseBuf →
      rb.x21 = BitVec.ofNat 64 (ch :: rest).length → SimdCsEq rb0 rb →
      ReachesAt onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x334#64)
        (pl.atomAddr tryDecryptWithStateAtom.id + 0x348#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF stackCap ∗
          ProtoChainSliceOwn m.Block elemPtr .full (ch :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spF ∧ rb'.x20 = baseBuf ∧ SimdCsEq rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spF stackCap ∗
          ptsToUninit elemPtr (104 * (ch :: rest).length) ∗ m.Heap pa sa) := by
  intro ch rest
  induction rest generalizing ch with
  | nil =>
    intro elemPtr rb hlen hbnd hsp hx19 hx20 hx21 hsimd
    have hven338 := hpl.no_veneers tryDecryptWithStateAtom.id 0x338
    have hch_ok := handshake_drop_glue_chain_of_code m elemPtr ch pa sa hpl (td_ctx_drop_chain hctx) hrt hm
    unfold ReachesAt
    simp only [List.length_singleton, ProtoChainSliceOwn, Nat.mul_one, sepConj_emp] at hbnd hx21 ⊢
    have hr0 : rb = { rb with sp := spF, x19 := elemPtr, x20 := baseBuf, x21 := 1#64 } := by
      rcases rb with ⟨⟩; dsimp only at hsp hx19 hx20 hx21 ⊢; rw [hsp, hx19, hx20, hx21]
    rw [hr0]; sym_steps
    sym_call hch_ok
    have hs_a := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
    sym_steps to 0x348; sym_bind_regs rbCur
    have hs_b := simdCsEq_upd hs_a rfl
    sym_pack_post [rbCur]
  | cons ch2 rest2 ih =>
    intro elemPtr rb hlen hbnd hsp hx19 hx20 hx21 hsimd
    have hven338 := hpl.no_veneers tryDecryptWithStateAtom.id 0x338
    have hch_ok := handshake_drop_glue_chain_of_code m elemPtr ch pa sa hpl (td_ctx_drop_chain hctx) hrt hm
    unfold ReachesAt
    rw [show ProtoChainSliceOwn m.Block elemPtr .full (ch :: ch2 :: rest2) =
      (ProtoChainOwn m.Block elemPtr .full ch ∗
        ProtoChainSliceOwn m.Block (elemPtr + 104#64) .full (ch2 :: rest2)) from rfl]
    let lenW := BitVec.ofNat 64 (ch :: ch2 :: rest2).length
    have hr0 : rb = { rb with sp := spF, x19 := elemPtr, x20 := baseBuf, x21 := lenW } := by
      rcases rb with ⟨⟩; dsimp only [lenW] at hsp hx19 hx20 hx21 ⊢; rw [hsp, hx19, hx20, hx21]
    rw [hr0]; sym_steps
    sym_call hch_ok
    have hs_a := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
    sym_steps to 0x344; sym_branch hbne
    · have hsub := ofNat64_sub_one (n := (ch :: ch2 :: rest2).length) (by simp) hlen
      have hbnd' : (elemPtr + 104#64).toNat + 104 * (ch2 :: rest2).length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
          Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
        simp only [List.length_cons] at hbnd ⊢; omega
      sym_bind_regs rbNext
      have hs_b := simdCsEq_upd hs_a rfl
      have hih := ih ch2 (elemPtr + 104#64) rbNext
        (by simp only [List.length_cons] at hlen ⊢; omega) hbnd'
        rfl rfl rfl (by dsimp [rbNext, lenW]; simpa [List.length_cons] using hsub) hs_b
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
      sym_open_inv as ⟨rb', hsp', hx20', hsimd'⟩
      refine reaches_merge_uninit elemPtr 104 (104 * (ch2 :: rest2).length)
        (by simp only [List.length_cons] at hbnd ⊢; omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show 104 + 104 * (ch2 :: rest2).length = 104 * (ch :: ch2 :: rest2).length by
        simp only [List.length_cons]; omega]
      sym_pack_post [rb']
    · exfalso
      simp only [bne_eq_false_iff_eq] at hbne
      have htn := congrArg BitVec.toNat hbne
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlen; omega)] at htn
      simp only [List.length_cons, show (1#64 : BitVec 64).toNat = 1 from rfl] at htn; omega

set_option maxHeartbeats 400000 in
/-- Shared error cleanup epilogue (`+0x304..+0x3a8`): moves the 48-byte `SignalProtocolError`
payload (`w0 @ x26`, `tail40 @ spF+0x168`) into `sretPtr`, drops
`VecProtoChainOwn` at `spF + 0x38` and `RustVecU8Own` at `spF + 0xe8`, and returns via
`try_decrypt_ret_epilogue`. -/
theorem try_decrypt_err_cleanup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr w0 : BitVec 64)
    (tail40 : List (BitVec 8)) (chs : List ProtoChainData) (pqrBs : List (BitVec 8))
    (KeepPayload : SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (ht40 : tail40.length = 40)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx26 : rb.x26 = w0)
    (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 0x5e0#64
    let innerNeed := 4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF innerNeed ∗
        ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 0x38 ∗
        VecProtoChainOwn m.Block (spF + 0x38#64) .full chs ∗
        ptsToUninit (spF + 0x50#64) 0x98 ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full pqrBs ∗
        ptsToUninit (spF + 0x100#64) 0x68 ∗
        ptsTo (spF + 0x168#64) .full tail40 ∗
        ptsToUninit (spF + 0x190#64) 0x3f0 ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
        (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)) := by
  intro spF innerNeed
  have _ := hsret48
  have hsd_pl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hven360 := hpl.no_veneers tryDecryptWithStateAtom.id 0x360
  have hven374 := hpl.no_veneers tryDecryptWithStateAtom.id 0x374
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x26 := w0 } := by
    rcases rb with ⟨⟩; dsimp only at hsp hx19 hx20 hx26 ⊢; rw [hsp, hx19, hx20, hx26]
  let b1 := tail40.take 16
  let b2 := (tail40.drop 16).take 8
  let b4 := tail40.drop 24
  have hb1 : b1.length = 16 := by simp [b1, ht40]
  have hb2 : b2.length = 8 := by simp [b2, ht40]
  have hb4 : b4.length = 16 := by simp [b4, ht40]
  have ht24 : b2 ++ b4 = tail40.drop 16 := by
    dsimp only [b2, b4]
    have hd : tail40.drop 24 = (tail40.drop 16).drop 8 := by rw [List.drop_drop]
    rw [hd, List.take_append_drop]
  have ht40_eq : tail40 = b1 ++ (b2 ++ b4) := by
    rw [ht24]; exact (List.take_append_drop 16 tail40).symm
  have hsp_split1 : ptsTo (spF + 0x168#64) .full tail40 =
      (ptsTo (spF + 0x168#64) .full b1 ∗
        ptsTo (spF + 0x178#64) .full b2 ∗
        ptsTo (spF + 0x180#64) .full b4) := by
    conv_lhs => rw [ht40_eq]
    have s1 := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := b1) (bs2 := b2 ++ b4)
      (by rw [hb1, List.length_append, hb2, hb4]; bv_omega)
    have s2 := ptsTo_append (addr := spF + 0x178#64) (dq := .full) (bs1 := b2) (bs2 := b4)
      (by rw [hb2, hb4]; bv_omega)
    rw [hb1, show (spF + 0x168#64) + 16#64 = spF + 0x178#64 by bv_omega] at s1
    rw [hb2, show (spF + 0x178#64) + 8#64 = spF + 0x180#64 by bv_omega] at s2
    rw [s1, s2]
  have hsret_merge :
      (ptsTo (sretPtr + 8#64) .full b1 ∗
        ptsTo (sretPtr + 24#64) .full b2 ∗
        ptsTo (sretPtr + 32#64) .full b4) =
      ptsTo (sretPtr + 8#64) .full tail40 := by
    conv_rhs => rw [ht40_eq]
    have s1 := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := b1) (bs2 := b2 ++ b4)
      (by rw [hb1, List.length_append, hb2, hb4]; bv_omega)
    have s2 := ptsTo_append (addr := sretPtr + 24#64) (dq := .full) (bs1 := b2) (bs2 := b4)
      (by rw [hb2, hb4]; bv_omega)
    rw [hb1, show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega] at s1
    rw [hb2, show (sretPtr + 24#64) + 8#64 = sretPtr + 32#64 by bv_omega] at s2
    rw [s1, s2]
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hvhdr, hchle, hcap63, h104lt, hbnz, hbal, hbbnd⟩
  sym_open_inv [RustVecU8Own] as ⟨pCap, pPtr, hphdr, hple, hp63, hpnz, hpbnd⟩
  have hpair_ch : ∀ n : Nat,
      (ptsToU64 ((spF + 0x38#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((spF + 0x38#64) + 16#64) .full (BitVec.ofNat 64 n)) =
      ptsTo (spF + 0x40#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 n)) := by
    intro n
    rw [show (spF + 0x38#64) + 8#64 = spF + 0x40#64 by bv_omega,
        show (spF + 0x38#64) + 16#64 = (spF + 0x40#64) + 8#64 by bv_omega]
    exact ptsToU64_pair_eq (spF + 0x40#64) bufPtr (BitVec.ofNat 64 n)
  sep_rw [Entails.of_eq (hpair_ch chs.length), Entails.of_eq hsp_split1]
  rw [hr]
  sym_steps to 0x32c
  rw [leBytes128_word128_exact hb1, leBytes64_word64_exact hb2, leBytes128_word128_exact hb4,
      show (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 by bv_omega,
      show (spF + 256#64) + 80#64 = spF + 0x150#64 by bv_omega,
      show (spF + 0x150#64) + 8#64 = spF + 0x158#64 by bv_omega]
  have hpack_err :
      (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsTo sretPtr .full (leBytes64 w0) ∗
        ptsTo (sretPtr + 8#64) .full b1 ∗
        ptsTo (sretPtr + 24#64) .full b2 ∗
        ptsTo (sretPtr + 32#64) .full b4) ⊢
      PollReadyVecResultOwn m.Block sretPtr none := by
    dsimp only [PollReadyVecResultOwn, ptsToU64]
    have hp_e : ∀ (W A B C D : SepProp),
        (W ∗ A ∗ B ∗ C ∗ D) = (W ∗ A ∗ (B ∗ C ∗ D)) := by intros; sep_perm
    rw [hp_e, hsret_merge]
    have hp_e2 : ∀ (W A T : SepProp), (W ∗ A ∗ T) = (W ∗ (A ∗ T)) := by intros; sep_perm
    rw [hp_e2]; exact sepImp_mp _ _
  have hafter_chains : ∀ (chsLen : Nat) (rbC : MachineRegs),
      rbC.sp = spF → rbC.x20 = bufPtr → SimdCsEq rb0 rbC →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x348#64)
        (ctx ∗ regsOwn rbC ∗ StackBelow spF innerNeed ∗
          PollReadyVecResultOwn m.Block sretPtr none ∗
          ptsToUninit spF 0x38 ∗
          ptsToU64 (spF + 0x38#64) .full (BitVec.ofNat 64 cap) ∗
          ptsTo (spF + 0x40#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 chsLen)) ∗
          (if cap = 0 then emp else ptsToUninit bufPtr (104 * cap) ∗ m.Block bufPtr (104 * cap)) ∗
          ptsToUninit (spF + 0x50#64) 0x98 ∗
          ptsToU64 (spF + 0xe8#64) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 ((spF + 0xe8#64) + 8#64) .full pPtr ∗
          ptsToU64 ((spF + 0xe8#64) + 16#64) .full (BitVec.ofNat 64 pqrBs.length) ∗
          (if pCap = 0 then emp
           else ptsTo pPtr .full pqrBs ∗
             ptsToUninit (pPtr + BitVec.ofNat 64 pqrBs.length) (pCap - pqrBs.length) ∗
             m.Block pPtr pCap) ∗
          ptsToUninit (spF + 0x100#64) 0x480 ∗
          TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
          (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)) := by
    intro chsLen rbC hc_sp hc_20 hc_simd
    have hrC : rbC = { rbC with sp := spF, x20 := bufPtr } := by
      rcases rbC with ⟨⟩; dsimp only at hc_sp hc_20 ⊢; rw [hc_sp, hc_20]
    have hafter_vec_dealloc : ∀ (rbD : MachineRegs),
        rbD.sp = spF → SimdCsEq rb0 rbD →
        Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x364#64)
          (ctx ∗ regsOwn rbD ∗ StackBelow spF innerNeed ∗
            PollReadyVecResultOwn m.Block sretPtr none ∗
            ptsToUninit spF 0xe8 ∗
            ptsToU64 (spF + 0xe8#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 ((spF + 0xe8#64) + 8#64) .full pPtr ∗
            ptsToU64 ((spF + 0xe8#64) + 16#64) .full (BitVec.ofNat 64 pqrBs.length) ∗
            (if pCap = 0 then emp
             else ptsTo pPtr .full pqrBs ∗
               ptsToUninit (pPtr + BitVec.ofNat 64 pqrBs.length) (pCap - pqrBs.length) ∗
               m.Block pPtr pCap) ∗
            ptsToUninit (spF + 0x100#64) 0x480 ∗
            TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
            (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)) := by
      intro rbD hd_sp hd_simd
      have hrD : rbD = { rbD with sp := spF } := by
        rcases rbD with ⟨⟩; dsimp only at hd_sp ⊢; rw [hd_sp]
      rw [hrD, show (spF + 0xe8#64) + 8#64 = spF + 0xf0#64 by bv_omega,
          show (spF + 0xe8#64) + 16#64 = spF + 0xf8#64 by bv_omega]
      sym_steps to 0x368; sym_branch hp0
      · have hpc0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hp0
        subst hpc0; simp only [↓reduceIte, emp_sepConj]; dsimp only [ptsToU64]
        refine reaches_forget_ptsTo (spF + 0xe8#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo (spF + 0xf0#64) 8 (by sep_frame; exact Entails.rfl) rfl
            (reaches_forget_ptsTo (spF + 0xf8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_))
        refine reaches_merge_uninit spF 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit spF 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit spF 0xf8 8 (by decide) (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit spF 0x100 0x480 (by decide) (by sep_frame; exact Entails.rfl) ?_)))
        sym_bind_regs rbE
        exact Reaches.mono_pre (by sep_frame)
          (try_decrypt_ret_epilogue m pops hcode rb0 rbE _ hsp_bound hsp_al rfl (simdCsEq_upd hd_simd rfl))
      · have hpc_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hp0
        simp only [hpc_ne, ↓reduceIte]
        sym_steps to 0x374
        refine reaches_forget_ptsTo pPtr pqrBs.length (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_merge_uninit pPtr pqrBs.length (pCap - pqrBs.length) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        rw [Nat.add_sub_of_le hple]
        have hp_tn : (BitVec.ofNat 64 pCap).toNat = pCap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym_call (dealloc_no_refund_in_runtime_ctx m pPtr pCap pa sa hsd_pl hrt hm)
        have hs_p := simdCsEq_step hd_simd ‹CalleeSavedPreserved _ _›
        sym_steps to 0x38c; dsimp only [ptsToU64]
        refine reaches_forget_ptsTo (spF + 0xe8#64) 8 (by sep_frame; exact Entails.rfl) rfl
          (reaches_forget_ptsTo (spF + 0xf0#64) 8 (by sep_frame; exact Entails.rfl) rfl
            (reaches_forget_ptsTo (spF + 0xf8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_))
        refine reaches_merge_uninit spF 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit spF 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit spF 0xf8 8 (by decide) (by sep_frame; exact Entails.rfl)
              (reaches_merge_uninit spF 0x100 0x480 (by decide) (by sep_frame; exact Entails.rfl) ?_)))
        sym_bind_regs rbE
        exact Reaches.mono_pre (by sep_frame)
          (try_decrypt_ret_epilogue m pops hcode rb0 rbE _ hsp_bound hsp_al rfl (simdCsEq_upd hs_p rfl))
    rw [hrC]; sym_steps to 0x34c; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hc0; simp only [↓reduceIte, emp_sepConj]; dsimp only [ptsToU64]
      refine reaches_forget_ptsTo (spF + 0x38#64) 8 (by sep_frame; exact Entails.rfl) rfl
        (reaches_forget_ptsTo (spF + 0x40#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_)
      refine reaches_merge_uninit spF 0x38 8 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit spF 0x40 16 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit spF 0x50 0x98 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      sym_bind_regs rbD
      exact Reaches.mono_pre (by sep_frame)
        (hafter_vec_dealloc rbD rfl (simdCsEq_upd hc_simd rfl))
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      sym_steps to 0x360
      rw [mul104_bv_eq h104lt]
      sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr (104 * cap) pa sa hsd_pl hrt hm)
      have hs_v := simdCsEq_step hc_simd ‹CalleeSavedPreserved _ _›; dsimp only [ptsToU64]
      refine reaches_forget_ptsTo (spF + 0x38#64) 8 (by sep_frame; exact Entails.rfl) rfl
        (reaches_forget_ptsTo (spF + 0x40#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_)
      refine reaches_merge_uninit spF 0x38 8 (by decide) (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit spF 0x40 16 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit spF 0x50 0x98 (by decide) (by sep_frame; exact Entails.rfl) ?_))
      sym_bind_regs rbD
      exact Reaches.mono_pre (by sep_frame)
        (hafter_vec_dealloc rbD rfl hs_v)
  have hmerge_mid : ∀ (P R : SepProp) {pc : BitVec 64} {post : BitVec 64 → SepProp},
      (P ⊢ (ptsToUninit (spF + 0x100#64) 0x40 ∗
            ptsTo (spF + 0x140#64) .full b1 ∗
            ptsTo (spF + 0x150#64) .full b2 ∗
            ptsToUninit (spF + 0x158#64) 0x10 ∗
            ptsTo (spF + 0x168#64) .full b1 ∗
            ptsTo (spF + 0x178#64) .full b2 ∗
            ptsTo (spF + 0x180#64) .full b4 ∗
            ptsToUninit (spF + 0x190#64) 0x3f0) ∗ R) →
      Reaches onExit pc (ptsToUninit (spF + 0x100#64) 0x480 ∗ R) post →
      Reaches onExit pc P post := by
    intro P R pc post hperm hk
    refine Reaches.mono_pre hperm ?_
    refine reaches_forget_ptsTo (spF + 0x140#64) 16 (by sep_frame; exact Entails.rfl) hb1
      (reaches_forget_ptsTo (spF + 0x150#64) 8 (by sep_frame; exact Entails.rfl) hb2
        (reaches_forget_ptsTo (spF + 0x168#64) 16 (by sep_frame; exact Entails.rfl) hb1
          (reaches_forget_ptsTo (spF + 0x178#64) 8 (by sep_frame; exact Entails.rfl) hb2
            (reaches_forget_ptsTo (spF + 0x180#64) 16 (by sep_frame; exact Entails.rfl) hb4 ?_))))
    refine reaches_merge_uninit (spF + 0x100#64) 0x40 0x10 (by decide)
      (by rw [show (spF + 0x100#64) + 0x40#64 = spF + 0x140#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x100#64) 0x50 0x08 (by decide)
      (by rw [show (spF + 0x100#64) + 0x50#64 = spF + 0x150#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x100#64) 0x58 0x10 (by decide)
      (by rw [show (spF + 0x100#64) + 0x58#64 = spF + 0x158#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x100#64) 0x68 0x10 (by decide)
      (by rw [show (spF + 0x100#64) + 0x68#64 = spF + 0x168#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x100#64) 0x78 0x08 (by decide)
      (by rw [show (spF + 0x100#64) + 0x78#64 = spF + 0x178#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x100#64) 0x80 0x10 (by decide)
      (by rw [show (spF + 0x100#64) + 0x80#64 = spF + 0x180#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    exact reaches_merge_uninit (spF + 0x100#64) 0x90 0x3f0 (by decide)
      (by rw [show (spF + 0x100#64) + 0x90#64 = spF + 0x190#64 by bv_omega]; sep_frame) hk
  have hdfrac_p :
      (if pCap = 0 then emp
       else ptsTo pPtr .full pqrBs ∗
         (if Dfrac.full = Dfrac.full then
            ptsToUninit (pPtr + BitVec.ofNat 64 pqrBs.length) (pCap - pqrBs.length) ∗
            m.Block pPtr pCap
          else emp)) =
      (if pCap = 0 then emp
       else ptsTo pPtr .full pqrBs ∗
         ptsToUninit (pPtr + BitVec.ofNat 64 pqrBs.length) (pCap - pqrBs.length) ∗
         m.Block pPtr pCap) := by simp
  have hdfrac_c :
      (if cap = 0 then emp
       else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
         (if Dfrac.full = Dfrac.full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
            m.Block bufPtr (104 * cap)
          else emp)) =
      (if cap = 0 then emp
       else ProtoChainSliceOwn m.Block bufPtr .full chs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
         m.Block bufPtr (104 * cap)) := by simp
  sep_rw [Entails.of_eq hdfrac_p, Entails.of_eq hdfrac_c]
  cases hchs : chs with
  | nil =>
    simp only [List.length_nil, ProtoChainSliceOwn, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero, emp_sepConj]
    sym_steps to 0x348
    sym_bind_regs rbC
    refine hmerge_mid _ _ (by sep_rw [hpack_err]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_frame)
      (hafter_chains 0 rbC rfl rfl (simdCsEq_v8_15 hsimd))
  | cons ch0 rest0 =>
    have hc_ne : cap ≠ 0 := by rw [hchs] at hchle; simp at hchle; omega
    simp only [hc_ne, ↓reduceIte]
    sym_branch hcbz
    · exfalso
      have hlt64 : (ch0 :: rest0).length < 2 ^ 64 := by rw [hchs] at hchle; omega
      have := (ofNat64_eq_zero_iff hlt64).mp hcbz
      simp at this
    · sym_steps to 0x334; sym_bind_regs rbL
      refine hmerge_mid _ _ (by sep_rw [hpack_err]; sep_frame; exact Entails.rfl) ?_
      have hlen_c : (ch0 :: rest0).length < 2 ^ 63 := by rw [hchs] at hchle; omega
      have hbnd_c : bufPtr.toNat + 104 * (ch0 :: rest0).length ≤ 2 ^ 64 := by
        rw [hchs] at hchle; omega
      have hloop := try_decrypt_drop_chains_loop m pa sa innerNeed hpl hctx hcode hrt hm
        spF bufPtr rb0 hsp_al (by dsimp [innerNeed]; omega)
        ch0 rest0 bufPtr rbL hlen_c hbnd_c rfl rfl rfl rfl (simdCsEq_v8_15 hsimd)
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      sym_open_inv as ⟨rbC, hc_sp, hc_20, hc_simd⟩
      have hle_c : (ch0 :: rest0).length ≤ cap := by rwa [hchs] at hchle
      refine reaches_merge_uninit bufPtr (104 * (ch0 :: rest0).length)
        (104 * (cap - (ch0 :: rest0).length)) (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show 104 * (ch0 :: rest0).length + 104 * (cap - (ch0 :: rest0).length) = 104 * cap by
        rw [← Nat.mul_add, Nat.add_sub_of_le hle_c]]
      exact Reaches.mono_pre (by simp only [hc_ne, ↓reduceIte]; sep_frame)
        (hafter_chains (ch0 :: rest0).length rbC hc_sp hc_20 hc_simd)

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
