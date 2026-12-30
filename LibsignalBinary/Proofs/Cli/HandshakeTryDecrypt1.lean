/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import LibsignalBinary.Proofs.Cli.HandshakeClone0

/-!
# `try_decrypt_with_state<Coins>` Narrow Loaded Context & Error-Word Helpers (`Cli.HandshakeTryDecrypt1`)

Defines the minimal 6-atom loaded context (`TryDecryptLoadedCtx`) and `SignalProtocolError`
discriminant-word unpackers (`speValOwn_word0_ne_neg2`, `speOwn_word0_ne_neg2`) for
`tryDecryptWithStateAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memmoveAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord vecNoneNicheWord isSpeCopyTag isSpeStringTag
  SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliTryDecryptCodeCtx CliHandshakeDataCtxPart2
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom
  tryDecrypt_ctx_hs_code hrm_ctx_drop_chain hrm_ctx_memcpy hrm_ctx_memmove
  hrm_ctx_coins hrm_ctx_hs_data2 pers_pair
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reloc_ptsTo reloc_pair reloc_vecU8)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_5Atom)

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
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htry : ctx ⊢ CliTryDecryptCodeCtx pl) :
    ctx ⊢ TryDecryptLoadedCtx pl := by
  unfold TryDecryptLoadedCtx
  exact pers_pair (tryDecrypt_ctx_hs_code htry)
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
    ipm enter as [pure hp, [hw, hpl]]
    rcases hp with ⟨_, htag, hlen⟩
    have htag_le : tag ≤ 34 := by
      unfold isSpeCopyTag at htag
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
      exact htag.1.1.1
    ipm goal exists (speTagBaseWord + BitVec.ofNat 64 tag), pl40
    ipm goal split left []
    · ipm goal pure; exact ⟨hlen, hw_tag tag htag_le⟩
    ipm frame
    ipm intro [hw', hpl']
    dsimp only [SignalProtocolErrorAnyOwn]
    ipm goal exists (.copy tag pl40)
    dsimp only [SignalProtocolErrorValOwn]
    ipm frame!
  | withString tag strBs tail16 =>
    dsimp only [SignalProtocolErrorValOwn]
    ipm enter as [pure hp, [hw, [hstr, htail]]]
    rcases hp with ⟨_, htag, hlen⟩
    have htag_le : tag ≤ 34 := by
      unfold isSpeStringTag at htag
      simp only [Bool.or_eq_true, beq_iff_eq] at htag
      rcases htag with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> omega
    have hrt := reloc_ptsTo .full tail16
    rw [hlen] at hrt
    have h40 := reloc_pair (reloc_vecU8 block .full strBs) hrt (src + 8#64) (dst + 8#64) (by bv_omega)
    dsimp only at h40
    rw [show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at h40
    ipm have ⟨pure rest40, [pure hr40, [hrest, hpack]]⟩ consuming [hstr, htail] by h40
    ipm goal exists (speTagBaseWord + BitVec.ofNat 64 tag), rest40
    ipm goal split left []
    · ipm goal pure; exact ⟨hr40, hw_tag tag htag_le⟩
    ipm frame
    ipm intro [hw', hrest']
    dsimp only [SignalProtocolErrorAnyOwn]
    ipm goal exists (.withString tag strBs tail16)
    dsimp only [SignalProtocolErrorValOwn]
    ipm goal split left []
    · ipm goal pure; exact ⟨hdst, htag, hlen⟩
    ipm frame
    ipm goal apply hyp hpack; ipm goal exact hrest'
  | sessionNotFound opt tail =>
    cases opt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]
      ipm enter as [pure hp, [hw, htail]]
      rcases hp with ⟨_, hlen⟩
      ipm goal exists vecNoneNicheWord, tail
      ipm goal split left []
      · ipm goal pure; exact ⟨hlen, by decide⟩
      ipm frame
      ipm intro [hw', htail']
      dsimp only [SignalProtocolErrorAnyOwn]
      ipm goal exists (.sessionNotFound none tail)
      dsimp only [SignalProtocolErrorValOwn]
      ipm frame!
    | some nameBs =>
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      ipm enter as [pure hp, [⟨pure cap, pure bufPtr, [pure hvec, [hcap, [hbuf, [hlen, hback]]]]⟩, htail]]
      rcases hp with ⟨_, hlen⟩
      rcases hvec with ⟨_, hle, hcap63, hbnz, hbbnd⟩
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
      have hsrc40 : (ptsToU64 (src + 8#64) .full bufPtr ∗
          ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗
          ptsTo (src + 24#64) .full tail) ⊢ ptsTo (src + 8#64) .full tail40 := by
        dsimp only [ptsToU64, tail40]; rw [hs_b, hs_a]; exact Entails.rfl
      have hdst40 : ptsTo (dst + 8#64) .full tail40 ⊢
          (ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 nameBs.length) ∗
            ptsTo (dst + 24#64) .full tail) := by
        dsimp only [ptsToU64, tail40]; rw [hd_a, hd_b]; exact Entails.rfl
      ipm have ht40p consuming [hbuf, hlen, htail] by hsrc40
      ipm goal exists (BitVec.ofNat 64 cap), tail40
      ipm goal split left []
      · ipm goal pure; exact ⟨ht40, by bv_omega⟩
      ipm frame
      ipm intro [hcap', ht40']
      ipm have [hbuf', [hlen', htail']] consuming ht40' by hdst40
      dsimp only [SignalProtocolErrorAnyOwn]
      ipm goal exists (.sessionNotFound (some nameBs) tail)
      dsimp only [SignalProtocolErrorValOwn, RustVecU8Own]
      ipm goal split left []
      · ipm goal pure; exact ⟨hdst, hlen⟩
      ipm goal split right [htail']
      · ipm goal exists cap, bufPtr
        ipm goal split left []
        · ipm goal pure; exact ⟨by omega, hle, hcap63, hbnz, hbbnd⟩
        ipm frame
      · ipm goal exact htail'

theorem speOwn_word0_ne_neg2 {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {err : SignalProtocolError} (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    SignalProtocolErrorOwn block src .full err ⊢
      ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)),
        ⌜tail40.length = 40 ∧ w0 ≠ 0xfffffffffffffffe#64⌝ ∗
        ptsToU64 src .full w0 ∗
        ptsTo (src + 8#64) .full tail40 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block dst .full) := by
  dsimp only [SignalProtocolErrorOwn]
  ipm enter as ⟨pure _rv, [pure _h, hval]⟩
  ipm goal apply by (speValOwn_word0_ne_neg2 hdst); ipm goal exact hval

theorem leBytes64_word64_exact {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

theorem leBytes128_word128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
