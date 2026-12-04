/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Chain -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.KdfAuthUpdate
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfAuth
import LibsignalBinary.Proofs.Spqr.KeyHistoryGrow
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase
import LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.ChainFromVn
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.ChainSendPure
import LibsignalBinary.Proofs.Spqr.MsgSerialize
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f

/-!
# Complete SPQR Callee Contracts for `Cli.SpqrSend` (`Cli.LinkExtSpqrSend1`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `LinkExtSpqrSend1{a,b,d,e}` (`decode_state`, `states_{from,into}_pb`, `poly_*`,
`send_*_chunk`, and `CliSpqrSendArmsExtraDeps`) and proves `.gib2` contracts for the remaining 9
SPQR exports of `CliSpqrSendExtDeps`: `auth_update`, `auth_mac_hdr`, `hkdf_to_vec`,
`chain_{from_pb, into_pb, from_vn, add_epoch, send_key}`, and `message_serialize`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac GName Entails StackBelow Reaches
  Reaches_ptsTo_va_bound emp ptsTo ptsToU64 ptsToUninit regsOwn pers_and_eq_sepConj sepAnd_intro
  sepConj_mono_left sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost)
open CryptoGames.HMAC (hmacWith)
open CryptoVerification.LibsignalSpqrV1 (Epoch Authenticator Chain ChainPB VersionNegotiationPB
  EpochSecret Error Message spqrPolyApi spqrHkdfWith)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cryptoFull libsignalCliStaticLoaded_to_spqrFull
  libsignalCliStaticLoaded_to_spqrExtRo)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (hmacPhysCost hmacSlotsCost hmacTagOutLen
  EncodeTagOpt libcruxHmacSha256VecSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extLibcruxHmacSym spqrAuthUpdateSym spqrAuthMacHdrSym
  spqrHkdfToVecSym spqrChainFromPbSym spqrChainIntoPbSym spqrChainFromVnSym spqrChainAddEpochSym
  spqrChainSendKeySym spqrMessageSerializeSym SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (spqrLoaded_to_kdfAuthCodeCtx)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (libcruxHmacSha256CallSpec)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.KdfConcat (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (SpqrKdfAuthExtDeps slice_concat2_chain_ok
  hkdf_to_slice_chain_ok)
open LibsignalBinary.Proofs.Spqr.KeyHistoryGrow (vecDequeGrowPhysCost)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (chainFromVnPhysCost chainFromVnSlotsCost
  chainFromVnSpec)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainSendPure (chainSendKeyExcept chainSendKeyPhysCost
  chainSendKeySlotsCost)
open LibsignalBinary.Proofs.Spqr.MsgSerialize (spqrMessageSerializeSpec msgSerializePhysNeed
  msgSerializeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (opt_req_le_max_of_phys_avail)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (authUpdateCallSpec authMacHdrCallSpec
  hkdfToVecCallSpec chainFromPbSpec chainIntoPbSpec chainFromVnCallSpec chainAddEpochCallSpec
  chainSendKeyCallSpec messageSerializeCallSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full staticLoaded_to_runtime
  cli_memcpy_uninit_ok cli_memmove_ok cli_calloc_gib2_10908_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliGib2_heap_le_max cliSpqrKdfAuthExtDeps)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e (messageOwn_eq chainOwn_eq chainPBOwn_eq
  versionNegotiationPBOwn_eq chainResultOwn_eq sendKeyResultOwn_eq)

export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (
  CliMlkemPkSlicePlacement CliMlkemPkSliceCtx cli_mlkem_pk1_ok cli_mlkem_pk2_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (
  cli_spqr_poly_next_chunk_ok cli_spqr_poly_next_chunk_tag64_ok
  cli_spqr_header_sent_send_ek_chunk_reloc_ok cli_spqr_ct1_recv_send_ek_chunk_reloc_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (
  cli_spqr_ek_recv_ct1_sampled_send_ct1_chunk_reloc_ok
  cli_spqr_ct2_sampled_send_ct2_chunk_reloc_ok cli_spqr_keys_sampled_send_hdr_chunk_68_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b (
  cli_spqr_poly_encode_bytes_tag64_ok cli_spqr_poly_encode_bytes_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1d (
  cli_spqr_ct1_sampled_send_ct1_chunk_tag64_ok cliSpqrSendArmsExtraDeps_holds
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e (
  chainOwn_eq cli_spqr_send_decode_state_ok cli_spqr_states_into_pb_ok cli_spqr_states_from_pb_ok
)

/-! ## 1. `.gib2` `libcrux_hmac_sha256` & `ChainExtDeps` -/

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

private theorem reaches_false_of_ptsTo_ge60 {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) : Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q :=
  Reaches_ptsTo_va_bound (fun h => hge (by simp [h]))
    fun hva => False.elim (hge (by unfold USER_VA_LIMIT at hva; omega))

private theorem reaches_false_of_byteVec_ge60 {onExit : ProcessOutcome → Prop}
    {block : BitVec 64 → Nat → SepProp} {pc vecPtr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hge : ¬ bs.length < 2 ^ 60) :
    Reaches onExit pc (SpqrByteVecOwn block vecPtr dq bs ∗ R) Q := by
  unfold SpqrByteVecOwn
  sym_open_inv as ⟨cap, _, _, _, _, _, _⟩
  have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_ptsTo_ge60 hge)

private theorem trunc32_and1_of_trunc8_eq1 {w : BitVec 64} (h : w.truncate 8 = 1#8) :
    (w.truncate 32 &&& 1#32) = 1#32 := by
  have hm : w.toNat % 256 = 1 := by
    simpa [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] using congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem hmacWith_take32_length
    (F : CryptoGames.HMAC.ShaState → List (BitVec 8) → CryptoGames.HMAC.ShaState)
    (key data : List (BitVec 8)) : ((hmacWith F key data).take 32).length = 32 := by
  rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hmacWith F key data]; rfl

theorem cli_hmac_gib2_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr extLibcruxHmacSym) ctx
      (libcruxHmacSha256CallSpec realCrypto.F m.Heap m.Block
        sretPtr keyPtr dataPtr dqKey dqData key data pa sa hmacPhysCost hmacSlotsCost 5152) := by
  intro onExit m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hsym_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat)
    (cryptoFullLoadedCtx_sym pl)
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hvec := cf.sym.libcrux_hmac_sha256_vec_ok m sretPtr keyPtr dqKey key dataPtr dqData data
    (some 32#64) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 (by decide) hrt.placement hsym_ctx
    (staticLoaded_to_runtime hstat) hm
    (cli_calloc_gib2_10908_ok hfull i Q sp0 γ hstat hm pa sa 4928 (Nat.le_refl _))
  have hsym_eq : extLibcruxHmacSym = LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSym := rfl
  rw [hsym_eq]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [libcruxHmacSha256CallSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0.truncate 8 = 0#8 ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧
        rb.x3 = dataPtr ∧ rb.x4 = BitVec.ofNat 64 data.length ∧
        rb.x5.truncate 8 = 1#8 ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧
        key.length < 2 ^ 32 ∧ data.length < 2 ^ 32 ∧
        keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        hmacPhysCost ≤ pa ∧ hmacSlotsCost ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 5152 ∗
        (ptsToUninit sretPtr 24 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ m.Heap pa sa)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8,
      hk32, hd32, hkb, hdb, hsr_al, hsr24, hpa, hsa⟩ => ?_
  have hx2_nat : rb.x2.toNat = key.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))]
  have hx4_nat : rb.x4.toNat = data.length := by
    rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))]
  have hcall := hvec rb 5152 hsp (by dsimp [libcruxHmacSha256VecSpec]; rw [hms, hfs]; decide)
  refine Reaches.conseq ?_ (fun _ => ?_) hcall
  · dsimp only [libcruxHmacSha256VecSpec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSha256Spec, EncodeTagOpt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2_nat, hk32, hkb, hx3, hx4_nat, hd32, hdb,
        ⟨trunc32_and1_of_trunc8_eq1 hx5, hx6⟩, hx8, hsr_al, hsr24, hpa, hsa⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [libcruxHmacSha256VecSpec, hmacTagOutLen, realCrypto]
    rw [sha256CompressState_eq_spqrSha256Compress]
    refine sepExists_elim fun outPtr => pure_sepConj_elim_left fun ⟨honz, _, _, hobnd⟩ => ?_
    let tagBs := (hmacWith CryptoVerification.LibsignalSpqrV1.sha256Compress key data).take 32
    have htag32 : tagBs.length = 32 := hmacWith_take32_length _ key data
    refine Entails.trans ?_ (sepExists_intro _ (pa - hmacPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - hmacSlotsCost))
    refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
    unfold SpqrByteVecOwn
    have hpack :
        (ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
          ptsToU64 (sretPtr + 16#64) .full 32#64 ∗
          ptsTo outPtr .full tagBs ∗ ptsToUninit (outPtr + 32#64) 0 ∗ m.Block outPtr 32) ⊢
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ tagBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 tagBs.length) ∗
          (if cap = 0 then emp
           else ptsTo bufPtr .full tagBs ∗
             (if (Dfrac.full : Dfrac) = .full then
                ptsToUninit (bufPtr + BitVec.ofNat 64 tagBs.length) (cap - tagBs.length) ∗
                m.Block bufPtr cap
              else emp))) := by
      refine Entails.trans ?_ (sepExists_intro _ 32)
      refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [htag32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self]
      exact pure_sepConj_intro_left ⟨hsr24, Nat.le_refl 32, by decide, honz, hobnd⟩ (by sep_perm)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
        ptsToU64 (sretPtr + 16#64) .full 32#64 ∗
        ptsTo outPtr .full tagBs ∗ ptsToUninit (outPtr + 32#64) 0 ∗ m.Block outPtr 32) ∗
      (ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗
        m.Heap (pa - hmacPhysCost) (sa - hmacSlotsCost))) ?_
    exact Entails.trans (sepConj_mono_left _ hpack) (by sep_perm)

theorem cliSpqrChainExtDeps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ChainExtDeps onExit pl ctx realCrypto.F m 4976 1440 4880 4960 1680 := by
  intro onExit m
  have hrt_ctx := staticLoaded_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hrs : Nat.max 64 m.reallocStackNeed = 4960 := rfl
  have hro := libsignalCliStaticLoaded_to_spqrExtRo hstat
  have hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx (libsignalCliStaticLoaded_to_spqrFull hstat) hro
  have hkdfDeps : SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx m 4880 4928 1680 208 :=
    hms ▸ hfs ▸ cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm
  exact
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hfull.spqrFull.kdfAuth hkdfCtx hkdfDeps
      shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
      alloc_ok := fun pa sa => hms ▸ hrt.rust_alloc_ok m pa sa hrt_ctx hm
      realloc_ok := fun ptr bs oldReq pa sa => hrs ▸ hrt.rust_realloc_ok m ptr bs oldReq pa sa hrt_ctx hm
      dealloc_ok := fun ptr req pa sa => hfs ▸ hrt.rust_dealloc_block_ok m ptr req pa sa hrt_ctx hm
      memcpy_ok := cli_memcpy_uninit_ok hfull hstat .full
      memmove_ok := cli_memmove_ok hfull hstat .full }

/-! ## 2. Remaining 9 `.gib2` SPQR Callees of `CliSpqrSendExtDeps` -/

theorem cli_spqr_auth_update_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
    (k : List (BitVec 8)) (pa sa : Nat)
    (hrk : auth.rootKey.length = 32) (hk : k.length = 32) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (authUpdateCallSpec realCrypto.F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        cliSpqrSendBudgets.authUpdatePhys cliSpqrSendBudgets.authUpdateSlots
        cliSpqrSendBudgets.authUpdateStack) := by
  intro onExit m
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  exact (spqr_full_satisfies hfull.spqrFull).auth_update_ok selfPtr kPtr dqK auth ep k pa sa
    cliSpqrSendBudgets.authUpdatePhys cliSpqrSendBudgets.authUpdateSlots
    cliSpqrSendBudgets.authUpdateStack
    (libsignalCliStaticLoaded_to_spqrFull hstat) (libsignalCliStaticLoaded_to_spqrExtRo hstat)
    (cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm)
    (by dsimp only [cliSpqrSendBudgets]; rw [hrk, hk])
    (by dsimp only [cliSpqrSendBudgets]; rw [hrk, hk])
    (by dsimp only [cliSpqrSendBudgets]; rw [hms, hfs]; decide)

theorem cli_spqr_auth_mac_hdr_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
    (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa : Nat)
    (hhdr : hdr.length = 64) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrAuthMacHdrSym) ctx
      (authMacHdrCallSpec realCrypto.F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr
        auth ep hdr mac pa sa cliSpqrSendBudgets.authMacHdrPhys
        cliSpqrSendBudgets.authMacHdrSlots cliSpqrSendBudgets.authMacHdrStack) := by
  intro onExit m
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  exact (spqr_full_satisfies hfull.spqrFull).auth_mac_hdr_ok
    selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac pa sa
    cliSpqrSendBudgets.authMacHdrPhys cliSpqrSendBudgets.authMacHdrSlots
    cliSpqrSendBudgets.authMacHdrStack
    (libsignalCliStaticLoaded_to_spqrFull hstat) (libsignalCliStaticLoaded_to_spqrExtRo hstat)
    (cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm)
    (by dsimp only [cliSpqrSendBudgets]; rw [hhdr])
    (by dsimp only [cliSpqrSendBudgets]; rw [hhdr])
    (by dsimp only [cliSpqrSendBudgets]; rw [hms, hfs]; decide)
    (fun kP dP pa0 sa0 =>
      cli_hmac_gib2_ok hfull hrt i Q sp0 γ hstat hm sretPtr kP dP dqSelf .full auth.macKey _ pa0 sa0)

theorem cli_spqr_hkdf_to_vec_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
    (salt ikm info : List (BitVec 8)) (okmLen pa sa : Nat) (hokm : okmLen ≤ 64) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrHkdfToVecSym) ctx
      (hkdfToVecCallSpec realCrypto.F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr
        dqSalt dqIkm dqInfo salt ikm info okmLen pa sa
        cliSpqrSendBudgets.hkdfToVecPhys cliSpqrSendBudgets.hkdfToVecSlots
        cliSpqrSendBudgets.hkdfToVecStack) := by
  intro onExit m
  have hp_le : optAllocPhysCost okmLen ≤ cliSpqrSendBudgets.hkdfToVecPhys := by
    dsimp only [optAllocPhysCost, cliSpqrSendBudgets,
      LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocPhysCost]
    have h64 : ¬(64 = 0) := by decide
    simp only [h64, ↓reduceIte]
    split
    · decide
    · unfold mallocPhysCost MMAP_THRESHOLD
      simp only [show okmLen < 131052 by omega, show (64 : Nat) < 131052 by decide, ↓reduceIte]
      change Nat.min _ _ ≤ Nat.min _ _; rw [show Nat.min = min from rfl]; omega
  have hs_le : optAllocSlotsCost okmLen ≤ cliSpqrSendBudgets.hkdfToVecSlots := by
    have hrhs : cliSpqrSendBudgets.hkdfToVecSlots = 32 := by decide
    rw [hrhs]; dsimp only [optAllocSlotsCost]
    split
    · decide
    · unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega
  exact (spqr_full_satisfies hfull.spqrFull).hkdf_to_vec_ok
    saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo salt ikm info okmLen pa sa
    cliSpqrSendBudgets.hkdfToVecPhys cliSpqrSendBudgets.hkdfToVecSlots
    cliSpqrSendBudgets.hkdfToVecStack
    (libsignalCliStaticLoaded_to_spqrFull hstat) (libsignalCliStaticLoaded_to_spqrExtRo hstat)
    (cliSpqrKdfAuthExtDeps hfull hrt i Q sp0 γ hstat hm) hp_le hs_le
    (by dsimp only [cliSpqrSendBudgets]; decide)

theorem cli_spqr_chain_from_pb_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa m.freeStackNeed) := by
  intro onExit m
  have hcall := (spqr_full_satisfies hfull.spqrFull).chain_from_pb_ok m pbPtr sretPtr pb pa sa
    m.freeStackNeed (libsignalCliStaticLoaded_to_spqrFull hstat)
    (fun p r a s => hrt.rust_dealloc_block_ok m p r a s (staticLoaded_to_runtime hstat) hm)
  exact abiCallOk_conseq hcall (Nat.le_refl _)
    (fun _ => by
      dsimp only [chainFromPbSpec, LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase.chainFromPbSpec]
      rw [chainPBOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [chainFromPbSpec, LibsignalBinary.Proofs.Spqr.ChainFromPbAfterBase.chainFromPbSpec]
      rw [chainResultOwn_eq]; exact Entails.rfl)

theorem cli_spqr_chain_into_pb_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa m.mallocStackNeed m.freeStackNeed) := by
  intro onExit m
  have hrt_ctx := staticLoaded_to_runtime hstat
  have hcall := (spqr_full_satisfies hfull.spqrFull).chain_into_pb_ok m selfPtr sretPtr ch pa sa
    m.mallocStackNeed m.freeStackNeed (libsignalCliStaticLoaded_to_spqrFull hstat)
    (hrt.rust_no_alloc_shim_ok hrt_ctx)
    (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
    (fun p r a s => hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
  exact abiCallOk_conseq hcall (Nat.le_refl _)
    (fun _ => by
      dsimp only [chainIntoPbSpec, LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop.chainIntoPbSpec,
        LibsignalBinary.Proofs.Spqr.ChainDefs.optAllocPhysCost,
        LibsignalBinary.Proofs.Spqr.ChainDefs.optAllocSlotsCost,
        LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.optAllocPhysCost,
        LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.optAllocSlotsCost]
      rw [chainOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [chainIntoPbSpec, LibsignalBinary.Proofs.Spqr.ChainIntoPbLoop.chainIntoPbSpec,
        LibsignalBinary.Proofs.Spqr.ChainDefs.optAllocPhysCost,
        LibsignalBinary.Proofs.Spqr.ChainDefs.optAllocSlotsCost,
        LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.optAllocPhysCost,
        LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.optAllocSlotsCost]
      rw [chainPBOwn_eq]; exact Entails.rfl)

theorem cli_spqr_chain_from_vn_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (vnPtr sretPtr : BitVec 64) (dqVn : Dfrac) (vn : VersionNegotiationPB) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainFromVnSym) ctx
      (chainFromVnCallSpec realCrypto.F m.Heap m.Block vnPtr sretPtr dqVn vn pa sa
        cliSpqrSendBudgets.chainFromVnPhys cliSpqrSendBudgets.chainFromVnSlots
        cliSpqrSendBudgets.chainFromVnStack) := by
  intro onExit m
  have hp_le : chainFromVnPhysCost vn ≤ chainNewPhysCost := by
    unfold chainFromVnPhysCost; split <;> [exact Nat.le_refl _; exact Nat.zero_le _]
  have hs_le : chainFromVnSlotsCost vn ≤ chainNewSlotsCost := by
    unfold chainFromVnSlotsCost; split <;> [exact Nat.le_refl _; exact Nat.zero_le _]
  have hcall := (spqr_full_satisfies hfull.spqrFull).chain_from_vn_ok realCrypto.F m
    dqVn vnPtr sretPtr vn pa sa (libsignalCliStaticLoaded_to_spqrFull hstat)
    (cliSpqrChainExtDeps hfull hrt i Q sp0 γ hstat hm)
  exact abiCallOk_conseq hcall
    (by dsimp only [LibsignalBinary.Proofs.Spqr.Chain.chainFromVnCallSpec, chainFromVnSpec,
          chainFromVnCallSpec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [chainFromVnCallSpec, LibsignalBinary.Proofs.Spqr.Chain.chainFromVnCallSpec,
        cliSpqrSendBudgets]
      rw [versionNegotiationPBOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h0, h8, _, _, _, hs0, hp, hsl⟩ =>
        pure_sepConj_intro_left ⟨h0, h8, hs0, by omega, by omega⟩ (by sep_perm))
    (fun _ _ => by
      dsimp only [chainFromVnCallSpec, LibsignalBinary.Proofs.Spqr.Chain.chainFromVnCallSpec,
        chainFromVnSpec, cliSpqrSendBudgets]
      rw [chainResultOwn_eq, versionNegotiationPBOwn_eq]
      refine Entails.trans ?_ (sepExists_intro _ (pa - chainFromVnPhysCost vn))
      refine Entails.trans ?_ (sepExists_intro _ (sa - chainFromVnSlotsCost vn))
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm))

theorem cli_spqr_chain_add_epoch_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochCallSpec realCrypto.F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (cliSpqrSendBudgets.chainAddEpochPhys ch.links.length)
        (cliSpqrSendBudgets.chainAddEpochSlots ch.links.length)
        cliSpqrSendBudgets.chainAddEpochStack) := by
  intro onExit m
  by_cases hnr : ch.nextRoot.length < 2 ^ 60
  · by_cases hes : es.secret.length < 2 ^ 60
    · intro rb cap hsp hneed
      refine Reaches.mono_pre
        (keep_pure (Entails.trans (by dsimp only [chainAddEpochCallSpec]; sep_cancel)
          (cliGib2_heap_le_max (phdrAddr := phdrAddr) (phnum := phnum) hfull i Q sp0 γ pa sa)))
        (Reaches.pure_left fun hpa => ?_)
      refine Reaches.assert_pure
        (φ := Chain.addEpoch (spqrHkdfWith realCrypto.F) ch es = .ok ch' ∧
          chainAddEpochPhysCost ch.links.length ≤ pa)
        (by
          dsimp only [chainAddEpochCallSpec, cliSpqrSendBudgets]
          sep_frame
          exact ⟨hpure.2.2.1, hpure.2.2.2.2.2.2.2.2.1⟩)
        fun ⟨hadd, hphys⟩ => ?_
      have hcur_ne : ch.currentEpoch ≠ 0xffffffffffffffff#64 := by
        intro h; simp [Chain.addEpoch, h] at hadd
      have hep_eq : es.epoch = ch.currentEpoch + 1#64 := by
        by_contra h
        have hb : (es.epoch != ch.currentEpoch + 1#64) = true := bne_iff_ne.mpr h
        simp [Chain.addEpoch, hcur_ne, hb] at hadd
      have hgrow_max : 112 * rawVecGrowOneCap ch.links.length ≤ MAX_MALLOC_REQ := by
        have hv : LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocPhysCost
            (112 * rawVecGrowOneCap ch.links.length) ≤ pa := by
          dsimp only [chainAddEpochPhysCost, vecDequeGrowPhysCost, reallocPhysCost,
            LibsignalBinary.Proofs.Spqr.InitApiDefs.optAllocPhysCost] at hphys ⊢
          split_ifs at hphys ⊢ <;> omega
        exact opt_req_le_max_of_phys_avail hv hpa
      have hcall := (spqr_full_satisfies hfull.spqrFull).chain_add_epoch_ok realCrypto.F m
        selfPtr esPtr ch es pa sa (libsignalCliStaticLoaded_to_spqrFull hstat)
        (cliSpqrChainExtDeps hfull hrt i Q sp0 γ hstat hm) (by decide)
      have hok : AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
          (chainAddEpochCallSpec realCrypto.F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
            (cliSpqrSendBudgets.chainAddEpochPhys ch.links.length)
            (cliSpqrSendBudgets.chainAddEpochSlots ch.links.length)
            cliSpqrSendBudgets.chainAddEpochStack) := by
        refine AbiCallOk.conseq
          (spec := LibsignalBinary.Proofs.Spqr.ChainAddEpochPure.chainAddEpochSpec
            realCrypto.F m.Heap m.Block selfPtr esPtr ch es pa sa 1440 4880 4960 1680)
          (by dsimp only [LibsignalBinary.Proofs.Spqr.ChainAddEpochPure.chainAddEpochSpec,
                chainAddEpochCallSpec, cliSpqrSendBudgets]; decide)
          (fun _ => by
            dsimp only [chainAddEpochCallSpec,
              LibsignalBinary.Proofs.Spqr.ChainAddEpochPure.chainAddEpochSpec, cliSpqrSendBudgets]
            rw [chainOwn_eq]
            exact pure_sepConj_elim_left fun ⟨h0, h1, _, _, _, _, _, _, hp, hsl⟩ =>
              pure_sepConj_intro_left ⟨h0, h1, hcur_ne, hep_eq, hnr, hes, hgrow_max, hp, hsl⟩
                Entails.rfl)
          (fun _ _ => by
            dsimp only [chainAddEpochCallSpec,
              LibsignalBinary.Proofs.Spqr.ChainAddEpochPure.chainAddEpochSpec, cliSpqrSendBudgets]
            refine pure_sepConj_elim_left fun hadd' => ?_
            have heq : _ = ch' := Except.ok.inj (hadd'.symm.trans hadd)
            rw [heq, chainOwn_eq]
            refine Entails.trans ?_ (sepExists_intro _ (pa - chainAddEpochPhysCost ch.links.length))
            refine Entails.trans ?_ (sepExists_intro _ (sa - chainAddEpochSlotsCost ch.links.length))
            exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
          hcall
      exact hok rb cap hsp hneed
    · apply AbiCallOk.of_exact_stack; intro _ _
      dsimp only [chainAddEpochCallSpec, LibsignalBinary.Proofs.Cli.SpqrSendDefs.EpochSecretOwn]
      rw [← LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f.spqrByteVecOwn_eq]
      exact Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_false_of_byteVec_ge60 hes)
  · apply AbiCallOk.of_exact_stack; intro _ _
    dsimp only [chainAddEpochCallSpec]; rw [← chainOwn_eq]
    sym_open_inv [LibsignalBinary.Proofs.Spqr.Defs.ChainOwn]
    exact Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (reaches_false_of_byteVec_ge60 (block := m.Block) (vecPtr := selfPtr + 0x20#64) (dq := .full) hnr)

theorem cli_spqr_chain_send_key_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (selfPtr sretPtr : BitVec 64) (ch ch' : Chain) (ep : Epoch)
    (res : Except Error (BitVec 32 × List (BitVec 8))) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyCallSpec realCrypto.F m.Heap m.Block selfPtr sretPtr ch ch' ep res pa sa
        cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
        cliSpqrSendBudgets.chainSendKeyStack) := by
  intro onExit m
  have hp_le : chainSendKeyPhysCost ch ep ≤ cliSpqrSendBudgets.chainSendKeyPhys := by
    unfold chainSendKeyPhysCost; dsimp only [cliSpqrSendBudgets]
    split <;> [decide; (split <;> decide)]
  have hs_le : chainSendKeySlotsCost ch ep ≤ cliSpqrSendBudgets.chainSendKeySlots := by
    unfold chainSendKeySlotsCost; dsimp only [cliSpqrSendBudgets]
    split <;> [decide; (split <;> decide)]
  have hcall := (spqr_full_satisfies hfull.spqrFull).chain_send_key_nopanic_ok realCrypto.F m
    selfPtr sretPtr ch ep pa sa (libsignalCliStaticLoaded_to_spqrFull hstat)
    (cliSpqrChainExtDeps hfull hrt i Q sp0 γ hstat hm)
  intro rb cap hsp hneed
  refine Reaches.assert_pure
    (φ := match Chain.sendKey (spqrHkdfWith realCrypto.F) ch ep with
      | .ok (c1, out) => ch' = c1 ∧ res = .ok out
      | .error (.err e) => ch' = ch ∧ res = .error e
      | .error (.panic _) => False)
    (by dsimp only [chainSendKeyCallSpec]; sep_frame; exact hpure.2.2.2.1)
    fun hmatch => ?_
  have hok : AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyCallSpec realCrypto.F m.Heap m.Block selfPtr sretPtr ch ch' ep res pa sa
        cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
        cliSpqrSendBudgets.chainSendKeyStack) := by
    refine AbiCallOk.conseq
      (spec := LibsignalBinary.Proofs.Spqr.Chain.chainSendKeyNoPanicSpec
        realCrypto.F m.Heap m.Block selfPtr sretPtr ch ep pa sa 4976 1440 4880 1680)
      (by dsimp only [LibsignalBinary.Proofs.Spqr.Chain.chainSendKeyNoPanicSpec,
            LibsignalBinary.Proofs.Spqr.ChainSendPure.chainSendKeySpec,
            chainSendKeyCallSpec, cliSpqrSendBudgets]; decide)
      (fun _ => by
        dsimp only [chainSendKeyCallSpec,
          LibsignalBinary.Proofs.Spqr.Chain.chainSendKeyNoPanicSpec]
        rw [chainOwn_eq]
        refine pure_sepConj_elim_left fun ⟨h0, h1, h8, hm0, _, _, _, hs0, hp, hsl⟩ => ?_
        have hnoP : !(ch.sendKey (spqrHkdfWith realCrypto.F) ep).isPanic = true := by
          cases hsk : Chain.sendKey (spqrHkdfWith realCrypto.F) ch ep with
          | ok _ => rfl
          | error ce =>
            cases ce with
            | err _ => rfl
            | panic _ => rw [hsk] at hm0; exact False.elim hm0
        exact pure_sepConj_intro_left ⟨h0, h1, h8, hs0, hnoP, by omega, by omega⟩ (by sep_perm))
      (fun _ _ => by
        dsimp only [chainSendKeyCallSpec,
          LibsignalBinary.Proofs.Spqr.Chain.chainSendKeyNoPanicSpec,
          LibsignalBinary.Proofs.Spqr.ChainSendPure.chainSendKeySpec]
        cases chainSendKeyExcept realCrypto.F ch ep with
        | ok p =>
          rcases p with ⟨c1, out⟩
          refine pure_sepConj_elim_left fun hsk => ?_
          have hm' := hmatch; rw [hsk] at hm'; rcases hm' with ⟨rfl, rfl⟩
          rw [chainOwn_eq, sendKeyResultOwn_eq]
          refine Entails.trans ?_ (sepExists_intro _ (pa - chainSendKeyPhysCost ch ep))
          refine Entails.trans ?_ (sepExists_intro _ (sa - chainSendKeySlotsCost ch ep))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
        | error e =>
          refine pure_sepConj_elim_left fun hsk => ?_
          have hm' := hmatch; rw [hsk] at hm'; rcases hm' with ⟨hch_eq, rfl⟩
          rw [hch_eq, chainOwn_eq, sendKeyResultOwn_eq]
          refine Entails.trans ?_ (sepExists_intro _ (pa - chainSendKeyPhysCost ch ep))
          refine Entails.trans ?_ (sepExists_intro _ (sa - chainSendKeySlotsCost ch ep))
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
      hcall
  exact hok rb cap hsp hneed

theorem cli_spqr_message_serialize_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (index : BitVec 32) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrMessageSerializeSym) ctx
      (messageSerializeCallSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa sa
        cliSpqrSendBudgets.msgSerializePhys cliSpqrSendBudgets.msgSerializeSlots
        cliSpqrSendBudgets.msgSerializeStack) := by
  intro onExit m
  have hrt_ctx := staticLoaded_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hrs_max : Nat.max 64 m.reallocStackNeed = m.reallocStackNeed := by rw [hrs]; decide
  have hcall := (spqr_full_satisfies hfull.spqrFull).message_serialize_ok m msgPtr sretPtr
    dqMsg msg index pa sa m.mallocStackNeed m.reallocStackNeed
    (libsignalCliStaticLoaded_to_spqrFull hstat) (hrt.rust_no_alloc_shim_ok hrt_ctx)
    (fun a s => hrt.rust_alloc_ok m a s hrt_ctx hm)
    (fun oP cB oR a s => hrs_max ▸ hrt.rust_realloc_ok m oP cB oR a s hrt_ctx hm)
  exact AbiCallOk.conseq
    (spec := spqrMessageSerializeSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa sa
      m.mallocStackNeed m.reallocStackNeed)
    (by dsimp only [spqrMessageSerializeSpec, messageSerializeCallSpec, cliSpqrSendBudgets];
        rw [hms, hrs]; decide)
    (fun _ => by
      dsimp only [messageSerializeCallSpec, spqrMessageSerializeSpec, cliSpqrSendBudgets]
      rw [messageOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h8, _, _, _, hs24, hp, hsl⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h8, hs24, hp, hsl⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [messageSerializeCallSpec, spqrMessageSerializeSpec, cliSpqrSendBudgets]
      rw [messageOwn_eq]; exact Entails.rfl)
    hcall

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1
