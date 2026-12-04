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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.HkdfSalt
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Top
import LibsignalBinary.Proofs.Crypto.MlKem.Incremental768
import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.RatchetKeys3
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f

/-!
# Crypto, Protocol, Format, `calloc`, & Panic Callees for `Cli.SpqrSend` (`Cli.LinkExtSpqrSend2`)

Part of [LibsignalBinary](../../../README.md).

Proves `.gib2` contracts for all non-SPQR callees and panic/allocation obligations of
`CliSpqrSendExtDeps` and `CliSpqrSendPanicExtDeps`:
1. ML-KEM-768 `from_seed` and `encapsulate1` (`ok` & `SampleNtt` `stuck`),
2. Hardware AES-256-CBC encryption (`cli_spqr_aes256_cbc_encrypt_ok`),
3. `Protocol` symmetric-ratchet callees (`ck_message_keys_ok`, `mkg_generate_keys_ok`,
   `ck_next_chain_key_ok`) and Seam S5 `signal_message_new_valid_ok`,
4. Seam S2 `cli_spqr_fmt_inner_err_bounded_ok`, Seam S4a `cli_spqr_send_calloc_10908_ok`,
   Seam S3 `cli_spqr_chain_send_key_panic_ctrOverflow_ok`, and `cli_spqr_ck_next_chain_key_panic_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2

export LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_aes256_cbc_encrypt_ok)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt (cli_spqr_fmt_inner_err_bounded_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac GName MachineRegs Entails StackBelow Reaches
  emp ptsTo ptsToUninit regsOwn sepConj_mono_right sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.RustStd (rustDeallocSym callocNonOomSpec)
open CryptoGames.HKDF (Salt)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (PublicKey IdentityKey ChainKey MessageKeyGenerator)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chain)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_cryptoFull libsignalCliStaticLoaded_to_protocolFull
  libsignalCliStaticLoaded_to_spqrFull libsignalCliStaticLoaded_to_spqrExtRo
  libsignalCliStaticLoaded_to_wire)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.BundleSpec (cryptoFullLoadedCtx_sym
  cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  Sha256HwStorageInv compress256Spec sha256StateAt sha256StateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Sha512HwStorageInv compress512Spec sha512StateAt
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.MlKem.Top (mlkemLoadedCtx_inc768 mlkemLoadedCtx_kyber1024)
open LibsignalBinary.Proofs.Crypto.MlKem.Incremental768 (incremental768LoadedCtx_fromSeed
  incremental768LoadedCtx_encaps1)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768 (mlkem768_from_seed_call_stuck
  mlkem768_encaps1_call_stuck)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber (kyber1024_decapsulate_div_sym_ok)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (x25519Pubkey_eq_edBasepoint)
open LibsignalBinary.Proofs.Protocol.Placement (sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (protocolFullLoadedCtx_to_allocDrop
  protocolFullLoadedCtx_to_core protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_codecs
  protocolFullLoadedCtx_to_ratchetPqxdh)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtocolAddressOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec
  sha512CompressBlocksCallSpec x25519PublicFromStaticCallSpec ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (chain_key_message_keys_sym_ok
  chain_key_next_chain_key_sym_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (message_key_gen_generate_keys_sym_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx SampleNttStuckPost)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx CliAbortTidEnv CliAbortPre)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrChainSendKeySym mlkemFromSeedSym
  mlkemEncaps1Sym chainKeyMessageKeysSym chainKeyNextChainKeySym messageKeyGenGenerateKeysSym
  signalMessageNewSym)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (mlkemFromSeedCallSpec mlkemEncaps1CallSpec
  serializeProtocolAddresses chainKeyMessageKeysCallSpec messageKeyGenGenerateKeysCallSpec
  chainKeyNextChainKeyCallSpec signalMessageNewCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainSendKeyPanicSpec chainKeyNextChainKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets cliCallocStack)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (protocolExtWire_of_loaded)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (cliStartupPlacement_of_full
  cliSpqrPanicPlacement_of_full protocolRatchetPanicPlacement_of_full staticLoaded_to_runtime
  staticLoaded_to_cliSpqrPanicRo staticLoaded_to_protocolRatchetPanicRo mainCtx_to_staticLoaded
  mainCtx_to_excuseCtx mainCtx_to_mCtx cliPanicLocContracts_holds cli_memcpy_uninit_ok
  cli_memset_uninit_ok cli_calloc_gib2_10908_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_getauxval_hwcap_callee_emp_ok)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (ck_next_chain_key_panic_loc_ok
  chain_send_key_panic_loc_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cli_decode_varint_slow_gib2_ok)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f (chainOwn_eq)

/-! ## 1. Polymorphic `sha256_compress` & `ProtocolExtCrypto` on `LibsignalCliStaticLoaded` -/

theorem cli_sha256_compress_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (pa sa : Nat) (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : CryptoGames.HMAC.ShaState)
    (n : Nat) (bs : List (BitVec 8)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
      (sha256CompressBlocksCallSpec realCrypto.F 4096 (m.Heap pa sa) stPtr blkPtr dqBlk st n bs) := by
  intro onExit m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hsym_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat)
    (cryptoFullLoadedCtx_sym pl)
  have hhwcap := cli_getauxval_hwcap_callee_emp_ok hfull i Q sp0 γ hstat hm
  refine abiCallOk_frame_conseq
    ((cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap pa sa ∗
      Sha512HwStorageInv pl)
    (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
    (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
  · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt,
      sha256StateBytes, shaStateBytes, m, cliMkMallocngGib2, mallocngWithFrame, cliShaHwStorageInv]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ => ?_
    have hp : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n :=
      ⟨hx0, hx1, hx2, hlen⟩
    exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt,
      sha256StateBytes, shaStateBytes, m, cliMkMallocngGib2, mallocngWithFrame, cliShaHwStorageInv,
      realCrypto]
    rw [sha256CompressState_eq_spqrSha256Compress]; sep_perm

set_option maxRecDepth 4000 in
/-- Polymorphic `ProtocolExtCrypto` on `(cliMkMallocngGib2 ...).Heap` for any persistent `ctx`
entailing `LibsignalCliStaticLoaded`, `SampleNttExcuseCtx`, and `m.Ctx`. -/
theorem cliProtocolExtCrypto_of_static {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    ProtocolExtCrypto onExit pl ctx m.Heap realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m
  have cf := crypto_full_satisfies hfull.cryptoFull
  have hcfull := libsignalCliStaticLoaded_to_cryptoFull hstat
  have hsym_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_sym pl)
  have hc25519_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hmlkem_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl)
  have hmc := cli_memcpy_uninit_ok (onExit := onExit) hfull hstat
  have hhwcap := cli_getauxval_hwcap_callee_emp_ok hfull i Q sp0 γ hstat hm
  refine
    { decaps_len := cf.mlkem.kyber1024_decaps_len_32
      sha256_compress_ok := cli_sha256_compress_ok hfull i Q sp0 γ hstat hm
      sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs => ?_
      x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_dh_ok (by decide : 1808 ≤ 4096) skPtr pkPtr sretPtr dqSk dqPk sk pk hc25519_ctx)
      x25519_pub_from_static_ok := fun sretPtr skPtr dqSk skBs => ?_
      x25519_shared_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_shared_drop_ok 512 ptr bs hc25519_ctx)
      x25519_static_drop_ok := fun ptr bs =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
      mont_to_ed_ok := fun uPtr sretPtr dq u sign =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dq u sign hc25519_ctx)
      ed_torsion_free_ok := fun ptPtr dq pt P =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_torsion_free_ok (by decide : 4848 ≤ 8192) ptPtr dq pt P hc25519_ctx hmc)
      ed_compress_ok := fun ptPtr sretPtr dq pt P =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt P hc25519_ctx)
      ed_neg_ok := fun ptPtr sretPtr pt P =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_neg_ok 2048 ptPtr sretPtr pt P hc25519_ctx)
      ed_dsmb_ok := fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt P b hc25519_ctx hmc)
      scalar_mod_ok := fun inPtr sretPtr a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx)
      scalar_wide_ok := fun inPtr sretPtr dq a =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx)
      kyber_decaps_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct => ?_ }
  · by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs =
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      refine abiCallOk_frame_conseq
        ((cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap pa sa ∗
          Sha256HwStorageInv pl)
        (cf.sym.compress512_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
        (by decide : 304 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes,
          m, cliMkMallocngGib2, mallocngWithFrame, cliShaHwStorageInv]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ => ?_
        have hp : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n :=
          ⟨hx0, hx1, hx2, hl⟩
        exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes,
          m, cliMkMallocngGib2, mallocngWithFrame, cliShaHwStorageInv]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
          1 ≤ n ∧ n < 2 ^ 57 ∧ bs.length = 128 * n ∧
          stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ m.Heap pa sa ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗
            ptsTo blkPtr dqBlk bs))
        (by sep_perm) ?_
      exact Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl)
  · have hpk0 := (cf.curve25519.montgomery (onExit := onExit)
        (ctx := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Curve25519LoadedCtx pl)
        Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs
    have hpk := AbiCallOk.mono_ctx hc25519_ctx hpk0
    refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
      (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk
    dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
    rw [x25519Pubkey_eq_edBasepoint skBs]; exact Entails.rfl
  · have hkyber_ctx := Entails.trans hmlkem_ctx (mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
    exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (kyber1024_decapsulate_div_sym_ok cf.mlkem.placement.kyber1024
        cf.mlkem.placement.inc768.keccak hkyber_ctx hexc
        65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536))

/-! ## 2. ML-KEM-768 `from_seed`, `encapsulate1`, & AES-256-CBC Contracts -/

theorem cli_spqr_mlkem_from_seed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedCallSpec realPqxdhPrims.K seedPtr sretPtr dqSeed seed
        cliSpqrSendBudgets.mlkemFromSeedStack) := by
  let cf := crypto_full_satisfies hfull.cryptoFull
  have hinc := Entails.trans
    (Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat) (cryptoFullLoadedCtx_mlkem pl))
    (mlkemLoadedCtx_inc768 pl)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.mlkem.inc768.from_seed_term_ok hinc seedPtr sretPtr dqSeed seed
      cliSpqrSendBudgets.mlkemFromSeedStack (by dsimp only [cliSpqrSendBudgets]; decide))

theorem cli_spqr_mlkem_from_seed_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (rb : MachineRegs) (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliSpqrSendBudgets.mlkemFromSeedStack ≤ cap)
    (hx0 : rb.x0 = seedPtr) (hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (hbSeed : seedPtr.toNat + 64 ≤ 2 ^ 64) (hbSret : sretPtr.toNat + 2400 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)
      (SampleNttStuckPost pl) := by
  let cf := crypto_full_satisfies hfull.cryptoFull
  have hinc := Entails.trans
    (Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat) (cryptoFullLoadedCtx_mlkem pl))
    (mlkemLoadedCtx_inc768 pl)
  exact mlkem768_from_seed_call_stuck cf.mlkem.inc768.placement.fromSeed
    (Entails.trans hinc (incremental768LoadedCtx_fromSeed cf.mlkem.inc768.placement))
    rb seedPtr sretPtr dqSeed seed cap hsp
    (Nat.le_trans (by dsimp only [cliSpqrSendBudgets]; decide) hcap)
    hx0 hx8 hdiv hbSeed hbSret

theorem cli_spqr_mlkem_encaps1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
      (mlkemEncaps1CallSpec realPqxdhPrims.K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand
        hdr rand cliSpqrSendBudgets.mlkemEncaps1Stack) := by
  let cf := crypto_full_satisfies hfull.cryptoFull
  have hinc := Entails.trans
    (Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat) (cryptoFullLoadedCtx_mlkem pl))
    (mlkemLoadedCtx_inc768 pl)
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.mlkem.inc768.encaps1_term_ok hinc hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand
      hdr rand cliSpqrSendBudgets.mlkemEncaps1Stack (by dsimp only [cliSpqrSendBudgets]; decide))

theorem cli_spqr_mlkem_encaps1_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    {ctx : SepProp} (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (rb : MachineRegs) (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliSpqrSendBudgets.mlkemEncaps1Stack ≤ cap)
    (hx0 : rb.x0 = hdrPtr) (hx1 : rb.x1 = BitVec.ofNat 64 hdr.length) (hx2 : rb.x2 = randPtr)
    (hx3 : rb.x3 = esPtr) (hx4 : rb.x4 = 2080#64) (hx5 : rb.x5 = ssPtr) (hx6 : rb.x6 = 32#64)
    (hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) (hlt : hdr.length < 2 ^ 64)
    (hbHdr : hdrPtr.toNat + hdr.length ≤ 2 ^ 64) (hbRand : randPtr.toNat + 32 ≤ 2 ^ 64)
    (hbEs : esPtr.toNat + 2080 ≤ 2 ^ 64) (hbSs : ssPtr.toNat + 32 ≤ 2 ^ 64)
    (hbSret : sretPtr.toNat + 961 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 961 ∗
        ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
        ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList)
      (SampleNttStuckPost pl) := by
  let cf := crypto_full_satisfies hfull.cryptoFull
  have hinc := Entails.trans
    (Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstat) (cryptoFullLoadedCtx_mlkem pl))
    (mlkemLoadedCtx_inc768 pl)
  exact mlkem768_encaps1_call_stuck cf.mlkem.inc768.placement.encaps1
    (Entails.trans hinc (incremental768LoadedCtx_encaps1 pl))
    rb hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand cap hsp
    (Nat.le_trans (by dsimp only [cliSpqrSendBudgets]; decide) hcap)
    hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hdiv hlt hbHdr hbRand hbEs hbSs hbSret

abbrev cli_spqr_aes256_cbc_encrypt_ok := @cli_aes256_cbc_encrypt_ok

/-! ## 3. `Protocol` Symmetric-Ratchet & `SignalMessage::new` (Seam S5) Contracts -/

theorem cli_spqr_ck_message_keys_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec realCrypto.F m.Heap m.Block ckPtr sretPtr dqCk ck
        pa sa cliSpqrSendBudgets.ckMessageKeysStack) := by
  intro onExit m
  have hms : m.mallocStackNeed = 4880 := rfl
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (chain_key_message_keys_sym_ok m realCrypto.F ckPtr sretPtr dqCk ck pa sa
      cliSpqrSendBudgets.ckMessageKeysStack
      (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide)
      hfull.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hprot)
      (protocolFullLoadedCtx_to_crypto hprot) (staticLoaded_to_runtime hstat) hm
      (cliProtocolExtCrypto_of_static hfull i Q sp0 γ hstat hexc hm) (cli_memset_uninit_ok hfull hstat))

theorem cli_spqr_mkg_generate_keys_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec realCrypto.F m.Heap m.Block mkgPtr optKeyPtr sretPtr
        mkg salt pa sa cliSpqrSendBudgets.mkgGenerateKeysStack) := by
  intro onExit m
  have hfs : m.freeStackNeed = 1680 := rfl
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (message_key_gen_generate_keys_sym_ok m realCrypto.F mkgPtr optKeyPtr sretPtr mkg salt pa sa
      cliSpqrSendBudgets.mkgGenerateKeysStack
      (by dsimp only [cliSpqrSendBudgets]; rw [hfs]; decide)
      hfull.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hprot)
      (protocolFullLoadedCtx_to_crypto hprot) (staticLoaded_to_runtime hstat) hm
      (cliProtocolExtCrypto_of_static hfull i Q sp0 γ hstat hexc hm) (cli_memset_uninit_ok hfull hstat))

theorem cli_spqr_ck_next_chain_key_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) := by
  intro onExit m
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (chain_key_next_chain_key_sym_ok realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
      cliSpqrSendBudgets.ckNextChainKeyStack (by dsimp only [cliSpqrSendBudgets]; decide)
      hfull.protocolFull.core (protocolFullLoadedCtx_to_ratchetPqxdh hprot)
      (protocolFullLoadedCtx_to_crypto hprot) (staticLoaded_to_runtime hstat)
      (cliProtocolExtCrypto_of_static hfull i Q sp0 γ hstat hexc hm) (cli_memset_uninit_ok hfull hstat))

/-- Concrete `.gib2` `SignalMessage::new` contract under the 2-disjunct `haddr` guard (Seam S5). -/
theorem cli_spqr_signal_message_new_valid_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pa sa : Nat)
    (haddr : (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
      (localAddrOptPtr ≠ 0#64 ∧
        ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
          serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
          addrOwn = (ProtocolAddressOwn
            (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Block
              localAddrOptPtr dqL lName lDev ∗
            ProtocolAddressOwn
              (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Block
              remoteAddrPtr dqR rName rDev))) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
      (signalMessageNewCallSpec realCrypto.F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr
        srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        pa sa (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
        (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
        cliSpqrSendBudgets.signalMsgNewStack) := by
  intro onExit m
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hrt_ctx := staticLoaded_to_runtime hstat
  have hw_ctx := libsignalCliStaticLoaded_to_wire hstat
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm (by rw [hrs]; decide)
  have hprost := protocolProstPrimitives_ok m hfull.protocolFull.core
    (protocolFullLoadedCtx_to_codecs hprot) (protocolFullLoadedCtx_to_allocDrop hprot)
    hrt_ctx hm hwire_ext (cli_decode_varint_slow_gib2_ok hfull hrt hwire i Q sp0 γ hstat hm)
  have hok := signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr
    dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter
    ct pqMsg localIk remoteIk pa sa haddr
    hfull.protocolFull.core hrt (protocolFullLoadedCtx_to_core hprot)
    (protocolFullLoadedCtx_to_crypto hprot) (protocolFullLoadedCtx_to_codecs hprot)
    hrt_ctx hm (cli_sha256_compress_ok hfull i Q sp0 γ hstat hm) (cli_memcpy_uninit_ok hfull hstat)
    (cli_memset_uninit_ok hfull hstat)
  exact abiCallOk_conseq hok
    (show smNewStackNeed m ≤ cliSpqrSendBudgets.signalMsgNewStack by
      dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-! ## 4. Seam S4a `calloc`, Seam S3 `chain_send_key_panic`, & `ck_next_chain_key_panic` -/

/-- `.gib2` `calloc` contract up to `CALLOC_ALLZEROP_ZERO_MAX = 10,908` B at `cliCallocStack` (Seam S4a). -/
theorem cli_spqr_send_calloc_10908_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa cliCallocStack) :=
  cli_calloc_gib2_10908_ok hfull i Q sp0 γ hstat hm pa sa cliCallocStack
    (by dsimp only [cliCallocStack]; decide)

/-- `.gib2` location-aware `Chain::send_key` panic contract for `cp = .ctrOverflow` (Seam S3). -/
theorem cli_spqr_chain_send_key_panic_ctrOverflow_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hp : CliPanicLocContracts (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyPanicSpec realCrypto.F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow
        abortPre pa sa cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
        cliSpqrSendBudgets.chainSendKeyStack) := by
  intro onExit m
  have hfs : m.freeStackNeed = 1680 := rfl
  have hchCode : ctx ⊢ LibsignalBinary.Proofs.Spqr.ChainDefs.SpqrChainCodeCtx pl :=
    Entails.trans (Entails.trans (Entails.of_eq (Carbon.pers_dup ctx))
      (Carbon.sepConj_mono (libsignalCliStaticLoaded_to_spqrFull hstat)
        (libsignalCliStaticLoaded_to_spqrExtRo hstat)))
      (by extract_loaded_ctx)
  have hcall := chain_send_key_panic_loc_ok realCrypto.F m selfPtr sretPtr ch ep abortPre pa sa
    cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
    m.freeStackNeed cliSpqrSendBudgets.chainSendKeyStack
    (by dsimp only [PANIC_HOOK_STACK, cliSpqrSendBudgets]; rw [hfs]; decide)
    hfull.spqrFull.chain (cliSpqrPanicPlacement_of_full hfull) hchCode
    (staticLoaded_to_cliSpqrPanicRo hstat)
    (fun ptr req pa' sa' => hrt.rust_dealloc_block_ok m ptr req pa' sa'
      (staticLoaded_to_runtime hstat) hm)
    hp
  exact abiCallOk_conseq hcall (Nat.le_refl _)
    (fun _ => by
      dsimp only [chainSendKeyPanicSpec,
        LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux.chainSendKeyPanicSpec]
      rw [← chainOwn_eq]; exact Entails.rfl)
    (fun _ _ => Entails.rfl)

/-- Location-aware `ChainKey::next_chain_key` panic contract matching `CliSpqrSendPanicExtDeps`. -/
theorem cli_spqr_ck_next_chain_key_panic_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hp : CliPanicLocContracts (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) := by
  intro onExit m
  have hprot := libsignalCliStaticLoaded_to_protocolFull hstat
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (ck_next_chain_key_panic_loc_ok realCrypto.F ckPtr sretPtr dqCk ck abortPre pa sa
      cliSpqrSendBudgets.ckNextChainKeyStack
      (by dsimp only [PANIC_HOOK_STACK, cliSpqrSendBudgets]; decide)
      hfull.protocolFull.core (protocolRatchetPanicPlacement_of_full hfull)
      (cliSpqrPanicPlacement_of_full hfull) (protocolFullLoadedCtx_to_ratchetPqxdh hprot)
      (protocolFullLoadedCtx_to_crypto hprot) (staticLoaded_to_runtime hstat)
      (staticLoaded_to_protocolRatchetPanicRo hstat)
      (cliProtocolExtCrypto_of_static hfull i Q sp0 γ hstat hexc hm) (cli_memset_uninit_ok hfull hstat) hp)

/-- Turnkey specialization of `cli_spqr_ck_next_chain_key_panic_ok` to `CliMainStartupCtx`. -/
theorem cli_spqr_ck_next_chain_key_panic_mainCtx_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) mainCtx
      (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck
        (CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes)) pa sa
        cliSpqrSendBudgets.ckNextChainKeyStack) :=
  cli_spqr_ck_next_chain_key_panic_ok hfull i Q sp0 γ mainCtx_to_staticLoaded mainCtx_to_excuseCtx
    mainCtx_to_mCtx (cliPanicLocContracts_holds hfull htls i Q sp0 γ lseFlag featWord)
    ckPtr sretPtr dqCk ck pa sa

/-- Turnkey specialization of `cli_spqr_chain_send_key_panic_ctrOverflow_ok` to `CliMainStartupCtx`. -/
theorem cli_spqr_chain_send_key_panic_ctrOverflow_mainCtx_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m
      (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) mainCtx
      (chainSendKeyPanicSpec realCrypto.F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow
        (CliAbortPre (CliAbortTidEnv pl Q tp tdataBytes)) pa sa
        cliSpqrSendBudgets.chainSendKeyPhys cliSpqrSendBudgets.chainSendKeySlots
        cliSpqrSendBudgets.chainSendKeyStack) :=
  cli_spqr_chain_send_key_panic_ctrOverflow_ok hfull hrt i Q sp0 γ
    mainCtx_to_staticLoaded mainCtx_to_mCtx
    (cliPanicLocContracts_holds hfull htls i Q sp0 γ lseFlag featWord) selfPtr sretPtr ch ep pa sa

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend2
