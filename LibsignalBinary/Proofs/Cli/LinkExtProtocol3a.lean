/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Crypto.Curve25519.Top -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.BundleSpec
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
import LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024
import LibsignalBinary.Proofs.Wire.Subtle
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv
import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1

/-!
# `Crypto` → `Protocol` Bridge & `.gib2` `ProtocolSatisfiesFull` (`Cli.LinkExtProtocol3a`)

Instantiates `ProtocolExtCrypto`, `ProtocolExtSupplement`, `ProtocolFullExtDeps`,
`ProtocolSatisfiesFull`, and `.gib2` `ProtocolPoolAllocContracts` directly from
`Crypto.Top.crypto_full_satisfies`, `LinkExtReallocShrink`, and `LinkExtProtocol1` (with zero
`MuslRustLeavesPlacement`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac GName AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right sepExists_mono
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.Process (execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngIface MallocngCodeRodataCtx mkMallocngIfaceGib2)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx LibsignalCliCoreLoaded LibsignalCliStaticLoaded
  libsignalCliStaticLoaded_to_core libsignalCliStaticLoaded_to_cryptoFull
  libsignalCliStaticLoaded_to_protocolFull libsignalCliStaticLoaded_to_protocolExtRo
  libsignalCliStaticLoaded_to_spqrFull libsignalCliStaticLoaded_to_wire
  libsignalCliStaticLoaded_to_cliAll
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Crypto.BundleSpec (
  cryptoFullLoadedCtx_sym cryptoFullLoadedCtx_curve25519 cryptoFullLoadedCtx_mlkem
)
open LibsignalBinary.Proofs.Crypto.Top (crypto_full_satisfies)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (
  Sha256HwStorageInv compress256Spec sha256StateAt sha256StateBytes
)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Sha512HwStorageInv compress512Spec sha512StateAt
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519PublicKeyFromSecretSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (scalarFromBytesModOrderUninitSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (Ed51Rep)
open LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024 (
  kyber1024DecapsulateCallSpec kyber1024DecapsulateTermCallSpec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge (
  sha256CompressState_eq_spqrSha256Compress
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math (chunks128_eq_map_range)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtSpqr)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  shaStateBytes sha256CompressBlocksCallSpec sha512CompressBlocksCallSpec
  x25519DhCallSpec x25519PublicFromStaticCallSpec x25519Drop32CallSpec
  montToEdRelCallSpec MontToEdRelOutOwn
  edIsTorsionFreeRelCallSpec edCompressRelCallSpec edNegRelCallSpec edDsmbRelCallSpec
  scalarModVecCallSpec scalarWideVecCallSpec kyberDecapsCallSpec
  ProtocolExtCrypto
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  kyberDecapsTermCallSpec subtleBlackBoxU8Spec ProtocolExtSupplement
)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (ProtocolFullExtDeps)
open LibsignalBinary.Proofs.Protocol.BundleSpec (
  ProtocolPoolAllocContracts ProtocolSatisfiesFull protocolSatisfiesFull_holds
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrInitB2A)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  CliStartupPlacement cliInputs0 cliMuslAllocDepsGib2
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink (
  rdlReallocShrinkOk_cliMkMallocngGib2Raw rdlReallocShrinkOk_cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_getauxval_hwcap_callee_auxv_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  protocolExtWire_of_loaded spqrFullLoadedCtx_to_varintSlow
  mainCtx_to_static mainCtx_to_excuse mainCtx_to_mCtx mainCtx_to_maxLogOff
)

/-! ## 1. `ProtocolExtCrypto` & `ProtocolExtSupplement` from `Crypto.Top` + `Wire` -/

set_option maxRecDepth 4000 in
/-- Discharges `ProtocolExtCrypto` on `(fun _ _ => cliShaHwStorageInv pl)` directly from
`crypto_full_satisfies` and `cli_getauxval_hwcap_callee_auxv_ok`. -/
theorem cliProtocolExtCrypto_raw_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolExtCrypto onExit pl mainCtx (fun _ _ => cliShaHwStorageInv pl)
      realCrypto.F Ed51Rep CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hexc := mainCtx_to_excuse (onExit := onExit) (m := m) (LoadedCtx := LoadedCtx)
    (sp0 := sp0) (i := i) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord)
  have hctxM : mainCtx ⊢ MallocngCodeRodataCtx pl _ (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes 0#8 := mainCtx_to_mCtx (m := m)
  have hhwcap := cli_getauxval_hwcap_callee_auxv_ok (onExit := onExit) hpl.full i sp0 hstatic
    (Entails.trans hctxM (by unfold MallocngCodeRodataCtx; sep_frame))
  have hcfull := libsignalCliStaticLoaded_to_cryptoFull hstatic
  have hsym_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_sym pl)
  have hc25519_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hmlkem_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hmc : ∀ dqM srcBs, AbiCallOk onExit (pl.symAddr "memcpy") mainCtx
      (memcpyUninitSpec dqM srcBs) := fun dqM srcBs =>
    AbiCallOk.mono_ctx (Entails.trans hrt_ctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dqM srcBs hpl.full.cliAll.hrm.sym_memcpy)
  refine
    { decaps_len := cf.mlkem.kyber1024_decaps_len_32
      sha256_compress_ok := fun _ _ stPtr blkPtr dqBlk st n bs => ?_
      sha512_compress_ok := fun _ _ stPtr blkPtr dqBlk st n bs => ?_
      x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk => ?_
      x25519_pub_from_static_ok := fun sretPtr skPtr dqSk skBs => ?_
      x25519_shared_drop_ok := fun ptr bs => ?_
      x25519_static_drop_ok := fun ptr bs => ?_
      mont_to_ed_ok := fun uPtr sretPtr dq u sign => ?_
      ed_torsion_free_ok := fun ptPtr dq pt Pt => ?_
      ed_compress_ok := fun ptPtr sretPtr dq pt Pt => ?_
      ed_neg_ok := fun ptPtr sretPtr pt Pt => ?_
      ed_dsmb_ok := fun aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b => ?_
      scalar_mod_ok := fun inPtr sretPtr a => ?_
      scalar_wide_ok := fun inPtr sretPtr dq a => ?_
      kyber_decaps_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct => ?_ }
  · refine abiCallOk_frame_conseq (Sha512HwStorageInv pl)
      (cf.sym.compress256_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
      (by decide : 208 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt,
        sha256StateBytes, shaStateBytes, cliShaHwStorageInv]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hlen, _, _, _⟩ => ?_
      have hp : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 64 * n :=
        ⟨hx0, hx1, hx2, hlen⟩
      exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
    · dsimp only [sha256CompressBlocksCallSpec, compress256Spec, sha256StateAt,
        sha256StateBytes, shaStateBytes, cliShaHwStorageInv, realCrypto]
      rw [sha256CompressState_eq_spqrSha256Compress]
      sep_perm
  · by_cases hlen : bs.length = 128 * n
    · have hchunks : CryptoVerification.E2E.chunks128 bs =
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.chunks128 n bs := by
        rw [chunks128_eq_map_range bs, show bs.length / 128 = n by omega]; rfl
      refine abiCallOk_frame_conseq (Sha256HwStorageInv pl)
        (cf.sym.compress512_ok stPtr blkPtr dqBlk st bs n hsym_ctx (by decide) hhwcap)
        (by decide : 304 ≤ 4096) (fun rb => ?_) (fun _ _ => ?_)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _, _, hl, _, _, _⟩ => ?_
        have hp : rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ bs.length = 128 * n :=
          ⟨hx0, hx1, hx2, hl⟩
        exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · dsimp only [sha512CompressBlocksCallSpec, compress512Spec, sha512StateAt,
          LibsignalBinary.Proofs.Crypto.Sha2.Compress512.sha512StateBytes,
          LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes, cliShaHwStorageInv]
        rw [hchunks]; sep_perm
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [sha512CompressBlocksCallSpec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = blkPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧
          1 ≤ n ∧ n < 2 ^ 57 ∧ bs.length = 128 * n ∧
          stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 64 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp 4096 ∗ cliShaHwStorageInv pl ∗
            ptsTo stPtr .full (LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.sha512StateBytes st) ∗
            ptsTo blkPtr dqBlk bs))
        (by sep_perm) ?_
      exact Reaches.pure_left fun ⟨_, _, _, _, _, hl, _, _, _⟩ => False.elim (hlen hl)
  · refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.x25519_dh_ok (by decide : 1808 ≤ 4096) skPtr pkPtr sretPtr dqSk dqPk sk pk hc25519_ctx)
  · have hpk0 := (cf.curve25519.montgomery (onExit := onExit)
        (ctx := LibsignalBinary.Proofs.Crypto.Curve25519.Top.Curve25519LoadedCtx pl)
        Entails.rfl).sym_x25519_pk_from_static_ok sretPtr skPtr dqSk skBs
    have hpk := AbiCallOk.mono_ctx hc25519_ctx hpk0
    refine AbiCallOk.conseq (spec := x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk skBs)
      (Nat.le_refl 1920) (fun _ => Entails.rfl) (fun _ _ => ?_) hpk
    dsimp only [x25519PublicKeyFromSecretSpec, x25519PublicFromStaticCallSpec]
    rw [x25519Pubkey_eq_edBasepoint skBs]
    exact Entails.rfl
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.x25519_shared_drop_ok 512 ptr bs hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.mont_to_ed_ok (by decide : 2640 ≤ 4096) uPtr sretPtr dq u sign hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.ed_torsion_free_ok (by decide : 4848 ≤ 8192) ptPtr dq pt Pt hc25519_ctx hmc)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.ed_compress_ok (by decide : 1552 ≤ 4096) ptPtr sretPtr dq pt Pt hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.ed_neg_ok 2048 ptPtr sretPtr pt Pt hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.ed_dsmb_ok (by decide : 5008 ≤ 8192) aPtr ptPtr bPtr sretPtr dqA dqPt dqB a pt Pt b hc25519_ctx hmc)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.scalar_mod_ok (by decide : 192 ≤ 2048) inPtr sretPtr a hc25519_ctx)
  · exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cf.curve25519.scalar_wide_ok (by decide : 448 ≤ 4096) inPtr sretPtr dq a hc25519_ctx)
  · have hkyber_ctx : mainCtx ⊢ LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024.Kyber1024LoadedCtx pl :=
      Entails.trans hmlkem_ctx (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
    exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber.kyber1024_decapsulate_div_sym_ok
        cf.mlkem.placement.kyber1024 cf.mlkem.placement.inc768.keccak hkyber_ctx hexc
        65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct (by decide : 36096 ≤ 65536))

/-- Discharges `ProtocolExtCrypto` on `(cliMkMallocngGib2 ...).Heap` by framing raw `.gib2` heap
ownership onto `cliProtocolExtCrypto_raw_holds`. -/
theorem cliProtocolExtCrypto_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolExtCrypto onExit pl mainCtx m.Heap realCrypto.F Ed51Rep
      CryptoGames.MLKEM.kyber1024Decaps := by
  intro onExit m mainCtx
  have raw := cliProtocolExtCrypto_raw_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  exact
    { raw with
      sha256_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Heap pa sa)
          (raw.sha256_compress_ok 0 0 stPtr blkPtr dqBlk st n bs)
          (Nat.le_refl 4096)
          (fun _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
          (fun _ _ => by dsimp only [sha256CompressBlocksCallSpec, m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
      sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
        abiCallOk_frame_conseq ((cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Heap pa sa)
          (raw.sha512_compress_ok 0 0 stPtr blkPtr dqBlk st n bs)
          (Nat.le_refl 4096)
          (fun _ => by dsimp only [sha512CompressBlocksCallSpec, m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm)
          (fun _ _ => by dsimp only [sha512CompressBlocksCallSpec, m, cliMkMallocngGib2, mallocngWithFrame]; sep_perm) }

/-- Discharges `ProtocolExtSupplement` on `CliMainStartupCtx` from `Crypto.Top` and `Wire`. -/
theorem cliProtocolExtSupplement_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolExtSupplement onExit pl mainCtx CryptoGames.MLKEM.kyber1024Decaps := by
  intro mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hcfull := libsignalCliStaticLoaded_to_cryptoFull hstatic
  have hc25519_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_curve25519 pl)
  have hmlkem_ctx := Entails.trans hcfull (cryptoFullLoadedCtx_mlkem pl)
  have hw_ctx : mainCtx ⊢ WireLoadedCtx pl := libsignalCliStaticLoaded_to_wire hstatic
  exact
    { subtle_black_box_dalek_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.curve25519.subtle_black_box_u8_ok hc25519_ctx)
      subtle_black_box_hpke_ok :=
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (hwire.subtle_black_box_u8_ok hw_ctx)
      kyber_decaps_term_ok := fun dkPtr ctPtr sretPtr dqDk dqCt dk ct =>
        AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
          (cf.mlkem.kyber1024_decaps_term_ok hmlkem_ctx 65536 dkPtr ctPtr sretPtr dqDk dqCt dk ct
            (by decide : 36096 ≤ 65536)) }

/-! ## 2. `ProtocolFullExtDeps`, `ProtocolSatisfiesFull`, & `.gib2` Pooled Contracts -/

/-- Assembles `ProtocolFullExtDeps` at `m = cliMkMallocngGib2 ...` with zero `MuslRustLeavesPlacement`. -/
theorem cliProtocolFullExtDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hspqr_proto :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolFullExtDeps onExit pl mainCtx m realCrypto.F Ed51Rep
      CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_ctx : mainCtx ⊢ m.Ctx := mainCtx_to_mCtx (m := m)
  have hw_ctx : mainCtx ⊢ WireLoadedCtx pl := libsignalCliStaticLoaded_to_wire hstatic
  have h64 : 64 ≤ m.reallocStackNeed := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      mkMallocngIfaceGib2, cliMuslAllocDepsGib2,
      VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt]; decide
  have hpwire := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm_ctx h64
  have hmemset := AbiCallOk.mono_ctx
    (Entails.trans (libsignalCliStaticLoaded_to_cliAll hstatic)
      (by unfold CliAllLoadedCtx; sep_cancel))
    (memset_uninit_sym_ok (onExit := onExit) hpl.full.extra.sym_memset)
  have hmemmove : mainCtx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memmoveAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm (libsignalCliStaticLoaded_to_cliAll hstatic))
      (by unfold CliHrmLoadedCtx; sep_cancel)
  exact
    { ext :=
        { runtime := hrt
          runtimeCtx := hrt_ctx
          mallocCtx := hm_ctx
          wire := hpwire
          crypto := cliProtocolExtCrypto_holds hpl hload
          spqr := hspqr_proto
          maxLogOff := mainCtx_to_maxLogOff (m := m) }
      supp := cliProtocolExtSupplement_holds hpl hwire hload
      memset_ok := hmemset
      memmoveCode := hmemmove
      ndef_memcpy := hpl.full.ndef_memcpy
      realloc_shrink_ok := rdlReallocShrinkOk_cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
        hrt_ctx hm_ctx }

/-- Full `ProtocolSatisfiesFull` bundle at `m = cliMkMallocngGib2 ...`. -/
theorem cliProtocolSatisfiesFull_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hspqr_proto :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolSatisfiesFull onExit pl mainCtx m realCrypto.F Ed51Rep
      CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  exact protocolSatisfiesFull_holds m realCrypto.F Ed51Rep
    CryptoGames.MLKEM.kyber1024Decaps cliSpqrInitB2A
    hpl.full.protocolFull (libsignalCliStaticLoaded_to_protocolFull hstatic)
    (libsignalCliStaticLoaded_to_protocolExtRo hstatic)
    (cliProtocolFullExtDeps_holds hpl hrt hwire hload hspqr_proto)

/-- Pooled `.gib2` `ProtocolPoolAllocContracts` at `m = cliMkMallocngGib2 ...`. -/
theorem cliProtocolPoolGib2_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hspqr_proto :
      let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
      ProtocolExtSpqr onExit pl mainCtx m cliSpqrInitB2A) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    ProtocolPoolAllocContracts onExit pl mainCtx hpl.full.mallocng
      (cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno)
      (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i))
      (cliInputs0 i).init.auxv.randomBytes 0#8 γ (cliShaHwStorageInv pl) realCrypto.F := by
  intro onExit m mainCtx
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic)
      (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm_raw : mainCtx ⊢ (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ).Ctx :=
    mainCtx_to_mCtx (m := m)
  have hw_ctx : mainCtx ⊢ WireLoadedCtx pl := libsignalCliStaticLoaded_to_wire hstatic
  have hpwire_raw := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx
    (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) hm_raw (show 64 ≤ 4960 by decide)
  have hsat := cliProtocolSatisfiesFull_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl hrt hwire hload hspqr_proto
  have hdeps := cliProtocolFullExtDeps_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord)
    hpl hrt hwire hload hspqr_proto
  have hcrypto_raw := cliProtocolExtCrypto_raw_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hrealloc_raw := rdlReallocShrinkOk_cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ
    hrt_ctx hm_raw
  dsimp only [m, cliMkMallocngGib2, cliMkMallocngGib2Raw] at hsat hdeps hpwire_raw hrealloc_raw
  exact hsat.poolGib2 hdeps hwire hw_ctx hpwire_raw
    (spqrFullLoadedCtx_to_varintSlow (libsignalCliStaticLoaded_to_spqrFull hstatic))
    hrealloc_raw hcrypto_raw

/-! ## 3. Kyber-1024 `SampleNtt`, `X25519` Drop, & `initialize_bob_session` Stuckness -/

theorem cli_kyber_encaps_len (pk c : List (BitVec 8))
    (_hpk : pk.length = 1568) (_hc : c.length = 32) :
    (CryptoGames.MLKEM.kyber1024Encaps pk c).1.length = 1568 ∧
    (CryptoGames.MLKEM.kyber1024Encaps pk c).2.length = 32 :=
  ⟨LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem.kyber1024Encaps_ct_len pk c,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem.kyber1024Encaps_ss_len pk c⟩

theorem cli_kyber_encaps_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqC : Dfrac) (pkBs coinsBs : List (BitVec 8)) :
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.kyber1024EncapsulateSym) mainCtx
      (ExtDepsProtocol3.kyber1024EncapsulateSpec LinkBudgets.cliProtocolOps.kyberEncaps
        sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs LinkBudgets.cliProtocolOps.callStack) := by
  intro mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hmlkem_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstatic)
    (cryptoFullLoadedCtx_mlkem pl)
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Crypto.MlKem.Kyber1024.kyber1024EncapsulateCallSpec
      sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs LinkBudgets.cliProtocolOps.callStack)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.mlkem.kyber1024_encaps_ok hmlkem_ctx sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs
      LinkBudgets.cliProtocolOps.callStack (by decide : 34288 ≤ LinkBudgets.cliProtocolOps.callStack))

theorem cli_kyber_encaps_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (sretPtr pkPtr coinsPtr : BitVec 64) (dqPk dqC : Dfrac) (pkBs coinsBs : List (BitVec 8)) :
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.kyber1024EncapsulateSym) mainCtx
      (ExtDepsProtocol3.kyber1024EncapsStuckSpec sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs
        LinkBudgets.cliProtocolOps.callStack) := by
  intro mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hexc := mainCtx_to_excuse (onExit := onExit) (pl := pl) (m := m) (LoadedCtx := LoadedCtx)
    (sp0 := sp0) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (i := i)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord)
  have hmlkem_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstatic)
    (cryptoFullLoadedCtx_mlkem pl)
  have hkyber_ctx := Entails.trans hmlkem_ctx
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
  exact LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivKyber.kyber1024_encaps_diverge_stuck_ok
    cf.mlkem.placement.kyber1024 cf.mlkem.placement.inc768.keccak hkyber_ctx hexc
    sretPtr pkPtr coinsPtr dqPk dqC pkBs coinsBs LinkBudgets.cliProtocolOps.callStack
    (by decide : 34288 ≤ LinkBudgets.cliProtocolOps.callStack)

theorem cli_x25519_static_drop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {phnum : Nat} {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.x25519StaticSecretDropSym) mainCtx
      (ExtDepsProtocol3.x25519Drop32CallSpec LinkBudgets.cliProtocolOps.callStack ptr bs) := by
  intro mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hc25519_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstatic)
    (cryptoFullLoadedCtx_curve25519 pl)
  exact AbiCallOk.conseq (spec := x25519Drop32CallSpec 512 ptr bs)
    (by decide : 512 ≤ LinkBudgets.cliProtocolOps.callStack)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (cf.curve25519.x25519_static_drop_ok 512 ptr bs hc25519_ctx)

theorem cli_initialize_bob_session_stuck {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr sp0 tp : BitVec 64}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    {i : Inputs} {P : Outcome → Prop} {phnum : Nat} {γ : GName}
    {lseFlag : BitVec 8} {featWord : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (hwire : WireSatisfiesModule pl)
    (hload : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (rb : Carbon.MachineRegs) (sretPtr pPtr ctBoxPtr rKpPtr : BitVec 64) (dqP dqCt dqRkp : Dfrac)
    (oIk : CryptoGames.LibsignalSession.IdentityKey)
    (oSk : CryptoGames.LibsignalSession.PrivateKey)
    (oSpk : CryptoGames.LibsignalSession.KeyPair)
    (tIk : CryptoGames.LibsignalSession.IdentityKey)
    (tEk : CryptoGames.LibsignalSession.PublicKey)
    (kPub kSec ctBs : List (BitVec 8))
    (oOpk : Option CryptoGames.LibsignalSession.KeyPair)
    (selfS : Bool) (rKp : CryptoGames.LibsignalSession.KeyPair) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : LinkBudgets.cliProtocolOps.callStack ≤ cap)
    (hx8 : rb.x8 = sretPtr) (hx0 : rb.x0 = pPtr) (hx1 : rb.x1 = rKpPtr)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hpre_ok : LinkBudgets.cliProtocolOps.bobPreDecapsOk oIk oSk oSpk tIk tEk ctBs oOpk = true)
    (hdiv : ¬ CryptoGames.MLKEM.Kyber1024DecapsTerminates kSec)
    (hpa : LinkBudgets.cliProtocolOps.callPhys ≤ pa)
    (hsa : LinkBudgets.cliProtocolOps.callSlots ≤ sa) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hpl sp0 i P phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    Reaches onExit (pl.symAddr ExtDepsProtocolLayout.initializeBobSessionSym)
      (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit sretPtr 344 ∗
        ExtDepsTypes.RecipientParamsOwn m.Block pPtr ctBoxPtr dqP oIk oSk oSpk tIk tEk kPub kSec oOpk selfS ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.KeyPairAt rKpPtr dqRkp rKp ∗
        m.Heap pa sa)
      (ExtDepsPlacement.SampleNttStuckPost pl) := by
  intro onExit m mainCtx
  have cf := crypto_full_satisfies hpl.full.cryptoFull
  have hstatic := mainCtx_to_static (onExit := onExit) (m := m)
    (sp0 := sp0) (i := i) (entryAddr := entryAddr) (tp := tp) (phnum := phnum)
    (lseFlag := lseFlag) (featWord := featWord) hload
  have hextCrypto := cliProtocolExtCrypto_holds (sp0 := sp0) (tp := tp) (i := i) (P := P)
    (phnum := phnum) (γ := γ) (lseFlag := lseFlag) (featWord := featWord) hpl hload
  have hextSupp := cliProtocolExtSupplement_holds (onExit := onExit) (m := m)
    (sp0 := sp0) (tp := tp) (i := i) (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord) hpl hwire hload
  have hpfull := libsignalCliStaticLoaded_to_protocolFull hstatic
  have hpro_ro := LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolExtRoCtx_to_mergedRo
    (libsignalCliStaticLoaded_to_protocolExtRo hstatic)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
    Entails.trans (libsignalCliStaticLoaded_to_core hstatic) (by unfold LibsignalCliCoreLoaded; sep_cancel)
  have hm := mainCtx_to_mCtx (onExit := onExit) (pl := pl) (m := m)
    (ExtraLoaded := LoadedCtx ∗ SampleNttExcuseCtx onExit pl)
    (sp0 := sp0) (phdrAddr := phdrAddr) (entryAddr := entryAddr) (tp := tp) (i := i)
    (phnum := phnum) (lseFlag := lseFlag) (featWord := featWord)
  have hmlkem_ctx := Entails.trans (libsignalCliStaticLoaded_to_cryptoFull hstatic)
    (cryptoFullLoadedCtx_mlkem pl)
  have hkyber_ctx := Entails.trans hmlkem_ctx
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_kyber1024 cf.mlkem.placement)
  have hcore_ctx := LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_core hpfull
  have hcanon : ∀ pkPtr dq pk,
      AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalAtom.id) mainCtx
        (LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.publicKeyIsCanonicalSpec pkPtr dq pk) :=
    fun pkPtr dq pk =>
      hpl.full.protocolFull.core.sym_22 ▸
        LibsignalBinary.Proofs.Protocol.CoreVerify1.public_key_is_canonical_sym_ok
          (Rep := Ed51Rep) pkPtr dq pk hpl.full.protocolFull.core hcore_ctx
          hextCrypto.mont_to_ed_ok hextCrypto.ed_torsion_free_ok
  have hsn : 768 + (4944 + LibsignalBinary.Proofs.Protocol.Pqxdh3a.pqxdhAcceptSubStack m) ≤
      LinkBudgets.cliProtocolOps.callStack := by
    dsimp [m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame,
      mkMallocngIfaceGib2, cliMuslAllocDepsGib2,
      VerifiedLibraries.MuslRust.muslAllocVmaDepsIfaceAt,
      LibsignalBinary.Proofs.Protocol.Pqxdh3a.pqxdhAcceptSubStack, LinkBudgets.cliProtocolOps]
    decide
  exact LibsignalBinary.Proofs.Protocol.PqxdhStuckDiv.initialize_bob_session_stuck_div_ok
    realCrypto.F CryptoGames.MLKEM.kyber1024Decaps m
    hpl.full.protocolFull.core cf.mlkem.placement.kyber1024 cf.mlkem.placement.inc768.keccak
    hextCrypto hextSupp
    (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_ratchetPqxdh hpfull)
    hcore_ctx
    (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_allocDrop hpfull)
    (LibsignalBinary.Proofs.Protocol.BundleLoadedCtx.protocolFullLoadedCtx_to_codecs hpfull)
    hpro_ro hrt_ctx hm hkyber_ctx hcanon
    LinkBudgets.cliProtocolOps.callPhys LinkBudgets.cliProtocolOps.callSlots LinkBudgets.cliProtocolOps.callStack
    (by decide) (by decide) hsn
    rb sretPtr pPtr ctBoxPtr rKpPtr dqP dqCt dqRkp
    oIk oSk oSpk tIk tEk kPub kSec ctBs oOpk selfS rKp pa sa cap
    hsp hcap hx8 hx0 hx1 hsretAl hsret344 hpre_ok hdiv hpa hsa

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3a
