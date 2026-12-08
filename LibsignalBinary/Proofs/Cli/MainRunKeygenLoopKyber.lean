/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Loop Body — Kyber Half & Drops (`Cli.MainRunKeygenLoopKyber`)

Proves the second half of the `for i in 1..=n` loop body (`cliRunAtom + 0x1cd8..+0x1c70` /
`+0x233c`): `64 × Coins::next_u32` stride-4 seed assembly → `mlkem1024::kyber::generate_key_pair`
(excused via `SampleNttExcuseCtxKeygen` on divergence) → boxing `KemKeyPairOwn` → XEdDSA
signature → `<KyberPreKeyRecord as GenericSignedPreKey>::new` → `KyberPreKeyFiles::save_one_time`
→ `PublicFiles::kyber_pre_key` → dropping `KyberPreKeyRecord`, `sig`, `kem::KeyPair`, and the live
`PreKeyRecordOwn` at `spF + 0x380` → branching back to `+0x1c70` (`k + 1 < n`) or exiting to
`+0x233c` (`k + 1 = n`).

Carves `cliRunAtom + 0x1cd8..+0x233c` into 10 contiguous sub-atoms (`4 × 16` `Coins::next_u32`
draws on disjoint stack regions, 4 seed-assembly windows into `spF + 0x1750`, Kyber keygen +
boxing + `kem::Key<Public>::serialize`, and XEdDSA sign + record construction + store/public
writes + 4 `DeserHeap0` drops + loop back-edge/exit).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber

open scoped LibsignalBinary.Proofs.Common.RflKernel

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName MachineRegs CalleeSavedPreserved
  AbiSpec AbiCallOk Reaches ReachesAt CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_frame_r
)
open AtomSep.ObjLink (CodeAtom LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure)
open CryptoVerification.SignalSession (stride4Bytes64 le32)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustBoxSliceOwn RustVecU8Own ResultNeg2AnyErrOwn
  PrivateKeyAt IdentityKeyAt IdentityKeyPairAt KemKeyPairOwn PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  ptsToU32_pair_eq readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 uninitRepeat ptsToUninit_eq_repeat
  uninitBytes ptsToUninit_eq_uninitBytes ptsToU8List ptsToU8List_eq_ptsTo reaches_forget_u32_pair
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32 coinsDw coinsDw_truncate8 coinsTb reaches_coins_merge
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30 ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn DirOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert dirUpsert_length_le oneTimeKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueKemKeyPairAtom cliDropGluePreKeyRecordAtom cliDropGlueKyberPreKeyRecordAtom
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueKemKeyPairSpec dropGlueKemKeyPairSpec_frameX16 dropGlueKemKeyPairSpec_frameX30
  cli_drop_glue_kem_key_pair_gen_ok
  dropGluePreKeyRecordSpec dropGluePreKeyRecordSpec_frameX16 dropGluePreKeyRecordSpec_frameX30
  cli_drop_glue_pre_key_record_gen_ok
  dropGlueKyberPreKeyRecordSpec dropGlueKyberPreKeyRecordSpec_frameX16 dropGlueKyberPreKeyRecordSpec_frameX30
  cli_drop_glue_kyber_pre_key_record_gen_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (mainCore_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_storesDrop cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_main_data1 extract_ro_pts_bnd liftRunSymOk liftRunAtomOk
  reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliKyberPreKeyNewAtom cliKyberPreKeyFilesSaveOneTimeAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400
  rustDeallocDeserSpec rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  kemPublicKeySerializeDeserSpec_frameX16 kemPublicKeySerializeDeserSpec_frameX30
  dirPutStringPoolPhys dirPutStringPoolSlots6400 pathPoolPhys pathPoolSlots6400
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400 KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_MID_LOOP_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  keygenCoinsOff tapeSliceVec tapeSliceVec_drop keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix keygenStoresFinal
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX16 cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  KeygenRunDeps KeygenEpilogueFrame KeygenPreludeLiveFrame KeygenLoopInv KeygenMidLoopInv
  reaches_open_resUnit reaches_forget_resUnit
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  kemPublicKeySerializeDeserSpec_frameX16 kemPublicKeySerializeDeserSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX16 cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  dropGlueKemKeyPairSpec_frameX16 dropGlueKemKeyPairSpec_frameX30
  dropGluePreKeyRecordSpec_frameX16 dropGluePreKeyRecordSpec_frameX30
  dropGlueKyberPreKeyRecordSpec_frameX16 dropGlueKyberPreKeyRecordSpec_frameX30
  readSlice8_leBytes32_pair word32_leBytes32_pair_0 word32_leBytes32_pair_4
  zeroExtend64_truncate8 zeroExtend64_truncate32 coinsDw_truncate8

/-! ## 1. Macros, Carved Sub-Atoms, & Pure Helpers -/

set_option hygiene false in
local macro "split_u" p:term "," segs:term : tactic => `(tactic| (
  have hseg := ptsToUninit_eq_segments $segs $p (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hseg
  sep_rw [Entails.of_eq hseg]; clear hseg))

local macro "forget_p" p:term "," sz:term "," hl:term : tactic => `(tactic|
  refine reaches_forget_ptsTo $p $sz (by sep_frame; exact Entails.rfl) $hl ?_)

local macro "merge_u" p:term "," m:term "," n:term : tactic => `(tactic|
  refine reaches_merge_uninit $p $m $n (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "step_simd_r" : tactic => `(tactic|
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd)

private def cliRunSub1cd8Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1cd8 0xd0
private def cliRunSub1da8Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1da8 0xc0
private def cliRunSub1e68Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1e68 0xc0
private def cliRunSub1f28Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1f28 0xbc
private def cliRunSub1fe4Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x1fe4 0xc0
private def cliRunSub20a4Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x20a4 0x48
private def cliRunSub20ecAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x20ec 0x60
private def cliRunSub214cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x214c 0x48
private def cliRunSub2194Atom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x2194 0xa8
private def cliRunSub223cAtom : CodeAtom := carveSubAtom cliRunAtom "__cli_run_sub" 0x223c 0x100

private theorem cliRunSub1cd8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1cd8Atom 0x1cd8 = true := by rfl_kernel
private theorem cliRunSub1da8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1da8Atom 0x1da8 = true := by rfl_kernel
private theorem cliRunSub1e68Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1e68Atom 0x1e68 = true := by rfl_kernel
private theorem cliRunSub1f28Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1f28Atom 0x1f28 = true := by rfl_kernel
private theorem cliRunSub1fe4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1fe4Atom 0x1fe4 = true := by rfl_kernel
private theorem cliRunSub20a4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub20a4Atom 0x20a4 = true := by rfl_kernel
private theorem cliRunSub20ecAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub20ecAtom 0x20ec = true := by rfl_kernel
private theorem cliRunSub214cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub214cAtom 0x214c = true := by rfl_kernel
private theorem cliRunSub2194Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub2194Atom 0x2194 = true := by rfl_kernel
private theorem cliRunSub223cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub223cAtom 0x223c = true := by rfl_kernel

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl := Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

private theorem ctx_add_ro48 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id).toNat + oneTimeKyberDirBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) .discarded oneTimeKyberDirBytes) := by
  have hro : ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl :=
    Entails.trans (hrm_to_main_data1 hctx) (by unfold CliMainDataCtxPart1; sep_cancel)
  have h := extract_ro_pts_bnd hro rfl (by decide)
  rw [show lanon_003f00a79e91920624d59726495b7b90_48Atom.bytes = oneTimeKyberDirBytes by decide] at h
  exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right _ h)

private theorem kyber1024KeyPair_lengths (seed : List (BitVec 8)) :
    (kyber1024KeyPair seed).1.length = 1568 ∧ (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]
  exact ⟨List.Vector.toList_length _, List.Vector.toList_length _⟩

private theorem keygenKyberPair_eq (tape : List (BitVec 8)) (off : Nat) :
    keygenKyberPair tape off = kyber1024KeyPair (stride4Bytes64 tape off).toList := by
  have htv : ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length = n → (toByteVec n bs).toList = bs := fun h =>
    List.ext_getElem (by simp [toByteVec, h]) fun i _ hi₂ => by
      simp [toByteVec, List.Vector.toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  dsimp only [keygenKyberPair]
  have ⟨h1, h2⟩ := kyber1024KeyPair_lengths (stride4Bytes64 tape off).toList
  generalize kyber1024KeyPair (stride4Bytes64 tape off).toList = kp at h1 h2 ⊢
  rcases kp with ⟨ek, dk⟩; dsimp only at h1 h2 ⊢; rw [htv h1, htv h2]

private theorem dirPutStringPoolPhys_le (len : Nat) :
    dirPutStringPoolPhys len ≤ 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
  unfold dirPutStringPoolPhys LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _; omega
  have hg : poolAllocPhys (48 * Nat.max (2 * len) 4) = 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
    unfold poolAllocPhys; rw [ite_eq_right fun h => by omega, ite_eq_right fun h => by omega]
  dsimp only; rw [show poolAllocPhys 192 = 24960 by decide, hg]; exact Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩

private theorem dirPutStringPoolSlots6400_eq (len : Nat) : dirPutStringPoolSlots6400 len = 25600 := by
  unfold dirPutStringPoolSlots6400 LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _; omega
  have hg : poolAllocSlots6400 (48 * Nat.max (2 * len) 4) = 25600 := by
    unfold poolAllocSlots6400; repeat rw [ite_eq_right fun h => by omega]
  dsimp only; rw [show poolAllocSlots6400 192 = 25600 by decide, hg]; rfl

private theorem keygenStoresPrefix_kyber_lens (meName : List (BitVec 8)) (meDev : BitVec 8) (tape : List (BitVec 8)) :
    ∀ k : Nat, (keygenStoresPrefix meName meDev tape k).kyberOneTime.length ≤ k ∧
      (keygenStoresPrefix meName meDev tape k).pubDir.length ≤ 4 + 2 * k
  | 0 => by simp [keygenStoresPrefix, keygenStoresAfterPrelude]
  | k + 1 => by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens meName meDev tape k
    simp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    exact ⟨Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      Nat.le_trans (dirUpsert_length_le _ _ _) (Nat.le_trans (Nat.add_le_add_right (dirUpsert_length_le _ _ _) 1) (by omega))⟩

private theorem kotRec_encode_len {k : Nat} (hk : k < 100) (rec : SignedPreKeyRecordStructure)
    (hid : rec.id = BitVec.ofNat 32 (k + 2)) (hpub : rec.publicKey.length = 1569)
    (hpriv : rec.privateKey.length = 3169) (hsig : rec.signature.length = 64) (hts : rec.timestamp = 0#64) :
    (SignedPreKeyRecordStructure.encode rec).length = 4812 := by
  have hbf : ∀ (tag : Nat) (bs : List (BitVec 8)) (n : Nat), bs.length = n → 0 < n →
      (CryptoVerification.RecordCodecs.encodeProto3BytesField tag bs).length =
        (CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited).length +
        (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n)).length + n := fun tag bs n hn hpos => by
    have hne : bs ≠ [] := fun h => by simp [h] at hn; omega
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField CryptoVerification.LibsignalProtoCodec.encodeBytesField
    simp [hne, hn, Nat.add_assoc]
  have hid_ne : BitVec.ofNat 32 (k + 2) ≠ 0 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
  have hvid : (CryptoVerification.LibsignalProtoCodec.encodeVarint ((BitVec.ofNat 32 (k + 2)).zeroExtend 64)).length = 1 := by
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint CryptoVerification.LibsignalProtoCodec.encodeVarintAux
    have hlt : ((BitVec.ofNat 32 (k + 2)).zeroExtend 64).toNat < 0x80 := by simp [BitVec.zeroExtend]; omega
    simp only [hlt, ↓reduceIte]; rfl
  unfold SignedPreKeyRecordStructure.encode; rw [hid, hts]
  simp only [List.length_append, hbf 2 _ 1569 hpub (by decide), hbf 3 _ 3169 hpriv (by decide), hbf 4 _ 64 hsig (by decide),
    show (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field 5 0#64).length = 0 by decide]
  unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field CryptoVerification.LibsignalProtoCodec.encodeUint32Field
  simp only [hid_ne, ↓reduceIte, List.length_append, hvid]; decide

private theorem c14_pool_phys_budget {rec : SignedPreKeyRecordStructure} {c1 c2 : Nat}
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812) (hc1 : c1 ≤ 99) (hc2 : c2 ≤ 203) :
    poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64 +
      kyberPreKeyNewPoolPhys 1568 3168 64 + kpkSaveOtPoolPhys rec c1 + pubKyberPoolPhys oneTimeKyberDirBytes.length c2 ≤ 470000 := by
  unfold kyberPreKeyNewPoolPhys kpkSaveOtPoolPhys spkEncodeToVecPoolPhys pubKyberPoolPhys DECIMAL_POOL_PHYS
  rw [hrec, show oneTimeKyberDirBytes.length = 23 from rfl, show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl]
  have hd1 := dirPutStringPoolPhys_le c1; have hd2 := dirPutStringPoolPhys_le c2
  have hm1 : Nat.max (2 * c1) 4 ≤ 198 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max (2 * c2) 4 ≤ 406 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpp : pathPoolPhys 23 10 ≤ 2048 := by decide
  dsimp only
  rw [show poolAllocPhys 64 = 384 by decide, show poolAllocPhys 1568 = 27712 by decide, show poolAllocPhys 1569 = 27714 by decide,
      show poolAllocPhys 1637 = 27850 by decide, show poolAllocPhys 3168 = 30912 by decide, show poolAllocPhys 3169 = 30914 by decide,
      show poolAllocPhys 4812 = 34200 by decide]; omega

private theorem c14_pool_slots_budget {rec : SignedPreKeyRecordStructure} (c1 c2 : Nat)
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812) :
    poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
      kyberPreKeyNewPoolSlots6400 1568 3168 64 + kpkSaveOtPoolSlots6400 rec c1 + pubKyberPoolSlots6400 oneTimeKyberDirBytes.length c2 ≤ 355000 := by
  unfold kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolSlots6400 spkEncodeToVecPoolSlots6400 pubKyberPoolSlots6400 DECIMAL_POOL_SLOTS6400
  rw [hrec, show oneTimeKyberDirBytes.length = 23 from rfl, show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl,
      dirPutStringPoolSlots6400_eq c1, dirPutStringPoolSlots6400_eq c2]
  have hps : pathPoolSlots6400 23 10 ≤ 2048 := by decide
  dsimp only
  rw [show poolAllocSlots6400 64 = 375 by decide, show poolAllocSlots6400 1568 = 25600 by decide, show poolAllocSlots6400 1569 = 25600 by decide,
      show poolAllocSlots6400 1637 = 25600 by decide, show poolAllocSlots6400 3168 = 25600 by decide, show poolAllocSlots6400 3169 = 25600 by decide,
      show poolAllocSlots6400 4812 = 25600 by decide]; generalize pathPoolSlots6400 23 10 = p at hps ⊢; omega

private theorem pack_rustBoxSlice_full {γ : GName} (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hlen_pos : 0 < bs.length) (hlen_lt : bs.length < 2 ^ 63)
    (hhdr_bnd : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢ RustBoxSliceOwn (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr_bnd, hlen_lt, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [show bs.length ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl

private theorem uninit_of_u32 (p : BitVec 64) (v : BitVec 32) : ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  have h := ptsTo_uninit_of_full p (leBytes32 v); rwa [show (leBytes32 v).length = 4 by simp] at h

private theorem uninit_of_u32_pair (p : BitVec 64) (v0 v1 : BitVec 32) :
    ptsTo p .full (leBytes32 v0 ++ leBytes32 v1) ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes32 v0 ++ leBytes32 v1); rwa [show (leBytes32 v0 ++ leBytes32 v1).length = 8 by simp] at h

/-! ## 2. 64× `Coins::next_u32` Draws & Stride-4 Seed Assembly (`+0x1cd8..+0x2194`) -/

private abbrev dw := coinsDw
private abbrev tb := coinsTb

private abbrev KyberSeedRegs (rb0 rb rb1 : MachineRegs) (spF : BitVec 64) : Prop :=
  rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
  rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1

private def SeedSlotsA (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToU32 (spF + 0x110#64) .full (dw tape bOff 15) ∗ ptsToUninit (spF + 0x114#64) 8 ∗
  ptsToU32 (spF + 0x11c#64) .full (dw tape bOff 14) ∗ ptsToU32 (spF + 0x120#64) .full (dw tape bOff 13) ∗
  ptsToUninit (spF + 0x124#64) 4 ∗ ptsToU32 (spF + 0x128#64) .full (dw tape bOff 12) ∗
  ptsToUninit (spF + 0x12c#64) 4 ∗ ptsToU32 (spF + 0x130#64) .full (dw tape bOff 11) ∗
  ptsToUninit (spF + 0x134#64) 4 ∗ ptsToU32 (spF + 0x138#64) .full (dw tape bOff 10) ∗
  ptsToUninit (spF + 0x13c#64) 4 ∗ ptsToU32 (spF + 0x140#64) .full (dw tape bOff 9) ∗
  ptsToUninit (spF + 0x144#64) 4 ∗ ptsToU32 (spF + 0x148#64) .full (dw tape bOff 8) ∗
  ptsToUninit (spF + 0x14c#64) 4 ∗ ptsToU32 (spF + 0x150#64) .full (dw tape bOff 7) ∗
  ptsToUninit (spF + 0x154#64) 4 ∗ ptsToU32 (spF + 0x158#64) .full (dw tape bOff 6) ∗
  ptsToUninit (spF + 0x15c#64) 8 ∗ ptsToU32 (spF + 0x164#64) .full (dw tape bOff 5) ∗
  ptsToU32 (spF + 0x168#64) .full (dw tape bOff 4) ∗ ptsToUninit (spF + 0x16c#64) 4 ∗
  ptsToU32 (spF + 0x170#64) .full (dw tape bOff 3) ∗ ptsToUninit (spF + 0x174#64) 4 ∗
  ptsToU32 (spF + 0x178#64) .full (dw tape bOff 2) ∗ ptsToUninit (spF + 0x17c#64) 4 ∗
  ptsToU32 (spF + 0x180#64) .full (dw tape bOff 1) ∗ ptsToUninit (spF + 0x184#64) 4 ∗
  ptsToU32 (spF + 0x188#64) .full (dw tape bOff 0) ∗ ptsToUninit (spF + 0x18c#64) 4

private def SeedSlotsBHi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToUninit (spF + 0xec#64) 4 ∗ ptsToU32 (spF + 0xf0#64) .full (dw tape bOff 19) ∗
  ptsToUninit (spF + 0xf4#64) 4 ∗ ptsToU32 (spF + 0xf8#64) .full (dw tape bOff 18) ∗
  ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToU32 (spF + 0x100#64) .full (dw tape bOff 17) ∗
  ptsToUninit (spF + 0x104#64) 4 ∗ ptsToU32 (spF + 0x108#64) .full (dw tape bOff 16) ∗ ptsToUninit (spF + 0x10c#64) 4

private def SeedSlotsBLo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xbc#64) .full (leBytes32 (dw tape bOff 31) ++ leBytes32 (dw tape bOff 30)) ∗
  ptsTo (spF + 0xc4#64) .full (leBytes32 (dw tape bOff 29) ++ leBytes32 (dw tape bOff 28)) ∗
  ptsTo (spF + 0xcc#64) .full (leBytes32 (dw tape bOff 27) ++ leBytes32 (dw tape bOff 26)) ∗
  ptsTo (spF + 0xd4#64) .full (leBytes32 (dw tape bOff 25) ++ leBytes32 (dw tape bOff 24)) ∗
  ptsTo (spF + 0xdc#64) .full (leBytes32 (dw tape bOff 23) ++ leBytes32 (dw tape bOff 22)) ∗
  ptsTo (spF + 0xe4#64) .full (leBytes32 (dw tape bOff 21) ++ leBytes32 (dw tape bOff 20))

private def SeedSlotsC (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x7c#64) .full (leBytes32 (dw tape bOff 47) ++ leBytes32 (dw tape bOff 46)) ∗
  ptsTo (spF + 0x84#64) .full (leBytes32 (dw tape bOff 45) ++ leBytes32 (dw tape bOff 44)) ∗
  ptsTo (spF + 0x8c#64) .full (leBytes32 (dw tape bOff 43) ++ leBytes32 (dw tape bOff 42)) ∗
  ptsTo (spF + 0x94#64) .full (leBytes32 (dw tape bOff 41) ++ leBytes32 (dw tape bOff 40)) ∗
  ptsTo (spF + 0x9c#64) .full (leBytes32 (dw tape bOff 39) ++ leBytes32 (dw tape bOff 38)) ∗
  ptsTo (spF + 0xa4#64) .full (leBytes32 (dw tape bOff 37) ++ leBytes32 (dw tape bOff 36)) ∗
  ptsTo (spF + 0xac#64) .full (leBytes32 (dw tape bOff 35) ++ leBytes32 (dw tape bOff 34)) ∗
  ptsTo (spF + 0xb4#64) .full (leBytes32 (dw tape bOff 33) ++ leBytes32 (dw tape bOff 32))

private def SeedSlotsD (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x40#64) .full (leBytes32 (dw tape bOff 60) ++ leBytes32 (dw tape bOff 59)) ∗
  ptsTo (spF + 0x48#64) .full (leBytes32 (dw tape bOff 58) ++ leBytes32 (dw tape bOff 57)) ∗
  ptsToUninit (spF + 0x50#64) 12 ∗
  ptsTo (spF + 0x5c#64) .full (leBytes32 (dw tape bOff 56) ++ leBytes32 (dw tape bOff 55)) ∗
  ptsTo (spF + 0x64#64) .full (leBytes32 (dw tape bOff 54) ++ leBytes32 (dw tape bOff 52)) ∗
  ptsTo (spF + 0x6c#64) .full (leBytes32 (dw tape bOff 51) ++ leBytes32 (dw tape bOff 50)) ∗
  ptsTo (spF + 0x74#64) .full (leBytes32 (dw tape bOff 49) ++ leBytes32 (dw tape bOff 48))

set_option hygiene false in
local macro "step_draw_coins" m:term "," m':term "," nextOff:num : tactic => `(tactic| (
  sym_call (hcall $m); step_simd_r; sym_bind_regs rCur
  refine AtomSep.Reaches.assert_pure (φ := rCur.x0 = (coinsDrawU32 (List.drop $m tape)).1.zeroExtend 64)
    (by dsimp only [rCur]; sep_cancel) fun hx0_ret => ?_
  dsimp only [rCur] at hx0_ret
  refine reaches_coins_merge pl nextPtr dqTape tape $m 4 $m' (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to $nextOff; try simp only [hx0_ret, zeroExtend64_truncate32]))

set_option hygiene false in
local macro "run_draw15_from_04" atom:ident "," ok:ident "," startOff:num "," base:term : tactic => `(tactic| (
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := ($atom).id) (startOff := $startOff) hpl.hrm.no_veneers
  have v04 := hnv ($atom).id 0x04; have v10 := hnv ($atom).id 0x10; have v1c := hnv ($atom).id 0x1c; have v28 := hnv ($atom).id 0x28
  have v34 := hnv ($atom).id 0x34; have v40 := hnv ($atom).id 0x40; have v4c := hnv ($atom).id 0x4c; have v58 := hnv ($atom).id 0x58
  have v64 := hnv ($atom).id 0x64; have v70 := hnv ($atom).id 0x70; have v7c := hnv ($atom).id 0x7c; have v88 := hnv ($atom).id 0x88
  have v94 := hnv ($atom).id 0x94; have va0 := hnv ($atom).id 0xa0; have vac := hnv ($atom).id 0xac; have vb8 := hnv ($atom).id 0xb8
  have hcall := fun off : Nat => liftRunSymOk $atom $startOff
    (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins $base, $base + 4, 0x10; step_draw_coins $base + 4, $base + 8, 0x1c
  step_draw_coins $base + 8, $base + 12, 0x28; step_draw_coins $base + 12, $base + 16, 0x34
  step_draw_coins $base + 16, $base + 20, 0x40; step_draw_coins $base + 20, $base + 24, 0x4c
  step_draw_coins $base + 24, $base + 28, 0x58; step_draw_coins $base + 28, $base + 32, 0x64
  step_draw_coins $base + 32, $base + 36, 0x70; step_draw_coins $base + 36, $base + 40, 0x7c
  step_draw_coins $base + 40, $base + 44, 0x88; step_draw_coins $base + 44, $base + 48, 0x94
  step_draw_coins $base + 48, $base + 52, 0xa0; step_draw_coins $base + 52, $base + 56, 0xac
  step_draw_coins $base + 56, $base + 60, 0xb8))

section SeedDraw

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
variable (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8)) (bOff remCap : Nat)
variable (hbOff : bOff + 256 ≤ 2 ^ 64) (hsp_al : spF.toNat % 16 = 0)
variable (hstack : 1024 ≤ remCap) (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb)

include hpl hctx rb0 rb spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack hsp hsimd

private theorem run_draw_1cd8 (k : Nat) (w21Init : BitVec 32) (hk : k < 100)
    (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1)) (hx21 : rb.x21.truncate 32 = w21Init) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) (pl.atomAddr cliRunAtom.id + 0x1da8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x110#64) 0x80 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧ rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ SeedSlotsA spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64))) := by
  unfold ReachesAt; have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub1cd8Atom.id) (startOff := 0x1cd8) hpl.hrm.no_veneers
  have v14 := hnv cliRunSub1cd8Atom.id 0x14; have v20 := hnv cliRunSub1cd8Atom.id 0x20; have v2c := hnv cliRunSub1cd8Atom.id 0x2c
  have v38 := hnv cliRunSub1cd8Atom.id 0x38; have v44 := hnv cliRunSub1cd8Atom.id 0x44; have v50 := hnv cliRunSub1cd8Atom.id 0x50
  have v5c := hnv cliRunSub1cd8Atom.id 0x5c; have v68 := hnv cliRunSub1cd8Atom.id 0x68; have v74 := hnv cliRunSub1cd8Atom.id 0x74
  have v80 := hnv cliRunSub1cd8Atom.id 0x80; have v8c := hnv cliRunSub1cd8Atom.id 0x8c; have v98 := hnv cliRunSub1cd8Atom.id 0x98
  have va4 := hnv cliRunSub1cd8Atom.id 0xa4; have vb0 := hnv cliRunSub1cd8Atom.id 0xb0; have vbc := hnv cliRunSub1cd8Atom.id 0xbc
  have vc8 := hnv cliRunSub1cd8Atom.id 0xc8
  have hcall := fun off : Nat => liftRunSymOk cliRunSub1cd8Atom 0x1cd8
    (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb, show (0x80 : Nat) = 0x18 + 0x68 from rfl, ptsToUninit_add (addr := spF + 0x110#64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show (0x18 : Nat) = listNatSum [4,8,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide),
      show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1cd8Atom 0x1cd8 0x00 cliRunSub1cd8Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x08; sym_branch hbr_ovf
  · exfalso; have hge := of_decide_eq_true hbr_ovf; rw [hx22] at hge; simp only [BitVec.toNat_ofNat] at hge
    change 4294967296 ≤ (k + 1) % 2 ^ 32 + (BitVec.truncate 32 1#64).toNat at hge
    have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
    omega
  · sym_steps to 0x14
    step_draw_coins bOff, bOff + 4, 0x20; step_draw_coins bOff + 4, bOff + 8, 0x2c
    step_draw_coins bOff + 8, bOff + 12, 0x38; step_draw_coins bOff + 12, bOff + 16, 0x44
    step_draw_coins bOff + 16, bOff + 20, 0x50; step_draw_coins bOff + 20, bOff + 24, 0x5c
    step_draw_coins bOff + 24, bOff + 28, 0x68; step_draw_coins bOff + 28, bOff + 32, 0x74
    step_draw_coins bOff + 32, bOff + 36, 0x80; step_draw_coins bOff + 36, bOff + 40, 0x8c
    step_draw_coins bOff + 40, bOff + 44, 0x98; step_draw_coins bOff + 44, bOff + 48, 0xa4
    step_draw_coins bOff + 48, bOff + 52, 0xb0; step_draw_coins bOff + 52, bOff + 56, 0xbc
    step_draw_coins bOff + 56, bOff + 60, 0xc8; step_draw_coins bOff + 60, bOff + 64, 0xd0
    refine reaches_exit_cliRunSub cliRunSub1cd8Atom 0x1cd8 0xd0 0x1da8#64 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, ?_, hx22, hsimd⟩ ?_
    · rw [zeroExtend64_truncate32, hx22]; apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · dsimp only [SeedSlotsA, dw, coinsDw, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]; rw [hx21]; sep_frame

private theorem run_draw_1da8 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1da8#64) (pl.atomAddr cliRunAtom.id + 0x1e68#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0xbc#64) 0x54 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length)) (tape.drop (bOff + 64)))
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlotsBLo spF tape bOff ∗ SeedSlotsBHi spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0xbc#64) 0x54 = uninitRepeat 4 (spF + 0xbc#64) 21 from ptsToUninit_eq_repeat 4 _ 21 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1da8Atom, cliRunSub1da8Atom_ok, 0x1da8, (bOff + 64)
  step_draw_coins (bOff + 64) + 60, bOff + 128, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1da8Atom 0x1da8 0xc0 0x1e68#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsBLo, SeedSlotsBHi, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0xbc#64), ← ptsToU32_pair_eq (spF + 0xc4#64), ← ptsToU32_pair_eq (spF + 0xcc#64),
      ← ptsToU32_pair_eq (spF + 0xd4#64), ← ptsToU32_pair_eq (spF + 0xdc#64), ← ptsToU32_pair_eq (spF + 0xe4#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1e68 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1e68#64) (pl.atomAddr cliRunAtom.id + 0x1f28#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x7c#64) 0x40 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length)) (tape.drop (bOff + 128)))
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ SeedSlotsC spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0x7c#64) 0x40 = uninitRepeat 4 (spF + 0x7c#64) 16 from ptsToUninit_eq_repeat 4 _ 16 (by decide)]
  dsimp only [uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1e68Atom, cliRunSub1e68Atom_ok, 0x1e68, (bOff + 128)
  step_draw_coins (bOff + 128) + 60, bOff + 192, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1e68Atom 0x1e68 0xc0 0x1f28#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsC, dw, coinsDw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0x7c#64), ← ptsToU32_pair_eq (spF + 0x84#64), ← ptsToU32_pair_eq (spF + 0x8c#64),
      ← ptsToU32_pair_eq (spF + 0x94#64), ← ptsToU32_pair_eq (spF + 0x9c#64), ← ptsToU32_pair_eq (spF + 0xa4#64),
      ← ptsToU32_pair_eq (spF + 0xac#64), ← ptsToU32_pair_eq (spF + 0xb4#64)]
  simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem run_draw_1f28 :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1f28#64) (pl.atomAddr cliRunAtom.id + 0x1fe4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗ ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length)) (tape.drop (bOff + 192)))
      (∃ₛ rb1 : MachineRegs,
        ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x24 = (dw tape bOff 53).zeroExtend 64 ∧ rb1.x25 = (dw tape bOff 61).zeroExtend 64 ∧
          rb1.x22 = (dw tape bOff 62).zeroExtend 64 ∧ rb1.x0 = (dw tape bOff 63).zeroExtend 64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗ SeedSlotsD spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length)) (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  rw [show ptsToUninit (spF + 0x40#64) 0x3c = UninitSegments (spF + 0x40#64) [4,4,4,4,12,4,4,4,4,4,4,4,4] from ptsToUninit_eq_segments [4,4,4,4,12,4,4,4,4,4,4,4,4] _ (by decide)]
  dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  run_draw15_from_04 cliRunSub1f28Atom, cliRunSub1f28Atom_ok, 0x1f28, (bOff + 192)
  sym_call (hcall ((bOff + 192) + 60)); step_simd_r; sym_bind_regs rLast
  refine AtomSep.Reaches.assert_pure (φ := rLast.x0 = (coinsDrawU32 (List.drop ((bOff + 192) + 60) tape)).1.zeroExtend 64)
    (by dsimp only [rLast]; sep_cancel) fun hx0_last => ?_
  dsimp only [rLast] at hx0_last
  refine reaches_coins_merge pl nextPtr dqTape tape ((bOff + 192) + 60) 4 (bOff + 256) (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1f28Atom 0x1f28 0xbc 0x1fe4#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ?_ ?_
  · simp only [KyberSeedRegs, rb1, dw, coinsDw, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, zeroExtend64_truncate32, true_and]
    exact ⟨hsimd, hx0_last⟩
  · dsimp only [SeedSlotsD, dw, coinsDw, Nat.reduceMul]
    rw [← ptsToU32_pair_eq (spF + 0x40#64), ← ptsToU32_pair_eq (spF + 0x48#64), ← ptsToU32_pair_eq (spF + 0x5c#64),
        ← ptsToU32_pair_eq (spF + 0x64#64), ← ptsToU32_pair_eq (spF + 0x6c#64), ← ptsToU32_pair_eq (spF + 0x74#64)]
    simp only [Nat.add_assoc, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

end SeedDraw

private theorem run_pack_1fe4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF)
    (hx24 : rb.x24 = (dw tape bOff 53).zeroExtend 64) (hx25 : rb.x25 = (dw tape bOff 61).zeroExtend 64)
    (hx22 : rb.x22 = (dw tape bOff 62).zeroExtend 64) (hx0 : rb.x0 = (dw tape bOff 63).zeroExtend 64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1fe4#64) (pl.atomAddr cliRunAtom.id + 0x20a4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ SeedSlotsBHi spF tape bOff ∗ SeedSlotsA spF tape bOff ∗
        ptsToUninit (spF + 0x1750#64) 20 ∗ ptsToUninit (spF + 0x1785#64) 1 ∗ ptsToUninit (spF + 0x178d#64) 3)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x1750#64⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0xec#64) 0xa4 ∗
        ptsTo (spF + 0x1750#64) .full ((List.range 20).map (tb tape bOff)) ∗
        ptsTo (spF + 0x1785#64) .full [tb tape bOff 53] ∗
        ptsTo (spF + 0x178d#64) .full [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x24 := (dw tape bOff 53).zeroExtend 64, x25 := (dw tape bOff 61).zeroExtend 64, x22 := (dw tape bOff 62).zeroExtend 64, x0 := (dw tape bOff 63).zeroExtend 64 } := by
    cases rb; dsimp only at hsp hx24 hx25 hx22 hx0; rw [hsp, hx24, hx25, hx22, hx0]
  rw [hrb]; dsimp only [SeedSlotsBHi, SeedSlotsA]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1750#64) 20 (by decide), ptsToUninit_eq_uninitBytes (spF + 0x178d#64) 3 (by decide)]
  dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1fe4Atom 0x1fe4 0x00 cliRunSub1fe4Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xc0
  refine reaches_exit_cliRunSub cliRunSub1fe4Atom 0x1fe4 0xc0 0x20a4#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
  apply Entails.trans
  · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                  | exact uninit_of_u32 _ _ | exact AtomSep.bupd_intro _)
  · apply AtomSep.bupd_mono
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
    rw [show (0xa4 : Nat) = 0x3c + 0x68 from rfl, ptsToUninit_add (addr := spF + 0xec#64) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show (0x3c : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,8,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide),
        show (0x68 : Nat) = listNatSum [4,4,4,4,4,4,4,4,4,4,4,4,4,8,4,4,4,4,4,4,4,4,4,4,4] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
    conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1750#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x1785#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x178d#64) _ (by simp)]
    dsimp only [UninitSegments, List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel

set_option hygiene false in
local macro "mk_pack_ldp" name:ident "," atom:ident "," ok:ident "," startOff:num "," lenOff:num "," endOff:num ","
    slotPred:ident "," slotBase:num "," slotSz:num "," nPairs:num "," outOff:num "," nBytes:num "," idx0:num : command => `(
  private theorem $name
      {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
      (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
      (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
      ReachesAt onExit (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $startOff) (pl.atomAddr cliRunAtom.id + BitVec.ofNat 64 $endOff)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ $slotPred spF tape bOff ∗ ptsToUninit (spF + BitVec.ofNat 64 $outOff) $nBytes)
        (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x1750#64⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + BitVec.ofNat 64 $slotBase) $slotSz ∗
          ptsTo (spF + BitVec.ofNat 64 $outOff) .full ((List.range $nBytes).map fun j => tb tape bOff ($idx0 + j))) := by
    unfold ReachesAt
    have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
    rw [hrb]; dsimp only [SeedSlotsBLo, SeedSlotsC]
    rw [ptsToUninit_eq_uninitBytes (spF + BitVec.ofNat 64 $outOff) $nBytes (by decide)]
    dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_enter_cliRunSub $atom $startOff 0x00 $ok rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps to $lenOff
    refine reaches_exit_cliRunSub $atom $startOff $lenOff (BitVec.ofNat 64 $endOff) rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
    apply Entails.trans
    · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                    | exact uninit_of_u32_pair _ _ _ | exact AtomSep.bupd_intro _)
    · apply AtomSep.bupd_mono
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
      refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl, rfl⟩ ?_
      rw [show ptsToUninit (spF + BitVec.ofNat 64 $slotBase) $slotSz = uninitRepeat 8 _ $nPairs from ptsToUninit_eq_repeat 8 _ $nPairs (by decide)]
      dsimp only [uninitRepeat]
      conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + BitVec.ofNat 64 $outOff) _ (by simp)]
      dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
      simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel)

mk_pack_ldp run_pack_20a4, cliRunSub20a4Atom, cliRunSub20a4Atom_ok, 0x20a4, 0x48, 0x20ec, SeedSlotsBLo, 0xbc, 0x30, 6, 0x1764, 12, 20
mk_pack_ldp run_pack_20ec, cliRunSub20ecAtom, cliRunSub20ecAtom_ok, 0x20ec, 0x60, 0x214c, SeedSlotsC, 0x7c, 0x40, 8, 0x1770, 16, 32

private theorem run_pack_214c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x214c#64) (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ SeedSlotsD spF tape bOff ∗
        ptsToUninit (spF + 0x1780#64) 5 ∗ ptsToUninit (spF + 0x1786#64) 7)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF ∧ rb1.x0 = rb.x0⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo (spF + 0x1780#64) .full ((List.range 5).map fun j => tb tape bOff (48 + j)) ∗
        ptsTo (spF + 0x1786#64) .full ((List.range 7).map fun j => tb tape bOff (54 + j))) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]; dsimp only [SeedSlotsD]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1780#64) 5 (by decide), ptsToUninit_eq_uninitBytes (spF + 0x1786#64) 7 (by decide)]
  dsimp only [uninitBytes, uninitRepeat]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub214cAtom 0x214c 0x00 cliRunSub214cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x48
  refine reaches_exit_cliRunSub cliRunSub214cAtom 0x214c 0x48 0x2194#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.bupd_left ?_ (AtomSep.Reaches.refl_post onExit _ _)
  apply Entails.trans
  · repeat (first | apply LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono
                  | exact uninit_of_u32_pair _ _ _ | exact AtomSep.bupd_intro _)
  · apply AtomSep.bupd_mono
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩ ?_
    rw [show ptsToUninit (spF + 0x40#64) 0x3c = UninitSegments (spF + 0x40#64) [8,8,12,8,8,8,8] from ptsToUninit_eq_segments [8,8,12,8,8,8,8] _ (by decide)]
    dsimp only [UninitSegments]
    conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1780#64) _ (by simp), ← ptsToU8List_eq_ptsTo (spF + 0x1786#64) _ (by simp)]
    dsimp only [List.range, List.range.loop, List.map, ptsToU8List, ptsToU8, tb, coinsTb]
    simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, coinsDw_truncate8]; sep_cancel

private theorem run_keygen_draw_seed_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (k bOff remCap : Nat) (w21Init : BitVec 32) (hk : k < 100) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hx21 : rb.x21.truncate 32 = w21Init) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗ ptsToUninit (spF + 0x1750#64) 64 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧ rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧
          rb1.x0 = spF + 0x1750#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape bOff).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length)) (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  split_u spF + 0x40#64, [0x3c, 0x40, 0x54, 0x80]; split_u spF + 0x1750#64, [20, 12, 16, 5, 1, 7, 3]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1cd8 hpl hctx rb0 rb spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack hsp hsimd k w21Init hk hx22 hx21) ?_
  sym_open_inv as ⟨rb1, h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1da8 hpl hctx rb0 rb1 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h1_sp h1_simd) ?_
  sym_open_inv as ⟨rb2, h2⟩; rcases h2 with ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1e68 hpl hctx rb0 rb2 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h2_sp h2_simd) ?_
  sym_open_inv as ⟨rb3, h3⟩; rcases h3 with ⟨h3_sp, h3_fp, h3_x19, h3_x20, h3_x21, h3_x23, h3_x28, h3_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_draw_1f28 hpl hctx rb0 rb3 spF nextPtr dqTape tape bOff remCap hbOff hsp_al hstack h3_sp h3_simd) ?_
  sym_open_inv as ⟨rb4, h4, h4_x24, h4_x25, h4_x22, h4_x0⟩; rcases h4 with ⟨h4_sp, h4_fp, h4_x19, h4_x20, h4_x21, h4_x23, h4_x28, h4_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_1fe4 (ctx := ctx) rb0 rb4 spF tape bOff hsp_al h4_sp h4_x24 h4_x25 h4_x22 h4_x0 h4_simd) ?_
  sym_open_inv as ⟨rb5, h5, h5_x0, h5_x8⟩; rcases h5 with ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, h5_x28, h5_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_20a4 (ctx := ctx) rb0 rb5 spF tape bOff hsp_al h5_sp h5_x8 h5_simd) ?_
  sym_open_inv as ⟨rb6, h6, h6_x0, h6_x8⟩; rcases h6 with ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x23, h6_x28, h6_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_20ec (ctx := ctx) rb0 rb6 spF tape bOff hsp_al h6_sp h6_x8 h6_simd) ?_
  sym_open_inv as ⟨rb7, h7, h7_x0, h7_x8⟩; rcases h7 with ⟨h7_sp, h7_fp, h7_x19, h7_x20, h7_x21, h7_x23, h7_x28, h7_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (run_pack_214c (ctx := ctx) rb0 rb7 spF tape bOff hsp_al h7_sp h7_x8 h7_simd) ?_
  sym_open_inv as ⟨rb8, h8, h8_x0⟩; rcases h8 with ⟨h8_sp, h8_fp, h8_x19, h8_x20, h8_x21, h8_x23, h8_x28, h8_simd⟩
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb8))
  refine pure_sepConj_intro_left ⟨h8_sp, by rw [h8_fp, h7_fp, h6_fp, h5_fp, h4_fp, h3_fp, h2_fp, h1_fp],
    by rw [h8_x19, h7_x19, h6_x19, h5_x19, h4_x19, h3_x19, h2_x19, h1_x19],
    by rw [h8_x23, h7_x23, h6_x23, h5_x23, h4_x23, h3_x23, h2_x23, h1_x23],
    by rw [h8_x28, h7_x28, h6_x28, h5_x28, h4_x28, h3_x28, h2_x28, h1_x28],
    by rw [h8_x20, h7_x20, h6_x20, h5_x20, h4_x20, h3_x20, h2_x20, h1_x20],
    by rw [h8_x21, h7_x21, h6_x21, h5_x21, h4_x21, h3_x21, h2_x21, h1_x21],
    by rw [h8_x0, h7_x0, h6_x0, h5_x0], h8_simd⟩ ?_
  have hst : (stride4Bytes64 tape bOff).toList = (List.range 20).map (tb tape bOff) ++ ((List.range 12).map fun j => tb tape bOff (20 + j)) ++
      ((List.range 16).map fun j => tb tape bOff (32 + j)) ++ ((List.range 5).map fun j => tb tape bOff (48 + j)) ++
      [tb tape bOff 53] ++ ((List.range 7).map fun j => tb tape bOff (54 + j)) ++ [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63] := rfl
  rw [hst, ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      show ptsToUninit (spF + 0x40#64) 0x150 = UninitSegments (spF + 0x40#64) [0x3c, 0x40, 0x30, 0xa4] from ptsToUninit_eq_segments [0x3c, 0x40, 0x30, 0xa4] _ (by decide)]
  dsimp only [UninitSegments]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

/-! ## 3. Kyber-1024 Keygen, Boxing `KemKeyPairOwn`, & `kem::Key<Public>::serialize` (`+0x2194..+0x223c`) -/

private theorem run_keygen_kyber_box_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ) (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (seed : List.Vector (BitVec 8) 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ remPhys)
    (hslots : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ remSlots)
    (hsp : rb.sp = spF) (hx0 : rb.x0 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    let (ek, dk) := kyber1024KeyPair seed.toList
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x2194#64) (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsTo (spF + 0x1750#64) .full seed.toList ∗ ptsToUninit (spF + 0x1790#64) 3104 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs, ⌜KyberSeedRegs rb0 rb rb1 spF⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
        BoxSliceRegsOwn (MallocngBlock γ) rb1.x0 rb1.x1 (0x08#8 :: ek) ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)) := by
  dsimp only; unfold ReachesAt
  have hhrm := cliAllLoadedCtx_to_mainCore hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub2194Atom.id) (startOff := 0x2194) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub2194Atom.id 0x04; have v18 := hnv cliRunSub2194Atom.id 0x18; have v30 := hnv cliRunSub2194Atom.id 0x30
  have v34 := hnv cliRunSub2194Atom.id 0x34; have v40 := hnv cliRunSub2194Atom.id 0x40; have v58 := hnv cliRunSub2194Atom.id 0x58
  have v5c := hnv cliRunSub2194Atom.id 0x5c; have v68 := hnv cliRunSub2194Atom.id 0x68; have v80 := hnv cliRunSub2194Atom.id 0x80
  have va4 := hnv cliRunSub2194Atom.id 0xa4
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  set ek := (kyber1024KeyPair seed.toList).1; set dk := (kyber1024KeyPair seed.toList).2
  have hek_len : ek.length = 1568 := hkp_lens.1; have hdk_len : dk.length = 3168 := hkp_lens.2
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 4736 ≤ 2 ^ 64 := by bv_omega
  have h1130_bnd : (spF + 0x1130#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have h1750_bnd : (spF + 0x1750#64).toNat + 3168 ≤ 2 ^ 64 := by bv_omega
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have hrb : rb = { rb with sp := spF, x0 := spF + 0x1750#64 } := by cases rb; dsimp only at hsp hx0; rw [hsp, hx0]
  rw [hrb]; split_u spF + 0x3b8#64, [8, 8, 8, 8]
  refine reaches_enter_cliRunSub cliRunSub2194Atom 0x2194 0x00 cliRunSub2194Atom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.crypto.kyber_generate_keypair_uncond_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full seed hntt))
  step_simd_r
  rw [ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := dk) (bs2 := ek) (by omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  forget_p spF + 0x1750#64, 64, (by simp); merge_u spF + 0x1750#64, 64, 3104
  sym_steps to 0x18; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x4d0#64, 3168, hdk_len
  sym_steps to 0x30; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x1130#64, 1568, hek_len; merge_u spF + 0x4d0#64, 3168, 1568
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x40
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots))
  step_simd_r; sym_bind_regs rEk; sym_open_inv as ⟨hek_ne, _, _, hek_bnd⟩
  sym_steps to 0x44; sym_branch hcbz1; · exfalso; exact hek_ne (beq_iff_eq.mp hcbz1)
  sym_steps to 0x58; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full ek hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x23b0#64, 1568, hek_len
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt)); step_simd_r
  sym_steps to 0x68
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168 (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568)))
  step_simd_r; sym_bind_regs rDk; sym_open_inv as ⟨hdk_ne, _, _, hdk_bnd⟩
  sym_steps to 0x6c; sym_branch hcbz2; · exfalso; exact hdk_ne (beq_iff_eq.mp hcbz2)
  sym_steps to 0x80; sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (mainCore_memcpy_uninit_ok .full dk hpl.hrm hhrm)); step_simd_r
  forget_p spF + 0x1750#64, 3168, hdk_len; sym_steps to 0xa4
  have hek_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = BitVec.ofNat 64 ek.length := by rw [hek_len]; decide
  have hser_phys : poolAllocPhys (1 + ek.length) ≤ remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 := by rw [hek_len, show 1 + 1568 = 1569 from rfl]; omega
  have hser_slots : poolAllocSlots6400 (1 + ek.length) ≤ remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 := by rw [hek_len, show 1 + 1568 = 1569 from rfl]; omega
  sym_call (liftRunAtomOk cliRunSub2194Atom 0x2194
    (deps.pool.kem_pub_serialize_ok rEk.x0 .full ek gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168) (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168)))
  step_simd_r
  refine reaches_exit_cliRunSub cliRunSub2194Atom 0x2194 0xa8 0x223c#64 rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  have hbox_ek := pack_rustBoxSlice_full (γ := γ) (spF + 0x3b8#64) rEk.x0 ek (by omega) (by omega) (by bv_omega) hek_ne (by dsimp only [rEk] at *; omega)
  have hbox_dk := pack_rustBoxSlice_full (γ := γ) (spF + 0x3c8#64) rDk.x0 dk (by omega) (by omega) (by bv_omega) hdk_ne (by dsimp only [rDk] at *; omega)
  have hkem : (ptsToU64 (spF + 0x3b8#64) .full rEk.x0 ∗ ptsToU64 (spF + 0x3c0#64) .full 1568#64 ∗ ptsTo rEk.x0 .full ek ∗ MallocngBlock γ rEk.x0 1568 ∗
      ptsToU64 (spF + 0x3c8#64) .full rDk.x0 ∗ ptsToU64 (spF + 0x3d0#64) .full 3168#64 ∗ ptsTo rDk.x0 .full dk ∗ MallocngBlock γ rDk.x0 3168) ⊢
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk := by
    unfold KemKeyPairOwn; refine pure_sepConj_intro_left ⟨by bv_omega, hek_len, hdk_len⟩ ?_
    rw [show (spF + 0x3b8#64) + 16#64 = spF + 0x3c8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    rw [hek_len] at hbox_ek; rw [hdk_len] at hbox_dk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk; sep_rw [hbox_ek, hbox_dk]; sep_cancel
  rw [show 1 + ek.length = 1569 by omega]; dsimp only [rEk, rDk] at hkem; sep_rw [hkem]; sep_cancel

/-! ## 4. XEdDSA Sign, Record Construction, Store/Public Writes, 4 Drops, & Loop Tail (`+0x223c..+0x1c70` / `+0x233c`) -/

private theorem keygenCoinsOff_succ_le {k : Nat} (hk : k < 100) : keygenCoinsOff (k + 1) ≤ 2 ^ 64 := by
  unfold keygenCoinsOff; omega

private theorem reaches_exit_cliRunSub_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) : Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

set_option maxHeartbeats 600000 in
private theorem run_keygen_sign_save_drop_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hxeddsa_atom : ∀ sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartCoinsAtom.id) ctx
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.xeddsaSignDeserSpec γ pl sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF fp storesPtr nextPtr : BitVec 64) (dqTape : Dfrac)
    (idKp : CryptoGames.LibsignalSession.KeyPair) (ek dk opkPub opkPriv : List (BitVec 8)) (opkId : BitVec 32)
    (tape : List (BitVec 8)) (stMid : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState)
    (k n gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut remCap : Nat)
    (hk_lt : k < n) (hn_le : n ≤ 100) (hek_len : ek.length = 1568) (hdk_len : dk.length = 3168)
    (hch_kot : stMid.kyberOneTime.length ≤ 99) (hch_pub : stMid.pubDir.length ≤ 203)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys_rem : remPhysOut + (470000 - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569) ≤ remPhys)
    (hslots_rem : remSlotsOut + (355000 - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569) ≤ remSlots)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20.truncate 32 = BitVec.ofNat 32 (k + 2)) (hx21 : rb.x21.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hsimd : RunSimdSaved rb0 rb) :
    let off := keygenCoinsOff k; let kotId := BitVec.ofNat 32 (k + 2); let pubSer := 0x08#8 :: ek
    let sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
    let kotRec : SignedPreKeyRecordStructure := { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
    let w21Init := BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)
    let stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
      { stMid with kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat) (SignedPreKeyRecordStructure.encode kotRec)
                   pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat)) (le32 kotId ++ pubSer ++ sig) }
    ReachesAt onExit (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (pl.atomAddr cliRunAtom.id + if k + 1 < n then CLI_RUN_KEYGEN_LOOP_HDR_OFF else CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗ ptsToU32 (spF + 0x3c#64) .full w21Init ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗ BoxSliceRegsOwn (MallocngBlock γ) rb.x0 rb.x1 pubSer ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length)) (tape.drop (off + 288)) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1 ∧
          (k + 1 < n → rb1.x8.truncate 32 = BitVec.ofNat 32 n ∧ rb1.x22.truncate 32 = BitVec.ofNat 32 (k + 2))⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length)) (tape.drop (keygenCoinsOff (k + 1))) ∗
        Sha512HwStorageInv pl ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub223cAtom.id) (startOff := 0x223c) hpl.hrm.no_veneers
  have v20 := hnv cliRunSub223cAtom.id 0x20; have v48 := hnv cliRunSub223cAtom.id 0x48; have v60 := hnv cliRunSub223cAtom.id 0x60
  have v78 := hnv cliRunSub223cAtom.id 0x78; have va4 := hnv cliRunSub223cAtom.id 0xa4; have vb8 := hnv cliRunSub223cAtom.id 0xb8
  have vcc := hnv cliRunSub223cAtom.id 0xcc; have vd4 := hnv cliRunSub223cAtom.id 0xd4; have vdc := hnv cliRunSub223cAtom.id 0xdc
  set off := keygenCoinsOff k; set kotId := BitVec.ofNat 32 (k + 2); set pubSer := (0x08#8 : BitVec 8) :: ek
  set sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
  set kotRec : SignedPreKeyRecordStructure := { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
  have hpubSer_len : pubSer.length = 1569 := by simp [pubSer, hek_len]
  have hpubSer_bv : (1569#64 : BitVec 64) = BitVec.ofNat 64 pubSer.length := by rw [hpubSer_len]
  have hsig_len : sig.length = 64 := List.Vector.toList_length _
  have hsig_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 sig.length := by rw [hsig_len]
  have hro48_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 0x17#64) = BitVec.ofNat 64 oneTimeKyberDirBytes.length := by decide
  have hkot_pub_ex : ∃ ekRaw, kotRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 := ⟨ek, rfl, hek_len⟩
  have hkot_enc : (SignedPreKeyRecordStructure.encode kotRec).length = 4812 :=
    kotRec_encode_len (by omega) kotRec rfl hpubSer_len (by dsimp only [kotRec]; simp only [List.length_cons, hdk_len]) hsig_len rfl
  have hbud_phys := c14_pool_phys_budget hkot_enc hch_kot hch_pub
  have hbud_slots := c14_pool_slots_budget stMid.kyberOneTime.length stMid.pubDir.length hkot_enc
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have h23b0_al : (spF + 0x23b0#64).toNat % 8 = 0 := by bv_omega
  dsimp only [BoxSliceRegsOwn, IdentityKeyPairAt]
  sym_open_inv as ⟨hid_bnd, _, hser_ne, hser_bnd, hx1_ser⟩
  simp only [hpubSer_len, show (1569 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hx1_ser hser_bnd ⊢
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x1 := 1569#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx1_ser; rw [hsp, hfp, hx19, hx1_ser]
  set serPtr := rb.x0 with hserPtr_def; rw [hrb]
  split_u spF + 0x40#64, [0x148, 8]; split_u spF + 0x4d0#64, [24, 64, 4648]; split_u spF + 0x23b0#64, [48, 1520]
  refine reaches_enter_cliRunSub cliRunSub223cAtom 0x223c 0x00 cliRunSub223cAtom_ok rfl (by sep_frame; exact Entails.rfl) ?_
  -- 1. XEdDSA sign & dealloc `serPtr`
  sym_steps to 0x20
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (hxeddsa_atom (spF + 0x4d0#64) (spF + 0x240#64) serPtr (fp - 17#64) (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
      .full .full dqTape idKp.privateKey pubSer (tape.drop (off + 288)) gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  step_simd_r; rw [tapeSliceVec_drop]
  refine reaches_coins_merge pl nextPtr dqTape tape (off + 288) 64 (keygenCoinsOff (k + 1))
    (by dsimp only [off, keygenCoinsOff]; omega) (keygenCoinsOff_succ_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  dsimp only [RustBoxSliceOwn]; sym_open_inv as ⟨sigPtr, _, _, hsig_ne, hsig_bnd⟩
  have hsig_len' : (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList.length = 64 := hsig_len
  simp only [hsig_len', show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hsig_bnd ⊢
  sym_steps to 0x48; forget_p serPtr, 1569, hpubSer_len
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c (deps.pool.rust_dealloc_ok serPtr 1569 gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  step_simd_r
  forget_p spF + 0x4d0#64, 4, (by simp); forget_p spF + 0x4d4#64, 4, (by simp)
  forget_p spF + 0x4d8#64, 8, (by simp); forget_p spF + 0x4e0#64, 8, (by simp)
  merge_u spF + 0x4d0#64, 4, 4; merge_u spF + 0x4d0#64, 8, 8; merge_u spF + 0x4d0#64, 16, 8; merge_u spF + 0x4d0#64, 24, 64
  -- 2. `KyberPreKeyRecord::new`, `save_one_time`, `PublicFiles::kyber_pre_key`
  have hnew_phys : kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤ remPhys - poolAllocPhys 64 := by rw [hek_len, hdk_len, hsig_len]; omega
  have hnew_slots : kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤ remSlots - poolAllocSlots6400 64 := by rw [hek_len, hdk_len, hsig_len]; omega
  sym_steps to 0x60
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kyber_pre_key_new_ok (spF + 0x4d0#64) (spF + 0x3b8#64) sigPtr .full .full kotId ek dk sig gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  step_simd_r; dsimp only [StoresOwn]; sym_open_inv as ⟨hstores_bnd⟩
  let rp1 := remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length
  let rs1 := remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length
  have hsave_phys : kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length ≤ rp1 := by dsimp only [rp1]; rw [hek_len, hdk_len, hsig_len]; omega
  have hsave_slots : kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length ≤ rs1 := by dsimp only [rs1]; rw [hek_len, hdk_len, hsig_len]; omega
  sym_steps to 0x78
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kpk_save_one_time_ok (spF + 0x23b0#64) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)
      (spF + 0x4d0#64) 23 .full stMid.kyberOneTime kotId kotRec gid0 ma0 m0 paFloor saFloor rp1 rs1))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64) (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  sym_steps to 0x88; refine reaches_forget_resUnit (spF + 0x23b0#64) hpad1 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [ctx_add_ro48 hctx]; sym_open_inv as ⟨hro48_bnd⟩
  let rp2 := rp1 - kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length
  let rs2 := rs1 - kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length
  have hpub_phys : pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rp2 := by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; omega
  have hpub_slots : pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length ≤ rs2 := by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; omega
  have hro48_shift := shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub223cAtom.id lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0x223c
  sym_steps to 0xa4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.pub_kyber_pre_key_ok (spF + 0x23b0#64) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (spF + 0x4d0#64) 6 .discarded .full stMid.pubDir oneTimeKyberDirBytes kotRec gid0 ma0 m0 paFloor saFloor rp2 rs2))
  step_simd_r
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64) (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  sym_steps to 0xb4; refine reaches_forget_resUnit (spF + 0x23b0#64) hpad2 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  merge_u spF + 0x23b0#64, 48, 1520
  sep_rw [deserHeap0_mono γ pl (remPhys := rp2 - pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length) (remPhys' := remPhysOut)
    (remSlots6400 := rs2 - pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length) (remSlots6400' := remSlotsOut)
    (by dsimp only [rp2, rp1]; rw [hek_len, hdk_len, hsig_len]; omega) (by dsimp only [rs2, rs1]; rw [hek_len, hdk_len, hsig_len]; omega)]
  -- 3. 4 zero-loss drops (`kotRec`, `sigPtr`, `kem::KeyPair`, `PreKeyRecord`) + loop back-edge/exit
  have hsd_ctx := cliAllLoadedCtx_to_storesDrop hctx
  rw [show SignedPreKeyRecordStructureOwn = LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn from rfl]
  sym_steps to 0xb8
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_kyber_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x4d0#64) kotRec remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; merge_u spF + 0x4d0#64, 88, 4648
  sym_steps to 0xcc; forget_p sigPtr, 64, hsig_len
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c (deps.pool.rust_dealloc_ok sigPtr 64 gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
  step_simd_r; forget_p spF + 0x188#64, 8, (by simp); merge_u spF + 0x40#64, 0x148, 8
  sym_steps to 0xd4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_kem_key_pair_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x3b8#64) ek dk remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; sym_steps to 0xdc
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (cli_drop_glue_pre_key_record_gen_ok (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1680 (spF + 0x380#64) opkPub opkPriv opkId remPhysOut remSlotsOut hpl.storesDrop hsd_ctx (fun p req => deps.pool.rust_dealloc_ok p req gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut)))
  step_simd_r; sym_steps to 0xec; sym_branch hbhs
  · have hge : ¬ (k + 1 < n) := by have h1 := of_decide_eq_true hbhs; rw [hx21] at h1; simp only [BitVec.le_def, BitVec.toNat_ofNat] at h1; omega
    simp only [hge, ↓reduceIte]; forget_p spF + 0x3c#64, 4, (by simp)
    refine reaches_exit_cliRunSub cliRunSub223cAtom 0x223c 0x100 CLI_RUN_KEYGEN_LOOP_EXIT_OFF rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun hlt => hlt.elim⟩ ?_
    refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) (Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_)
    dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]; simp only [Nat.reduceAdd]; sep_cancel
  · have hlt : k + 1 < n := by
      have hnot : ¬ (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) := fun hle => by rw [hx21] at hbhs; exact Bool.false_ne_true (hbhs.symm.trans (decide_eq_true hle))
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at hnot; omega
    simp only [hlt, ↓reduceIte]; sym_steps to 0xfc; sym_branch hbls
    · forget_p spF + 0x3c#64, 4, (by simp)
      refine reaches_exit_cliRunSub_eq (pl := pl) cliRunSub223cAtom 0x223c CLI_RUN_KEYGEN_LOOP_HDR_OFF
        (by rw [shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1; refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb1))
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun _ => by
        simp only [rb1, kotId, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, zeroExtend64_truncate32, and_self]⟩ ?_
      refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) (Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_)
      dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]; simp only [Nat.reduceAdd]; sep_cancel
    · exfalso; exact Bool.false_ne_true (hbls.symm.trans (decide_eq_true (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)))

private theorem split_uninit_38 (spF : BitVec 64) :
    ptsToUninit (spF + 0x38#64) 0x158 =
      (ptsToUninit (spF + 0x38#64) 4 ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150) := by
  have h := ptsToUninit_eq_segments [4, 4, 0x150] (spF + 0x38#64) (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using h

/-! ## 5. Public Entrypoint (`run_keygen_loop_kyber_at`) -/

/-- Second half of one `Call::Keygen` loop iteration (`cliRunAtom + 0x1cd8`, `C14`):
branches back to `+0x1c70` with `k + 1` when `k + 1 < n`, or exits to `+0x233c` when `k + 1 = n`. -/
theorem run_keygen_loop_kyber_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (mid : KeygenMidLoopInv pl γ) (rb0 rb : MachineRegs) (remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hsp_al : mid.base.spF.toNat % 16 = 0) (hsp_bnd : mid.base.spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hregs : mid.regsOk rb) (hsimd : RunSimdSaved rb0 rb) :
    let inv := mid.base
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_MID_LOOP_OFF)
      (pl.atomAddr cliRunAtom.id +
        if inv.k + 1 < inv.n then CLI_RUN_KEYGEN_LOOP_HDR_OFF else CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow inv.spF remCap ∗ mid.sepProp)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = inv.spF ∧ rb1.x29 = inv.fp ∧ rb1.x19 = inv.storesPtr ∧
          rb1.x23 = inv.x23Val ∧ rb1.x28 = inv.x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow inv.spF remCap ∗
        (if hlt : inv.k + 1 < inv.n then
          let invNext : KeygenLoopInv pl γ := { inv with k := inv.k + 1, hk_lt := hlt }
          ⌜invNext.regsOk rb1⌝ ∗ invNext.sepProp
        else
          KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
          StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
            (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
          ptsTo inv.nextPtr inv.dqTape
            (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
          CoinsState pl inv.dqTape
            (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
            (inv.tape.drop (keygenCoinsOff inv.n)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
            (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400))) := by
  have _ := hplK; have _ := hctxK; dsimp only; unfold ReachesAt
  set inv := mid.base; rcases hregs with ⟨hsp, hfp, hx19, hx23, hx28, hx22, hx21⟩
  set off := keygenCoinsOff inv.k; set bOff := off + 32; set seed := stride4Bytes64 inv.tape bOff
  set idKp := keygenCurveKeyPair inv.tape 0; set opkId := BitVec.ofNat 32 (inv.k + 1); set opkKp := keygenCurveKeyPair inv.tape off
  set stMid := keygenStepOpkStores inv.tape inv.k (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k)
  set w21Init := BitVec.ofNat 32 (if inv.k + 1 < inv.n then inv.k + 2 else inv.k + 1)
  have hk_lt := inv.hk_lt; have hn_le := inv.hn_le; have hk_100 : inv.k < 100 := by omega
  have hbOff_le : bOff + 256 ≤ 2 ^ 64 := by dsimp only [bOff, off, keygenCoinsOff]; omega
  have hst_lens : stMid.kyberOneTime.length ≤ 99 ∧ stMid.pubDir.length ≤ 203 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens inv.meName inv.meDev inv.tape inv.k
    dsimp only [stMid, keygenStepOpkStores]; exact ⟨by omega, Nat.le_trans (dirUpsert_length_le _ _ _) (by omega)⟩
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  have hbox_phys_le : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ 470000 := by decide
  have hbox_slots_le : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ 355000 := by decide
  have hphys_mid := mid.hphys_mid; have hslots_mid := mid.hslots_mid
  have hxeddsa_atom := fun sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs => by
    have h := deps.crypto.xeddsa_sign_ok sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs
    rw [deps.crypto.sym_xeddsa_sign] at h; exact h
  change Reaches onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) _ _
  refine Reaches.mono_pre (by
    dsimp only [KeygenMidLoopInv.sepProp, KeygenPreludeLiveFrame]
    rw [split_uninit_38 inv.spF, ptsToUninit_add (addr := inv.spF + 0x1750#64) (m := 64) (n := 3104) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_draw_seed_at hpl hctx rb0 rb inv.spF inv.nextPtr inv.dqTape inv.tape inv.k bOff remCap w21Init hk_100 hbOff_le hsp_al hsp_bnd (by omega) hsp hx22 hx21 hsimd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_x0, h1_simd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_kyber_box_at deps hpl hctx hrt hntt rb0 rb1 inv.spF seed inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor mid.remPhysMid mid.remSlotsMid remCap hsp_al hsp_bnd hstack (by omega) (by omega) h1_sp h1_x0 h1_simd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  have hbOff256 : bOff + 256 = off + 288 := rfl
  refine reaches_bind_framed (by rw [hbOff256]; sep_frame; exact Entails.rfl)
    (run_keygen_sign_save_drop_at deps hxeddsa_atom hpl hctx rb0 rb2 inv.spF inv.fp inv.storesPtr inv.nextPtr inv.dqTape idKp
      (kyber1024KeyPair seed.toList).1 (kyber1024KeyPair seed.toList).2 opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId inv.tape stMid
      inv.k inv.n inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (mid.remPhysMid - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
      (mid.remSlotsMid - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)
      (inv.remPhys0 - (inv.k + 1) * ITER_POOL_PHYS) (inv.remSlots0 - (inv.k + 1) * ITER_POOL_SLOTS6400)
      remCap hk_lt hn_le hkp_lens.1 hkp_lens.2 hst_lens.1 hst_lens.2 hsp_al hsp_bnd hstack
      (by dsimp only [inv] at *; omega) (by dsimp only [inv] at *; omega)
      h2_sp (by rw [h2_fp, h1_fp, hfp]) (by rw [h2_x19, h1_x19, hx19]) (by rw [h2_x20, h1_x20]) (by rw [h2_x21, h1_x21]) h2_simd) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨h3_sp, h3_fp, h3_x19, h3_x23, h3_x28, h3_simd, h3_loop⟩
  have h3_x23' : rb3.x23 = inv.x23Val := by rw [h3_x23, h2_x23, h1_x23, hx23]
  have h3_x28' : rb3.x28 = inv.x28Val := by rw [h3_x28, h2_x28, h1_x28, hx28]
  have hst_eq : ({ stMid with
        kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat)
          (SignedPreKeyRecordStructure.encode
            { id := BitVec.ofNat 32 (inv.k + 2), publicKey := 0x08#8 :: (kyber1024KeyPair seed.toList).1,
              privateKey := 0x08#8 :: (kyber1024KeyPair seed.toList).2,
              signature := (realXeddsaSignVec idKp.privateKey.bytes (0x08#8 :: (kyber1024KeyPair seed.toList).1) (tapeSliceVec inv.tape (off + 288) 64)).toList,
              timestamp := 0#64 })
        pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat))
          (le32 (BitVec.ofNat 32 (inv.k + 2)) ++ (0x08#8 :: (kyber1024KeyPair seed.toList).1) ++
            (realXeddsaSignVec idKp.privateKey.bytes (0x08#8 :: (kyber1024KeyPair seed.toList).1) (tapeSliceVec inv.tape (off + 288) 64)).toList) } :
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState) = keygenStoresPrefix inv.meName inv.meDev inv.tape (inv.k + 1) := by
    dsimp only [keygenStoresPrefix, keygenStepKyberStores, keygenKyberRecord, stMid, idKp, off, seed, bOff]
    rw [keygenKyberPair_eq inv.tape (keygenCoinsOff inv.k + 32)]
  refine Reaches.mono_pre ?_ (AtomSep.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb3))
  refine pure_sepConj_intro_left ⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_simd⟩ ?_
  have hn_ne0 : inv.n ≠ 0 := by omega
  by_cases hlt : inv.k + 1 < inv.n
  · simp only [hlt, ↓reduceDIte]; have ⟨h3_x8, h3_x22⟩ := h3_loop hlt
    refine Entails.trans (pure_sepConj_intro_left (⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_x8, h3_x22⟩ : ({ inv with k := inv.k + 1, hk_lt := hlt } : KeygenLoopInv pl γ).regsOk rb3) Entails.rfl) ?_
    dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, KeygenPreludeLiveFrame]
    simp only [hn_ne0, ↓reduceIte]; rw [split_uninit_38 inv.spF, ← hst_eq]; sep_cancel
  · simp only [hlt, ↓reduceDIte]; have hkn : inv.k + 1 = inv.n := by omega
    dsimp only [KeygenEpilogueFrame, KeygenPreludeLiveFrame, keygenStoresFinal]
    simp only [hn_ne0, ↓reduceIte]; rw [split_uninit_38 inv.spF, ← hkn, ← hst_eq]; sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
