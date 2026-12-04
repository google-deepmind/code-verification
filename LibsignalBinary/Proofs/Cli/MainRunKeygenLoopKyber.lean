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

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails GName MachineRegs CalleeSavedPreserved
  AbiSpec AbiCallOk Reaches ReachesAt
  CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_frame_r
)
open Carbon.ObjLink (CodeAtom LinkPlacement)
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
  PrivateKeyAt IdentityKeyPairAt KemKeyPairOwn PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes SignedPreKeyRecordStructureOwn DirOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert dirUpsert_length_le oneTimeKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueKemKeyPairAtom cliDropGluePreKeyRecordAtom cliDropGlueKyberPreKeyRecordAtom
  pure_eq_true reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 reaches_forget_pair16 reaches_forget_vec_data
  reaches_forget_u32_pad4 ofNat64_eq_zero_iff CsAboveX19
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueKemKeyPairSpec dropGlueKemKeyPairSpec_frameX16 dropGlueKemKeyPairSpec_frameX30
  dropGluePreKeyRecordSpec dropGluePreKeyRecordSpec_frameX16 dropGluePreKeyRecordSpec_frameX30
  dropGlueKyberPreKeyRecordSpec dropGlueKyberPreKeyRecordSpec_frameX16 dropGlueKyberPreKeyRecordSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_storesDrop cliRunAtom
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (aligned_off_props)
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
  cliKemPubSerializeAtom dirPutStringPoolPhys dirPutStringPoolSlots6400
  pathPoolPhys pathPoolSlots6400 DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  KeygenPoolContracts
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_MID_LOOP_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  keygenCoinsOff tapeSliceVec keygenCurveKeyPair keygenKyberPair keygenKyberRecord
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix keygenStoresFinal
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  kpkSaveOtPoolPhys kpkSaveOtPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX16 cliKyberPreKeyFilesSaveOneTimeDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  KeygenRunDeps KeygenEpilogueFrame KeygenLoopScratch KeygenPreludeLiveFrame
  KeygenLoopInv KeygenMidLoopInv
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

/-! ## 1. Pure Coins, Word-Pair, `.rodata`, & `DeserHeap0` Helpers -/

@[local simp] private theorem readSlice8_leBytes32_pair (x y : BitVec 32) :
    Carbon.Pure.readSlice (leBytes32 x ++ leBytes32 y) 0 8 = leBytes32 x ++ leBytes32 y := by
  unfold Carbon.Pure.readSlice leBytes32; rfl

@[local simp] private theorem word32_leBytes32_pair_0 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0 = x := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 0) = leBytes32 x := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

@[local simp] private theorem word32_leBytes32_pair_4 (x y : BitVec 32) :
    word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4 = y := by
  have h : leBytes32 (word32OfBytesLE (leBytes32 x ++ leBytes32 y) 4) = leBytes32 y := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), List.drop_append_of_le_length (by simp)]
    change (List.drop 0 (leBytes32 y)).take 4 = leBytes32 y
    rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) h

private theorem ptsToU32_pair_eq (addr : BitVec 64) (v0 v1 : BitVec 32) :
    (ptsToU32 addr .full v0 ∗ ptsToU32 (addr + 4#64) .full v1) =
      ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 v0) (bs2 := leBytes32 v1) (by simp)).symm

private theorem drawWord_truncate8 (tape : List (BitVec 8)) (off : Nat) :
    (coinsDrawU32 (tape.drop off)).1.truncate 8 = tape.getD off 0#8 := by
  unfold coinsDrawU32 coinsDraw word32OfBytesLE
  dsimp only
  set ts := tape.drop off with hts_def
  have hget0 : (ts.take (min ts.length 4) ++ List.replicate (4 - min ts.length 4) 0#8).getD 0 0#8 =
      tape.getD off 0#8 := by
    cases hts : ts with
    | nil =>
      have hle : tape.length ≤ off := List.drop_eq_nil_iff.mp (hts_def ▸ hts)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    | cons b rest =>
      have hmin : min (b :: rest).length 4 = min rest.length 3 + 1 := by simp; omega
      have hget : tape.getD off 0#8 = b := by
        have h1 : (tape.drop off).getD 0 0#8 = tape.getD off 0#8 := by
          simp [List.getD_eq_getElem?_getD]
        rw [← h1, ← hts_def, hts]; rfl
      rw [hmin, hget]; rfl
  rw [hget0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]
  simp [hi]

private theorem tape_take_min_append (tape : List (BitVec 8)) (m step : Nat) :
    tape.take (Nat.min m tape.length) ++
      (tape.drop m).take (Nat.min (tape.drop m).length step) =
      tape.take (Nat.min (m + step) tape.length) := by
  have h1 : tape.take (Nat.min m tape.length) = tape.take m := by
    rw [List.take_eq_take_iff]; simp
  have h2 : (tape.drop m).take (Nat.min (tape.drop m).length step) = (tape.drop m).take step := by
    rw [List.take_eq_take_iff]; simp [Nat.min_comm]
  have h3 : tape.take (Nat.min (m + step) tape.length) = tape.take (m + step) := by
    rw [List.take_eq_take_iff]; simp
  rw [h1, h2, h3]
  have hsplit : tape.take (m + step) = (tape.take (m + step)).take m ++ (tape.take (m + step)).drop m :=
    (List.take_append_drop m (tape.take (m + step))).symm
  rw [hsplit, List.take_take, Nat.min_eq_left (by omega), List.drop_take,
    show m + step - m = step by omega]

private theorem coins_advance_merge (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step : Nat) (hstep : m + step ≤ 2 ^ 64) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
     ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
       ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
     CoinsState pl dqTape
       ((nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
         BitVec.ofNat 64 (Nat.min (tape.drop m).length step))
       ((tape.drop m).drop (Nat.min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) ∗
     CoinsState pl dqTape
       (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length))
       (tape.drop (m + step))) := by
  have hlen1 : (tape.take (Nat.min m tape.length)).length = Nat.min m tape.length := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
  have hlen2 : ((tape.drop m).take (Nat.min (tape.drop m).length step)).length =
      Nat.min (tape.drop m).length step := by
    rw [List.length_take, Nat.min_eq_left (Nat.min_le_left _ _)]
  have hsum : Nat.min m tape.length + Nat.min (tape.drop m).length step =
      Nat.min (m + step) tape.length := by
    rw [List.length_drop]; simp only [Nat.min_def]; split <;> split <;> split <;> omega
  have hdrop : (tape.drop m).drop (Nat.min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]
    simp only [Nat.min_def]
    split
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
    · rfl
  have hptr : (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) +
      BitVec.ofNat 64 (Nat.min (tape.drop m).length step) =
      nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hsum]
  have hpts : (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step))) =
      ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) := by
    have hsum_le : (tape.take (Nat.min m tape.length)).length +
        ((tape.drop m).take (Nat.min (tape.drop m).length step)).length ≤ 2 ^ 64 := by
      rw [hlen1, hlen2, hsum]; exact Nat.le_trans (Nat.min_le_left _ _) hstep
    have h := ptsTo_append (addr := nextPtr) (dq := dqTape)
      (bs1 := tape.take (Nat.min m tape.length))
      (bs2 := (tape.drop m).take (Nat.min (tape.drop m).length step)) hsum_le
    rw [hlen1, tape_take_min_append] at h; exact h.symm
  rw [← sepConj_assoc, hpts, hptr, hdrop]

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_hrm h) (by unfold CliHrmLoadedCtx; sep_cancel)

private theorem hrm_ro_48 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro48_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_48Atom.bytes = oneTimeKyberDirBytes := by
  decide

private theorem reaches_extract_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx] {atom : Carbon.ObjLink.ObjDataAtom} {pl : LinkPlacement}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hperm : P ⊢ ctx ∗ R) {post : BitVec 64 → SepProp}
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ ctx ∗ R) post) :
    Reaches onExit pc P post := by
  have h1 := extract_ro_pts_bnd hro hnorel hlen
  refine Reaches.mono_pre (Entails.trans hperm ?_) (Reaches.pure_left hk)
  refine Entails.trans (sepConj_mono_left R (by sep_cancel : ctx ⊢ ctx ∗ ctx)) ?_
  refine Entails.trans (sepConj_mono_left R (sepConj_mono_left ctx h1)) ?_
  rw [sepConj_assoc, sepConj_assoc]
  exact Entails.rfl

private theorem reaches_deserHeap0_mono {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (γ : GName) (pl : LinkPlacement) {gid0 ma0 m0 paF saF rp rp' rs rs' : Nat}
    (hp : rp' ≤ rp) (hs : rs' ≤ rs)
    (hperm : P ⊢ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs ∗ R)
    (hk : Reaches onExit pc (DeserHeap0 γ pl gid0 ma0 m0 paF saF rp' rs' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left R (deserHeap0_mono γ pl hp hs))) hk

/-! ## 2. `DeserHeap0` `drop_glue` Contracts (`kem::KeyPair`, `PreKeyRecord`, `KyberPreKeyRecord`) -/

local macro "prove_cs_kyber" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
   repeat cases ‹Carbon.CalleeSavedPreserved _ _›
   try dsimp only at *
   refine { x19_eq := ?_, x20_eq := ?_, x21_eq := ?_, x22_eq := ?_, x23_eq := ?_,
            x24_eq := ?_, x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            x29_eq := ?_, sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_,
            d11_eq := ?_, d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | simp))

local macro "unpack_cs_kyber" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

private theorem reaches_finish_tail_dealloc_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req gid0 ma0 m0 paF saF rp rs stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 1680 ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗
        (R ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hdealloc := pool.rust_dealloc_ok ptr req gid0 ma0 m0 paF saF rp rs
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, rustDeallocDeserSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

set_option hygiene false in
local macro "drop_vec_cbz_deser" atom:ident callOff:num nextOff:num vecPtr:term : tactic => `(tactic| {
  try sym_steps
  sym_branch hcbz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    subst hc0; simp only [↓reduceIte]
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs_kyber
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    have hven := hpl.no_veneers (Carbon.ObjLink.CodeAtom.id $atom) $callOff
    sym_steps; sym_call (pool.rust_dealloc_ok bufPtr cap gid0 ma0 m0 paF saF rp rs)
    try sym_steps to $nextOff
    refine reaches_forget_vecHdr24 $vecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_cs_kyber })

set_option hygiene false in
local macro "seq_vec_cbz_deser" "(" atom:ident "," callOff:num "," off2:num "," spE:term "," vecPtr:term "," bs:term "," inv:term ")" : tactic => `(tactic|
  refine reaches_bind_framed (nextPc := pl.atomAddr (Carbon.ObjLink.CodeAtom.id $atom) + BitVec.ofNat 64 $off2)
    (A := ctx ∗ regsOwn _ ∗ StackBelow $spE 1680 ∗ RustVecU8Own (MallocngBlock γ) $vecPtr .full $bs ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)
    (Q := ∃ₛ r : MachineRegs, ⌜$inv r⌝ ∗ regsOwn r ∗ StackBelow $spE 1680 ∗ ptsToUninit $vecPtr 24 ∗
      DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)
    (by sep_frame; exact Entails.rfl)
    (by unfold ReachesAt; sym_open_inv [RustVecU8Own]; drop_vec_cbz_deser $atom $callOff $off2 $vecPtr)
    ?_)

private theorem drop_glue_kem_key_pair_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairSpec (DeserHeap0 γ pl gid0 ma0 m0 paF saF) (MallocngBlock γ)
        selfPtr ek dk rp rs 1680) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKemKeyPairAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven20 := hpl.no_veneers cliDropGlueKemKeyPairAtom.id 0x20
  have hven3c := hpl.no_veneers cliDropGlueKemKeyPairAtom.id 0x3c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKemKeyPairSpec]
  sym_open_inv [KemKeyPairOwn, RustBoxSliceOwn]
  subst ‹rb0.x0 = selfPtr›
  have hek0 : ek.length ≠ 0 := by omega
  have hdk0 : dk.length ≠ 0 := by omega
  simp only [hek0, hdk0, ↓reduceIte]
  refine reaches_forget_ptsTo bufPtr 1568 (by sep_frame; exact Entails.rfl) ‹ek.length = 1568› ?_
  refine reaches_forget_ptsTo bufPtr_1 3168 (by sep_frame; exact Entails.rfl) ‹dk.length = 3168› ?_
  rw [‹ek.length = 1568›, ‹dk.length = 3168›,
    show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]
  sym_stack_alloc 32; sym_steps
  sym_call (pool.rust_dealloc_ok bufPtr 1568 gid0 ma0 m0 paF saF rp rs)
  sym_steps to 0x3c; sym_stack_free
  refine reaches_forget_pair16 rb0.x0 _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair16 (rb0.x0 + 16#64) _ _
    (by rw [show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbTail
  exact reaches_finish_tail_dealloc_deser pool rb0 rbTail bufPtr_1 3168 gid0 ma0 m0 paF saF rp rs
    (32 + 1680) hsp0 (by omega) rfl (by prove_cs_kyber) ⟨‹bufPtr_1 ≠ 0#64›, rfl⟩ (by sep_frame)

private theorem drop_glue_pre_key_record_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (selfPtr : BitVec 64) (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGluePreKeyRecordAtom.id) ctx
      (dropGluePreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paF saF) (MallocngBlock γ)
        selfPtr pubBytes privBytes preKeyId rp rs 1680) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGluePreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven3c := hpl.no_veneers cliDropGluePreKeyRecordAtom.id 0x3c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGluePreKeyRecordSpec]
  sym_open_inv [PreKeyRecordOwn]; subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 32; sym_steps to 0x0c
  seq_vec_cbz_deser (cliDropGluePreKeyRecordAtom, 0x20, 0x24, rb0.sp - 32#64, rb0.x0, pubBytes,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  sym_open_inv [RustVecU8Own]
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1, show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega,
    show rb0.x0 + 52#64 = (rb0.x0 + 48#64) + 4#64 by bv_omega]
  refine reaches_forget_u32_pad4 (rb0.x0 + 48#64) preKeyId ‹pad.length = 4› (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x28; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
      (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs_kyber hcs1; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap privBytes (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x3c; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
      (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_deser pool rb0 rbTail bufPtr cap gid0 ma0 m0 paF saF rp rs
      (32 + 1680) hsp0 (by omega) rfl (by prove_cs_kyber) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

private theorem drop_glue_kyber_pre_key_record_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliStoresDropPlacement pl) (hctx : ctx ⊢ CliStoresDropLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordSpec (DeserHeap0 γ pl gid0 ma0 m0 paF saF) (MallocngBlock γ)
        selfPtr rec rp rs 1680) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKyberPreKeyRecordAtom pl :=
    Entails.trans hctx (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven50 := hpl.no_veneers cliDropGlueKyberPreKeyRecordAtom.id 0x50
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKyberPreKeyRecordSpec]
  sym_open_inv [LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn]; subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 32; sym_steps to 0x0c
  seq_vec_cbz_deser (cliDropGlueKyberPreKeyRecordAtom, 0x20, 0x24, rb0.sp - 32#64, rb0.x0, rec.publicKey,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; subst hsp1 hx19_1; rfl
  rw [hr1]
  seq_vec_cbz_deser (cliDropGlueKyberPreKeyRecordAtom, 0x34, 0x38, rb0.sp - 32#64, rb0.x0 + 24#64, rec.privateKey,
    fun r => r.sp = rb0.sp - 32#64 ∧ r.x19 = rb0.x0 ∧ CsAboveX19 rb0 r)
  sym_open_inv as ⟨rb2, hsp2, hx19_2, hcs2⟩
  sym_open_inv [RustVecU8Own]
  have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb2; subst hsp2 hx19_2; rfl
  rw [hr2, show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega,
    show rb0.x0 + 84#64 = (rb0.x0 + 80#64) + 4#64 by bv_omega]
  refine reaches_forget_ptsTo (rb0.x0 + 72#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_u32_pad4 (rb0.x0 + 80#64) rec.id ‹pad4.length = 4› (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x3c; sym_branch hcap0
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
    sym_steps; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _
      (by rw [show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    unpack_cs_kyber hcs2; sym_ret
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
    simp only [hc_ne, ↓reduceIte]
    refine reaches_forget_vec_data bufPtr cap rec.signature (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x50; sym_stack_free
    refine reaches_forget_vecHdr24 (rb0.x0 + 48#64) _ _ _
      (by rw [show (rb0.x0 + 48#64) + 8#64 = rb0.x0 + 56#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 48 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_step; sym_bind_regs rbTail
    exact reaches_finish_tail_dealloc_deser pool rb0 rbTail bufPtr cap gid0 ma0 m0 paF saF rp rs
      (32 + 1680) hsp0 (by omega) rfl (by prove_cs_kyber) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

/-! ## 3. Carved `cliRunAtom` Sub-Atom Windows (`+0x1cd8..+0x233c`) -/

private def cliRunSub1cd8Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1cd8 }, align := 4,
  bytes := [
    0xd4#8, 0x06#8, 0x00#8, 0x31#8, 0xf5#8, 0x3f#8, 0x00#8, 0xb9#8, 0x22#8, 0x86#8, 0x00#8, 0x54#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x7b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x73#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x67#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x5b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x53#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x3b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x33#8, 0x01#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x2b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x23#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x1f#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x13#8, 0x01#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x14, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x20, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x38, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x44, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x50, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x68, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x80, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x8c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xc8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1da8Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1da8 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x01#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xfb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xf3#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xeb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xe7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xe3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xdf#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xdb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xd7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xd3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xcf#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xcb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xc7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xc3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbf#8, 0x00#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1e68Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1e68 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xbb#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xb7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xb3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xaf#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xab#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0xa7#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xa3#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9f#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x9b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x97#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x93#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8f#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x8b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x87#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x83#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7f#8, 0x00#8, 0xb9#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1f28Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1f28 }, align := 4,
  bytes := [
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x7b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x77#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x73#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6f#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x6b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x67#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x63#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x5f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x4f#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x4b#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x47#8, 0x00#8, 0xb9#8,
    0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x00#8, 0xb9#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0x2a#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x10, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x1c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x4c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x88, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xac, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 }
  ] }

private def cliRunSub1fe4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1fe4 }, align := 4,
  bytes := [
    0xe8#8, 0x07#8, 0x40#8, 0x91#8, 0xe9#8, 0x8b#8, 0x41#8, 0xb9#8, 0x08#8, 0x41#8, 0x1d#8, 0x91#8, 0x09#8, 0x01#8, 0x00#8, 0x39#8,
    0xe9#8, 0x83#8, 0x41#8, 0xb9#8, 0x00#8, 0xfd#8, 0x00#8, 0x39#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x09#8, 0x05#8, 0x00#8, 0x39#8,
    0xe9#8, 0x7b#8, 0x41#8, 0xb9#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x18#8, 0xd5#8, 0x00#8, 0x39#8, 0x09#8, 0x09#8, 0x00#8, 0x39#8,
    0xe9#8, 0x73#8, 0x41#8, 0xb9#8, 0x19#8, 0xf5#8, 0x00#8, 0x39#8, 0x09#8, 0x0d#8, 0x00#8, 0x39#8, 0xe9#8, 0x6b#8, 0x41#8, 0xb9#8,
    0x16#8, 0xf9#8, 0x00#8, 0x39#8, 0x09#8, 0x11#8, 0x00#8, 0x39#8, 0xe9#8, 0x67#8, 0x41#8, 0xb9#8, 0x09#8, 0x15#8, 0x00#8, 0x39#8,
    0xe9#8, 0x5b#8, 0x41#8, 0xb9#8, 0x09#8, 0x19#8, 0x00#8, 0x39#8, 0xe9#8, 0x53#8, 0x41#8, 0xb9#8, 0x09#8, 0x1d#8, 0x00#8, 0x39#8,
    0xe9#8, 0x4b#8, 0x41#8, 0xb9#8, 0x09#8, 0x21#8, 0x00#8, 0x39#8, 0xe9#8, 0x43#8, 0x41#8, 0xb9#8, 0x09#8, 0x25#8, 0x00#8, 0x39#8,
    0xe9#8, 0x3b#8, 0x41#8, 0xb9#8, 0x09#8, 0x29#8, 0x00#8, 0x39#8, 0xe9#8, 0x33#8, 0x41#8, 0xb9#8, 0x09#8, 0x2d#8, 0x00#8, 0x39#8,
    0xe9#8, 0x2b#8, 0x41#8, 0xb9#8, 0x09#8, 0x31#8, 0x00#8, 0x39#8, 0xe9#8, 0x23#8, 0x41#8, 0xb9#8, 0x09#8, 0x35#8, 0x00#8, 0x39#8,
    0xe9#8, 0x1f#8, 0x41#8, 0xb9#8, 0x09#8, 0x39#8, 0x00#8, 0x39#8, 0xe9#8, 0x13#8, 0x41#8, 0xb9#8, 0x09#8, 0x3d#8, 0x00#8, 0x39#8,
    0xe9#8, 0x0b#8, 0x41#8, 0xb9#8, 0x09#8, 0x41#8, 0x00#8, 0x39#8, 0xe9#8, 0x03#8, 0x41#8, 0xb9#8, 0x09#8, 0x45#8, 0x00#8, 0x39#8,
    0xe9#8, 0xfb#8, 0x40#8, 0xb9#8, 0x09#8, 0x49#8, 0x00#8, 0x39#8, 0xe9#8, 0xf3#8, 0x40#8, 0xb9#8, 0x09#8, 0x4d#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub20a4Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x20a4 }, align := 4,
  bytes := [
    0xe9#8, 0xab#8, 0x5c#8, 0x29#8, 0x0a#8, 0x51#8, 0x00#8, 0x39#8, 0x09#8, 0x55#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5b#8, 0x29#8,
    0x0a#8, 0x59#8, 0x00#8, 0x39#8, 0x09#8, 0x5d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x5a#8, 0x29#8, 0x0a#8, 0x61#8, 0x00#8, 0x39#8,
    0x09#8, 0x65#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x59#8, 0x29#8, 0x0a#8, 0x69#8, 0x00#8, 0x39#8, 0x09#8, 0x6d#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x58#8, 0x29#8, 0x0a#8, 0x71#8, 0x00#8, 0x39#8, 0x09#8, 0x75#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x57#8, 0x29#8,
    0x0a#8, 0x79#8, 0x00#8, 0x39#8, 0x09#8, 0x7d#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub20ecAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x20ec }, align := 4,
  bytes := [
    0xe9#8, 0xab#8, 0x56#8, 0x29#8, 0x0a#8, 0x81#8, 0x00#8, 0x39#8, 0x09#8, 0x85#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x55#8, 0x29#8,
    0x0a#8, 0x89#8, 0x00#8, 0x39#8, 0x09#8, 0x8d#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x54#8, 0x29#8, 0x0a#8, 0x91#8, 0x00#8, 0x39#8,
    0x09#8, 0x95#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x53#8, 0x29#8, 0x0a#8, 0x99#8, 0x00#8, 0x39#8, 0x09#8, 0x9d#8, 0x00#8, 0x39#8,
    0xe9#8, 0xab#8, 0x52#8, 0x29#8, 0x0a#8, 0xa1#8, 0x00#8, 0x39#8, 0x09#8, 0xa5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x51#8, 0x29#8,
    0x0a#8, 0xa9#8, 0x00#8, 0x39#8, 0x09#8, 0xad#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x50#8, 0x29#8, 0x0a#8, 0xb1#8, 0x00#8, 0x39#8,
    0x09#8, 0xb5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4f#8, 0x29#8, 0x0a#8, 0xb9#8, 0x00#8, 0x39#8, 0x09#8, 0xbd#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub214cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x214c }, align := 4,
  bytes := [
    0xe9#8, 0xab#8, 0x4e#8, 0x29#8, 0x0a#8, 0xc1#8, 0x00#8, 0x39#8, 0x09#8, 0xc5#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4d#8, 0x29#8,
    0x0a#8, 0xc9#8, 0x00#8, 0x39#8, 0x09#8, 0xcd#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4c#8, 0x29#8, 0x0a#8, 0xd1#8, 0x00#8, 0x39#8,
    0x09#8, 0xd9#8, 0x00#8, 0x39#8, 0xe9#8, 0xab#8, 0x4b#8, 0x29#8, 0x0a#8, 0xdd#8, 0x00#8, 0x39#8, 0x09#8, 0xe1#8, 0x00#8, 0x39#8,
    0xe9#8, 0x2b#8, 0x49#8, 0x29#8, 0x0a#8, 0xe5#8, 0x00#8, 0x39#8, 0x09#8, 0xe9#8, 0x00#8, 0x39#8, 0xe9#8, 0x2b#8, 0x48#8, 0x29#8,
    0x0a#8, 0xed#8, 0x00#8, 0x39#8, 0x09#8, 0xf1#8, 0x00#8, 0x39#8
  ],
  relocs := [] }

private def cliRunSub2194Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x2194 }, align := 4,
  bytes := [
    0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8,
    0x02#8, 0x8c#8, 0x81#8, 0x52#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8,
    0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0x01#8, 0x81#8, 0x31#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xc4#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x5d#8, 0x00#8, 0xb4#8, 0xe1#8, 0x0b#8, 0x40#8, 0x91#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x21#8, 0xc0#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x8c#8, 0x81#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x5c#8, 0x00#8, 0xb4#8,
    0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0x02#8, 0x8c#8, 0x81#8, 0x52#8, 0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0x21#8, 0x40#8, 0x1d#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0xc4#8, 0x80#8, 0x52#8,
    0xe8#8, 0xe3#8, 0x01#8, 0xf9#8, 0x08#8, 0x8c#8, 0x81#8, 0x52#8, 0xf6#8, 0xdf#8, 0x01#8, 0xf9#8, 0xf9#8, 0xe7#8, 0x01#8, 0xf9#8,
    0xe8#8, 0xeb#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" false, addend := 0 },
    { offset := 0x18, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x30, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x68, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x80, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .atom cliKemPubSerializeAtom.id 0, addend := 0 }
  ] }

private def cliRunSub223cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x223c }, align := 4,
  bytes := [
    0xf9#8, 0x03#8, 0x00#8, 0xaa#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xe8#8, 0x83#8, 0x08#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8,
    0x01#8, 0x81#8, 0x00#8, 0x91#8, 0xa4#8, 0x47#8, 0x00#8, 0xd1#8, 0xe2#8, 0x03#8, 0x19#8, 0xaa#8, 0xe3#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd3#8, 0x44#8, 0xb9#8, 0x08#8, 0x54#8, 0x00#8, 0x37#8, 0xe8#8, 0x6f#8, 0x42#8, 0xf9#8,
    0xf8#8, 0x73#8, 0x42#8, 0xf9#8, 0xe8#8, 0xc7#8, 0x00#8, 0xf9#8, 0xb6#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x19#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0xc7#8, 0x40#8, 0xf9#8,
    0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe2#8, 0xe3#8, 0x0e#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0x2a#8, 0xe4#8, 0x03#8, 0x18#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0x61#8, 0xe2#8, 0x01#8, 0x91#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8,
    0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0xe2#8, 0x03#8, 0x14#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x51#8, 0xf9#8,
    0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x41#8, 0x4f#8, 0x00#8, 0x54#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0x61#8, 0x62#8, 0x04#8, 0x91#8,
    0xe4#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8,
    0xe3#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xdb#8, 0x51#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8,
    0xe1#8, 0x4d#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb8#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0xc7#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xe3#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0xcb#8, 0x41#8, 0xb9#8, 0xf3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xbf#8, 0x02#8, 0x08#8, 0x6b#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8,
    0xf5#8, 0x3f#8, 0x40#8, 0xb9#8, 0xbf#8, 0x02#8, 0x08#8, 0x6b#8, 0xf6#8, 0x03#8, 0x15#8, 0x2a#8, 0xc9#8, 0xc9#8, 0xff#8, 0x54#8
  ],
  relocs := [
    { offset := 0x20, kind := .call26, target := .atom xeddsaSignMultipartCoinsAtom.id 0, addend := 0 },
    { offset := 0x48, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x60, kind := .call26, target := .atom cliKyberPreKeyNewAtom.id 0, addend := 0 },
    { offset := 0x78, kind := .call26, target := .atom cliKyberPreKeyFilesSaveOneTimeAtom.id 0, addend := 0 },
    { offset := 0x98, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 },
    { offset := 0x9c, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .atom cliPublicFilesKyberPreKeyAtom.id 0, addend := 0 },
    { offset := 0xb8, kind := .call26, target := .atom cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0 },
    { offset := 0xcc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0xd4, kind := .call26, target := .atom cliDropGlueKemKeyPairAtom.id 0, addend := 0 },
    { offset := 0xdc, kind := .call26, target := .atom cliDropGluePreKeyRecordAtom.id 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub1cd8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1cd8Atom 0x1cd8 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1da8Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1da8Atom 0x1da8 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1e68Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1e68Atom 0x1e68 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1f28Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1f28Atom 0x1f28 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub1fe4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub1fe4Atom 0x1fe4 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub20a4Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub20a4Atom 0x20a4 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub20ecAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub20ecAtom 0x20ec = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub214cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub214cAtom 0x214c = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub2194Atom_ok : checkSubCodeAtom cliRunAtom cliRunSub2194Atom 0x2194 = true := by decide
set_option maxRecDepth 100000 in
private theorem cliRunSub223cAtom_ok : checkSubCodeAtom cliRunAtom cliRunSub223cAtom 0x223c = true := by decide

/-! ## 4. Pure Length, Protobuf Encoding, `kyber1024KeyPair`, & Budget Lemmas -/

private theorem toByteVec_toList_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  apply List.ext_getElem
  · rw [List.Vector.toList_length, h]
  · intro i hi₁ hi₂
    simp only [toByteVec, List.Vector.toList, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

private theorem kyber1024KeyPair_lengths (seed : List (BitVec 8)) :
    (kyber1024KeyPair seed).1.length = 1568 ∧ (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]
  exact ⟨List.Vector.toList_length _, List.Vector.toList_length _⟩

private theorem keygenKyberPair_eq (tape : List (BitVec 8)) (off : Nat) :
    keygenKyberPair tape off = kyber1024KeyPair (stride4Bytes64 tape off).toList := by
  dsimp only [keygenKyberPair]
  have ⟨h1, h2⟩ := kyber1024KeyPair_lengths (stride4Bytes64 tape off).toList
  generalize kyber1024KeyPair (stride4Bytes64 tape off).toList = kp at h1 h2 ⊢
  rcases kp with ⟨ek, dk⟩
  dsimp only at h1 h2 ⊢
  rw [toByteVec_toList_of_length h1, toByteVec_toList_of_length h2]

private theorem reaches_open_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hperm : P ⊢ ResultNeg2AnyErrOwn block 0 (fun _ _ _ => emp) ptr .full (some ()) ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = 40 →
      Reaches onExit pc (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ResultNeg2AnyErrOwn]
  rw [Carbon.sepExists_sepConj_left]
  apply Reaches.exists_left; intro pad
  rw [sepConj_assoc]
  apply Reaches.pure_left; rintro ⟨_, _, hpad⟩
  exact Reaches.mono_pre (by sep_cancel) (hk pad hpad)

private theorem reaches_forget_resUnit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hpad : pad.length = 40)
    (hperm : P ⊢ (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 48 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ptsToU64]
  refine reaches_forget_ptsTo ptr 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (ptr + 8#64) 40 (by sep_frame; exact Entails.rfl) hpad ?_
  exact reaches_merge_uninit ptr 8 40 (by decide) (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) hk)

private theorem dirPutStringPoolPhys_le (len : Nat) :
    dirPutStringPoolPhys len ≤ 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
  unfold dirPutStringPoolPhys LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocPhys 192 = 24960 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocPhys (48 * Nat.max (2 * len) 4) = 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
    unfold poolAllocPhys
    rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
  dsimp only
  rw [h192, hg]
  exact Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩

private theorem dirPutStringPoolSlots6400_eq (len : Nat) :
    dirPutStringPoolSlots6400 len = 25600 := by
  unfold dirPutStringPoolSlots6400 LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocSlots6400 192 = 25600 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocSlots6400 (48 * Nat.max (2 * len) 4) = 25600 := by
    unfold poolAllocSlots6400
    rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
        ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]
  dsimp only
  rw [h192, hg]; rfl

private theorem keygenStoresPrefix_kyber_lens (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat,
      (keygenStoresPrefix meName meDev tape k).kyberOneTime.length ≤ k ∧
      (keygenStoresPrefix meName meDev tape k).pubDir.length ≤ 4 + 2 * k
  | 0 => by
    simp [keygenStoresPrefix, keygenStoresAfterPrelude]
  | k + 1 => by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens meName meDev tape k
    simp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    refine ⟨Nat.le_trans (dirUpsert_length_le _ _ _) (by omega),
      Nat.le_trans (dirUpsert_length_le _ _ _)
        (Nat.le_trans (Nat.add_le_add_right (dirUpsert_length_le _ _ _) 1) (by omega))⟩

private theorem kotRec_encode_len {k : Nat} (hk : k < 100) (rec : SignedPreKeyRecordStructure)
    (hid : rec.id = BitVec.ofNat 32 (k + 2))
    (hpub : rec.publicKey.length = 1569) (hpriv : rec.privateKey.length = 3169)
    (hsig : rec.signature.length = 64) (hts : rec.timestamp = 0#64) :
    (SignedPreKeyRecordStructure.encode rec).length = 4812 := by
  unfold SignedPreKeyRecordStructure.encode
  rw [hid, hts]
  have hid_ne : BitVec.ofNat 32 (k + 2) ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    change (k + 2) % 2 ^ 32 = 0 at this; omega
  have hpub_ne : rec.publicKey ≠ [] := by intro h; rw [h] at hpub; simp at hpub
  have hpriv_ne : rec.privateKey ≠ [] := by intro h; rw [h] at hpriv; simp at hpriv
  have hsig_ne : rec.signature ≠ [] := by intro h; rw [h] at hsig; simp at hsig
  have hts0 : (0#64 : BitVec 64) = 0 := rfl
  unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field
    CryptoVerification.RecordCodecs.encodeProto3BytesField
    CryptoVerification.RecordCodecs.encodeProto3Fixed64Field
  simp only [hid_ne, hpub_ne, hpriv_ne, hsig_ne, hts0, ↓reduceIte,
    CryptoVerification.LibsignalProtoCodec.encodeUint32Field,
    CryptoVerification.LibsignalProtoCodec.encodeBytesField, List.length_append, List.length_nil,
    hpub, hpriv, hsig]
  have hvid : (CryptoVerification.LibsignalProtoCodec.encodeVarint
      ((BitVec.ofNat 32 (k + 2)).zeroExtend 64)).length = 1 := by
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
      CryptoVerification.LibsignalProtoCodec.encodeVarintAux
    have hlt : ((BitVec.ofNat 32 (k + 2)).zeroExtend 64).toNat < 0x80 := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    simp only [hlt, ↓reduceIte]; rfl
  have hk1 : (CryptoVerification.LibsignalProtoCodec.encodeKey 1 .varint).length = 1 := by decide
  have hk2 : (CryptoVerification.LibsignalProtoCodec.encodeKey 2 .lengthDelimited).length = 1 := by decide
  have hk3 : (CryptoVerification.LibsignalProtoCodec.encodeKey 3 .lengthDelimited).length = 1 := by decide
  have hk4 : (CryptoVerification.LibsignalProtoCodec.encodeKey 4 .lengthDelimited).length = 1 := by decide
  have hv1569 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2 := by decide
  have hv3169 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 3169)).length = 2 := by decide
  have hv64 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 64)).length = 1 := by decide
  rw [hvid, hk1, hk2, hk3, hk4, hv1569, hv3169, hv64]

private theorem c14_pool_phys_budget {rec : SignedPreKeyRecordStructure} {c1 c2 : Nat}
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812)
    (hc1 : c1 ≤ 99) (hc2 : c2 ≤ 203) :
    poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64 +
      kyberPreKeyNewPoolPhys 1568 3168 64 +
      kpkSaveOtPoolPhys rec c1 + pubKyberPoolPhys oneTimeKyberDirBytes.length c2 ≤ 470000 := by
  have hdir : oneTimeKyberDirBytes.length = 23 := rfl
  unfold kyberPreKeyNewPoolPhys kpkSaveOtPoolPhys spkEncodeToVecPoolPhys
    pubKyberPoolPhys DECIMAL_POOL_PHYS
  rw [hrec, hdir]
  have hp64 : poolAllocPhys 64 = 384 := by decide
  have hpp : pathPoolPhys 23 10 ≤ 2048 := by decide
  have hp1568 : poolAllocPhys 1568 = 27712 := by decide
  have hp1569 : poolAllocPhys 1569 = 27714 := by decide
  have hp1637 : poolAllocPhys 1637 = 27850 := by decide
  have hp3168 : poolAllocPhys 3168 = 30912 := by decide
  have hp3169 : poolAllocPhys 3169 = 30914 := by decide
  have hp4812 : poolAllocPhys 4812 = 34200 := by decide
  have hd1 := dirPutStringPoolPhys_le c1
  have hd2 := dirPutStringPoolPhys_le c2
  have hm1 : Nat.max (2 * c1) 4 ≤ 198 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max (2 * c2) 4 ≤ 406 := Nat.max_le.mpr ⟨by omega, by omega⟩
  dsimp only
  rw [show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl,
    hp64, hp1568, hp1569, hp1637, hp3168, hp3169, hp4812]
  omega

private theorem c14_pool_slots_budget {rec : SignedPreKeyRecordStructure} (c1 c2 : Nat)
    (hrec : (SignedPreKeyRecordStructure.encode rec).length = 4812) :
    poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64 +
      kyberPreKeyNewPoolSlots6400 1568 3168 64 +
      kpkSaveOtPoolSlots6400 rec c1 + pubKyberPoolSlots6400 oneTimeKyberDirBytes.length c2 ≤ 355000 := by
  have hdir : oneTimeKyberDirBytes.length = 23 := rfl
  unfold kyberPreKeyNewPoolSlots6400 kpkSaveOtPoolSlots6400 spkEncodeToVecPoolSlots6400
    pubKyberPoolSlots6400 DECIMAL_POOL_SLOTS6400
  rw [hrec, hdir]
  have hs64 : poolAllocSlots6400 64 = 375 := by decide
  have hps : pathPoolSlots6400 23 10 ≤ 2048 := by decide
  have hs1568 : poolAllocSlots6400 1568 = 25600 := by decide
  have hs1569 : poolAllocSlots6400 1569 = 25600 := by decide
  have hs1637 : poolAllocSlots6400 1637 = 25600 := by decide
  have hs3168 : poolAllocSlots6400 3168 = 25600 := by decide
  have hs3169 : poolAllocSlots6400 3169 = 25600 := by decide
  have hs4812 : poolAllocSlots6400 4812 = 25600 := by decide
  dsimp only
  rw [show (1 + 1568 : Nat) = 1569 from rfl, show (1 + 3168 : Nat) = 3169 from rfl,
    hs64, hs1568, hs1569, hs1637, hs3168, hs3169, hs4812,
    dirPutStringPoolSlots6400_eq c1, dirPutStringPoolSlots6400_eq c2]
  generalize pathPoolSlots6400 23 10 = p at hps ⊢
  omega

/-! ## 5. 64× `Coins::next_u32` Draws & Stride-4 Seed Assembly (`+0x1cd8..+0x2194`) -/

private def dw (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 32 :=
  (coinsDrawU32 (tape.drop (bOff + 4 * j))).1

@[local simp] private theorem dw_truncate8 (tape : List (BitVec 8)) (bOff j : Nat) :
    (dw tape bOff j).truncate 8 = tape.getD (bOff + 4 * j) 0#8 :=
  drawWord_truncate8 tape (bOff + 4 * j)

@[local simp] private theorem zeroExtend64_truncate8 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

@[local simp] private theorem zeroExtend64_truncate32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem ptsTo_cons (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (bs : List (BitVec 8))
    (h : 1 + bs.length ≤ 2 ^ 64) :
    (ptsToU8 addr dq b ∗ ptsTo (addr + 1#64) dq bs) = ptsTo addr dq (b :: bs) := by
  dsimp only [ptsToU8]
  exact (ptsTo_append (addr := addr) (dq := dq) (bs1 := [b]) (bs2 := bs) h).symm

private theorem reaches_coins_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step m' : Nat) (hm' : m + step = m') (hstep : m' ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
         ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + Nat.min (tape.drop m).length step))
         ((tape.drop m).drop (Nat.min (tape.drop m).length step))) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo nextPtr dqTape (tape.take (Nat.min m' tape.length)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'
  refine Reaches.mono_pre hperm ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, coins_advance_merge pl nextPtr dqTape tape m step hstep,
    sepConj_assoc]
  exact hk

/-- Spill region A (`[spF + 0x110 .. spF + 0x190)`, `0x80` B): calls `0..15` (`ldr`-accessed). -/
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

/-- Spill region BHi (`[spF + 0xec .. spF + 0x110)`, `0x24` B): calls `16..19` (`ldr`-accessed). -/
private def SeedSlotsBHi (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsToUninit (spF + 0xec#64) 4 ∗ ptsToU32 (spF + 0xf0#64) .full (dw tape bOff 19) ∗
  ptsToUninit (spF + 0xf4#64) 4 ∗ ptsToU32 (spF + 0xf8#64) .full (dw tape bOff 18) ∗
  ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToU32 (spF + 0x100#64) .full (dw tape bOff 17) ∗
  ptsToUninit (spF + 0x104#64) 4 ∗ ptsToU32 (spF + 0x108#64) .full (dw tape bOff 16) ∗
  ptsToUninit (spF + 0x10c#64) 4

/-- Spill region BLo (`[spF + 0xbc .. spF + 0xec)`, `0x30` B): calls `20..31` (6 `ldp` pairs). -/
private def SeedSlotsBLo (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0xbc#64) .full (leBytes32 (dw tape bOff 31) ++ leBytes32 (dw tape bOff 30)) ∗
  ptsTo (spF + 0xc4#64) .full (leBytes32 (dw tape bOff 29) ++ leBytes32 (dw tape bOff 28)) ∗
  ptsTo (spF + 0xcc#64) .full (leBytes32 (dw tape bOff 27) ++ leBytes32 (dw tape bOff 26)) ∗
  ptsTo (spF + 0xd4#64) .full (leBytes32 (dw tape bOff 25) ++ leBytes32 (dw tape bOff 24)) ∗
  ptsTo (spF + 0xdc#64) .full (leBytes32 (dw tape bOff 23) ++ leBytes32 (dw tape bOff 22)) ∗
  ptsTo (spF + 0xe4#64) .full (leBytes32 (dw tape bOff 21) ++ leBytes32 (dw tape bOff 20))

/-- Spill region C (`[spF + 0x7c .. spF + 0xbc)`, `0x40` B): calls `32..47` (8 `ldp` pairs). -/
private def SeedSlotsC (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x7c#64) .full (leBytes32 (dw tape bOff 47) ++ leBytes32 (dw tape bOff 46)) ∗
  ptsTo (spF + 0x84#64) .full (leBytes32 (dw tape bOff 45) ++ leBytes32 (dw tape bOff 44)) ∗
  ptsTo (spF + 0x8c#64) .full (leBytes32 (dw tape bOff 43) ++ leBytes32 (dw tape bOff 42)) ∗
  ptsTo (spF + 0x94#64) .full (leBytes32 (dw tape bOff 41) ++ leBytes32 (dw tape bOff 40)) ∗
  ptsTo (spF + 0x9c#64) .full (leBytes32 (dw tape bOff 39) ++ leBytes32 (dw tape bOff 38)) ∗
  ptsTo (spF + 0xa4#64) .full (leBytes32 (dw tape bOff 37) ++ leBytes32 (dw tape bOff 36)) ∗
  ptsTo (spF + 0xac#64) .full (leBytes32 (dw tape bOff 35) ++ leBytes32 (dw tape bOff 34)) ∗
  ptsTo (spF + 0xb4#64) .full (leBytes32 (dw tape bOff 33) ++ leBytes32 (dw tape bOff 32))

/-- Spill region D (`[spF + 0x40 .. spF + 0x7c)`, `0x3c` B): calls `48..60` (6 `ldp` pairs + 12B gap). -/
private def SeedSlotsD (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat) : SepProp :=
  ptsTo (spF + 0x40#64) .full (leBytes32 (dw tape bOff 60) ++ leBytes32 (dw tape bOff 59)) ∗
  ptsTo (spF + 0x48#64) .full (leBytes32 (dw tape bOff 58) ++ leBytes32 (dw tape bOff 57)) ∗
  ptsToUninit (spF + 0x50#64) 12 ∗
  ptsTo (spF + 0x5c#64) .full (leBytes32 (dw tape bOff 56) ++ leBytes32 (dw tape bOff 55)) ∗
  ptsTo (spF + 0x64#64) .full (leBytes32 (dw tape bOff 54) ++ leBytes32 (dw tape bOff 52)) ∗
  ptsTo (spF + 0x6c#64) .full (leBytes32 (dw tape bOff 51) ++ leBytes32 (dw tape bOff 50)) ∗
  ptsTo (spF + 0x74#64) .full (leBytes32 (dw tape bOff 49) ++ leBytes32 (dw tape bOff 48))

local macro "step_draw_coins" hcall:ident "," hsimd:ident "," pl:ident "," nextPtr:ident "," dqTape:ident ","
    tape:ident "," m:term "," m':term "," nextOff:num : tactic => `(tactic| (
  sym_call ($hcall $m)
  have hcs_step := ‹CalleeSavedPreserved _ _›
  have $hsimd := runSimdSaved_step hcs_step $hsimd
  sym_bind_regs rCur
  refine Carbon.Reaches.assert_pure (φ := rCur.x0 = (coinsDrawU32 (List.drop $m $tape)).1.zeroExtend 64)
    (by dsimp only [rCur]; sep_cancel) fun hx0_ret => ?_
  dsimp only [rCur] at hx0_ret
  refine reaches_coins_merge $pl $nextPtr $dqTape $tape $m 4 $m' (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to $nextOff
  try simp only [hx0_ret, zeroExtend64_truncate32]
))

/-- Window `1cd8..1da8`: `adds w20`, spill `w21` to `[sp+0x3c]`, `mov x21, x22`, and calls `0..15`. -/
private theorem run_draw_1cd8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (k bOff remCap : Nat) (w21Init : BitVec 32)
    (hk : k < 100) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hx21 : rb.x21.truncate 32 = w21Init) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1cd8#64)
      (pl.atomAddr cliRunAtom.id + 0x1da8#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x110#64) 0x80 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧
          rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ SeedSlotsA spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length))
          (tape.drop (bOff + 64))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1cd8Atom.id) (startOff := 0x1cd8) hpl.hrm.no_veneers
  have v14 := hnv cliRunSub1cd8Atom.id 0x14; have v20 := hnv cliRunSub1cd8Atom.id 0x20
  have v2c := hnv cliRunSub1cd8Atom.id 0x2c; have v38 := hnv cliRunSub1cd8Atom.id 0x38
  have v44 := hnv cliRunSub1cd8Atom.id 0x44; have v50 := hnv cliRunSub1cd8Atom.id 0x50
  have v5c := hnv cliRunSub1cd8Atom.id 0x5c; have v68 := hnv cliRunSub1cd8Atom.id 0x68
  have v74 := hnv cliRunSub1cd8Atom.id 0x74; have v80 := hnv cliRunSub1cd8Atom.id 0x80
  have v8c := hnv cliRunSub1cd8Atom.id 0x8c; have v98 := hnv cliRunSub1cd8Atom.id 0x98
  have va4 := hnv cliRunSub1cd8Atom.id 0xa4; have vb0 := hnv cliRunSub1cd8Atom.id 0xb0
  have vbc := hnv cliRunSub1cd8Atom.id 0xbc; have vc8 := hnv cliRunSub1cd8Atom.id 0xc8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1cd8Atom 0x1cd8
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x110#64) (m := 4) (n := 0x7c) (by decide),
      ptsToUninit_add (addr := (spF + 0x110#64) + 4#64) (m := 8) (n := 0x74) (by decide),
      ptsToUninit_add (addr := ((spF + 0x110#64) + 4#64) + 8#64) (m := 4) (n := 0x70) (by decide),
      ptsToUninit_add (addr := (((spF + 0x110#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x6c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x110#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x68) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x128#64) (m := 4) (n := 0x64) (by decide),
      ptsToUninit_add (addr := (spF + 0x128#64) + 4#64) (m := 4) (n := 0x60) (by decide),
      ptsToUninit_add (addr := ((spF + 0x128#64) + 4#64) + 4#64) (m := 4) (n := 0x5c) (by decide),
      ptsToUninit_add (addr := (((spF + 0x128#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x58) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x54) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x50) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x140#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := (spF + 0x140#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((spF + 0x140#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := (((spF + 0x140#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x38) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x158#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (spF + 0x158#64) + 4#64) (m := 8) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x158#64) + 4#64) + 8#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((spF + 0x158#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x158#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x170#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x170#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x170#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x170#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1cd8Atom 0x1cd8 0x00 cliRunSub1cd8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x08
  sym_branch hbr_ovf
  · exfalso
    have hge := of_decide_eq_true hbr_ovf
    rw [hx22] at hge
    simp only [BitVec.toNat_ofNat] at hge
    change 4294967296 ≤ (k + 1) % 2 ^ 32 + (BitVec.truncate 32 1#64).toNat at hge
    have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
    omega
  · sym_steps to 0x14
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff, bOff + 4, 0x20
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 4, bOff + 8, 0x2c
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 8, bOff + 12, 0x38
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 12, bOff + 16, 0x44
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 16, bOff + 20, 0x50
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 20, bOff + 24, 0x5c
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 24, bOff + 28, 0x68
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 28, bOff + 32, 0x74
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 32, bOff + 36, 0x80
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 36, bOff + 40, 0x8c
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 40, bOff + 44, 0x98
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 44, bOff + 48, 0xa4
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 48, bOff + 52, 0xb0
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 52, bOff + 56, 0xbc
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 56, bOff + 60, 0xc8
    step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 60, bOff + 64, 0xd0
    refine reaches_exit_cliRunSub cliRunSub1cd8Atom 0x1cd8 0xd0 0x1da8#64
      rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left ?_ ?_
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, hx22, hsimd⟩
      rw [zeroExtend64_truncate32, hx22]
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.truncate 32 1#64).toNat = 1 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · dsimp only [SeedSlotsA, dw, Nat.mul_zero, Nat.add_zero, Nat.reduceMul]
      rw [hx21]
      sep_frame

/-- Window `1da8..1e68`: calls `16..31` spilling into `SeedSlotsBHi` and `SeedSlotsBLo`. -/
private theorem run_draw_1da8
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1da8#64)
      (pl.atomAddr cliRunAtom.id + 0x1e68#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0xbc#64) 0x54 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 64) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 64) tape.length))
          (tape.drop (bOff + 64)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlotsBLo spF tape bOff ∗ SeedSlotsBHi spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length))
          (tape.drop (bOff + 128))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1da8Atom.id) (startOff := 0x1da8) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1da8Atom.id 0x04; have v10 := hnv cliRunSub1da8Atom.id 0x10
  have v1c := hnv cliRunSub1da8Atom.id 0x1c; have v28 := hnv cliRunSub1da8Atom.id 0x28
  have v34 := hnv cliRunSub1da8Atom.id 0x34; have v40 := hnv cliRunSub1da8Atom.id 0x40
  have v4c := hnv cliRunSub1da8Atom.id 0x4c; have v58 := hnv cliRunSub1da8Atom.id 0x58
  have v64 := hnv cliRunSub1da8Atom.id 0x64; have v70 := hnv cliRunSub1da8Atom.id 0x70
  have v7c := hnv cliRunSub1da8Atom.id 0x7c; have v88 := hnv cliRunSub1da8Atom.id 0x88
  have v94 := hnv cliRunSub1da8Atom.id 0x94; have va0 := hnv cliRunSub1da8Atom.id 0xa0
  have vac := hnv cliRunSub1da8Atom.id 0xac; have vb8 := hnv cliRunSub1da8Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1da8Atom 0x1da8
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0xbc#64) (m := 4) (n := 0x50) (by decide),
      ptsToUninit_add (addr := (spF + 0xbc#64) + 4#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := ((spF + 0xbc#64) + 4#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := (((spF + 0xbc#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xbc#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xbc#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0xd4#64) (m := 4) (n := 0x38) (by decide),
      ptsToUninit_add (addr := (spF + 0xd4#64) + 4#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := ((spF + 0xd4#64) + 4#64) + 4#64) (m := 4) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((spF + 0xd4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xd4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xd4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0xec#64) (m := 4) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (spF + 0xec#64) + 4#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := ((spF + 0xec#64) + 4#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (((spF + 0xec#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1da8Atom 0x1da8 0x00 cliRunSub1da8Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 64, bOff + 68, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 68, bOff + 72, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 72, bOff + 76, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 76, bOff + 80, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 80, bOff + 84, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 84, bOff + 88, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 88, bOff + 92, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 92, bOff + 96, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 96, bOff + 100, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 100, bOff + 104, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 104, bOff + 108, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 108, bOff + 112, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 112, bOff + 116, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 116, bOff + 120, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 120, bOff + 124, 0xb8
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 124, bOff + 128, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1da8Atom 0x1da8 0xc0 0x1e68#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsBLo, SeedSlotsBHi, dw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0xbc#64), ← ptsToU32_pair_eq (spF + 0xc4#64),
      ← ptsToU32_pair_eq (spF + 0xcc#64), ← ptsToU32_pair_eq (spF + 0xd4#64),
      ← ptsToU32_pair_eq (spF + 0xdc#64), ← ptsToU32_pair_eq (spF + 0xe4#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `1e68..1f28`: calls `32..47` spilling into `SeedSlotsC`. -/
private theorem run_draw_1e68
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1e68#64)
      (pl.atomAddr cliRunAtom.id + 0x1f28#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x7c#64) 0x40 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 128) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 128) tape.length))
          (tape.drop (bOff + 128)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlotsC spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length))
          (tape.drop (bOff + 192))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1e68Atom.id) (startOff := 0x1e68) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1e68Atom.id 0x04; have v10 := hnv cliRunSub1e68Atom.id 0x10
  have v1c := hnv cliRunSub1e68Atom.id 0x1c; have v28 := hnv cliRunSub1e68Atom.id 0x28
  have v34 := hnv cliRunSub1e68Atom.id 0x34; have v40 := hnv cliRunSub1e68Atom.id 0x40
  have v4c := hnv cliRunSub1e68Atom.id 0x4c; have v58 := hnv cliRunSub1e68Atom.id 0x58
  have v64 := hnv cliRunSub1e68Atom.id 0x64; have v70 := hnv cliRunSub1e68Atom.id 0x70
  have v7c := hnv cliRunSub1e68Atom.id 0x7c; have v88 := hnv cliRunSub1e68Atom.id 0x88
  have v94 := hnv cliRunSub1e68Atom.id 0x94; have va0 := hnv cliRunSub1e68Atom.id 0xa0
  have vac := hnv cliRunSub1e68Atom.id 0xac; have vb8 := hnv cliRunSub1e68Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1e68Atom 0x1e68
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x7c#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (spF + 0x7c#64) + 4#64) (m := 4) (n := 0x38) (by decide),
      ptsToUninit_add (addr := ((spF + 0x7c#64) + 4#64) + 4#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (((spF + 0x7c#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x30) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x7c#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x7c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x7c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0x7c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x9c#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x9c#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x9c#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x9c#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x9c#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x9c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x9c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1e68Atom 0x1e68 0x00 cliRunSub1e68Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 128, bOff + 132, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 132, bOff + 136, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 136, bOff + 140, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 140, bOff + 144, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 144, bOff + 148, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 148, bOff + 152, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 152, bOff + 156, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 156, bOff + 160, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 160, bOff + 164, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 164, bOff + 168, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 168, bOff + 172, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 172, bOff + 176, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 176, bOff + 180, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 180, bOff + 184, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 184, bOff + 188, 0xb8
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 188, bOff + 192, 0xc0
  refine reaches_exit_cliRunSub cliRunSub1e68Atom 0x1e68 0xc0 0x1f28#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  dsimp only [SeedSlotsC, dw, Nat.reduceMul]
  rw [← ptsToU32_pair_eq (spF + 0x7c#64), ← ptsToU32_pair_eq (spF + 0x84#64),
      ← ptsToU32_pair_eq (spF + 0x8c#64), ← ptsToU32_pair_eq (spF + 0x94#64),
      ← ptsToU32_pair_eq (spF + 0x9c#64), ← ptsToU32_pair_eq (spF + 0xa4#64),
      ← ptsToU32_pair_eq (spF + 0xac#64), ← ptsToU32_pair_eq (spF + 0xb4#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `1f28..1fe4`: calls `48..63` spilling into `SeedSlotsD` plus `w24, w25, w22, w0`. -/
private theorem run_draw_1f28
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (bOff remCap : Nat)
    (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (_hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1f28#64)
      (pl.atomAddr cliRunAtom.id + 0x1fe4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 192) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 192) tape.length))
          (tape.drop (bOff + 192)))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x24 = (dw tape bOff 53).zeroExtend 64 ∧
          rb1.x25 = (dw tape bOff 61).zeroExtend 64 ∧
          rb1.x22 = (dw tape bOff 62).zeroExtend 64 ∧
          rb1.x0 = (dw tape bOff 63).zeroExtend 64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        SeedSlotsD spF tape bOff ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
          (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1f28Atom.id) (startOff := 0x1f28) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub1f28Atom.id 0x04; have v10 := hnv cliRunSub1f28Atom.id 0x10
  have v1c := hnv cliRunSub1f28Atom.id 0x1c; have v28 := hnv cliRunSub1f28Atom.id 0x28
  have v34 := hnv cliRunSub1f28Atom.id 0x34; have v40 := hnv cliRunSub1f28Atom.id 0x40
  have v4c := hnv cliRunSub1f28Atom.id 0x4c; have v58 := hnv cliRunSub1f28Atom.id 0x58
  have v64 := hnv cliRunSub1f28Atom.id 0x64; have v70 := hnv cliRunSub1f28Atom.id 0x70
  have v7c := hnv cliRunSub1f28Atom.id 0x7c; have v88 := hnv cliRunSub1f28Atom.id 0x88
  have v94 := hnv cliRunSub1f28Atom.id 0x94; have va0 := hnv cliRunSub1f28Atom.id 0xa0
  have vac := hnv cliRunSub1f28Atom.id 0xac; have vb8 := hnv cliRunSub1f28Atom.id 0xb8
  have hcall := fun (off : Nat) =>
    liftRunSymOk cliRunSub1f28Atom 0x1f28
      (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min off tape.length)) (tape.drop off) hpl.coins hcoins)
  have hrb : rb = { rb with sp := spF } := by cases rb; dsimp only at hsp; rw [hsp]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 4) (n := 0x38) (by decide),
      ptsToUninit_add (addr := (spF + 0x40#64) + 4#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := ((spF + 0x40#64) + 4#64) + 4#64) (m := 4) (n := 0x30) (by decide),
      ptsToUninit_add (addr := (((spF + 0x40#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x40#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 12) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x5c#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x5c#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x5c#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x5c#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1f28Atom 0x1f28 0x00 cliRunSub1f28Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 192, bOff + 196, 0x10
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 196, bOff + 200, 0x1c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 200, bOff + 204, 0x28
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 204, bOff + 208, 0x34
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 208, bOff + 212, 0x40
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 212, bOff + 216, 0x4c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 216, bOff + 220, 0x58
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 220, bOff + 224, 0x64
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 224, bOff + 228, 0x70
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 228, bOff + 232, 0x7c
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 232, bOff + 236, 0x88
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 236, bOff + 240, 0x94
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 240, bOff + 244, 0xa0
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 244, bOff + 248, 0xac
  step_draw_coins hcall, hsimd, pl, nextPtr, dqTape, tape, bOff + 248, bOff + 252, 0xb8
  sym_call (hcall (bOff + 252))
  have hcs_last := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs_last hsimd
  sym_bind_regs rLast
  refine Carbon.Reaches.assert_pure (φ := rLast.x0 = (coinsDrawU32 (List.drop (bOff + 252) tape)).1.zeroExtend 64)
    (by dsimp only [rLast]; sep_cancel) fun hx0_last => ?_
  dsimp only [rLast] at hx0_last
  refine reaches_coins_merge pl nextPtr dqTape tape (bOff + 252) 4 (bOff + 256) (by omega) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1f28Atom 0x1f28 0xbc 0x1fe4#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ?_ ?_
  · simp only [rb1, dw, Nat.reduceMul,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
      BitVec.zero_or, zeroExtend64_truncate32, true_and]
    exact ⟨hx0_last, hsimd⟩
  · dsimp only [SeedSlotsD, dw, Nat.reduceMul]
    rw [← ptsToU32_pair_eq (spF + 0x40#64), ← ptsToU32_pair_eq (spF + 0x48#64),
        ← ptsToU32_pair_eq (spF + 0x5c#64), ← ptsToU32_pair_eq (spF + 0x64#64),
        ← ptsToU32_pair_eq (spF + 0x6c#64), ← ptsToU32_pair_eq (spF + 0x74#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame

private def tb (tape : List (BitVec 8)) (bOff j : Nat) : BitVec 8 :=
  tape.getD (bOff + 4 * j) 0#8

private def uninitBytes (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit base 1
  | n + 2 => ptsToUninit base 1 ∗ uninitBytes (base + 1#64) (n + 1)

private theorem ptsToUninit_eq_uninitBytes (base : BitVec 64) :
    ∀ n : Nat, n ≤ 2 ^ 64 → ptsToUninit base n = uninitBytes base n
  | 0, _ => Carbon.ptsToUninit_zero base
  | 1, _ => rfl
  | n + 2, h => by
    dsimp only [uninitBytes]
    rw [show n + 2 = 1 + (n + 1) by omega, ptsToUninit_add (by omega),
      ptsToUninit_eq_uninitBytes (base + 1#64) (n + 1) (by omega)]

private def ptsToU8List (base : BitVec 64) : List (BitVec 8) → SepProp
  | [] => emp
  | [b] => ptsToU8 base .full b
  | b :: c :: rest => ptsToU8 base .full b ∗ ptsToU8List (base + 1#64) (c :: rest)

private theorem ptsToU8List_eq_ptsTo (base : BitVec 64) :
    ∀ (bs : List (BitVec 8)), bs.length ≤ 2 ^ 64 →
      ptsToU8List base bs = ptsTo base .full bs
  | [], _ => by unfold ptsToU8List; exact (Carbon.ptsTo_nil base .full).symm
  | [b], _ => by unfold ptsToU8List ptsToU8; rfl
  | b :: c :: rest, h => by
    dsimp only [ptsToU8List]
    rw [ptsToU8List_eq_ptsTo (base + 1#64) (c :: rest) (by simp at h ⊢; omega)]
    exact ptsTo_cons base .full b (c :: rest) (by simp at h ⊢; omega)

private theorem reaches_forget_u32_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (v0 v1 : BitVec 32)
    (hperm : P ⊢ ptsTo addr .full (leBytes32 v0 ++ leBytes32 v1) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo addr 8 hperm (by simp) hk

private theorem reaches_forget_SeedSlotsBHi_A {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hperm : P ⊢ (SeedSlotsBHi spF tape bOff ∗ SeedSlotsA spF tape bOff) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0xec#64) 0xa4 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [SeedSlotsBHi, SeedSlotsA, ptsToU32]
  refine reaches_forget_ptsTo (spF + 0xf0#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0xf8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x100#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x108#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x110#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x11c#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x120#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x128#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x130#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x138#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x140#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x148#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x150#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x158#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x164#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x168#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x170#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x178#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x180#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (spF + 0x188#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine Reaches.mono_pre (P' := ptsToUninit (spF + 0xec#64) 0xa4 ∗ R) ?_ hk
  rw [ptsToUninit_add (addr := spF + 0xec#64) (m := 4) (n := 0xa0) (by decide),
      ptsToUninit_add (addr := (spF + 0xec#64) + 4#64) (m := 4) (n := 0x9c) (by decide),
      ptsToUninit_add (addr := ((spF + 0xec#64) + 4#64) + 4#64) (m := 4) (n := 0x98) (by decide),
      ptsToUninit_add (addr := (((spF + 0xec#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x94) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x90) (by decide),
      ptsToUninit_add (addr := (((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x8c) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x88) (by decide),
      ptsToUninit_add (addr := (((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x84) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 0xec#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x80) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x110#64) (m := 4) (n := 0x7c) (by decide),
      ptsToUninit_add (addr := (spF + 0x110#64) + 4#64) (m := 8) (n := 0x74) (by decide),
      ptsToUninit_add (addr := ((spF + 0x110#64) + 4#64) + 8#64) (m := 4) (n := 0x70) (by decide),
      ptsToUninit_add (addr := (((spF + 0x110#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x6c) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x110#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x68) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x128#64) (m := 4) (n := 0x64) (by decide),
      ptsToUninit_add (addr := (spF + 0x128#64) + 4#64) (m := 4) (n := 0x60) (by decide),
      ptsToUninit_add (addr := ((spF + 0x128#64) + 4#64) + 4#64) (m := 4) (n := 0x5c) (by decide),
      ptsToUninit_add (addr := (((spF + 0x128#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x58) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x54) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x128#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x50) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x140#64) (m := 4) (n := 0x4c) (by decide),
      ptsToUninit_add (addr := (spF + 0x140#64) + 4#64) (m := 4) (n := 0x48) (by decide),
      ptsToUninit_add (addr := ((spF + 0x140#64) + 4#64) + 4#64) (m := 4) (n := 0x44) (by decide),
      ptsToUninit_add (addr := (((spF + 0x140#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x40) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x3c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x140#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x38) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x158#64) (m := 4) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (spF + 0x158#64) + 4#64) (m := 8) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x158#64) + 4#64) + 8#64) (m := 4) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((spF + 0x158#64) + 4#64) + 8#64) + 4#64) (m := 4) (n := 0x24) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x158#64) + 4#64) + 8#64) + 4#64) + 4#64) (m := 4) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x170#64) (m := 4) (n := 0x1c) (by decide),
      ptsToUninit_add (addr := (spF + 0x170#64) + 4#64) (m := 4) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((spF + 0x170#64) + 4#64) + 4#64) (m := 4) (n := 0x14) (by decide),
      ptsToUninit_add (addr := (((spF + 0x170#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x0c) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x08) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x170#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) (m := 4) (n := 0x04) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

/-- Window `1fe4..20a4`: packs bytes `0..19`, `53`, `61..63` and reclaims `SeedSlotsBHi ∗ SeedSlotsA`. -/
private theorem run_pack_1fe4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF)
    (hx24 : rb.x24 = (dw tape bOff 53).zeroExtend 64)
    (hx25 : rb.x25 = (dw tape bOff 61).zeroExtend 64)
    (hx22 : rb.x22 = (dw tape bOff 62).zeroExtend 64)
    (hx0 : rb.x0 = (dw tape bOff 63).zeroExtend 64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1fe4#64)
      (pl.atomAddr cliRunAtom.id + 0x20a4#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlotsBHi spF tape bOff ∗ SeedSlotsA spF tape bOff ∗
        ptsToUninit (spF + 0x1750#64) 20 ∗
        ptsToUninit (spF + 0x1785#64) 1 ∗
        ptsToUninit (spF + 0x178d#64) 3)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x0 = spF + 0x1750#64 ∧ rb1.x8 = spF + 0x1750#64 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0xec#64) 0xa4 ∗
        ptsTo (spF + 0x1750#64) .full
          [tb tape bOff 0, tb tape bOff 1, tb tape bOff 2, tb tape bOff 3,
           tb tape bOff 4, tb tape bOff 5, tb tape bOff 6, tb tape bOff 7,
           tb tape bOff 8, tb tape bOff 9, tb tape bOff 10, tb tape bOff 11,
           tb tape bOff 12, tb tape bOff 13, tb tape bOff 14, tb tape bOff 15,
           tb tape bOff 16, tb tape bOff 17, tb tape bOff 18, tb tape bOff 19] ∗
        ptsTo (spF + 0x1785#64) .full [tb tape bOff 53] ∗
        ptsTo (spF + 0x178d#64) .full [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63]) := by
  unfold ReachesAt
  have hrb : rb = { rb with
      sp := spF,
      x24 := (dw tape bOff 53).zeroExtend 64,
      x25 := (dw tape bOff 61).zeroExtend 64,
      x22 := (dw tape bOff 62).zeroExtend 64,
      x0 := (dw tape bOff 63).zeroExtend 64 } := by
    cases rb; dsimp only at hsp hx24 hx25 hx22 hx0; rw [hsp, hx24, hx25, hx22, hx0]
  rw [hrb]
  dsimp only [SeedSlotsBHi, SeedSlotsA]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1750#64) 20 (by decide),
      ptsToUninit_eq_uninitBytes (spF + 0x178d#64) 3 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub1fe4Atom 0x1fe4 0x00 cliRunSub1fe4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xc0
  refine reaches_forget_SeedSlotsBHi_A spF tape bOff
    (by dsimp only [SeedSlotsBHi, SeedSlotsA]; sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub1fe4Atom 0x1fe4 0xc0 0x20a4#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  conv_rhs =>
    rw [← ptsToU8List_eq_ptsTo (spF + 0x1750#64) _ (by simp),
        ← ptsToU8List_eq_ptsTo (spF + 0x1785#64) _ (by simp),
        ← ptsToU8List_eq_ptsTo (spF + 0x178d#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

/-- Window `20a4..20ec`: packs bytes `20..31` from `SeedSlotsBLo` and reclaims `0x30` B. -/
private theorem run_pack_20a4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x20a4#64)
      (pl.atomAddr cliRunAtom.id + 0x20ec#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlotsBLo spF tape bOff ∗ ptsToUninit (spF + 0x1764#64) 12)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x1750#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0xbc#64) 0x30 ∗
        ptsTo (spF + 0x1764#64) .full
          [tb tape bOff 20, tb tape bOff 21, tb tape bOff 22, tb tape bOff 23,
           tb tape bOff 24, tb tape bOff 25, tb tape bOff 26, tb tape bOff 27,
           tb tape bOff 28, tb tape bOff 29, tb tape bOff 30, tb tape bOff 31]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]
  dsimp only [SeedSlotsBLo]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1764#64) 12 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub20a4Atom 0x20a4 0x00 cliRunSub20a4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x48
  refine reaches_forget_u32_pair (spF + 0xbc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xc4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xcc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xd4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xdc#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xe4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub20a4Atom 0x20a4 0x48 0x20ec#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  rw [ptsToUninit_add (addr := spF + 0xbc#64) (m := 8) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (spF + 0xbc#64) + 8#64) (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := ((spF + 0xbc#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (((spF + 0xbc#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((spF + 0xbc#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x08) (by decide)]
  conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1764#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

/-- Window `20ec..214c`: packs bytes `32..47` from `SeedSlotsC` and reclaims `0x40` B. -/
private theorem run_pack_20ec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x20ec#64)
      (pl.atomAddr cliRunAtom.id + 0x214c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlotsC spF tape bOff ∗ ptsToUninit (spF + 0x1770#64) 16)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x0 = rb.x0 ∧ rb1.x8 = spF + 0x1750#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0x7c#64) 0x40 ∗
        ptsTo (spF + 0x1770#64) .full
          [tb tape bOff 32, tb tape bOff 33, tb tape bOff 34, tb tape bOff 35,
           tb tape bOff 36, tb tape bOff 37, tb tape bOff 38, tb tape bOff 39,
           tb tape bOff 40, tb tape bOff 41, tb tape bOff 42, tb tape bOff 43,
           tb tape bOff 44, tb tape bOff 45, tb tape bOff 46, tb tape bOff 47]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]
  dsimp only [SeedSlotsC]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1770#64) 16 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub20ecAtom 0x20ec 0x00 cliRunSub20ecAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x60
  refine reaches_forget_u32_pair (spF + 0x7c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x84#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x8c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x94#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x9c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xa4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xac#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0xb4#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub20ecAtom 0x20ec 0x60 0x214c#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  rw [ptsToUninit_add (addr := spF + 0x7c#64) (m := 8) (n := 0x38) (by decide),
      ptsToUninit_add (addr := (spF + 0x7c#64) + 8#64) (m := 8) (n := 0x30) (by decide),
      ptsToUninit_add (addr := ((spF + 0x7c#64) + 8#64) + 8#64) (m := 8) (n := 0x28) (by decide),
      ptsToUninit_add (addr := (((spF + 0x7c#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x20) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x7c#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x7c#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x7c#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 0x08) (by decide)]
  conv_rhs => rw [← ptsToU8List_eq_ptsTo (spF + 0x1770#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

/-- Window `214c..2194`: packs bytes `48..52` & `54..60` from `SeedSlotsD` and reclaims `0x3c` B. -/
private theorem run_pack_214c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (spF : BitVec 64) (tape : List (BitVec 8)) (bOff : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp : rb.sp = spF) (hx8 : rb.x8 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x214c#64)
      (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        SeedSlotsD spF tape bOff ∗
        ptsToUninit (spF + 0x1780#64) 5 ∗ ptsToUninit (spF + 0x1786#64) 7)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x0 = rb.x0 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗
        ptsToUninit (spF + 0x40#64) 0x3c ∗
        ptsTo (spF + 0x1780#64) .full
          [tb tape bOff 48, tb tape bOff 49, tb tape bOff 50, tb tape bOff 51, tb tape bOff 52] ∗
        ptsTo (spF + 0x1786#64) .full
          [tb tape bOff 54, tb tape bOff 55, tb tape bOff 56, tb tape bOff 57,
           tb tape bOff 58, tb tape bOff 59, tb tape bOff 60]) := by
  unfold ReachesAt
  have hrb : rb = { rb with sp := spF, x8 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx8; rw [hsp, hx8]
  rw [hrb]
  dsimp only [SeedSlotsD]
  rw [ptsToUninit_eq_uninitBytes (spF + 0x1780#64) 5 (by decide),
      ptsToUninit_eq_uninitBytes (spF + 0x1786#64) 7 (by decide)]
  dsimp only [uninitBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub214cAtom 0x214c 0x00 cliRunSub214cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x48
  refine reaches_forget_u32_pair (spF + 0x40#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x48#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x5c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x64#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x6c#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32_pair (spF + 0x74#64) _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub214cAtom 0x214c 0x48 0x2194#64
    rfl (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
  rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 8) (n := 0x34) (by decide),
      ptsToUninit_add (addr := (spF + 0x40#64) + 8#64) (m := 8) (n := 0x2c) (by decide),
      ptsToUninit_add (addr := ((spF + 0x40#64) + 8#64) + 8#64) (m := 12) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((spF + 0x40#64) + 8#64) + 8#64) + 12#64) (m := 8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x40#64) + 8#64) + 8#64) + 12#64) + 8#64) (m := 8) (n := 0x10) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x40#64) + 8#64) + 8#64) + 12#64) + 8#64) + 8#64) (m := 8) (n := 0x08) (by decide)]
  conv_rhs =>
    rw [← ptsToU8List_eq_ptsTo (spF + 0x1780#64) _ (by simp),
        ← ptsToU8List_eq_ptsTo (spF + 0x1786#64) _ (by simp)]
  dsimp only [ptsToU8List, ptsToU8, tb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zeroExtend64_truncate8, dw_truncate8]
  sep_cancel

private theorem stride4Bytes64_toList_eq (tape : List (BitVec 8)) (bOff : Nat) :
    (stride4Bytes64 tape bOff).toList =
      [tb tape bOff 0, tb tape bOff 1, tb tape bOff 2, tb tape bOff 3,
       tb tape bOff 4, tb tape bOff 5, tb tape bOff 6, tb tape bOff 7,
       tb tape bOff 8, tb tape bOff 9, tb tape bOff 10, tb tape bOff 11,
       tb tape bOff 12, tb tape bOff 13, tb tape bOff 14, tb tape bOff 15,
       tb tape bOff 16, tb tape bOff 17, tb tape bOff 18, tb tape bOff 19] ++
      [tb tape bOff 20, tb tape bOff 21, tb tape bOff 22, tb tape bOff 23,
       tb tape bOff 24, tb tape bOff 25, tb tape bOff 26, tb tape bOff 27,
       tb tape bOff 28, tb tape bOff 29, tb tape bOff 30, tb tape bOff 31] ++
      [tb tape bOff 32, tb tape bOff 33, tb tape bOff 34, tb tape bOff 35,
       tb tape bOff 36, tb tape bOff 37, tb tape bOff 38, tb tape bOff 39,
       tb tape bOff 40, tb tape bOff 41, tb tape bOff 42, tb tape bOff 43,
       tb tape bOff 44, tb tape bOff 45, tb tape bOff 46, tb tape bOff 47] ++
      [tb tape bOff 48, tb tape bOff 49, tb tape bOff 50, tb tape bOff 51, tb tape bOff 52] ++
      [tb tape bOff 53] ++
      [tb tape bOff 54, tb tape bOff 55, tb tape bOff 56, tb tape bOff 57,
       tb tape bOff 58, tb tape bOff 59, tb tape bOff 60] ++
      [tb tape bOff 61, tb tape bOff 62, tb tape bOff 63] := by
  rfl

/-- Combined `+0x1cd8..+0x2194` seed-draw + assembly lemma: consumes 256 coin bytes and fills
`spF + 0x1750` with `stride4Bytes64 tape bOff`, keeping `[spF + 0x3c] = w21Init` and returning
`[spF + 0x40..0x190)` as `ptsToUninit (spF + 0x40) 0x150`. -/
private theorem run_keygen_draw_seed_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (k bOff remCap : Nat) (w21Init : BitVec 32)
    (hk : k < 100) (hbOff : bOff + 256 ≤ 2 ^ 64)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 1024 ≤ remCap)
    (hsp : rb.sp = spF) (hx22 : rb.x22.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hx21 : rb.x21.truncate 32 = w21Init) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1cd8#64)
      (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToUninit (spF + 0x1750#64) 64 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          rb1.x20.truncate 32 = BitVec.ofNat 32 (k + 2) ∧
          rb1.x21.truncate 32 = BitVec.ofNat 32 (k + 1) ∧
          rb1.x0 = spF + 0x1750#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗ ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape bOff).toList ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (bOff + 256) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (bOff + 256) tape.length))
          (tape.drop (bOff + 256))) := by
  unfold ReachesAt
  refine Reaches.mono_pre
    (P' := ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
      ptsToUninit (spF + 0x3c#64) 4 ∗
      (ptsToUninit (spF + 0x40#64) 0x3c ∗ ptsToUninit (spF + 0x7c#64) 0x40 ∗
        ptsToUninit (spF + 0xbc#64) 0x54 ∗ ptsToUninit (spF + 0x110#64) 0x80) ∗
      (ptsToUninit (spF + 0x1750#64) 20 ∗ ptsToUninit (spF + 0x1764#64) 12 ∗
        ptsToUninit (spF + 0x1770#64) 16 ∗ ptsToUninit (spF + 0x1780#64) 5 ∗
        ptsToUninit (spF + 0x1785#64) 1 ∗ ptsToUninit (spF + 0x1786#64) 7 ∗
        ptsToUninit (spF + 0x178d#64) 3) ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min bOff tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min bOff tape.length)) (tape.drop bOff))
    (by
      rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 0x3c) (n := 0x114) (by decide),
          ptsToUninit_add (addr := (spF + 0x40#64) + 0x3c#64) (m := 0x40) (n := 0xd4) (by decide),
          ptsToUninit_add (addr := ((spF + 0x40#64) + 0x3c#64) + 0x40#64) (m := 0x54) (n := 0x80) (by decide)]
      rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 20) (n := 44) (by decide),
          ptsToUninit_add (addr := (spF + 0x1750#64) + 20#64) (m := 12) (n := 32) (by decide),
          ptsToUninit_add (addr := ((spF + 0x1750#64) + 20#64) + 12#64) (m := 16) (n := 16) (by decide),
          ptsToUninit_add (addr := (((spF + 0x1750#64) + 20#64) + 12#64) + 16#64) (m := 5) (n := 11) (by decide),
          ptsToUninit_add (addr := ((((spF + 0x1750#64) + 20#64) + 12#64) + 16#64) + 5#64) (m := 1) (n := 10) (by decide),
          ptsToUninit_add (addr := (((((spF + 0x1750#64) + 20#64) + 12#64) + 16#64) + 5#64) + 1#64) (m := 7) (n := 3) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) ?_
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1cd8 hpl hctx rb0 rb spF nextPtr dqTape tape k bOff remCap w21Init
      hk hbOff hsp_al hsp_bnd hstack hsp hx22 hx21 hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1da8 hpl hctx rb0 rb1 spF nextPtr dqTape tape bOff remCap
      hbOff hsp_al hsp_bnd hstack h1_sp h1_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1e68 hpl hctx rb0 rb2 spF nextPtr dqTape tape bOff remCap
      hbOff hsp_al hsp_bnd hstack h2_sp h2_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h3_sp, h3_fp, h3_x19, h3_x20, h3_x21, h3_x23, h3_x28, h3_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_draw_1f28 hpl hctx rb0 rb3 spF nextPtr dqTape tape bOff remCap
      hbOff hsp_al hsp_bnd hstack h3_sp h3_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb4
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h4_sp, h4_fp, h4_x19, h4_x20, h4_x21, h4_x23, h4_x28,
    h4_x24, h4_x25, h4_x22, h4_x0, h4_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_pack_1fe4 (ctx := ctx) rb0 rb4 spF tape bOff hsp_al h4_sp h4_x24 h4_x25 h4_x22 h4_x0 h4_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb5
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, h5_x28,
    h5_x0, h5_x8, h5_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_pack_20a4 (ctx := ctx) rb0 rb5 spF tape bOff hsp_al h5_sp h5_x8 h5_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb6
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x23, h6_x28,
    h6_x0, h6_x8, h6_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_pack_20ec (ctx := ctx) rb0 rb6 spF tape bOff hsp_al h6_sp h6_x8 h6_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb7
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h7_sp, h7_fp, h7_x19, h7_x20, h7_x21, h7_x23, h7_x28,
    h7_x0, h7_x8, h7_simd⟩
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_pack_214c (ctx := ctx) rb0 rb7 spF tape bOff hsp_al h7_sp h7_x8 h7_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb8
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h8_sp, h8_fp, h8_x19, h8_x20, h8_x21, h8_x23, h8_x28,
    h8_x0, h8_simd⟩
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb8)
  refine pure_sepConj_intro_left ?_ ?_
  · refine ⟨h8_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h8_simd⟩
    · rw [h8_fp, h7_fp, h6_fp, h5_fp, h4_fp, h3_fp, h2_fp, h1_fp]
    · rw [h8_x19, h7_x19, h6_x19, h5_x19, h4_x19, h3_x19, h2_x19, h1_x19]
    · rw [h8_x23, h7_x23, h6_x23, h5_x23, h4_x23, h3_x23, h2_x23, h1_x23]
    · rw [h8_x28, h7_x28, h6_x28, h5_x28, h4_x28, h3_x28, h2_x28, h1_x28]
    · rw [h8_x20, h7_x20, h6_x20, h5_x20, h4_x20, h3_x20, h2_x20, h1_x20]
    · rw [h8_x21, h7_x21, h6_x21, h5_x21, h4_x21, h3_x21, h2_x21, h1_x21]
    · rw [h8_x0, h7_x0, h6_x0, h5_x0]
  · rw [stride4Bytes64_toList_eq]
    rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
    rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 0x3c) (n := 0x114) (by decide),
        ptsToUninit_add (addr := (spF + 0x40#64) + 0x3c#64) (m := 0x40) (n := 0xd4) (by decide),
        ptsToUninit_add (addr := ((spF + 0x40#64) + 0x3c#64) + 0x40#64) (m := 0x30) (n := 0xa4) (by decide)]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd]
    sep_cancel

/-! ## 6. Kyber-1024 Keygen, Boxing `KemKeyPairOwn`, & `kem::Key<Public>::serialize` (`+0x2194..+0x223c`) -/

private theorem pack_rustBoxSlice_full {γ : GName} (hdrPtr bufPtr : BitVec 64)
    (bs : List (BitVec 8)) (hlen_pos : 0 < bs.length) (hlen_lt : bs.length < 2 ^ 63)
    (hhdr_bnd : hdrPtr.toNat + 16 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full bufPtr ∗ ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
      RustBoxSliceOwn (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustBoxSliceOwn
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr_bnd, hlen_lt, hbuf_ne, hbuf_bnd⟩ ?_
  have hne : bs.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Entails.rfl

/-- Window `2194..223c`: runs `mlkem1024::kyber::generate_key_pair`, boxes `(ek, dk)` into
`KemKeyPairOwn` at `spF + 0x3b8`, calls `kem::Key<Public>::serialize`, and returns scratch slots
`spF + 0x4d0`, `spF + 0x1750`, `spF + 0x23b0` clean as `ptsToUninit`. -/
private theorem run_keygen_kyber_box_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (rb0 rb : MachineRegs) (spF : BitVec 64) (seed : List.Vector (BitVec 8) 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ remPhys)
    (hslots : poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ remSlots)
    (hsp : rb.sp = spF) (hx0 : rb.x0 = spF + 0x1750#64) (hsimd : RunSimdSaved rb0 rb) :
    let (ek, dk) := kyber1024KeyPair seed.toList
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x2194#64)
      (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsTo (spF + 0x1750#64) .full seed.toList ∗
        ptsToUninit (spF + 0x1790#64) 3104 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = rb.x29 ∧ rb1.x19 = rb.x19 ∧
          rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
        BoxSliceRegsOwn (MallocngBlock γ) rb1.x0 rb1.x1 (0x08#8 :: ek) ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)) := by
  dsimp only
  unfold ReachesAt
  have hhrm := cliAllLoadedCtx_to_hrm hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub2194Atom.id) (startOff := 0x2194) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub2194Atom.id 0x04; have v18 := hnv cliRunSub2194Atom.id 0x18
  have v30 := hnv cliRunSub2194Atom.id 0x30; have v34 := hnv cliRunSub2194Atom.id 0x34
  have v40 := hnv cliRunSub2194Atom.id 0x40; have v58 := hnv cliRunSub2194Atom.id 0x58
  have v5c := hnv cliRunSub2194Atom.id 0x5c; have v68 := hnv cliRunSub2194Atom.id 0x68
  have v80 := hnv cliRunSub2194Atom.id 0x80; have va4 := hnv cliRunSub2194Atom.id 0xa4
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  set ek := (kyber1024KeyPair seed.toList).1
  set dk := (kyber1024KeyPair seed.toList).2
  have hek_len : ek.length = 1568 := hkp_lens.1
  have hdk_len : dk.length = 3168 := hkp_lens.2
  have h3b8_toNat : (spF + 0x3b8#64).toNat = spF.toNat + 0x3b8 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x3b8) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h3c8_toNat : (spF + 0x3c8#64).toNat = spF.toNat + 0x3c8 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x3c8) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h4d0_toNat : (spF + 0x4d0#64).toNat = spF.toNat + 0x4d0 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x4d0) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h1130_toNat : (spF + 0x1130#64).toNat = spF.toNat + 0x1130 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x1130) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h1750_toNat : (spF + 0x1750#64).toNat = spF.toNat + 0x1750 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x1750) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h23b0_toNat : (spF + 0x23b0#64).toNat = spF.toNat + 0x23b0 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x23b0) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hrb : rb = { rb with sp := spF, x0 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hx0; rw [hsp, hx0]
  rw [hrb]
  rw [ptsToUninit_add (addr := spF + 0x3b8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (spF + 0x3b8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((spF + 0x3b8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_enter_cliRunSub cliRunSub2194Atom 0x2194 0x00 cliRunSub2194Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x04
  -- Call 1 (`+0x2198`): `mlkem1024::kyber::generate_key_pair`
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194
    (deps.crypto.kyber_generate_keypair_uncond_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full seed hntt))
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs1 hsimd
  -- Split `dk ++ ek` at `spF + 0x4d0` and reclaim `seed` at `spF + 0x1750` into `ptsToUninit (spF + 0x1750) 3168`
  rw [ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := dk) (bs2 := ek) (by omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo (spF + 0x1750#64) 64 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 64 3104 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Call 2 (`+0x21ac`): `memcpy(spF + 0x1750, spF + 0x4d0, 3168)`
  sym_steps to 0x18
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (hrm_memcpy_uninit_ok .full dk hpl.hrm hhrm))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs2 hsimd
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 3168 (by sep_frame; exact Entails.rfl) hdk_len ?_
  -- Call 3 (`+0x21c4`): `memcpy(spF + 0x23b0, spF + 0x1130, 1568)`
  sym_steps to 0x30
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (hrm_memcpy_uninit_ok .full ek hpl.hrm hhrm))
  have hcs3 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs3 hsimd
  refine reaches_forget_ptsTo (spF + 0x1130#64) 1568 (by sep_frame; exact Entails.rfl) hek_len ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 3168 1568 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Call 4 (`+0x21c8`): `__rust_no_alloc_shim_is_unstable_v2`
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  have hcs4 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs4 hsimd
  -- Call 5 (`+0x21d4`): `__rust_alloc(1568, 1)`
  sym_steps to 0x40
  sym_call (liftRunSymOk cliRunSub2194Atom 0x2194
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots))
  have hcs5 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs5 hsimd
  sym_bind_regs rEk
  refine Carbon.Reaches.assert_pure
    (φ := rEk.x0 ≠ 0#64 ∧ rEk.x0.toNat % 16 = 0 ∧
      rEk.x0.toNat + 1568 ≤ Arm64.USER_VA_LIMIT ∧ rEk.x0.toNat + 1568 ≤ 2 ^ 64)
    (by dsimp only [rEk]; sep_cancel; rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
    fun ⟨hek_ne, _, _, hek_bnd⟩ => ?_
  dsimp only [rEk] at hek_ne hek_bnd
  -- `cbz x0` (dead since `ekPtr ≠ 0`) + Call 6 (`+0x21ec`): `memcpy(ekPtr, spF + 0x23b0, 1568)`
  sym_steps to 0x44
  sym_branch hcbz1
  · exfalso; exact hek_ne (beq_iff_eq.mp hcbz1)
  · sym_steps to 0x58
    sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (hrm_memcpy_uninit_ok .full ek hpl.hrm hhrm))
    have hcs6 := ‹CalleeSavedPreserved _ _›
    have hsimd := runSimdSaved_step hcs6 hsimd
    refine reaches_forget_ptsTo (spF + 0x23b0#64) 1568 (by sep_frame; exact Entails.rfl) hek_len ?_
    -- Call 7 (`+0x21f0`): `__rust_no_alloc_shim_is_unstable_v2`
    sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
    have hcs7 := ‹CalleeSavedPreserved _ _›
    have hsimd := runSimdSaved_step hcs7 hsimd
    -- Call 8 (`+0x21fc`): `__rust_alloc(3168, 1)`
    sym_steps to 0x68
    sym_call (liftRunSymOk cliRunSub2194Atom 0x2194
      (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168
        (remPhys - poolAllocPhys 1568) (remSlots - poolAllocSlots6400 1568)))
    have hcs8 := ‹CalleeSavedPreserved _ _›
    have hsimd := runSimdSaved_step hcs8 hsimd
    sym_bind_regs rDk
    refine Carbon.Reaches.assert_pure
      (φ := rDk.x0 ≠ 0#64 ∧ rDk.x0.toNat % 16 = 0 ∧
        rDk.x0.toNat + 3168 ≤ Arm64.USER_VA_LIMIT ∧ rDk.x0.toNat + 3168 ≤ 2 ^ 64)
      (by dsimp only [rDk]; sep_cancel; rcases ‹_ ∧ _ ∧ _ ∧ _› with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩)
      fun ⟨hdk_ne, _, _, hdk_bnd⟩ => ?_
    dsimp only [rDk] at hdk_ne hdk_bnd
    -- `cbz x0` (dead since `dkPtr ≠ 0`) + Call 9 (`+0x2214`): `memcpy(dkPtr, spF + 0x1750, 3168)`
    sym_steps to 0x6c
    sym_branch hcbz2
    · exfalso; exact hdk_ne (beq_iff_eq.mp hcbz2)
    · sym_steps to 0x80
      sym_call (liftRunSymOk cliRunSub2194Atom 0x2194 (hrm_memcpy_uninit_ok .full dk hpl.hrm hhrm))
      have hcs9 := ‹CalleeSavedPreserved _ _›
      have hsimd := runSimdSaved_step hcs9 hsimd
      refine reaches_forget_ptsTo (spF + 0x1750#64) 3168 (by sep_frame; exact Entails.rfl) hdk_len ?_
      -- Store `KemKeyPairOwn` fields at `spF + 0x3b8..+0x3d8` & Call 10 (`+0x2238`): `kem::Key<Public>::serialize`
      sym_steps to 0xa4
      have hek_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = BitVec.ofNat 64 ek.length := by
        rw [hek_len]; decide
      have hser_phys : poolAllocPhys (1 + ek.length) ≤
          remPhys - poolAllocPhys 1568 - poolAllocPhys 3168 := by
        rw [hek_len, show (1 + 1568 : Nat) = 1569 from rfl]; omega
      have hser_slots : poolAllocSlots6400 (1 + ek.length) ≤
          remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 := by
        rw [hek_len, show (1 + 1568 : Nat) = 1569 from rfl]; omega
      sym_call (liftRunAtomOk cliRunSub2194Atom 0x2194
        (deps.pool.kem_pub_serialize_ok rEk.x0 .full ek gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568 - poolAllocPhys 3168)
          (remSlots - poolAllocSlots6400 1568 - poolAllocSlots6400 3168)))
      have hcs10 := ‹CalleeSavedPreserved _ _›
      have hsimd := runSimdSaved_step hcs10 hsimd
      refine reaches_exit_cliRunSub cliRunSub2194Atom 0x2194 0xa8 0x223c#64
        rfl (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb1)
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
      have hbox_ek := pack_rustBoxSlice_full (γ := γ) (spF + 0x3b8#64) rEk.x0 ek
        (by omega) (by omega) (by omega) hek_ne (by omega)
      have hbox_dk := pack_rustBoxSlice_full (γ := γ) (spF + 0x3c8#64) rDk.x0 dk
        (by omega) (by omega) (by omega) hdk_ne (by omega)
      have hkem : (ptsToU64 (spF + 0x3b8#64) .full rEk.x0 ∗ ptsToU64 (spF + 0x3c0#64) .full 1568#64 ∗
          ptsTo rEk.x0 .full ek ∗ MallocngBlock γ rEk.x0 1568 ∗
          ptsToU64 (spF + 0x3c8#64) .full rDk.x0 ∗ ptsToU64 (spF + 0x3d0#64) .full 3168#64 ∗
          ptsTo rDk.x0 .full dk ∗ MallocngBlock γ rDk.x0 3168) ⊢
          KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk := by
        unfold KemKeyPairOwn
        refine pure_sepConj_intro_left ⟨by omega, hek_len, hdk_len⟩ ?_
        rw [show (spF + 0x3b8#64) + 16#64 = spF + 0x3c8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        rw [hek_len] at hbox_ek
        rw [hdk_len] at hbox_dk
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk
        sep_rw [hbox_ek, hbox_dk]
        sep_cancel
      rw [show 1 + ek.length = 1569 by omega]
      dsimp only [rEk, rDk] at hkem
      sep_rw [hkem]
      sep_cancel

/-! ## 7. XEdDSA Sign, Record Construction, Store/Public Writes, 4 Drops, & Loop Tail (`+0x223c..+0x1c70` / `+0x233c`) -/

private theorem tapeSliceVec_drop (tape : List (BitVec 8)) (off len : Nat) :
    tapeSliceVec (tape.drop off) 0 len = tapeSliceVec tape off len := by
  simp only [tapeSliceVec, List.drop_zero]

private theorem keygenCoinsOff_succ_le {k : Nat} (hk : k < 100) :
    keygenCoinsOff (k + 1) ≤ 2 ^ 64 := by
  unfold keygenCoinsOff; omega

private theorem reaches_exit_cliRunSub_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (Carbon.sepConj_elim_right _ _)) hk

set_option maxHeartbeats 600000 in
/-- Window `223c..233c` / `1c70`: XEdDSA signature, `KyberPreKeyRecord::new`,
`KyberPreKeyFiles::save_one_time`, `PublicFiles::kyber_pre_key`, all 4 `DeserHeap0` drops
(`KyberPreKeyRecord`, `sig`, `kem::KeyPair`, live `PreKeyRecordOwn`), and loop back-edge/exit. -/
private theorem run_keygen_sign_save_drop_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hxeddsa_atom :
      ∀ sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
        gid0 ma0 m0 paF saF rp rs,
        AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartCoinsAtom.id) ctx
          (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.xeddsaSignDeserSpec γ pl sretPtr skPtr
            msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs))
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (rb0 rb : MachineRegs) (spF fp storesPtr nextPtr : BitVec 64) (dqTape : Dfrac)
    (idKp : CryptoGames.LibsignalSession.KeyPair)
    (ek dk opkPub opkPriv : List (BitVec 8)) (opkId : BitVec 32)
    (tape : List (BitVec 8)) (stMid : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState)
    (k n gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut remCap : Nat)
    (hk_lt : k < n) (hn_le : n ≤ 100)
    (hek_len : ek.length = 1568) (hdk_len : dk.length = 3168)
    (hch_kot : stMid.kyberOneTime.length ≤ 99) (hch_pub : stMid.pubDir.length ≤ 203)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hphys_rem : remPhysOut + (470000 - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569) ≤ remPhys)
    (hslots_rem : remSlotsOut + (355000 - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569) ≤ remSlots)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20.truncate 32 = BitVec.ofNat 32 (k + 2))
    (hx21 : rb.x21.truncate 32 = BitVec.ofNat 32 (k + 1))
    (hsimd : RunSimdSaved rb0 rb) :
    let off := keygenCoinsOff k
    let kotId := BitVec.ofNat 32 (k + 2)
    let pubSer := 0x08#8 :: ek
    let sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
    let kotRec : SignedPreKeyRecordStructure :=
      { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
    let w21Init := BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)
    let stNext : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
      { stMid with
        kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes kotId.toNat)
          (SignedPreKeyRecordStructure.encode kotRec)
        pubDir := dirUpsert stMid.pubDir (pathBytes oneTimeKyberDirBytes (decimalBytes kotId.toNat))
          (le32 kotId ++ pubSer ++ sig) }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x223c#64)
      (pl.atomAddr cliRunAtom.id +
        if k + 1 < n then CLI_RUN_KEYGEN_LOOP_HDR_OFF else CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗
        ptsToU32 (spF + 0x3c#64) .full w21Init ∗
        ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
        BoxSliceRegsOwn (MallocngBlock γ) rb.x0 rb.x1 pubSer ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
          (tape.drop (off + 288)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧ RunSimdSaved rb0 rb1 ∧
          (k + 1 < n →
            rb1.x8.truncate 32 = BitVec.ofNat 32 n ∧
            rb1.x22.truncate 32 = BitVec.ofNat 32 (k + 2))⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x30#64) .full storesPtr ∗
        ptsToUninit (spF + 0x3c#64) 4 ∗
        ptsToUninit (spF + 0x40#64) 0x150 ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x380#64) 56 ∗
        ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stNext ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff (k + 1)) tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff (k + 1)) tape.length))
          (tape.drop (keygenCoinsOff (k + 1))) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut) := by
  dsimp only
  unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub223cAtom.id) (startOff := 0x223c) hpl.hrm.no_veneers
  have v20 := hnv cliRunSub223cAtom.id 0x20; have v48 := hnv cliRunSub223cAtom.id 0x48
  have v60 := hnv cliRunSub223cAtom.id 0x60; have v78 := hnv cliRunSub223cAtom.id 0x78
  have va4 := hnv cliRunSub223cAtom.id 0xa4; have vb8 := hnv cliRunSub223cAtom.id 0xb8
  have vcc := hnv cliRunSub223cAtom.id 0xcc; have vd4 := hnv cliRunSub223cAtom.id 0xd4
  have vdc := hnv cliRunSub223cAtom.id 0xdc
  set off := keygenCoinsOff k
  set kotId := BitVec.ofNat 32 (k + 2)
  set pubSer := (0x08#8 : BitVec 8) :: ek
  set sig := (realXeddsaSignVec idKp.privateKey.bytes pubSer (tapeSliceVec tape (off + 288) 64)).toList
  set kotRec : SignedPreKeyRecordStructure :=
    { id := kotId, publicKey := pubSer, privateKey := 0x08#8 :: dk, signature := sig, timestamp := 0#64 }
  have hpubSer_len : pubSer.length = 1569 := by dsimp only [pubSer]; simp [hek_len]
  have hpubSer_bv : (1569#64 : BitVec 64) = BitVec.ofNat 64 pubSer.length := by rw [hpubSer_len]
  have hprivSer_len : ((0x08#8 : BitVec 8) :: dk).length = 3169 := by simp [hdk_len]
  have hsig_len : sig.length = 64 := List.Vector.toList_length _
  have hsig_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 sig.length := by rw [hsig_len]
  have hro48_bv : (BitVec.zeroExtend 64 (BitVec.truncate 32 0x17#64)) =
      BitVec.ofNat 64 oneTimeKyberDirBytes.length := by decide
  have hkot_pub_ex : ∃ ekRaw, kotRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 := ⟨ek, rfl, hek_len⟩
  have hkot_enc : (SignedPreKeyRecordStructure.encode kotRec).length = 4812 :=
    kotRec_encode_len (by omega) kotRec rfl hpubSer_len hprivSer_len hsig_len rfl
  have hoff_step : off + 288 + 64 = keygenCoinsOff (k + 1) := by
    dsimp only [off, keygenCoinsOff]; omega
  have hoff_le : keygenCoinsOff (k + 1) ≤ 2 ^ 64 := keygenCoinsOff_succ_le (by omega)
  have hbud_phys := c14_pool_phys_budget hkot_enc hch_kot hch_pub
  have hbud_slots := c14_pool_slots_budget stMid.kyberOneTime.length stMid.pubDir.length hkot_enc
  have h4d0_toNat : (spF + 0x4d0#64).toNat = spF.toNat + 0x4d0 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x4d0) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h23b0_toNat : (spF + 0x23b0#64).toNat = spF.toNat + 0x23b0 := by
    rw [BitVec.toNat_add]; change (spF.toNat + 0x23b0) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have h23b0_al : (spF + 0x23b0#64).toNat % 8 = 0 := by rw [h23b0_toNat]; omega
  -- Open `BoxSliceRegsOwn` and `IdentityKeyPairAt`
  refine Reaches.mono_pre
    (P' := BoxSliceRegsOwn (MallocngBlock γ) rb.x0 rb.x1 pubSer ∗
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
      ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
      ptsToU64 (spF + 0x30#64) .full storesPtr ∗
      ptsToU32 (spF + 0x3c#64) .full (BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)) ∗
      ptsToUninit (spF + 0x40#64) 0x150 ∗
      ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
      PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
      ptsToUninit (spF + 0x4d0#64) 4736 ∗
      ptsToUninit (spF + 0x23b0#64) 1568 ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
        (tape.drop (off + 288)) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) (by sep_frame) ?_
  dsimp only [BoxSliceRegsOwn, IdentityKeyPairAt]
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, hser_ne, hser_bnd, hx1_ser⟩
  have hpubSer_ne0 : pubSer.length ≠ 0 := by omega
  simp only [hpubSer_ne0, ↓reduceIte]
  rw [hpubSer_len] at hx1_ser hser_bnd ⊢
  refine Reaches.mono_pre
    (P' := ⌜(spF + 0x220#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
      PrivateKeyAt ((spF + 0x220#64) + 32#64) .full idKp.privateKey ∗
      ptsTo rb.x0 .full pubSer ∗ MallocngBlock γ rb.x0 1569 ∗
      ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
      ptsToU64 (spF + 0x30#64) .full storesPtr ∗
      ptsToU32 (spF + 0x3c#64) .full (BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)) ∗
      ptsToUninit (spF + 0x40#64) 0x150 ∗
      ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
      PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
      ptsToUninit (spF + 0x4d0#64) 4736 ∗
      ptsToUninit (spF + 0x23b0#64) 1568 ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
        (tape.drop (off + 288)) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots) (by sep_frame) ?_
  apply Reaches.pure_left; intro hid_bnd
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x1 := 1569#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx1_ser; rw [hsp, hfp, hx19, hx1_ser]
  set serPtr := rb.x0 with hserPtr_def
  rw [hrb]
  refine Reaches.mono_pre
    (P' := LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
      PrivateKeyAt (spF + 0x240#64) .full idKp.privateKey ∗
      ptsTo serPtr .full pubSer ∗ MallocngBlock γ serPtr 1569 ∗
      ctx ∗ CodeAtomLoaded cliRunAtom pl ∗
      regsOwn { rb with sp := spF, x29 := fp, x19 := storesPtr, x1 := 1569#64 } ∗ StackBelow spF remCap ∗
      ptsToU64 (spF + 0x30#64) .full storesPtr ∗
      ptsToU32 (spF + 0x3c#64) .full (BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1)) ∗
      (ptsToUninit (spF + 0x40#64) 0x148 ∗ ptsToUninit (spF + 0x188#64) 8) ∗
      ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
      PreKeyRecordOwn (MallocngBlock γ) (spF + 0x380#64) .full opkPub opkPriv opkId ∗
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x3b8#64) .full ek dk ∗
      (ptsToUninit (spF + 0x4d0#64) 24 ∗ ptsToUninit (spF + 0x4e8#64) 64 ∗ ptsToUninit (spF + 0x528#64) 4648) ∗
      (ptsToUninit (spF + 0x23b0#64) 48 ∗ ptsToUninit (spF + 0x23e0#64) 1520) ∗
      StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗
      ptsTo nextPtr dqTape (tape.take (Nat.min (off + 288) tape.length)) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
        (tape.drop (off + 288)) ∗
      Sha512HwStorageInv pl ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
    (by
      rw [ptsToUninit_add (addr := spF + 0x40#64) (m := 0x148) (n := 8) (by decide),
          ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 4712) (by decide),
          ptsToUninit_add (addr := (spF + 0x4d0#64) + 24#64) (m := 64) (n := 4648) (by decide),
          ptsToUninit_add (addr := spF + 0x23b0#64) (m := 48) (n := 1520) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) ?_
  refine reaches_enter_cliRunSub cliRunSub223cAtom 0x223c 0x00 cliRunSub223cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- Call 1 (`+0x225c`): `PrivateKey::calculate_signature_for_multipart_message::<Coins>`
  sym_steps to 0x20
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (hxeddsa_atom (spF + 0x4d0#64) (spF + 0x240#64) serPtr (fp - 17#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min (off + 288) tape.length))
      .full .full dqTape idKp.privateKey pubSer (tape.drop (off + 288))
      gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hcs1 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs1 hsimd
  rw [tapeSliceVec_drop]
  -- Merge 64 consumed coin bytes (`off + 288 + 64 = keygenCoinsOff (k + 1)`)
  refine reaches_coins_merge pl nextPtr dqTape tape (off + 288) 64 (keygenCoinsOff (k + 1))
    hoff_step hoff_le (by sep_frame; exact Entails.rfl) ?_
  -- Split `ptsToU64 (spF + 0x4d0) .full 0#64` into two `ptsToU32` and open `RustBoxSliceOwn` for `sig`
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  refine Reaches.mono_pre (P' := RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full sig ∗ _)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  dsimp only [RustBoxSliceOwn]
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro sigPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨_, _, hsig_ne, hsig_bnd⟩
  simp only [hsig_len, show (64 : Nat) ≠ 0 by decide, ↓reduceIte] at hsig_bnd ⊢
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step `ldr w8, [sp, #0x4d0]; tbnz (dead); ldr x8; ldr x24; str x8, [sp, #0x188]; cbz x22 (dead)` → Call 2 (`0x48`)
  sym_steps to 0x48
  -- Call 2 (`+0x2284`): `__rust_dealloc(serPtr, 1569, 1)`
  refine reaches_forget_ptsTo serPtr 1569 (by sep_frame; exact Entails.rfl) hpubSer_len ?_
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c
    (deps.pool.rust_dealloc_ok serPtr 1569 gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  have hcs2 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs2 hsimd
  -- Reclaim `spF + 0x4d0..0x4e8` (24B) + `spF + 0x4e8` (64B) → `ptsToUninit (spF + 0x4d0) 88`
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 4 (by try dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (bs := leBytes32 (BitVec.truncate 32 (0#64 >>> 32))) (spF + 0x4d4#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (bs := leBytes64 sigPtr) (spF + 0x4d8#64) 8
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (bs := leBytes64 64#64) (spF + 0x4e0#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 4 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 64 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Call 3 (`+0x229c`): `<KyberPreKeyRecord as GenericSignedPreKey>::new`
  have hnew_phys : kyberPreKeyNewPoolPhys ek.length dk.length sig.length ≤
      remPhys - poolAllocPhys 64 := by rw [hek_len, hdk_len, hsig_len]; omega
  have hnew_slots : kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length ≤
      remSlots - poolAllocSlots6400 64 := by rw [hek_len, hdk_len, hsig_len]; omega
  sym_steps to 0x60
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kyber_pre_key_new_ok (spF + 0x4d0#64) (spF + 0x3b8#64) sigPtr .full .full
      kotId ek dk sig gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64) (remSlots - poolAllocSlots6400 64)))
  have hcs3 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs3 hsimd
  -- Open `StoresOwn` for `kyberOneTime` (`+120`) and `pubDir` (`+280`)
  refine Reaches.mono_pre (P' := StoresOwn pl (MallocngBlock γ) storesPtr .full stMid ∗ _)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [StoresOwn]
  rw [sepConj_assoc]; apply Reaches.pure_left; intro hstores_bnd
  -- Call 4 (`+0x22b4`): `KyberPreKeyFiles::save_one_time`
  have hsave_phys : kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length ≤
      remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length := by
    rw [hek_len, hdk_len, hsig_len]; omega
  have hsave_slots : kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length ≤
      remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length := by
    rw [hek_len, hdk_len, hsig_len]; omega
  sym_steps to 0x78
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.kpk_save_one_time_ok (spF + 0x23b0#64) (storesPtr + 120#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (spF + 0x4d0#64)
      23 .full stMid.kyberOneTime kotId kotRec gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
      (remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length)))
  have hcs4 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs4 hsimd
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64)
    (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  sym_steps to 0x88
  refine reaches_forget_resUnit (spF + 0x23b0#64) hpad1
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Extract `.rodata` string `oneTimeKyberDirBytes` (`ro48`, length `23`)
  have hro48_ctx := hrm_ro_48 hctx
  refine reaches_extract_ro hro48_ctx rfl (by decide)
    (by sep_frame; exact Entails.rfl) fun hro48_bnd => ?_
  rw [ro48_bytes_eq] at hro48_bnd ⊢
  -- Call 5 (`+0x22e0`): `PublicFiles::kyber_pre_key`
  have hpub_phys : pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length ≤
      remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length -
        kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length := by
    rw [hek_len, hdk_len, hsig_len]; omega
  have hpub_slots : pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length ≤
      remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length -
        kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length := by
    rw [hek_len, hdk_len, hsig_len]; omega
  have hro48_shift := shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub223cAtom.id
    lanon_003f00a79e91920624d59726495b7b90_48Atom.id 0x223c
  sym_steps to 0xa4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (deps.cli.pub_kyber_pre_key_ok (spF + 0x23b0#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) (spF + 0x4d0#64)
      6 .discarded .full stMid.pubDir oneTimeKyberDirBytes kotRec gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length -
        kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length)
      (remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length -
        kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length)))
  have hcs5 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs5 hsimd
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x23b0#64)
    (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  sym_steps to 0xb4
  refine reaches_forget_resUnit (spF + 0x23b0#64) hpad2
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x23b0#64) 48 1520 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Relax `DeserHeap0` once right before the 4 zero-loss drops!
  set rpEnd :=
    remPhys - poolAllocPhys 64 - kyberPreKeyNewPoolPhys ek.length dk.length sig.length -
      kpkSaveOtPoolPhys kotRec stMid.kyberOneTime.length -
      pubKyberPoolPhys oneTimeKyberDirBytes.length stMid.pubDir.length
  set rsEnd :=
    remSlots - poolAllocSlots6400 64 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length -
      kpkSaveOtPoolSlots6400 kotRec stMid.kyberOneTime.length -
      pubKyberPoolSlots6400 oneTimeKyberDirBytes.length stMid.pubDir.length
  refine reaches_deserHeap0_mono γ pl
    (rp := rpEnd) (rp' := remPhysOut) (rs := rsEnd) (rs' := remSlotsOut)
    (by dsimp only [rpEnd]; rw [hek_len, hdk_len, hsig_len]; omega)
    (by dsimp only [rsEnd]; rw [hek_len, hdk_len, hsig_len]; omega)
    (by sep_frame; exact Entails.rfl) ?_
  -- Call 6 (`+0x22f4`): `drop_glue<KyberPreKeyRecord>` at `spF + 0x4d0`
  have hsd_ctx := cliAllLoadedCtx_to_storesDrop hctx
  rw [show SignedPreKeyRecordStructureOwn = LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn from rfl]
  sym_steps to 0xb8
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (drop_glue_kyber_pre_key_record_deser_ok deps.pool (spF + 0x4d0#64) kotRec
      gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut hpl.storesDrop hsd_ctx))
  have hcs6 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs6 hsimd
  refine reaches_merge_uninit (spF + 0x4d0#64) 88 4648 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Call 7 (`+0x2308`): `cbz x24` (dead: `64 ≠ 0`) → `__rust_dealloc(sigPtr, 64, 1)`
  sym_steps to 0xcc
  refine reaches_forget_ptsTo sigPtr 64 (by sep_frame; exact Entails.rfl) hsig_len ?_
  sym_call (liftRunSymOk cliRunSub223cAtom 0x223c
    (deps.pool.rust_dealloc_ok sigPtr 64 gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut))
  have hcs7 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs7 hsimd
  -- Reclaim `sigPtr` spill at `spF + 0x188` back into `ptsToUninit (spF + 0x40) 0x150`
  refine reaches_forget_ptsTo (bs := leBytes64 sigPtr) (spF + 0x188#64) 8
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit (spF + 0x40#64) 0x148 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- Call 8 (`+0x2310`): `drop_glue<kem::KeyPair>` at `spF + 0x3b8`
  sym_steps to 0xd4
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (drop_glue_kem_key_pair_deser_ok deps.pool (spF + 0x3b8#64) ek dk
      gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut hpl.storesDrop hsd_ctx))
  have hcs8 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs8 hsimd
  -- Call 9 (`+0x2318`): `drop_glue<PreKeyRecord>` at `spF + 0x380`
  sym_steps to 0xdc
  sym_call (liftRunAtomOk cliRunSub223cAtom 0x223c
    (drop_glue_pre_key_record_deser_ok deps.pool (spF + 0x380#64) opkPub opkPriv opkId
      gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut hpl.storesDrop hsd_ctx))
  have hcs9 := ‹CalleeSavedPreserved _ _›
  have hsimd := runSimdSaved_step hcs9 hsimd
  -- Loop tail (`+0x231c..+0x2338`): `ldr w8, [sp, #0x1c8]; ldr x19, [sp, #0x30]; cmp w21, w8; b.hs +0x233c`
  sym_steps to 0xec
  sym_branch hbhs
  · -- Branch `b.hs +0x233c` taken (`n ≤ k + 1`, so `¬ (k + 1 < n)`)
    have hge : ¬ (k + 1 < n) := by
      have h1 := of_decide_eq_true hbhs
      rw [hx21] at h1
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at h1
      omega
    simp only [hge, ↓reduceIte]
    refine reaches_forget_ptsTo (bs := leBytes32 (BitVec.ofNat 32 (k + 1))) (spF + 0x3c#64) 4
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_exit_cliRunSub cliRunSub223cAtom 0x223c 0x100 CLI_RUN_KEYGEN_LOOP_EXIT_OFF
      rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun hlt => hlt.elim⟩ ?_
    refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) ?_
    refine Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_
    dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]
    simp only [Nat.reduceAdd]
    sep_cancel
  · -- Branch `b.hs` NOT taken (`k + 1 < n`): load `w21 = k + 2`, `cmp w21, w8`, `mov w22, w21`, `b.ls +0x1c70`
    have hlt : k + 1 < n := by
      have hnot : ¬ (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) := by
        intro hle
        have : decide (BitVec.ofNat 32 n ≤ BitVec.ofNat 32 (k + 1)) = true := decide_eq_true hle
        rw [hx21] at hbhs
        exact Bool.false_ne_true (hbhs.symm.trans this)
      simp only [BitVec.le_def, BitVec.toNat_ofNat] at hnot
      omega
    simp only [hlt, ↓reduceIte]
    sym_steps to 0xfc
    sym_branch hbls
    · -- `b.ls +0x1c70` taken!
      refine reaches_forget_ptsTo (bs := leBytes32 (BitVec.ofNat 32 (k + 2))) (spF + 0x3c#64) 4
        (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_exit_cliRunSub_eq (pl := pl) cliRunSub223cAtom 0x223c CLI_RUN_KEYGEN_LOOP_HDR_OFF
        (by rw [shiftAtomPl_atomAddr_self, BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1)
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rb1)
      refine pure_sepConj_intro_left ?_ ?_
      · refine ⟨rfl, rfl, rfl, rfl, rfl, hsimd, fun _ => ?_⟩
        simp only [rb1, kotId, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
          BitVec.zero_or, zeroExtend64_truncate32, and_self]
      · refine Entails.trans (pure_sepConj_intro_left hid_bnd Entails.rfl) ?_
        refine Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) ?_
        dsimp only [IdentityKeyPairAt, StoresOwn, ptsToU32, ptsToU64]
        simp only [Nat.reduceAdd]
        sep_cancel
    · exfalso
      have hle : BitVec.ofNat 32 (k + 2) ≤ BitVec.ofNat 32 n := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
      exact Bool.false_ne_true (hbls.symm.trans (decide_eq_true hle))

private theorem split_uninit_38 (spF : BitVec 64) :
    ptsToUninit (spF + 0x38#64) 0x158 =
      (ptsToUninit (spF + 0x38#64) 4 ∗ ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 0x150) := by
  rw [ptsToUninit_add (addr := spF + 0x38#64) (m := 4) (n := 0x154) (by decide),
      ptsToUninit_add (addr := (spF + 0x38#64) + 4#64) (m := 4) (n := 0x150) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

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
  have _ := hplK; have _ := hctxK
  dsimp only
  unfold ReachesAt
  set inv := mid.base
  rcases hregs with ⟨hsp, hfp, hx19, hx23, hx28, hx22, hx21⟩
  set off := keygenCoinsOff inv.k
  set bOff := off + 32
  set seed := stride4Bytes64 inv.tape bOff
  set idKp := keygenCurveKeyPair inv.tape 0
  set opkId := BitVec.ofNat 32 (inv.k + 1)
  set opkKp := keygenCurveKeyPair inv.tape off
  set stMid := keygenStepOpkStores inv.tape inv.k
    (keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k)
  set w21Init := BitVec.ofNat 32 (if inv.k + 1 < inv.n then inv.k + 2 else inv.k + 1)
  have hk_lt : inv.k < inv.n := inv.hk_lt
  have hn_le : inv.n ≤ 100 := inv.hn_le
  have hk_100 : inv.k < 100 := by omega
  have hbOff_le : bOff + 256 ≤ 2 ^ 64 := by dsimp only [bOff, off, keygenCoinsOff]; omega
  have hst_lens : stMid.kyberOneTime.length ≤ 99 ∧ stMid.pubDir.length ≤ 203 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_kyber_lens inv.meName inv.meDev inv.tape inv.k
    dsimp only [stMid, keygenStepOpkStores]
    exact ⟨by omega, Nat.le_trans (dirUpsert_length_le _ _ _) (by omega)⟩
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  have hbox_phys_le : poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 ≤ 470000 := by decide
  have hbox_slots_le :
      poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 ≤ 355000 := by decide
  have hphys_mid := mid.hphys_mid
  have hslots_mid := mid.hslots_mid
  have hxeddsa_atom :
      ∀ sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
        gid0 ma0 m0 paF saF rp rs,
        AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartCoinsAtom.id) ctx
          (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.xeddsaSignDeserSpec γ pl sretPtr skPtr
            msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs) := by
    intro sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape gid0 ma0 m0 paF saF rp rs
    rw [← deps.crypto.sym_xeddsa_sign]
    exact deps.crypto.xeddsa_sign_ok sretPtr skPtr msgPtr rngPtr nextPtr dqSk dqMsg dqTape sk msg tape
      gid0 ma0 m0 paF saF rp rs
  -- Unpack `KeygenMidLoopInv.sepProp`, carving `[spF+0x3c..0x190)` from `KeygenPreludeLiveFrame`
  -- and `[spF+0x1750..0x1790)` from `ptsToUninit (spF + 0x1750) 3168`.
  change Reaches onExit (pl.atomAddr cliRunAtom.id + 0x1cd8#64) _ _
  refine Reaches.mono_pre
    (by
      dsimp only [KeygenMidLoopInv.sepProp, KeygenPreludeLiveFrame]
      rw [split_uninit_38 inv.spF,
          ptsToUninit_add (addr := inv.spF + 0x1750#64) (m := 64) (n := 3104) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.rfl) ?_
  -- Stage 1 (`+0x1cd8 → +0x2194`): `64 × Coins::next_u32` + stride-4 seed assembly
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_keygen_draw_seed_at hpl hctx rb0 rb inv.spF inv.nextPtr inv.dqTape inv.tape
      inv.k bOff remCap w21Init hk_100 hbOff_le hsp_al hsp_bnd (by omega) hsp hx22 hx21 hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h1_sp, h1_fp, h1_x19, h1_x23, h1_x28, h1_x20, h1_x21, h1_x0, h1_simd⟩
  -- Stage 2 (`+0x2194 → +0x223c`): Kyber-1024 keygen + boxing + `kem::Key<Public>::serialize`
  refine reaches_bind_framed
    (by sep_frame; exact Entails.rfl)
    (run_keygen_kyber_box_at deps hpl hctx hrt hntt rb0 rb1 inv.spF seed
      inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor mid.remPhysMid mid.remSlotsMid remCap
      hsp_al hsp_bnd hstack (by omega) (by omega) h1_sp h1_x0 h1_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, h2_x28, h2_simd⟩
  -- Stage 3 (`+0x223c → +0x1c70` / `+0x233c`): XEdDSA sign, save, 4 drops, loop tail
  have h2_fp' : rb2.x29 = inv.fp := by rw [h2_fp, h1_fp, hfp]
  have h2_x19' : rb2.x19 = inv.storesPtr := by rw [h2_x19, h1_x19, hx19]
  have h2_x20' : rb2.x20.truncate 32 = BitVec.ofNat 32 (inv.k + 2) := by rw [h2_x20, h1_x20]
  have h2_x21' : rb2.x21.truncate 32 = BitVec.ofNat 32 (inv.k + 1) := by rw [h2_x21, h1_x21]
  have hbOff256 : bOff + 256 = off + 288 := rfl
  refine reaches_bind_framed
    (by rw [hbOff256]; sep_frame; exact Entails.rfl)
    (run_keygen_sign_save_drop_at deps hxeddsa_atom hpl hctx rb0 rb2 inv.spF inv.fp inv.storesPtr
      inv.nextPtr inv.dqTape idKp (kyber1024KeyPair seed.toList).1 (kyber1024KeyPair seed.toList).2
      opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId inv.tape stMid
      inv.k inv.n inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
      (mid.remPhysMid - poolAllocPhys 1568 - poolAllocPhys 3168 - poolAllocPhys 1569)
      (mid.remSlotsMid - poolAllocSlots6400 1568 - poolAllocSlots6400 3168 - poolAllocSlots6400 1569)
      (inv.remPhys0 - (inv.k + 1) * ITER_POOL_PHYS)
      (inv.remSlots0 - (inv.k + 1) * ITER_POOL_SLOTS6400)
      remCap hk_lt hn_le hkp_lens.1 hkp_lens.2 hst_lens.1 hst_lens.2
      hsp_al hsp_bnd hstack
      (by dsimp only [inv] at *; omega) (by dsimp only [inv] at *; omega)
      h2_sp h2_fp' h2_x19' h2_x20' h2_x21' h2_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb3
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h3_sp, h3_fp, h3_x19, h3_x23, h3_x28, h3_simd, h3_loop⟩
  have h3_x23' : rb3.x23 = inv.x23Val := by rw [h3_x23, h2_x23, h1_x23, hx23]
  have h3_x28' : rb3.x28 = inv.x28Val := by rw [h3_x28, h2_x28, h1_x28, hx28]
  have hst_eq :
      ({ stMid with
          kyberOneTime := dirUpsert stMid.kyberOneTime (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat)
            (SignedPreKeyRecordStructure.encode
              { id := BitVec.ofNat 32 (inv.k + 2)
                publicKey := 0x08#8 :: (kyber1024KeyPair seed.toList).1
                privateKey := 0x08#8 :: (kyber1024KeyPair seed.toList).2
                signature := (realXeddsaSignVec idKp.privateKey.bytes
                  (0x08#8 :: (kyber1024KeyPair seed.toList).1)
                  (tapeSliceVec inv.tape (off + 288) 64)).toList
                timestamp := 0#64 })
          pubDir := dirUpsert stMid.pubDir
            (pathBytes oneTimeKyberDirBytes (decimalBytes (BitVec.ofNat 32 (inv.k + 2)).toNat))
            (le32 (BitVec.ofNat 32 (inv.k + 2)) ++
              (0x08#8 :: (kyber1024KeyPair seed.toList).1) ++
              (realXeddsaSignVec idKp.privateKey.bytes
                (0x08#8 :: (kyber1024KeyPair seed.toList).1)
                (tapeSliceVec inv.tape (off + 288) 64)).toList) } :
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState) =
      keygenStoresPrefix inv.meName inv.meDev inv.tape (inv.k + 1) := by
    dsimp only [keygenStoresPrefix, keygenStepKyberStores, keygenKyberRecord, stMid, idKp, off, seed, bOff]
    rw [keygenKyberPair_eq inv.tape (keygenCoinsOff inv.k + 32)]
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb3)
  refine pure_sepConj_intro_left ⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_simd⟩ ?_
  have hn_ne0 : inv.n ≠ 0 := by omega
  by_cases hlt : inv.k + 1 < inv.n
  · simp only [hlt, ↓reduceDIte]
    have hregsNext : ({ inv with k := inv.k + 1, hk_lt := hlt } : KeygenLoopInv pl γ).regsOk rb3 := by
      have ⟨h3_x8, h3_x22⟩ := h3_loop hlt
      exact ⟨h3_sp, h3_fp, h3_x19, h3_x23', h3_x28', h3_x8, h3_x22⟩
    refine Entails.trans (pure_sepConj_intro_left hregsNext Entails.rfl) ?_
    dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, KeygenPreludeLiveFrame]
    simp only [hn_ne0, ↓reduceIte]
    rw [split_uninit_38 inv.spF, ← hst_eq]
    sep_cancel
  · simp only [hlt, ↓reduceDIte]
    have hkn : inv.k + 1 = inv.n := by omega
    dsimp only [KeygenEpilogueFrame, KeygenPreludeLiveFrame, keygenStoresFinal]
    simp only [hn_ne0, ↓reduceIte]
    rw [split_uninit_38 inv.spF, ← hkn, ← hst_eq]
    sep_cancel

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
