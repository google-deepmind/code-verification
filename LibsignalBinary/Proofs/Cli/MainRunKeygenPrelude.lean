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
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk
import LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Prelude & Post-Loop Epilogue (`Cli.MainRunKeygenPrelude`)

Proves the straight-line `Call::Keygen` prelude (`cliRunAtom + 0x0220..+0x1c70` / `+0x233c`:
identity keygen, registration ID, X25519 signed pre-key `1`, Kyber-1024 last-resort `1`, and
`n = 0` skip) and the post-loop cleanup & `Ok((stores, Vec::new()))` return epilogue
(`cliRunAtom + 0x233c..+0x2c84`) over full-range `.gib2` `DeserHeap0` (`C12`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Qp Entails GName MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded regsOwn StackBelow emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full bupd_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtom AtomId)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Pubkey x25519PubFromSecretRef)
open CryptoGames.MLKEM (Kyber1024KeyGenTerminates kyber1024KeyPair toByteVec)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
)
open CryptoVerification.SignalSession (le32 le32Val realPEParams realCrypto stride4Bytes64)
open CryptoVerification.E2E (keyPairOf)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.Placement (x25519StaticSecretDropSym)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (derivePublicKeyBytesSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord resultOkNeg2Word RustVecU8Own RustBoxSliceOwn ResultNeg2AnyErrOwn KemKeyPairOwn
  IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt KeyPairAt
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  x25519PublicFromStaticCallSpec x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  identityKeyPairSerializeSym ID_KP_SER_POOL_PHYS ID_KP_SER_POOL_SLOTS6400
  identityKeyPairSerializeDeserSpec_frameX16 identityKeyPairSerializeDeserSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDrawU32 coinsDraw_fst_length
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  ratchet_coins_next_u32_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx CliMainDataCtxPart1)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  decimalBytes pathBytes addressTextBytes CliAddressRef CliAddressOwn DirOwn
  StoresState StoresOwn CliCallOwn CliRunResultOwn SignedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn dirUpsert idKeyPairFileBytes regIdFileBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropLoadedCtx cliDropGlueKemKeyPairAtom cliDropGlueKyberPreKeyRecordAtom
  pure_eq_true reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_pair16 reaches_forget_vec_data reaches_forget_u32_pad4
  ofNat64_eq_zero_iff CsAboveX19
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_no_veneers shiftAtomPl_atomAddr_ne
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliRunAtom
  cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (StoresDetached storesOwn_detach storesOwn_reattach)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (
  ptsTo_half_split ptsTo_half_merge_agree VecHalfWitness rustVecU8_borrow_half reaches_vec_unborrow_raw
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  ptsToU64_pair_eq len_leBytes64 readSlice_leBytes64_pair reaches_drop_ro
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RunSimdSaved runSimdSaved_step RawHeapBuf)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  hrm_to_memcpy hrm_to_main_data1 extract_ro_pts_bnd hrm_ro_54 hrm_ro_13 hrm_ro_50
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub reaches_exit_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliKyberPreKeyNewAtom cliKyberPreKeyFilesSaveLastResortAtom cliPublicFilesKyberPreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  addressTextPoolPhys addressTextPoolSlots6400
  dirPutStrPoolPhys dirPutStrPoolSlots6400
  addressTextDeserSpec_frameX16 addressTextDeserSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  rustDeallocDeserSpec rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_ENTRY_OFF CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  tapeSliceVec keygenCurveKeyPair keygenRegId keygenAddressFileBytes
  keygenPubIdentityKeyFileBytes keygenSignedPreKeysSubdirBytes
  keygenKyberPair keygenKyberRecord keygenStoresAfterPrelude keygenStoresPrefix
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  kpkSaveLrPoolPhys kpkSaveLrPoolSlots6400
  pubKyberPoolPhys pubKyberPoolSlots6400
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX16 cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30
  keygenCoinsOff keygenStoresFinal KeygenRunDeps KeygenPreludeLiveFrame KeygenEpilogueFrame KeygenLoopInv
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSpk (
  spkStagePhys spkStageSlots spkStagePhys_le spkStageSlots_le run_prelude_spk_stores_0354_at
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPreludeSeed (run_keygen_prelude_seed_at)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  kyberGenerateKeyPairUncondSpec_frameX16 kyberGenerateKeyPairUncondSpec_frameX30
  xeddsaSignDeserSpec_frameX16 xeddsaSignDeserSpec_frameX30
  cliKyberPreKeyNewDeserSpec_frameX16 cliKyberPreKeyNewDeserSpec_frameX30
  cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX16 cliKyberPreKeyFilesSaveLastResortDeserSpec_frameX30
  cliPublicFilesKyberPreKeyDeserSpec_frameX16 cliPublicFilesKyberPreKeyDeserSpec_frameX30

local macro "prove_cs" : tactic => `(tactic|
  (try dsimp only [CsAboveX19] at *
   repeat cases ‹CalleeSavedPreserved _ _›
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

local macro "unpack_cs" h:ident : tactic => `(tactic|
  (dsimp only [CsAboveX19] at $h:ident;
   rcases $h:ident with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩))

/-! ## Private `DeserHeap0` Helpers (`drop_glue` & 3-Slice `slice::concat`) -/

private theorem reaches_finish_tail_dealloc_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64)
    (req gid0 ma0 m0 paF saF rp rs stackCap : Nat)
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
  have hdealloc := deps.pool.rust_dealloc_ok ptr req gid0 ma0 m0 paF saF rp rs
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, rustDeallocDeserSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

private def dropGlueKemKeyPairDeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat) : AbiSpec where
  stackNeed := 32 + 1680
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗
    KemKeyPairOwn (MallocngBlock γ) selfPtr .full ek dk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs
  post := fun _ _ =>
    ptsToUninit selfPtr 32 ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs

private theorem dropGlueKemKeyPairDeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (dropGlueKemKeyPairDeserSpec γ pl selfPtr ek dk gid0 ma0 m0 paF saF rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem dropGlueKemKeyPairDeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8)) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (dropGlueKemKeyPairDeserSpec γ pl selfPtr ek dk gid0 ma0 m0 paF saF rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem cli_drop_glue_kem_key_pair_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (selfPtr : BitVec 64) (ek dk : List (BitVec 8))
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKemKeyPairAtom.id) ctx
      (dropGlueKemKeyPairDeserSpec γ pl selfPtr ek dk gid0 ma0 m0 paF saF rp rs) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKemKeyPairAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_storesDrop hctx) (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven20 := hpl.hrm.no_veneers cliDropGlueKemKeyPairAtom.id 0x20
  have hven3c := hpl.hrm.no_veneers cliDropGlueKemKeyPairAtom.id 0x3c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKemKeyPairDeserSpec]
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
  sym_call (deps.pool.rust_dealloc_ok bufPtr 1568 gid0 ma0 m0 paF saF rp rs)
  sym_steps to 0x3c; sym_stack_free
  refine reaches_forget_pair16 rb0.x0 _ _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pair16 (rb0.x0 + 16#64) _ _
    (by rw [show (rb0.x0 + 16#64) + 8#64 = rb0.x0 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_step; sym_bind_regs rbTail
  exact reaches_finish_tail_dealloc_deser deps rb0 rbTail bufPtr_1 3168 gid0 ma0 m0 paF saF rp rs
    (32 + 1680) hsp0 (by omega) rfl (by dsimp only [rbTail]; prove_cs) ⟨‹bufPtr_1 ≠ 0#64›, rfl⟩ (by sep_frame)

private def dropGlueKyberPreKeyRecordDeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paF saF rp rs : Nat) : AbiSpec where
  stackNeed := 32 + 1680
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗
    SignedPreKeyRecordStructureOwn (MallocngBlock γ) selfPtr .full rec ∗
    DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs
  post := fun _ _ =>
    ptsToUninit selfPtr 88 ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs

private theorem dropGlueKyberPreKeyRecordDeserSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (dropGlueKyberPreKeyRecordDeserSpec γ pl selfPtr rec gid0 ma0 m0 paF saF rp rs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem dropGlueKyberPreKeyRecordDeserSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure) (gid0 ma0 m0 paF saF rp rs : Nat) :
    (dropGlueKyberPreKeyRecordDeserSpec γ pl selfPtr rec gid0 ma0 m0 paF saF rp rs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem cli_drop_glue_kyber_pre_key_record_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paF saF rp rs : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id) ctx
      (dropGlueKyberPreKeyRecordDeserSpec γ pl selfPtr rec gid0 ma0 m0 paF saF rp rs) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDropGlueKyberPreKeyRecordAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_storesDrop hctx) (by unfold CliStoresDropLoadedCtx; sep_cancel)
  have hven20 := hpl.hrm.no_veneers cliDropGlueKyberPreKeyRecordAtom.id 0x20
  have hven34 := hpl.hrm.no_veneers cliDropGlueKyberPreKeyRecordAtom.id 0x34
  have hven50 := hpl.hrm.no_veneers cliDropGlueKyberPreKeyRecordAtom.id 0x50
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dropGlueKyberPreKeyRecordDeserSpec]
  sym_open_inv [SignedPreKeyRecordStructureOwn]; subst ‹rb0.x0 = selfPtr›
  sym_stack_alloc 32; sym_steps to 0x0c
  -- Step 1: drop rec.publicKey at [x0] (`+0x0c..+0x24`, sets `x19 := x0` at `+0x10`)
  have hvec1 : ∀ (rbIn : MachineRegs),
      rbIn.sp = rb0.sp - 32#64 → rbIn.x0 = rb0.x0 → CsAboveX19 rb0 rbIn →
      ReachesAt onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id + 0x0c#64)
        (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id + 0x24#64)
        (ctx ∗ regsOwn rbIn ∗ StackBelow (rb0.sp - 32#64) 1680 ∗
          RustVecU8Own (MallocngBlock γ) rb0.x0 .full rec.publicKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb0.sp - 32#64 ∧ rb1.x19 = rb0.x0 ∧ CsAboveX19 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb0.sp - 32#64) 1680 ∗
          ptsToUninit rb0.x0 24 ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) := by
    intro rbIn hspI hx0I hcsI
    have hrI : rbIn = { rbIn with sp := rb0.sp - 32#64, x0 := rb0.x0 } := by
      cases rbIn; subst hspI hx0I; rfl
    rw [hrI]; dsimp only [ReachesAt]
    sym_open_inv [RustVecU8Own]
    sym_steps; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
      refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOut; sym_pack_post [rbOut]; prove_cs
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap rec.publicKey (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x20
      sym_call (deps.pool.rust_dealloc_ok bufPtr cap gid0 ma0 m0 paF saF rp rs)
      refine reaches_forget_vecHdr24 rb0.x0 _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOut; sym_pack_post [rbOut]; prove_cs
  -- Step 2: drop rec.privateKey at [x19 + 24..48] (`+0x24..+0x38`)
  have hvec2 : ∀ (rbIn : MachineRegs),
      rbIn.sp = rb0.sp - 32#64 → rbIn.x19 = rb0.x0 → CsAboveX19 rb0 rbIn →
      ReachesAt onExit (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id + 0x24#64)
        (pl.atomAddr cliDropGlueKyberPreKeyRecordAtom.id + 0x38#64)
        (ctx ∗ regsOwn rbIn ∗ StackBelow (rb0.sp - 32#64) 1680 ∗
          RustVecU8Own (MallocngBlock γ) (rb0.x0 + 24#64) .full rec.privateKey ∗
          DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs)
        (∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = rb0.sp - 32#64 ∧ rb2.x19 = rb0.x0 ∧ CsAboveX19 rb0 rb2⌝ ∗
          regsOwn rb2 ∗ StackBelow (rb0.sp - 32#64) 1680 ∗
          ptsToUninit (rb0.x0 + 24#64) 24 ∗ DeserHeap0 γ pl gid0 ma0 m0 paF saF rp rs) := by
    intro rbIn hspI hx19I hcsI
    have hrI : rbIn = { rbIn with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by
      cases rbIn; subst hspI hx19I; rfl
    rw [hrI]; dsimp only [ReachesAt]
    sym_open_inv [RustVecU8Own]
    rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]
    sym_steps; sym_branch hcap0
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0; subst hc0; simp only [↓reduceIte]
      refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
        (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOut; sym_pack_post [rbOut]; prove_cs
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap rec.privateKey (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x34
      sym_call (deps.pool.rust_dealloc_ok bufPtr cap gid0 ma0 m0 paF saF rp rs)
      refine reaches_forget_vecHdr24 (rb0.x0 + 24#64) _ _ _
        (by rw [show (rb0.x0 + 24#64) + 8#64 = rb0.x0 + 32#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbOut; sym_pack_post [rbOut]; prove_cs
  sym_bind_regs rb0c
  refine Cli.StoresDrop1.reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hvec1 rb0c rfl rfl (by prove_cs)) ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  refine Cli.StoresDrop1.reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (hvec2 rb1 hsp1 hx19_1 hcs1) ?_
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
    unpack_cs hcs2; sym_ret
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
    exact reaches_finish_tail_dealloc_deser deps rb0 rbTail bufPtr cap gid0 ma0 m0 paF saF rp rs
      (32 + 1680) hsp0 (by omega) rfl (by dsimp only [rbTail]; prove_cs) ⟨‹bufPtr ≠ 0#64›, rfl⟩ (by sep_frame)

attribute [local simp]
  dropGlueKemKeyPairDeserSpec_frameX16 dropGlueKemKeyPairDeserSpec_frameX30
  dropGlueKyberPreKeyRecordDeserSpec_frameX16 dropGlueKyberPreKeyRecordDeserSpec_frameX30

/-! ## Post-Loop Epilogue (`cliRunAtom + 0x233c..+0x2c84`) -/

private def cliRunSub233cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x233c }, align := 4,
  bytes := [
    0xe0#8, 0x83#8, 0x0c#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xcf#8, 0x40#8, 0xf9#8, 0x88#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x07#8, 0x59#8, 0xa9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x0c#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x0a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xe3#8, 0x40#8, 0xf9#8,
    0x88#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x87#8, 0x5b#8, 0xa9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x28#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x01#8, 0xf9#8, 0xe8#8, 0x0b#8, 0x01#8, 0xf9#8, 0xff#8, 0x0f#8, 0x01#8, 0xf9#8,
    0xb7#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xdb#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x02#8, 0x28#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x27#8, 0x04#8, 0x91#8, 0xe0#8, 0x17#8, 0x40#8, 0xf9#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8,
    0x00#8, 0xf1#8, 0xcf#8, 0x3c#8, 0xe8#8, 0x0f#8, 0x41#8, 0xf9#8, 0x02#8, 0x2b#8, 0x80#8, 0x52#8, 0xe0#8, 0x87#8, 0x81#8, 0x3d#8,
    0xe8#8, 0x13#8, 0x03#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xd7#8, 0x40#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8,
    0x4b#8, 0x45#8, 0x00#8, 0x54#8, 0xe1#8, 0xd7#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1c#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x25#8, 0x02#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x4, kind := .call26, target := .atom cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0 },
    { offset := 0x18, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x20, kind := .call26, target := .atom cliDropGlueKemKeyPairAtom.id 0, addend := 0 },
    { offset := 0x28, kind := .call26, target := .atom cliDropGlueKyberPreKeyRecordAtom.id 0, addend := 0 },
    { offset := 0x3c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x60, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xb0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub233cAtom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub233cAtom 0x233c = true := by decide

private theorem reaches_forget_idkp64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p : BitVec 64)
    (ik : IdentityKey) (sk : PrivateKey)
    (hperm : P ⊢ IdentityKeyPairAt p .full ik sk ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 64 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hunf : IdentityKeyPairAt p .full ik sk ⊢
      ptsTo p .full ik.publicKey.bytes.toList ∗ ptsTo (p + 32#64) .full sk.bytes.toList := by
    unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
    apply pure_sepConj_elim_left; intro _
    apply sepConj_mono
    · exact pure_sepConj_elim_left (fun _ => Entails.rfl)
    · exact pure_sepConj_elim_left (fun _ => Entails.rfl)
  sep_rw [hunf]
  refine reaches_forget_ptsTo p 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (p + 32#64) 32 (by sep_frame; exact Entails.rfl) (by simp) ?_
  exact reaches_merge_uninit p 32 32 (by decide) (by sep_perm) hk

private theorem keygen_frame_uninit_eq (spF : BitVec 64) :
    ptsToUninit spF 10736 =
      (ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗ ptsToUninit (spF + 0x30#64) 8 ∗
       ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
       ptsToUninit (spF + 0x1a0#64) 8 ∗ ptsToUninit (spF + 0x1a8#64) 8 ∗
       ptsToUninit (spF + 0x1b0#64) 8 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
       ptsToUninit (spF + 0x1c8#64) 4 ∗ ptsToUninit (spF + 0x1cc#64) 0x54 ∗
       ptsToUninit (spF + 0x220#64) 64 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
       ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗
       ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
       ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
       ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
       ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗
       ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20) := by
  rw [ptsToUninit_add (addr := spF) (m := 0x28) (n := 10696) (by decide),
      ptsToUninit_add (addr := spF + 0x28#64) (m := 8) (n := 10688) (by decide),
      ptsToUninit_add (addr := (spF + 0x28#64) + 8#64) (m := 8) (n := 10680) (by decide),
      ptsToUninit_add (addr := ((spF + 0x28#64) + 8#64) + 8#64) (m := 0x158) (n := 10336) (by decide),
      ptsToUninit_add (addr := (((spF + 0x28#64) + 8#64) + 8#64) + 0x158#64) (m := 16) (n := 10320) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x1a0#64) (m := 8) (n := 10312) (by decide),
      ptsToUninit_add (addr := (spF + 0x1a0#64) + 8#64) (m := 8) (n := 10304) (by decide),
      ptsToUninit_add (addr := ((spF + 0x1a0#64) + 8#64) + 8#64) (m := 8) (n := 10296) (by decide),
      ptsToUninit_add (addr := (((spF + 0x1a0#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 10280) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x1a0#64) + 8#64) + 8#64) + 8#64) + 16#64) (m := 4) (n := 10276) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x1a0#64) + 8#64) + 8#64) + 8#64) + 16#64) + 4#64) (m := 0x54) (n := 10192) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x220#64) (m := 64) (n := 10128) (by decide),
      ptsToUninit_add (addr := (spF + 0x220#64) + 64#64) (m := 0x40) (n := 10064) (by decide),
      ptsToUninit_add (addr := ((spF + 0x220#64) + 64#64) + 0x40#64) (m := 88) (n := 9976) (by decide),
      ptsToUninit_add (addr := (((spF + 0x220#64) + 64#64) + 0x40#64) + 88#64) (m := 8) (n := 9968) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x220#64) + 64#64) + 0x40#64) + 88#64) + 8#64) (m := 32) (n := 9936) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x220#64) + 64#64) + 0x40#64) + 88#64) + 8#64) + 32#64) (m := 88) (n := 9848) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := spF + 0x378#64) (m := 8) (n := 9840) (by decide),
      ptsToUninit_add (addr := (spF + 0x378#64) + 8#64) (m := 56) (n := 9784) (by decide),
      ptsToUninit_add (addr := ((spF + 0x378#64) + 8#64) + 56#64) (m := 32) (n := 9752) (by decide),
      ptsToUninit_add (addr := (((spF + 0x378#64) + 8#64) + 56#64) + 32#64) (m := 0xf8) (n := 9504) (by decide),
      ptsToUninit_add (addr := ((((spF + 0x378#64) + 8#64) + 56#64) + 32#64) + 0xf8#64) (m := 4736) (n := 4768) (by decide),
      ptsToUninit_add (addr := (((((spF + 0x378#64) + 8#64) + 56#64) + 32#64) + 0xf8#64) + 4736#64) (m := 3168) (n := 1600) (by decide),
      ptsToUninit_add (addr := ((((((spF + 0x378#64) + 8#64) + 56#64) + 32#64) + 0xf8#64) + 4736#64) + 3168#64) (m := 1568) (n := 0x20) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem run_keygen_epilogue_233c_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr x23Val x28Val : BitVec 64)
    (n : Nat) (idIk : IdentityKey) (idSk : PrivateKey)
    (spkRec lrRec : SignedPreKeyRecordStructure)
    (lrEk lrDk spkSig lrSig : List (BitVec 8))
    (st' : StoresState)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hlrSig : lrSig.length = 64) (hspkSig : spkSig.length = 64)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 4096 ≤ remCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr)
    (hx23 : rb.x23 = x23Val) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrSig ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        (∃ₛ w28 : BitVec 64,
          ptsToU64 (spF + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp
           else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat)) ∗
        (∃ₛ (cap23 : Nat) (ptr23 : BitVec 64),
          ⌜x23Val = BitVec.ofNat 64 cap23 ∧ cap23 < 2 ^ 63⌝ ∗
          ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
          (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (spF + 0x1cc#64) 0x54 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full idIk idSk ∗
        ptsToUninit (spF + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x320#64) .full lrRec ∗
        ptsToUninit (spF + 0x378#64) 8 ∗
        ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full st' ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub233cAtom.id) (startOff := 0x233c) hpl.hrm.no_veneers
  have v04 := hnv cliRunSub233cAtom.id 0x04
  have v18 := hnv cliRunSub233cAtom.id 0x18
  have v20 := hnv cliRunSub233cAtom.id 0x20
  have v28 := hnv cliRunSub233cAtom.id 0x28
  have v3c := hnv cliRunSub233cAtom.id 0x3c
  have v60 := hnv cliRunSub233cAtom.id 0x60
  have v70 := hnv cliRunSub233cAtom.id 0x70
  have v94 := hnv cliRunSub233cAtom.id 0x94
  have vb0 := hnv cliRunSub233cAtom.id 0xb0
  have hmc_ctx := hrm_to_memcpy hctx
  have hmc : ∀ (bs : List (BitVec 8)),
      AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).symAddr "memcpy")
        ctx (memcpyUninitSpec .full bs) := fun bs =>
    liftRunSymOk cliRunSub233cAtom 0x233c
      (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full bs hpl.hrm.sym_memcpy))
  have hdealloc : ∀ (ptr : BitVec 64) (req : Nat),
      AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).symAddr rustDeallocSym)
        ctx (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
    fun ptr req => liftRunSymOk cliRunSub233cAtom 0x233c
      (deps.pool.rust_dealloc_ok ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hdrop_kpk : ∀ (selfPtr : BitVec 64) (rec : SignedPreKeyRecordStructure),
      AbiCallOk onExit
        ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).atomAddr cliDropGlueKyberPreKeyRecordAtom.id)
        ctx (dropGlueKyberPreKeyRecordDeserSpec γ pl selfPtr rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
    fun selfPtr rec => liftRunAtomOk cliRunSub233cAtom 0x233c
      (cli_drop_glue_kyber_pre_key_record_deser_atom_ok deps selfPtr rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl hctx)
  have hdrop_kem : AbiCallOk onExit
      ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).atomAddr cliDropGlueKemKeyPairAtom.id)
      ctx (dropGlueKemKeyPairDeserSpec γ pl (spF + 0x300#64) lrEk lrDk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
    liftRunAtomOk cliRunSub233cAtom 0x233c
      (cli_drop_glue_kem_key_pair_deser_atom_ok deps (spF + 0x300#64) lrEk lrDk gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl hctx)
  -- Open existentials `w28`, `cap23`, `ptr23`, `lrSig`, `spkSig`
  sym_open_inv as ⟨w28, cap23, ptr23, hx23_eq, hcap23_63⟩
  have hunf_lrsig : RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrSig ⊢
      ∃ₛ lrSigPtr : BitVec 64,
        ⌜(spF + 0x190#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ lrSigPtr ≠ 0#64 ∧ lrSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (spF + 0x190#64) .full lrSigPtr ∗ ptsToU64 (spF + 0x198#64) .full 64#64 ∗
        ptsTo lrSigPtr .full lrSig ∗ MallocngBlock γ lrSigPtr 64 := by
    unfold RustBoxSliceOwn; rw [hlrSig]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  have hunf_spksig : RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ⊢
      ∃ₛ spkSigPtr : BitVec 64,
        ⌜(spF + 0x1b8#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧ spkSigPtr ≠ 0#64 ∧ spkSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (spF + 0x1b8#64) .full spkSigPtr ∗ ptsToU64 (spF + 0x1c0#64) .full 64#64 ∗
        ptsTo spkSigPtr .full spkSig ∗ MallocngBlock γ spkSigPtr 64 := by
    unfold RustBoxSliceOwn; rw [hspkSig]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  sep_rw [hunf_lrsig]
  sym_open_inv as ⟨lrSigPtr, _, _, hlrSig_ne, _⟩
  sep_rw [hunf_spksig]
  sym_open_inv as ⟨spkSigPtr, _, _, hspkSig_ne, _⟩
  refine reaches_forget_ptsTo lrSigPtr 64 (by sep_frame; exact Entails.rfl) hlrSig ?_
  refine reaches_forget_ptsTo spkSigPtr 64 (by sep_frame; exact Entails.rfl) hspkSig ?_
  refine reaches_forget_u32 (spF + 0x1c8#64) (BitVec.ofNat 32 n) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_idkp64 (spF + 0x220#64) idIk idSk (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x23 := BitVec.ofNat 64 cap23, x28 := x28Val } := by
    cases rb; dsimp only at hsp hx19 hx23 hx28; rw [hsp, hx19, hx23, hx23_eq, hx28]
  rw [hrb]
  -- Split `spF + 0x1cc` (0x54 = 0x3c + 24) and `spF + 0x4d0` (4736 = 320 + 16 + 8 + 4392)
  have hsplit_1cc : ptsToUninit (spF + 0x1cc#64) 0x54 ⊢
      (ptsToUninit (spF + 0x1cc#64) 0x3c ∗ ptsToUninit (spF + 0x208#64) 8 ∗
       ptsToUninit (spF + 0x210#64) 8 ∗ ptsToUninit (spF + 0x218#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x1cc#64) (m := 0x3c) (n := 24) (by decide),
        ptsToUninit_add (addr := (spF + 0x1cc#64) + 0x3c#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := ((spF + 0x1cc#64) + 0x3c#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hsplit_4d0 : ptsToUninit (spF + 0x4d0#64) 4736 ⊢
      (ptsToUninit (spF + 0x4d0#64) 320 ∗ ptsToUninit (spF + 0x610#64) 16 ∗
       ptsToUninit (spF + 0x620#64) 8 ∗ ptsToUninit (spF + 0x628#64) 4392) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 320) (n := 4416) (by decide),
        ptsToUninit_add (addr := (spF + 0x4d0#64) + 320#64) (m := 16) (n := 4400) (by decide),
        ptsToUninit_add (addr := ((spF + 0x4d0#64) + 320#64) + 16#64) (m := 8) (n := 4392) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hsplit_1cc]
  sep_rw [hsplit_4d0]
  -- Detach `StoresOwn` into `bs320`
  sep_rw [storesOwn_detach pl (MallocngBlock γ) storesPtr st']
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro bs320
  apply Reaches.assert_pure (φ := storesPtr.toNat + 320 ≤ 2 ^ 64 ∧ bs320.length = 320)
    (by sep_cancel); rintro ⟨_, hbs320⟩
  -- Enter `cliRunSub233cAtom`
  refine reaches_enter_cliRunSub cliRunSub233cAtom 0x233c 0x00 cliRunSub233cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `drop_glue::<KyberPreKeyRecord>(sp + 0x320)` (`lrRec`)
  sym_steps to 0x04
  sym_call (hdrop_kpk (spF + 0x320#64) lrRec)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 2. `dealloc(lrSigPtr, 64, 1)`
  sym_steps to 0x10
  have hpair_lr := ptsToU64_pair_eq (spF + 0x190#64) lrSigPtr 64#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_lr
  sep_rw [Entails.of_eq hpair_lr]
  sym_steps to 0x18
  sym_call (hdealloc lrSigPtr 64)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x190#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [Arm64.leBytes64]) ?_
  -- 3. `drop_glue::<kem::KeyPair>(sp + 0x300)` (`lrKemKeyPair`)
  sym_steps to 0x20
  sym_call hdrop_kem
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 4. `drop_glue::<KyberPreKeyRecord>(sp + 0x2a0)` (`spkRec`)
  sym_steps to 0x28
  sym_call (hdrop_kpk (spF + 0x2a0#64) spkRec)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 5. `dealloc(spkSigPtr, 64, 1)`
  sym_steps to 0x34
  have hpair_spk := ptsToU64_pair_eq (spF + 0x1b8#64) spkSigPtr 64#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_spk
  sep_rw [Entails.of_eq hpair_spk]
  sym_steps to 0x3c
  sym_call (hdealloc spkSigPtr 64)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x1b8#64) 16 (by sep_frame; exact Entails.rfl)
    (by simp [Arm64.leBytes64]) ?_
  -- 6. Write empty `Vec` `[0, 1, 0]` to `[sp + 0x208..0x220]` and optionally dealloc `(ptr23, cap23)`
  sym_steps to 0x50
  sym_bind_regs rb23
  have htail64 : ∀ (rbIn : MachineRegs),
      rbIn.sp = spF → rbIn.x19 = storesPtr → rbIn.x28 = x28Val → RunSimdSaved rb0 rbIn →
      Reaches onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c).atomAddr cliRunSub233cAtom.id + 0x64#64)
        (ctx ∗ CodeAtomLoaded cliRunSub233cAtom (shiftAtomPl pl cliRunAtom.id cliRunSub233cAtom.id 0x233c) ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbIn ∗ StackBelow spF remCap ∗
          ptsToUninit sretPtr 344 ∗
          ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗
          ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
          ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
          ptsToU64 (spF + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp
           else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) ∗
          ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
          ptsToUninit (spF + 0x1b8#64) 16 ∗ ptsToUninit (spF + 0x1c8#64) 4 ∗
          ptsToUninit (spF + 0x1cc#64) 0x3c ∗
          ptsToU64 (spF + 0x208#64) .full 0#64 ∗ ptsToU64 (spF + 0x210#64) .full 1#64 ∗
          ptsToU64 (spF + 0x218#64) .full 0#64 ∗
          ptsToUninit (spF + 0x220#64) 64 ∗ ptsToUninit (spF + 0x260#64) 0x40 ∗
          ptsToUninit (spF + 0x2a0#64) 88 ∗ ptsToUninit (spF + 0x2f8#64) 8 ∗
          ptsToUninit (spF + 0x300#64) 32 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
          ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 56 ∗
          ptsToUninit (spF + 0x3b8#64) 32 ∗ ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
          ptsToUninit (spF + 0x4d0#64) 320 ∗ ptsToUninit (spF + 0x610#64) 16 ∗
          ptsToUninit (spF + 0x620#64) 8 ∗ ptsToUninit (spF + 0x628#64) 4392 ∗
          ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
          ptsToUninit (spF + 0x29d0#64) 0x20 ∗
          ptsTo storesPtr .full bs320 ∗ StoresDetached pl (MallocngBlock γ) st' bs320 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (fun pc => ⌜pc = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
          ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
            CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
            ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗
            CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
    intro rbIn hspI hx19I hx28I hsimdI
    have hrI : rbIn = { rbIn with sp := spF, x19 := storesPtr, x28 := x28Val } := by
      cases rbIn; dsimp only at hspI hx19I hx28I; rw [hspI, hx19I, hx28I]
    rw [hrI]
    have h4d0_bnd : (spF + 0x4d0#64).toNat + 344 ≤ 2 ^ 64 := by bv_omega
    -- 7. `memcpy(sp + 0x4d0, storesPtr, 320)`
    sym_steps to 0x70
    have hmc1_p : bs320.length = (320#64 : BitVec 64).toNat ∧
        (spF + 0x4d0#64).toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        storesPtr.toNat + (320#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨hbs320, by change (spF + 0x4d0#64).toNat + 320 ≤ 2 ^ 64; omega, hstores⟩
    sym_call (hmc bs320)
    have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
    refine reaches_forget_ptsTo storesPtr 320 (by sep_frame; exact Entails.rfl) hbs320 ?_
    -- 8. Copy empty `Vec` header `[0, 1, 0]` to `[sp + 0x610..0x628]` and `memcpy(sretPtr, sp + 0x4d0, 344)`
    have hpair_vec := ptsToU64_pair_eq (spF + 0x208#64) 0#64 1#64
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_vec
    sep_rw [Entails.of_eq hpair_vec]
    sym_steps to 0x94
    refine reaches_forget_ptsTo (spF + 0x208#64) 16 (by sep_frame; exact Entails.rfl)
      (by simp [Arm64.leBytes64]) ?_
    refine reaches_forget_ptsTo (spF + 0x218#64) 8 (by sep_frame; exact Entails.rfl)
      (by simp [Arm64.leBytes64]) ?_
    refine reaches_merge_uninit (spF + 0x208#64) 16 8 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x1cc#64) 0x3c 24 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    let bsVec24 : List (BitVec 8) := Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64 ++ Arm64.leBytes64 0#64
    let bs344 : List (BitVec 8) := bs320 ++ bsVec24
    have hbs344 : bs344.length = 344 := by simp [bs344, bsVec24, hbs320, Arm64.leBytes64]
    have hq0_eq : Arm64.leBytes128 18446744073709551616#128 =
        Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64 := by decide
    have hjoin344 : (ptsTo (spF + 0x4d0#64) .full bs320 ∗
        ptsTo (spF + 0x610#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64) ∗
        ptsTo (spF + 0x620#64) .full (Arm64.leBytes64 0#64)) ⊢
        ptsTo (spF + 0x4d0#64) .full bs344 := by
      apply Entails.of_eq; dsimp only [bs344, bsVec24]; symm
      rw [ptsTo_append (addr := spF + 0x4d0#64) (by simp [hbs320, Arm64.leBytes64]), hbs320,
          show (spF + 0x4d0#64) + BitVec.ofNat 64 320 = spF + 0x610#64 by bv_omega,
          ptsTo_append (addr := spF + 0x610#64) (by simp [Arm64.leBytes64]),
          show (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 1#64).length = 16 from rfl,
          show (spF + 0x610#64) + BitVec.ofNat 64 16 = spF + 0x620#64 by bv_omega]
    rw [hq0_eq]
    sep_rw [hjoin344]
    have hmc2_p : bs344.length = (344#64 : BitVec 64).toNat ∧
        sretPtr.toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        (spF + 0x4d0#64).toNat + (344#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
      ⟨hbs344, hsret, h4d0_bnd⟩
    sym_call (hmc bs344)
    have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
    refine reaches_forget_ptsTo (spF + 0x4d0#64) 344 (by sep_frame; exact Entails.rfl) hbs344 ?_
    refine reaches_merge_uninit (spF + 0x4d0#64) 344 4392 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    -- Pack `CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', []))`
    have hsret320 : (sretPtr + 320#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have hpack_res : (ptsTo sretPtr .full bs344 ∗ StoresDetached pl (MallocngBlock γ) st' bs320) ⊢
        CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (st', [])) := by
      have hsp_sret : ptsTo sretPtr .full bs344 =
          (ptsTo sretPtr .full bs320 ∗
           ptsToU64 (sretPtr + 320#64) .full 0#64 ∗
           ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗
           ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) := by
        dsimp only [ptsToU64, bs344, bsVec24]
        rw [ptsTo_append (addr := sretPtr) (by simp [hbs320, Arm64.leBytes64]), hbs320,
            ptsTo_append (addr := sretPtr + 320#64) (by simp [Arm64.leBytes64]),
            ptsTo_append (addr := sretPtr + 320#64) (by simp [Arm64.leBytes64])]
        simp only [List.length_append, len_leBytes64, Nat.reduceAdd,
          BitVec.add_assoc, BitVec.reduceAdd, Carbon.sepConj_assoc]
      rw [hsp_sret]; unfold CliRunResultOwn
      refine pure_sepConj_intro_left hsret ?_
      have hre_st := storesOwn_reattach pl (MallocngBlock γ) (dst := sretPtr) (st := st') (bs320 := bs320) (by omega)
      have hre_vec : (ptsToU64 (sretPtr + 320#64) .full 0#64 ∗
          ptsToU64 ((sretPtr + 320#64) + 8#64) .full 1#64 ∗
          ptsToU64 ((sretPtr + 320#64) + 16#64) .full 0#64) ⊢
          RustVecU8Own (MallocngBlock γ) (sretPtr + 320#64) .full [] := by
        unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        refine pure_sepConj_intro_left ⟨hsret320, by decide, by decide, by decide, by decide⟩ ?_
        simp only [List.length_nil, ↓reduceIte]; sep_cancel
      sep_rw [hre_st]; sep_rw [hre_vec]; sep_cancel
    sep_rw [hpack_res]
    refine reaches_forget_u64 (spF + 0x28#64) sretPtr (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x1b0#64) ptr23 (by sep_frame; exact Entails.rfl) ?_
    -- 9. `ldr x8, [sp, #0x1a8]; cmp x8, #1; b.lt +0x2c84` (else `dealloc(x28, w28, 1); b +0x2c84`)
    sym_steps to 0xa0
    sym_branch hlt
    · simp only [hlt, ↓reduceIte]
      refine reaches_forget_u64 (spF + 0x1a8#64) w28 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_exit_cliRunSub_bv cliRunSub233cAtom 0x233c 0x948#64 0x2c84#64 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbFin
      refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rbFin)
      refine pure_sepConj_intro_left ⟨rfl, hsimdI⟩ ?_
      rw [keygen_frame_uninit_eq spF]; sep_cancel
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      sym_open_inv as ⟨hx28_ne⟩
      sym_steps to 0xb0
      sym_call (hdealloc x28Val w28.toNat)
      have hsimdI := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimdI
      sym_steps to 0x948
      refine reaches_forget_u64 (spF + 0x1a8#64) w28 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_exit_cliRunSub_bv cliRunSub233cAtom 0x233c 0x948#64 0x2c84#64 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbFin
      refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
      refine pure_sepConj_intro_left rfl ?_
      refine Entails.trans ?_ (sepExists_intro _ rbFin)
      refine pure_sepConj_intro_left ⟨rfl, hsimdI⟩ ?_
      rw [keygen_frame_uninit_eq spF]; sep_cancel
  -- Branch `cbz x23, +0x64`
  sym_branch hcbz23
  · have hcap0 : cap23 = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz23
    subst hcap0; simp only [↓reduceIte]
    sym_bind_regs rbJ
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (htail64 rbJ rfl rfl rfl hsimd)
  · have hcap_ne : cap23 ≠ 0 := fun h0 => by subst h0; simp at hcbz23
    simp only [hcap_ne, ↓reduceIte]
    sym_open_inv as ⟨hptr23_ne⟩
    sym_steps to 0x60
    sym_call (hdealloc ptr23 cap23)
    have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
    sym_bind_regs rbJ
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_cancel) (htail64 rbJ rfl rfl rfl hsimd)

/-! ## Shared Prelude Helpers (Clamping, `CoinsState`, `.rodata`, `Vec` Packing) -/

attribute [local simp]
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchetCoinsNextU32Spec_frameX16 ratchetCoinsNextU32Spec_frameX30
  x25519PublicFromStaticCallSpec_frameX16 x25519PublicFromStaticCallSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  addressTextDeserSpec_frameX16 addressTextDeserSpec_frameX30
  dirPutStrDeserSpec_frameX16 dirPutStrDeserSpec_frameX30
  identityKeyPairSerializeDeserSpec_frameX16 identityKeyPairSerializeDeserSpec_frameX30
  publicKeySerializeDeserSpec_frameX16 publicKeySerializeDeserSpec_frameX30
  privateKeySerializeDeserSpec_frameX16 privateKeySerializeDeserSpec_frameX30
  curvePubKeySerdeDeserSpec_frameX16 curvePubKeySerdeDeserSpec_frameX30

private theorem hrm_to_coins {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ CliAllLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_hrm h) (by unfold CliHrmLoadedCtx; sep_cancel)

private theorem hrm_ro_17 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_17Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro54_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = keygenAddressFileBytes := by decide

private theorem ro17_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_17Atom.bytes = idKeyPairFileBytes := by decide

private theorem ro13_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes := by decide

private theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hdrop_len : (bs.drop 16).length ≤ 16 := by simp [hlen]
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le hdrop_len, List.take_append_drop]
  have h0 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16 := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  have hlen0 : ((bs.drop 0).take 16).length = 16 := by simp [hlen]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, hlen0, ← h0, ← h16] at happ
  exact happ

private theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have hd : (bs.drop 16).length ≤ 16 := by simp [hlen]
  rw [List.take_of_length_le hd, List.take_append_drop]

private theorem clamp_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      (clampScalar ⟨raw, h32⟩).toList =
        [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8))
    (b31 : BitVec 8) (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [h30, show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at s2
  rw [List.append_assoc, s1, s2]
  rfl

private theorem clamp_bfxil_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
            BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clamp_and_f8_u8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 1065151889656#64))) =
      b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clampScalar_idem (v : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar v) = clampScalar v := by
  rcases v with ⟨raw, h32⟩
  rcases clamp_split32 h32 with ⟨b0, mid30, b31, hmid30, hraw_eq, hcl_eq⟩
  apply Subtype.ext
  have hcl32 : (clampScalar ⟨raw, h32⟩).toList.length = 32 := (clampScalar ⟨raw, h32⟩).2
  rcases clamp_split32 hcl32 with ⟨c0, cmid, c31, hcmid, hceq, hc2⟩
  change (clampScalar ⟨(clampScalar ⟨raw, h32⟩).toList, hcl32⟩).toList = (clampScalar ⟨raw, h32⟩).toList
  rw [hc2]
  have hjoin : [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] =
      [c0] ++ cmid ++ [c31] := hcl_eq.symm.trans hceq
  have hc0 : c0 = b0 &&& 0xf8#8 := by
    have := congrArg (fun l => l.getD 0 0#8) hjoin
    simpa [List.getD] using this.symm
  have hc31 : c31 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
    have := congrArg (fun l => l.getD 31 0#8) hjoin
    simp [List.getD, hmid30, hcmid] at this
    exact this.symm
  have hcm : cmid = mid30 := by
    have := congrArg (fun l => (l.drop 1).take 30) hjoin
    simp [hmid30, hcmid] at this
    exact this.symm
  rw [hc0, hc31, hcm, hcl_eq]
  have hb0 : (b0 &&& 0xf8#8) &&& 0xf8#8 = b0 &&& 0xf8#8 := by
    rw [BitVec.and_assoc]; rfl
  have hb31 : (((b31 &&& 0x7f#8) ||| 0x40#8) &&& 0x7f#8) ||| 0x40#8 = (b31 &&& 0x7f#8) ||| 0x40#8 := by
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  rw [hb0, hb31]

private theorem coinsDraw_eq_tapeSliceVec (tape : List (BitVec 8)) (off len : Nat) :
    (coinsDraw (tape.drop off) len).1 = (tapeSliceVec tape off len).toList := by
  dsimp only [coinsDraw, tapeSliceVec, toByteVec, List.Vector.toList]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_append, List.length_take, List.getElem_take,
      List.getElem_replicate, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases hi : i < (tape.drop off).length
    · simp only [List.length_drop] at hi
      have htake_len : i < ((tape.drop off).take len).length := by simp; omega
      rw [List.getElem?_eq_getElem htake_len]
      simp [hi, h2]
    · simp only [List.length_drop] at hi
      have hge : ((tape.drop off).take len).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hge]
      simp [hi]

private theorem keygenCurveKeyPair_pub_eq (tape : List (BitVec 8)) (off : Nat) :
    x25519Pubkey (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).publicKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf realPEParams realCrypto x25519PubFromSecretRef
  dsimp only
  rw [clampScalar_idem]
  rfl

private theorem keygenCurveKeyPair_priv_eq (tape : List (BitVec 8)) (off : Nat) :
    (clampScalar (tapeSliceVec tape off 32)).toList =
      (keygenCurveKeyPair tape off).privateKey.bytes.toList := by
  unfold keygenCurveKeyPair keyPairOf
  dsimp only
  rw [clampScalar_idem]

private theorem leBytes32_eq_le32 (w : BitVec 32) : Arm64.leBytes32 w = le32 w := rfl

private theorem coinsDrawU32_eq_keygenRegId (tape : List (BitVec 8)) :
    (coinsDrawU32 (tape.drop 32)).1 = keygenRegId tape := by
  dsimp only [coinsDrawU32, keygenRegId, le32Val]
  have h4 := coinsDraw_eq_tapeSliceVec tape 32 4
  rw [h4]
  dsimp only [tapeSliceVec, toByteVec, List.Vector.toList, Arm64.word32OfBytesLE]
  have hget : ∀ k : Nat, k < 4 →
      ((List.range 4).map fun i => ((tape.drop 32).take 4).getD i 0#8).getD k 0#8 =
        ((tape.drop 32).take 4).getD k 0#8 := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  generalize ((tape.drop 32).take 4).getD 0 0#8 = b0
  generalize ((tape.drop 32).take 4).getD 1 0#8 = b1
  generalize ((tape.drop 32).take 4).getD 2 0#8 = b2
  generalize ((tape.drop 32).take 4).getD 3 0#8 = b3
  have hge : ∀ (b : BitVec 8) (k : Nat), 8 ≤ k → b.getLsbD k = false := fun b k hk => by
    have hlt : b.toNat < 2 ^ k := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hk)
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · rw [hge b0 i (by omega)]
      simp [h8, h16, show i - 8 < 8 by omega, show i < 24 by omega]
    · by_cases h24 : i < 24
      · rw [hge b0 i (by omega), hge b1 (i - 8) (by omega)]
        simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show i - 8 - 8 = i - 16 by omega,
          show i - 16 < 8 by omega]
      · rw [hge b0 i (by omega), hge b1 (i - 8) (by omega), hge b2 (i - 16) (by omega)]
        simp [h8, h16, h24, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
          show i - 8 - 8 - 8 = i - 24 by omega]
        rfl

private theorem coins_advance_merge (pl : LinkPlacement) (nextPtr : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8)) (m step : Nat) (hstep : m + step ≤ 2 ^ 64) :
    (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length) +
          BitVec.ofNat 64 (Nat.min (tape.drop m).length step))
        ((tape.drop m).drop (Nat.min (tape.drop m).length step))) =
    (ptsTo nextPtr dqTape (tape.take (Nat.min (m + step) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (m + step) tape.length))
        (tape.drop (m + step))) := by
  have hmin_add : Nat.min m tape.length + Nat.min (tape.drop m).length step =
      Nat.min (m + step) tape.length := by
    simp only [List.length_drop, Nat.min_def]; repeat (first | split | omega)
  have htake : tape.take (Nat.min m tape.length) ++
      (tape.drop m).take (Nat.min (tape.drop m).length step) =
      tape.take (Nat.min (m + step) tape.length) := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop, Nat.min_def]
      repeat (first | split | omega)
    · intro i h1 h2
      simp only [List.getElem_append, List.length_take, List.getElem_take, List.getElem_drop]
      by_cases hi : i < Nat.min m tape.length
      · simp [hi]
      · have hi_lt : i < tape.length := by
          simp only [List.length_take, Nat.min_def] at h2; repeat (first | split at h2 | omega)
        have hsub : m + (i - Nat.min m tape.length) = i := by
          simp only [Nat.min_def] at hi ⊢; repeat (first | split at hi | split | omega)
        simp [hi, hsub]
  have hdrop : (tape.drop m).drop (Nat.min (tape.drop m).length step) = tape.drop (m + step) := by
    rw [List.drop_drop]
    by_cases h : (tape.drop m).length ≤ step
    · simp only [Nat.min_def, h, ↓reduceIte]
      simp only [List.length_drop] at h ⊢
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    · simp only [Nat.min_def, h, ↓reduceIte]
  have hlen1 : (tape.take (Nat.min m tape.length)).length = Nat.min m tape.length := by
    simp only [List.length_take, Nat.min_def]; repeat (first | split | omega)
  have hsum_lt : (tape.take (Nat.min m tape.length)).length +
      ((tape.drop m).take (Nat.min (tape.drop m).length step)).length ≤ 2 ^ 64 := by
    simp only [List.length_take, List.length_drop, Nat.min_def]; repeat (first | split | omega)
  have hpts := ptsTo_append (addr := nextPtr) (dq := dqTape)
    (bs1 := tape.take (Nat.min m tape.length))
    (bs2 := (tape.drop m).take (Nat.min (tape.drop m).length step)) hsum_lt
  rw [hlen1, htake] at hpts
  rw [← sepConj_assoc, ← hpts, hdrop, BitVec.add_assoc, ← BitVec.ofNat_add, hmin_add]

private theorem reaches_coins_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (pl : LinkPlacement) (nextPtr : BitVec 64) (dqTape : Dfrac)
    (tape : List (BitVec 8)) (m step m' : Nat) (hm' : m + step = m') (hstep : m' ≤ 2 ^ 64)
    (hperm : P ⊢
      (ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
       ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
         ((tape.drop m).take (min (tape.drop m).length step)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + min (tape.drop m).length step))
         ((tape.drop m).drop (min (tape.drop m).length step))) ∗ R)
    (hk : Reaches onExit pc
      (ptsTo nextPtr dqTape (tape.take (Nat.min m' tape.length)) ∗
       CoinsState pl dqTape
         (nextPtr + BitVec.ofNat 64 (Nat.min m' tape.length))
         (tape.drop m') ∗ R) post) :
    Reaches onExit pc P post := by
  subst hm'
  refine Reaches.mono_pre hperm ?_
  have hm := coins_advance_merge pl nextPtr dqTape tape m step hstep
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  change Reaches onExit pc
    ((ptsTo nextPtr dqTape (tape.take (Nat.min m tape.length)) ∗
      ptsTo (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length)) dqTape
        ((tape.drop m).take (Nat.min (tape.drop m).length step)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min m tape.length + Nat.min (tape.drop m).length step))
        ((tape.drop m).drop (Nat.min (tape.drop m).length step))) ∗ R) post
  rw [hm, sepConj_assoc]
  exact hk

private theorem pack_rustVecU8_exact {γ : GName} (hdrPtr bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen_pos : bs.length ≠ 0) (hlen63 : bs.length < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
      RustVecU8Own (MallocngBlock γ) hdrPtr .full bs := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlen63, hbuf_ne, hbuf_bnd⟩ ?_
  simp only [hlen_pos, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  sep_cancel

/-! ## Prelude Stage 1a (`cliRunAtom + 0x0220..+0x0354`) -/

private def cliRunSub0220Atom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x220 }, align := 4,
  bytes := [
    0x00#8, 0xe4#8, 0x00#8, 0x6f#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0x37#8, 0xe3#8, 0xc0#8, 0xa9#8,
    0x36#8, 0x23#8, 0x40#8, 0xb9#8, 0x02#8, 0x04#8, 0x80#8, 0x52#8, 0xe0#8, 0x3b#8, 0x81#8, 0x3d#8, 0xe0#8, 0x37#8, 0x81#8, 0x3d#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe9#8, 0xbf#8, 0x53#8, 0x39#8, 0xe8#8, 0x43#8, 0x53#8, 0x39#8, 0x0a#8, 0x08#8, 0x80#8, 0x52#8,
    0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x2a#8, 0x15#8, 0x00#8, 0x33#8, 0x08#8, 0x11#8, 0x1d#8, 0x12#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8,
    0xe8#8, 0x43#8, 0x13#8, 0x39#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8, 0xea#8, 0xbf#8, 0x13#8, 0x39#8, 0xe0#8, 0x37#8, 0xc1#8, 0x3d#8,
    0xe1#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xd7#8, 0x85#8, 0x3d#8, 0xe1#8, 0xdb#8, 0x85#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0xd7#8, 0xc5#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc5#8, 0x3d#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8,
    0xe0#8, 0x3f#8, 0x81#8, 0x3d#8, 0xe1#8, 0x43#8, 0x81#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x37#8, 0xc1#8, 0x3d#8,
    0xe1#8, 0x3b#8, 0xc1#8, 0x3d#8, 0xa0#8, 0x47#8, 0x00#8, 0xd1#8, 0xe2#8, 0x43#8, 0xc1#8, 0x3d#8, 0xe0#8, 0x07#8, 0x11#8, 0xad#8,
    0xe0#8, 0x3f#8, 0xc1#8, 0x3d#8, 0xe0#8, 0x0b#8, 0x12#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x03#8, 0x00#8, 0x2a#8,
    0xe0#8, 0x43#8, 0x13#8, 0x91#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8,
    0x21#8, 0x00#8, 0x00#8, 0x91#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe2#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x83#8, 0x08#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x6b#8, 0x02#8, 0xf9#8,
    0xe3#8, 0x43#8, 0x13#8, 0x91#8, 0x22#8, 0x02#8, 0x80#8, 0x52#8, 0xe0#8, 0x6f#8, 0x02#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
    0xe1#8, 0x73#8, 0x02#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x00#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xc0#8, 0x50#8, 0x01#8, 0xb4#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xe0#8, 0x6f#8, 0x02#8, 0xf9#8, 0x01#8, 0x00#8, 0x00#8, 0x90#8,
    0x21#8, 0x00#8, 0x00#8, 0x91#8, 0x1a#8, 0x00#8, 0x00#8, 0xb9#8, 0xe3#8, 0x43#8, 0x13#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
    0xe2#8, 0x01#8, 0x80#8, 0x52#8, 0xf6#8, 0xcb#8, 0x01#8, 0xb9#8, 0xe8#8, 0x6b#8, 0x02#8, 0xf9#8, 0xe8#8, 0x73#8, 0x02#8, 0xf9#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x20, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore10fill_bytes" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "_RNvMNtNtCsam87zzszM7h_14libsignal_core5curve10curve25519NtB2_10PrivateKey23derive_public_key_bytes" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "_RNvXCsc0EQJte0mPO_21libsignal_cli_ratchetNtB2_5CoinsNtCsCC5MGTixzh_9rand_core7RngCore8next_u32" false, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .atom rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id 0, addend := 0 },
    { offset := 0xac, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0xb0, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0, addend := 0 },
    { offset := 0xc0, kind := .call26, target := .atom rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id 0, addend := 0 },
    { offset := 0xc8, kind := .call26, target := .sym "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPair9serialize" false, addend := 0 },
    { offset := 0xe4, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_17Atom.id 0, addend := 0 },
    { offset := 0xe8, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_17Atom.id 0, addend := 0 },
    { offset := 0xec, kind := .call26, target := .atom rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id 0, addend := 0 },
    { offset := 0xf0, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0xfc, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x10c, kind := .adrpHi21, target := .atom lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0, addend := 0 },
    { offset := 0x110, kind := .addLo12, target := .atom lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0, addend := 0 },
    { offset := 0x130, kind := .call26, target := .atom rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub0220Atom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub0220Atom 0x0220 = true := by decide

private def stage1aPhys (nameLen : Nat) : Nat :=
  addressTextPoolPhys nameLen + dirPutStrPoolPhys 7 0 +
  ID_KP_SER_POOL_PHYS + dirPutStrPoolPhys 17 1 +
  poolAllocPhys 4 + dirPutStrPoolPhys 15 2

private def stage1aSlots (nameLen : Nat) : Nat :=
  addressTextPoolSlots6400 nameLen + dirPutStrPoolSlots6400 7 0 +
  ID_KP_SER_POOL_SLOTS6400 + dirPutStrPoolSlots6400 17 1 +
  poolAllocSlots6400 4 + dirPutStrPoolSlots6400 15 2

private theorem idKpSer_len_ne_zero (pk : PublicKey) (sk : PrivateKey) :
    (IdentityKeyPairStructure.encode ⟨pk.serialize, sk.bytes.toList⟩).length ≠ 0 := by
  unfold IdentityKeyPairStructure.encode CryptoVerification.RecordCodecs.encodeProto3BytesField
  have hpk_ne : pk.serialize ≠ [] := by
    intro h; have := congrArg List.length h; simp [PublicKey.serialize] at this
  have hsk_ne : sk.bytes.toList ≠ [] := by
    intro h; have hlen : sk.bytes.toList.length = 0 := by rw [h]; rfl
    have h32 : sk.bytes.toList.length = 32 := sk.bytes.2; omega
  simp [hpk_ne, hsk_ne, CryptoVerification.LibsignalProtoCodec.encodeBytesField]

private theorem run_prelude_0220_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr callPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hname : meName.length ≤ 8180)
    (hphys : stage1aPhys meName.length ≤ remPhys)
    (hslots : stage1aSlots meName.length ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0220#64)
      (pl.atomAddr cliRunAtom.id + 0x0354#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
        ptsToUninit (spF + 0x1c8#64) 4 ∗
        ptsToUninit (spF + 0x220#64) 64 ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        CoinsState pl dqTape nextPtr tape ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (cap23 : Nat) (ptr23 : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x24 = ptr23 ∧
          rb1.x26.truncate 32 = regId ∧ rb1.x27 = spF + 0x1750#64 ∧
          rb1.x28 = rb.x28 ∧ cap23 < 2 ^ 63 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit callPtr 56 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full
          [(keygenAddressFileBytes, addressTextBytes meName meDev),
           (idKeyPairFileBytes,
             IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
           (regIdFileBytes, le32 regId)] ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x4d0#64) 64 ∗
        ptsToUninit (spF + 0x1750#64) 32 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 36 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 36 tape.length)) (tape.drop 36) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage1aPhys meName.length) (remSlots - stage1aSlots meName.length)) := by
  dsimp only; unfold ReachesAt
  have hcoins := hrm_to_coins hctx
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub0220Atom.id) (startOff := 0x0220) hpl.hrm.no_veneers
  have v20 := hnv cliRunSub0220Atom.id 0x20; have v5c := hnv cliRunSub0220Atom.id 0x5c
  have v78 := hnv cliRunSub0220Atom.id 0x78; have v98 := hnv cliRunSub0220Atom.id 0x98
  have va8 := hnv cliRunSub0220Atom.id 0xa8; have vc0 := hnv cliRunSub0220Atom.id 0xc0
  have vc8 := hnv cliRunSub0220Atom.id 0xc8; have vec := hnv cliRunSub0220Atom.id 0xec
  have vf0 := hnv cliRunSub0220Atom.id 0xf0; have vfc := hnv cliRunSub0220Atom.id 0xfc
  have v130 := hnv cliRunSub0220Atom.id 0x130
  have hro54_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0220 (by decide)
  have hro17_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_17Atom.id = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_17Atom.id 0x0220 (by decide)
  have hro13_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub0220Atom.id 0x0220).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_13Atom.id = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0220Atom.id lanon_003f00a79e91920624d59726495b7b90_13Atom.id 0x0220 (by decide)
  -- Extract `.rodata` slices for `"address"`, `"identity-key-pair"`, `"registration-id"`
  have hro54 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat + 7 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded keygenAddressFileBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_54 hctx); rw [ro54_bytes_eq] at h; exact h
  have hro17 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id).toNat + 17 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id) .discarded idKeyPairFileBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_17 hctx); rw [ro17_bytes_eq] at h; exact h
  have hro13 : ctx ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes := by
    have h := extract_ro_pts_bnd (hrm_ro_13 hctx); rw [ro13_bytes_eq] at h; exact h
  have hctx_ro : ctx ⊢ ctx ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat + 7 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded keygenAddressFileBytes) ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id).toNat + 17 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id) .discarded idKeyPairFileBytes) ∗
      (⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat + 15 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes) := by
    refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono_right _ ?_)
    refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono hro54 ?_)
    refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (sepConj_mono hro17 hro13)
  sep_rw [hctx_ro]
  sym_open_inv as ⟨hro54_bnd, hro17_bnd, hro13_bnd⟩
  -- Unpack `CliCallOwn` to expose `cap23`, `ptr23`, `n` for `ldp`/`ldr`
  dsimp only [CliCallOwn, CliAddressOwn]
  sym_open_inv as ⟨tail12, pad7, hcall56, htail12, haddr32, hpad7⟩
  have hunf_vec : RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) .full meName ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(callPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ meName.length ≤ cap ∧ cap < 2 ^ 63 ∧
         bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 ((callPtr + 8#64) + 8#64) .full bufPtr ∗
        ptsToU64 ((callPtr + 8#64) + 16#64) .full (BitVec.ofNat 64 meName.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full meName ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 meName.length) (cap - meName.length) ∗
           MallocngBlock γ bufPtr cap) := by
    unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl
  sep_rw [hunf_vec]
  sym_open_inv as ⟨cap23, ptr23, hvec24, hme_le, hcap23_63, hptr23_ne, hptr23_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x25 := callPtr, x27 := spF + 0x1750#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx25 hx27
    rw [hsp, hfp, hx19, hx20, hx21, hx25, hx27]
  rw [hrb]
  have hpair_call := ptsToU64_pair_eq (callPtr + 8#64) (BitVec.ofNat 64 cap23) ptr23
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair_call
  have hsplit_4d0 : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 16 ∗ ptsToUninit (spF + 0x4e0#64) 16 ∗
       ptsToUninit (spF + 0x4f0#64) 16 ∗ ptsToUninit (spF + 0x500#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 16) (n := 48) (by decide),
        ptsToUninit_add (addr := (spF + 0x4d0#64) + 16#64) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := ((spF + 0x4d0#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hsplit_4d0]
  sep_rw [Entails.of_eq hpair_call]
  refine reaches_enter_cliRunSub cliRunSub0220Atom 0x0220 0x00 cliRunSub0220Atom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `ldp x23, x24, [x25, #8]!`, `ldr w22`, zero `[sp+0x4d0..0x4f0)`, `Coins::fill_bytes(32)`
  sym_steps to 0x20
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h4d0_32 : (spF + 0x4d0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have h1750_32 : (spF + 0x1750#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hfill := liftRunSymOk cliRunSub0220Atom 0x0220
    (ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape (spF + 0x4d0#64) nextPtr 32 tape hpl.coins hcoins)
  sym_call hfill
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 2. Clamp 32 bytes in `[sp+0x4d0..0x4f0)`, copy to `[sp+0x1750..0x1770)`, `derive_public_key_bytes`
  let raw0 : List (BitVec 8) := (coinsDraw tape 32).1
  have hraw0_32 : raw0.length = 32 := coinsDraw_fst_length tape 32
  have hraw0_eq : raw0 = (tapeSliceVec tape 0 32).toList := by
    simpa [raw0] using coinsDraw_eq_tapeSliceVec tape 0 32
  let cl0Vec : List.Vector (BitVec 8) 32 := clampScalar (tapeSliceVec tape 0 32)
  let cl0 : List (BitVec 8) := cl0Vec.toList
  have hcl0_32 : cl0.length = 32 := cl0Vec.2
  have hraw0_sub : (⟨raw0, hraw0_32⟩ : List.Vector (BitVec 8) 32) = tapeSliceVec tape 0 32 :=
    Subtype.ext hraw0_eq
  rcases clamp_split32 hraw0_32 with ⟨b0, mid30, b31, hmid30, hraw_sp, hcl_sp⟩
  rw [hraw0_sub] at hcl_sp
  have hraw_pts : ptsTo (spF + 0x4d0#64) .full raw0 ⊢
      (ptsToU8 (spF + 0x4d0#64) .full b0 ∗ ptsTo (spF + 0x4d1#64) .full mid30 ∗
       ptsToU8 (spF + 0x4ef#64) .full b31) := by
    rw [hraw_sp, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hraw_pts]
  sym_steps to 0x4c
  rw [clamp_bfxil_u8 b31, clamp_and_f8_u8 b0]
  have hcl_pts : (ptsToU8 (spF + 0x4d0#64) .full (b0 &&& 0xf8#8) ∗
      ptsTo (spF + 0x4d1#64) .full mid30 ∗
      ptsToU8 (spF + 0x4ef#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) ⊢
      ptsTo (spF + 0x4d0#64) .full cl0 := by
    dsimp only [cl0, cl0Vec]
    rw [hcl_sp, ptsTo_split_1_30_1 _ (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hcl_pts]
  have hcl_split : ptsTo (spF + 0x4d0#64) .full cl0 ⊢
      (ptsToU128 (spF + 0x4d0#64) .full (Arm64.word128OfBytesLE cl0 0) ∗
       ptsToU128 (spF + 0x4e0#64) .full (Arm64.word128OfBytesLE cl0 16)) := by
    rw [ptsTo_32_split_u128 (spF + 0x4d0#64) .full hcl0_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 32 ⊢
      (ptsToUninit (spF + 0x1750#64) 16 ∗ ptsToUninit (spF + 0x1760#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hcl_split]
  sep_rw [h1750_sp]
  sym_steps to 0x5c
  have h1750_join : (ptsToU128 (spF + 0x1750#64) .full (Arm64.word128OfBytesLE cl0 0) ∗
      ptsToU128 (spF + 0x1760#64) .full (Arm64.word128OfBytesLE cl0 16)) ⊢
      ptsTo (spF + 0x1750#64) .full cl0 := by
    rw [ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl0_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_join]
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (deps.crypto.derive_public_key_bytes_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full cl0))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 3. Copy `cl0` to `[sp+0x4f0..0x510)`, `StaticSecret::drop(sp+0x1750)`, store `IdentityKeyPairAt` at `sp+0x220`
  have h1750_sp2 : ptsTo (spF + 0x1750#64) .full cl0 ⊢
      (ptsToU128 (spF + 0x1750#64) .full (Arm64.word128OfBytesLE cl0 0) ∗
       ptsToU128 (spF + 0x1760#64) .full (Arm64.word128OfBytesLE cl0 16)) := by
    rw [ptsTo_32_split_u128 (spF + 0x1750#64) .full hcl0_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp2]
  sym_steps to 0x78
  sep_rw [h1750_join]
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (deps.crypto.static_secret_drop_ok (spF + 0x1750#64) cl0))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  have hpub0_eq : x25519Pubkey cl0 = (keygenCurveKeyPair tape 0).publicKey.bytes.toList :=
    keygenCurveKeyPair_pub_eq tape 0
  have hpub0_32 : (x25519Pubkey cl0).length = 32 := by rw [hpub0_eq]; exact (keygenCurveKeyPair tape 0).publicKey.bytes.2
  have hpub_sp : ptsTo (spF + 0x4d0#64) .full (x25519Pubkey cl0) ⊢
      (ptsToU128 (spF + 0x4d0#64) .full (Arm64.word128OfBytesLE (x25519Pubkey cl0) 0) ∗
       ptsToU128 (spF + 0x4e0#64) .full (Arm64.word128OfBytesLE (x25519Pubkey cl0) 16)) := by
    rw [ptsTo_32_split_u128 (spF + 0x4d0#64) .full hpub0_32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have h220_sp : ptsToUninit (spF + 0x220#64) 64 ⊢
      (ptsToUninit (spF + 0x220#64) 32 ∗ ptsToUninit (spF + 0x240#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 0x220#64) (m := 32) (n := 32) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hpub_sp]
  sep_rw [h220_sp]
  sym_steps to 0x98
  rw [leBytes128_pair_of_len32 hpub0_32, leBytes128_pair_of_len32 hcl0_32]
  have hpack_idkp : (ptsTo (spF + 0x220#64) .full (x25519Pubkey cl0) ∗
      ptsTo (spF + 0x240#64) .full cl0) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey := by
    dsimp only [cl0, cl0Vec]
    rw [hpub0_eq, keygenCurveKeyPair_priv_eq tape 0]
    unfold IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
    have hb64 : (spF + 0x220#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
    have hb32a : (spF + 0x220#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hb32b : (spF + 0x240#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left hb64
      (sepConj_mono (pure_sepConj_intro_left hb32a Entails.rfl) (pure_sepConj_intro_left hb32b Entails.rfl))
  sep_rw [hpack_idkp]
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4e0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x4f0#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (spF + 0x500#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 32 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 4. `Coins::next_u32` (`w26 = regId`)
  have hmin32 : min tape.length 32 = Nat.min 32 tape.length := Nat.min_comm _ _
  have hcoins32 : tape.drop (Nat.min 32 tape.length) = tape.drop 32 := by
    by_cases h : tape.length ≤ 32
    · have hm : Nat.min 32 tape.length = tape.length := by omega
      rw [hm, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
    · have hm : Nat.min 32 tape.length = 32 := by omega
      rw [hm]
  rw [hmin32, hcoins32]
  have hnext32 := liftRunSymOk cliRunSub0220Atom 0x0220
    (ratchet_coins_next_u32_sym_ok (onExit := onExit) dqTape
      (nextPtr + BitVec.ofNat 64 (Nat.min 32 tape.length)) (tape.drop 32) hpl.coins hcoins)
  sym_call hnext32
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hx0_reg⟩
  rw [hx0_reg]
  refine reaches_coins_merge pl nextPtr dqTape tape 32 4 36 (by decide) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- 5. `address_text(sp + 0x4d0, callPtr + 8)` via `Qp.half` borrow, then reclaim `callPtr` (`56` B) + `RawHeapBuf`
  have h4d0_24_40 : ptsToUninit (spF + 0x4d0#64) 64 ⊢
      (ptsToUninit (spF + 0x4d0#64) 24 ∗ ptsToUninit (spF + 0x4e8#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 40) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_24_40]
  sep_rw [Entails.of_eq hpair_call.symm]
  have hborrow_call : (ptsToU64 (callPtr + 8#64) .full (BitVec.ofNat 64 cap23) ∗
      ptsToU64 (callPtr + 16#64) .full ptr23 ∗
      ptsToU64 (callPtr + 24#64) .full (BitVec.ofNat 64 meName.length) ∗
      (if cap23 = 0 then emp
       else ptsTo ptr23 .full meName ∗
         ptsToUninit (ptr23 + BitVec.ofNat 64 meName.length) (cap23 - meName.length) ∗
         MallocngBlock γ ptr23 cap23) ∗
      ptsToU8 (callPtr + 32#64) .full meDev) ⊢
      CliAddressRef (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName meDev ∗
      VecHalfWitness (MallocngBlock γ) (callPtr + 8#64) cap23 ptr23 meName ∗
      ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev := by
    have hsplit_tail : (if cap23 = 0 then emp
        else ptsTo ptr23 .full meName ∗
          ptsToUninit (ptr23 + BitVec.ofNat 64 meName.length) (cap23 - meName.length) ∗
          MallocngBlock γ ptr23 cap23) ⊢
        ptsTo ptr23 .full meName ∗ VecU8Tail (MallocngBlock γ) cap23 ptr23 .full meName := by
      unfold VecU8Tail
      by_cases hc0 : cap23 = 0
      · subst hc0
        have hnil : meName = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; simp only [↓reduceIte, Carbon.ptsTo_nil, Carbon.emp_sepConj]; exact Entails.rfl
      · simp only [hc0, ↓reduceIte]; sep_cancel
    have hbv := rustVecU8_borrow_half (MallocngBlock γ) (hdrPtr := callPtr + 8#64)
      (bufPtr := ptr23) (cap := cap23) (bs := meName) hvec24 hme_le hcap23_63 hptr23_ne hptr23_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbv
    have hdev := ptsTo_half_split (callPtr + 32#64) [meDev]
    sep_rw [hsplit_tail]
    sep_rw [hbv]
    dsimp only [ptsToU8] at hdev ⊢
    rw [hdev]
    unfold CliAddressRef
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢
      (RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName ∗
        ptsTo (callPtr + 32#64) (.own Qp.half) [meDev]) ∗
      (VecHalfWitness (MallocngBlock γ) (callPtr + 8#64) cap23 ptr23 meName ∗
        ptsTo (callPtr + 32#64) (.own Qp.half) [meDev])) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left haddr32 Entails.rfl)
  sep_rw [hborrow_call]
  sym_steps to 0xa8
  have hw26_eq : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (coinsDrawU32 (tape.drop 32)).1)) =
      (keygenRegId tape).zeroExtend 64 := by
    rw [coinsDrawU32_eq_keygenRegId tape]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hw26_eq]
  have h4d0_24 : (spF + 0x4d0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hp1_le : addressTextPoolPhys meName.length ≤ remPhys := by unfold stage1aPhys at hphys; omega
  have hs1_le : addressTextPoolSlots6400 meName.length ≤ remSlots := by unfold stage1aSlots at hslots; omega
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.address_text_ok (spF + 0x4d0#64) (callPtr + 8#64) (.own Qp.half) meName meDev
      gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- Reclaim `CliAddressRef` + rest of `callPtr` (`56` B) + `RawHeapBuf (MallocngBlock γ) cap23 ptr23`
  have hunf_ref : CliAddressRef (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName meDev ⊢
      RustVecU8Own (MallocngBlock γ) (callPtr + 8#64) (.own Qp.half) meName ∗
      ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev := by
    unfold CliAddressRef; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_elim_left (fun _ => Entails.rfl)
  sep_rw [hunf_ref]
  refine reaches_vec_unborrow_raw (MallocngBlock γ) (callPtr + 8#64) cap23 ptr23 meName
    (by sep_frame; exact Entails.rfl) ?_
  have hdev_merge : (ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev ∗
      ptsToU8 (callPtr + 32#64) (.own Qp.half) meDev) ⊢ ptsTo (callPtr + 32#64) .full [meDev] := by
    dsimp only [ptsToU8]; rw [← ptsTo_half_split]; exact Entails.rfl
  sep_rw [hdev_merge]
  refine reaches_forget_u64 callPtr speTagBaseWord (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 32#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (callPtr + 33#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_forget_u32 (callPtr + 40#64) (BitVec.ofNat 32 n) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (callPtr + 44#64) 12 (by sep_frame; exact Entails.rfl) htail12 ?_
  refine reaches_merge_uninit callPtr 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit callPtr 32 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit callPtr 33 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit callPtr 40 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit callPtr 44 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
  -- 6. `Dir::put::<&str>(storesPtr, "address", 7, sp + 0x4d0)`
  sym_steps to 0xc0
  rw [hro54_ne]
  have hp2_le : dirPutStrPoolPhys 7 0 ≤ remPhys - addressTextPoolPhys meName.length := by
    unfold stage1aPhys at hphys; omega
  have hs2_le : dirPutStrPoolSlots6400 7 0 ≤ remSlots - addressTextPoolSlots6400 meName.length := by
    unfold stage1aSlots at hslots; omega
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      (spF + 0x4d0#64) 0 .discarded [] keygenAddressFileBytes (addressTextBytes meName meDev)
      gid0 ma0 m0 paFloor saFloor
      (remPhys - addressTextPoolPhys meName.length) (remSlots - addressTextPoolSlots6400 meName.length)))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 7. `IdentityKeyPair::serialize(sp + 0x220)` -> `Dir::put::<&str>(storesPtr, "identity-key-pair", 17, sp + 0x4d0)`
  sym_steps to 0xc8
  let rp2 := remPhys - addressTextPoolPhys meName.length - dirPutStrPoolPhys 7 0
  let rs2 := remSlots - addressTextPoolSlots6400 meName.length - dirPutStrPoolSlots6400 7 0
  have hp3_le : ID_KP_SER_POOL_PHYS ≤ rp2 := by dsimp only [rp2]; unfold stage1aPhys at hphys; omega
  have hs3_le : ID_KP_SER_POOL_SLOTS6400 ≤ rs2 := by dsimp only [rs2]; unfold stage1aSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (deps.proto.identity_key_pair_serialize_ok (spF + 0x220#64) .full
      ⟨(keygenCurveKeyPair tape 0).publicKey⟩ (keygenCurveKeyPair tape 0).privateKey
      gid0 ma0 m0 paFloor saFloor rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  let idKpSer := IdentityKeyPairStructure.encode
    ⟨(keygenCurveKeyPair tape 0).publicKey.serialize, (keygenCurveKeyPair tape 0).privateKey.bytes.toList⟩
  have hidKpSer_ne : idKpSer.length ≠ 0 :=
    idKpSer_len_ne_zero (keygenCurveKeyPair tape 0).publicKey (keygenCurveKeyPair tape 0).privateKey
  dsimp only [LibsignalBinary.Proofs.Protocol.CoreCurve.BoxSliceRegsOwn, IdentityKey.publicKey]
  sym_open_inv as ⟨hid_63, hid_ptr_ne, hid_ptr_bnd, hid_len⟩
  dsimp only [idKpSer] at hidKpSer_ne
  simp only [hidKpSer_ne, ↓reduceIte]
  have h4d0_888 : ptsToUninit (spF + 0x4d0#64) 24 ⊢
      (ptsToUninit (spF + 0x4d0#64) 8 ∗ ptsToUninit (spF + 0x4d8#64) 8 ∗ ptsToUninit (spF + 0x4e0#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := (spF + 0x4d0#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_888]
  sym_steps to 0xec
  rw [hro17_ne, hid_len]
  have hpack_idvec := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) _ idKpSer
    h4d0_24 hidKpSer_ne hid_63 hid_ptr_ne hid_ptr_bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_idvec
  sep_rw [hpack_idvec]
  let rp3 := rp2 - ID_KP_SER_POOL_PHYS
  let rs3 := rs2 - ID_KP_SER_POOL_SLOTS6400
  have hp4_le : dirPutStrPoolPhys 17 1 ≤ rp3 := by dsimp only [rp3, rp2]; unfold stage1aPhys at hphys; omega
  have hs4_le : dirPutStrPoolSlots6400 17 1 ≤ rs3 := by dsimp only [rs3, rs2]; unfold stage1aSlots at hslots; omega
  have hup1 : dirUpsert [] keygenAddressFileBytes (addressTextBytes meName meDev) =
      [(keygenAddressFileBytes, addressTextBytes meName meDev)] := rfl
  rw [hup1]
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id)
      (spF + 0x4d0#64) 0 .discarded
      [(keygenAddressFileBytes, addressTextBytes meName meDev)]
      idKeyPairFileBytes idKpSer gid0 ma0 m0 paFloor saFloor rp3 rs3))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  -- 8. `shim`, `alloc(4)`, `str w26, [buf4]`, `str w22, [sp+0x1c8]`, `Dir::put("registration-id")`
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0xfc
  let rp4 := rp3 - dirPutStrPoolPhys 17 1
  let rs4 := rs3 - dirPutStrPoolSlots6400 17 1
  have h4_le : 1 ≤ (4 : Nat) ∧ (4 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (4 : Nat) := by decide
  have hp5_le : poolAllocPhys 4 ≤ rp4 := by dsimp only [rp4, rp3, rp2]; unfold stage1aPhys at hphys; omega
  have hs5_le : poolAllocSlots6400 4 ≤ rs4 := by dsimp only [rs4, rs3, rs2]; unfold stage1aSlots at hslots; omega
  sym_call (liftRunSymOk cliRunSub0220Atom 0x0220
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 4 rp4 rs4))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hbuf4_ne, _, _, hbuf4_bnd⟩
  have hname4 : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨buf4, hbuf4_eq⟩ := hname4 hbuf4_ne
  rw [hbuf4_eq] at hbuf4_ne hbuf4_bnd ⊢
  sep_rw [h4d0_888]
  sym_branch hoom4
  · exfalso; exact hbuf4_ne (beq_iff_eq.mp hoom4)
  sym_steps to 0x130
  rw [hro13_ne]
  try rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 by decide]
  have hpack_reg : (ptsToU64 (spF + 0x4d0#64) .full 4#64 ∗
      ptsToU64 (spF + 0x4d8#64) .full buf4 ∗
      ptsToU64 (spF + 0x4e0#64) .full 4#64 ∗
      ptsTo buf4 .full (Arm64.leBytes32 (keygenRegId tape)) ∗
      MallocngBlock γ buf4 4) ⊢
      RustVecU8Own (MallocngBlock γ) (spF + 0x4d0#64) .full (le32 (keygenRegId tape)) := by
    rw [leBytes32_eq_le32]
    have h4 := pack_rustVecU8_exact (γ := γ) (spF + 0x4d0#64) buf4 (le32 (keygenRegId tape))
      h4d0_24 (by simp [le32]) (by simp [le32]) hbuf4_ne (by simpa [le32] using hbuf4_bnd)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show (le32 (keygenRegId tape)).length = 4 from rfl] at h4
    exact h4
  sep_rw [hpack_reg]
  let rp5 := rp4 - poolAllocPhys 4
  let rs5 := rs4 - poolAllocSlots6400 4
  have hp6_le : dirPutStrPoolPhys 15 2 ≤ rp5 := by dsimp only [rp5, rp4, rp3, rp2]; unfold stage1aPhys at hphys; omega
  have hs6_le : dirPutStrPoolSlots6400 15 2 ≤ rs5 := by dsimp only [rs5, rs4, rs3, rs2]; unfold stage1aSlots at hslots; omega
  have hup2 : dirUpsert [(keygenAddressFileBytes, addressTextBytes meName meDev)]
      idKeyPairFileBytes idKpSer =
      [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)] := by
    simp [dirUpsert, keygenAddressFileBytes, idKeyPairFileBytes]
  rw [hup2]
  sym_call (liftRunAtomOk cliRunSub0220Atom 0x0220
    (deps.pool.dir_put_str_ok storesPtr 1#64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id)
      (spF + 0x4d0#64) 0 .discarded
      [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)]
      regIdFileBytes (le32 (keygenRegId tape)) gid0 ma0 m0 paFloor saFloor rp5 rs5))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 40 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded keygenAddressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_17Atom.id) .discarded idKeyPairFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub cliRunSub0220Atom 0x0220 0x134 0x0354#64 rfl
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ cap23)
  refine Entails.trans ?_ (sepExists_intro _ ptr23)
  have hup3 : dirUpsert [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer)]
      regIdFileBytes (le32 (keygenRegId tape)) =
      [(keygenAddressFileBytes, addressTextBytes meName meDev), (idKeyPairFileBytes, idKpSer),
       (regIdFileBytes, le32 (keygenRegId tape))] := by
    simp [dirUpsert, keygenAddressFileBytes, idKeyPairFileBytes, regIdFileBytes]
  have hrp_eq : rp5 - dirPutStrPoolPhys regIdFileBytes.length 2 = remPhys - stage1aPhys meName.length := by
    dsimp only [rp5, rp4, rp3, rp2]; unfold stage1aPhys
    rw [show regIdFileBytes.length = 15 from rfl]; omega
  have hrs_eq : rs5 - dirPutStrPoolSlots6400 regIdFileBytes.length 2 = remSlots - stage1aSlots meName.length := by
    dsimp only [rs5, rs4, rs3, rs2]; unfold stage1aSlots
    rw [show regIdFileBytes.length = 15 from rfl]; omega
  have hx26_eq : rb1.x26.truncate 32 = keygenRegId tape := by
    dsimp only [rb1]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hup3, hrp_eq, hrs_eq]
  refine pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx26_eq, rfl, rfl, hcap23_63, hsimd⟩ ?_
  dsimp only [ptsToU32, RawHeapBuf, idKpSer]
  rw [show (24 + 40 : Nat) = 64 from rfl, show (44 + 12 : Nat) = 56 from rfl]
  sep_cancel

/-! ## Prelude Stages 6–7 Helpers (`Kyber-1024` Keygen, `lrSig`, `lrRec`, Save/Public, & Loop/Exit Branch) -/

private abbrev xeddsaSignMultipartCoinsAtom : CodeAtom :=
  rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom

private theorem hrm_ro_49 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_49Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

private theorem ro49_bytes_eq :
    lanon_003f00a79e91920624d59726495b7b90_49Atom.bytes = lastResortKyberDirBytes := by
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

private theorem toByteVec_toList_of_length {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) :
    (toByteVec n bs).toList = bs := by
  refine List.ext_getElem (by simp [toByteVec, h]) (fun i hi₁ hi₂ => ?_)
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

private theorem tapeSliceVec_drop (tape : List (BitVec 8)) (off len : Nat) :
    tapeSliceVec (tape.drop off) 0 len = tapeSliceVec tape off len := by
  simp only [tapeSliceVec, List.drop_zero]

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

private theorem lrRec_encode_len (rec : SignedPreKeyRecordStructure)
    (hid : rec.id = 1#32)
    (hpub : rec.publicKey.length = 1569) (hpriv : rec.privateKey.length = 3169)
    (hsig : rec.signature.length = 64) (hts : rec.timestamp = 0#64) :
    (SignedPreKeyRecordStructure.encode rec).length = 4812 := by
  unfold SignedPreKeyRecordStructure.encode
  rw [hid, hts]
  have hid_ne : (1#32 : BitVec 32) ≠ 0 := by decide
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
  have hvid : (CryptoVerification.LibsignalProtoCodec.encodeVarint ((1#32 : BitVec 32).zeroExtend 64)).length = 1 := by decide
  have hk1 : (CryptoVerification.LibsignalProtoCodec.encodeKey 1 .varint).length = 1 := by decide
  have hk2 : (CryptoVerification.LibsignalProtoCodec.encodeKey 2 .lengthDelimited).length = 1 := by decide
  have hk3 : (CryptoVerification.LibsignalProtoCodec.encodeKey 3 .lengthDelimited).length = 1 := by decide
  have hk4 : (CryptoVerification.LibsignalProtoCodec.encodeKey 4 .lengthDelimited).length = 1 := by decide
  have hv1569 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2 := by decide
  have hv3169 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 3169)).length = 2 := by decide
  have hv64 : (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 64)).length = 1 := by decide
  rw [hvid, hk1, hk2, hk3, hk4, hv1569, hv3169, hv64]

/-! ## Prelude Stage 6 (`cliRunAtom + 0x197c..+0x1bdc`) -/

private def cliRunSub197cAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x197c }, align := 4,
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0xe1#8, 0x43#8, 0x13#8, 0x91#8, 0x02#8, 0x8c#8, 0x81#8, 0x52#8,
    0x00#8, 0x40#8, 0x1d#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x0b#8, 0x40#8, 0x91#8, 0xe8#8, 0x43#8, 0x13#8, 0x91#8,
    0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0x00#8, 0xc0#8, 0x0e#8, 0x91#8, 0x01#8, 0x81#8, 0x31#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0xc4#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x20#8, 0x9e#8, 0x00#8, 0xb4#8, 0xe1#8, 0x0b#8, 0x40#8, 0x91#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0xfa#8, 0x03#8, 0x00#8, 0xaa#8,
    0x21#8, 0xc0#8, 0x0e#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x8c#8, 0x81#8, 0x52#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0xd3#8, 0x40#8, 0xf9#8, 0x20#8, 0x9d#8, 0x00#8, 0xb4#8,
    0xe1#8, 0x07#8, 0x40#8, 0x91#8, 0x02#8, 0x8c#8, 0x81#8, 0x52#8, 0xfb#8, 0x03#8, 0x00#8, 0xaa#8, 0x21#8, 0x40#8, 0x1d#8, 0x91#8,
    0x16#8, 0x8c#8, 0x81#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0xc4#8, 0x80#8, 0x52#8, 0xfa#8, 0x83#8, 0x01#8, 0xf9#8,
    0xe8#8, 0x87#8, 0x01#8, 0xf9#8, 0xfb#8, 0x8b#8, 0x01#8, 0xf9#8, 0xf6#8, 0x8f#8, 0x01#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x20#8, 0xc4#8, 0x80#8, 0x52#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0x9b#8, 0x00#8, 0xb4#8,
    0x08#8, 0x01#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x1a#8, 0xaa#8, 0x02#8, 0xc4#8, 0x80#8, 0x52#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8,
    0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x83#8, 0x08#8, 0x91#8, 0xe0#8, 0x43#8, 0x13#8, 0x91#8,
    0xa4#8, 0x47#8, 0x00#8, 0xd1#8, 0x01#8, 0x81#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x23#8, 0xc4#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x6b#8, 0x42#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xa1#8, 0x0b#8, 0x00#8, 0x54#8
  ],
  relocs := [
    { offset := 0x0, kind := .call26, target := .sym "_RNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber17generate_key_pair" false, addend := 0 },
    { offset := 0x14, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x30, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x3c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x54, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x9c, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xe0, kind := .call26, target := .atom LibsignalBinary.Generated.Cli.rINvMs8_NtCsam87zzszM7h_14libsignal_core5curveNtB6_10PrivateKey41calculate_signature_for_multipart_messageNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtomId 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub197cAtom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub197cAtom 0x197c = true := by decide

private def stage6Phys : Nat :=
  poolAllocPhys 1568 + poolAllocPhys 3168 + poolAllocPhys 1569 + poolAllocPhys 64

private def stage6Slots : Nat :=
  poolAllocSlots6400 1568 + poolAllocSlots6400 3168 + poolAllocSlots6400 1569 + poolAllocSlots6400 64

private theorem run_prelude_197c_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr spkSigCopy1 : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hphys : stage6Phys ≤ remPhys) (hslots : stage6Slots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx0 : rb.x0 = spF + 0x1750#64) (hx8 : rb.x8 = spF + 0x4d0#64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x197c#64)
      (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x300#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsTo (spF + 0x1750#64) .full (stride4Bytes64 tape 132).toList ∗
        ptsToUninit (spF + 0x1790#64) 3104 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 388 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) (tape.drop 388) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (msgPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = msgPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          msgPtr ≠ 0#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        ptsToUninit (spF + 0x4d0#64) 8 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x4e8#64) 4712 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
          (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage6Phys) (remSlots - stage6Slots)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub197cAtom.id) (startOff := 0x197c) hpl.hrm.no_veneers
  have v00 := hnv cliRunSub197cAtom.id 0x00; have v14 := hnv cliRunSub197cAtom.id 0x14
  have v2c := hnv cliRunSub197cAtom.id 0x2c; have v30 := hnv cliRunSub197cAtom.id 0x30
  have v3c := hnv cliRunSub197cAtom.id 0x3c; have v54 := hnv cliRunSub197cAtom.id 0x54
  have v58 := hnv cliRunSub197cAtom.id 0x58; have v64 := hnv cliRunSub197cAtom.id 0x64
  have v84 := hnv cliRunSub197cAtom.id 0x84; have v9c := hnv cliRunSub197cAtom.id 0x9c
  have va8 := hnv cliRunSub197cAtom.id 0xa8; have vc4 := hnv cliRunSub197cAtom.id 0xc4
  have ve0 := hnv cliRunSub197cAtom.id 0xe0
  have hmc_ctx := hrm_to_memcpy hctx
  have hmc : ∀ (bs : List (BitVec 8)),
      AbiCallOk onExit ((shiftAtomPl pl cliRunAtom.id cliRunSub197cAtom.id 0x197c).symAddr "memcpy")
        ctx (memcpyUninitSpec .full bs) := fun bs =>
    liftRunSymOk cliRunSub197cAtom 0x197c
      (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full bs hpl.hrm.sym_memcpy))
  have hxeddsa_atom :
      ∀ sretP skP msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs,
        AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartCoinsAtom.id) ctx
          (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.xeddsaSignDeserSpec γ pl sretP skP
            msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs) := by
    intro sretP skP msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs
    have h := deps.crypto.xeddsa_sign_ok sretP skP msgP rngP nextP dqSk dqMsg dqT sk msg tp g ma m paF saF rp rs
    rw [deps.crypto.sym_xeddsa_sign] at h; exact h
  let idKp := keygenCurveKeyPair tape 0
  let seed := stride4Bytes64 tape 132
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths seed.toList
  rcases hkp : kyber1024KeyPair seed.toList with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_lens hkp_eq
  have hek_len : lrEk.length = 1568 := hkp_lens.1
  have hdk_len : lrDk.length = 3168 := hkp_lens.2
  rw [hkp_eq]; dsimp only
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x0 := spF + 0x1750#64, x8 := spF + 0x4d0#64 } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx0 hx8
    rw [hsp, hfp, hx19, hx20, hx21, hx0, hx8]
  rw [hrb]
  have h300_sp : ptsToUninit (spF + 0x300#64) 32 ⊢
      (ptsToUninit (spF + 0x300#64) 8 ∗ ptsToUninit (spF + 0x308#64) 8 ∗
       ptsToUninit (spF + 0x310#64) 8 ∗ ptsToUninit (spF + 0x318#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x300#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := (spF + 0x300#64) + 8#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := ((spF + 0x300#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h300_sp]
  refine reaches_enter_cliRunSub cliRunSub197cAtom 0x197c 0x00 cliRunSub197cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. `mlkem1024::kyber::generate_key_pair(sp + 0x4d0, sp + 0x1750)`
  have h4d0_bnd : (spF + 0x4d0#64).toNat + 4736 ≤ 2 ^ 64 := by bv_omega
  have h1750_bnd : (spF + 0x1750#64).toNat + 3168 ≤ 2 ^ 64 := by bv_omega
  have h23b0_bnd : (spF + 0x23b0#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  have h1130_bnd : (spF + 0x1130#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c
    (deps.crypto.kyber_generate_keypair_uncond_ok (spF + 0x4d0#64) (spF + 0x1750#64) .full seed hntt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  rw [hkp]; dsimp only
  sym_open_inv as ⟨_⟩
  rw [ptsTo_append (addr := spF + 0x4d0#64) (dq := .full) (bs1 := lrDk) (bs2 := lrEk) (by omega), hdk_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo (spF + 0x1750#64) 64 (by sep_frame; exact Entails.rfl) (by simp [seed]) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 64 3104 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 2. `memcpy(sp + 0x1750, sp + 0x4d0, 3168)` & `memcpy(sp + 0x23b0, sp + 0x1130, 1568)`
  sym_steps to 0x14
  sym_call (hmc lrDk)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x4d0#64) 3168 (by sep_frame; exact Entails.rfl) hdk_len ?_
  sym_steps to 0x2c
  sym_call (hmc lrEk)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x1130#64) 1568 (by sep_frame; exact Entails.rfl) hek_len ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 3168 1568 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 3. `alloc(1568)` + `memcpy(ekPtr, sp + 0x23b0, 1568)`
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x3c
  have hp1 : poolAllocPhys 1568 ≤ remPhys := by unfold stage6Phys at hphys; omega
  have hs1 : poolAllocSlots6400 1568 ≤ remSlots := by unfold stage6Slots at hslots; omega
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hek_ne, _, _, hek_bnd⟩
  have hname1 : ∀ {x : BitVec 64}, x ≠ 0#64 → ∃ b : BitVec 64, x = b := fun _ => ⟨_, rfl⟩
  obtain ⟨ekPtr, hek_eq⟩ := hname1 hek_ne
  rw [hek_eq] at hek_ne hek_bnd ⊢
  sym_branch hcbz1
  · exfalso; exact hek_ne (beq_iff_eq.mp hcbz1)
  sym_steps to 0x54
  sym_call (hmc lrEk)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x23b0#64) 1568 (by sep_frame; exact Entails.rfl) hek_len ?_
  -- 4. `alloc(3168)` + `ldr x25, [sp, #0x1a0]` + `memcpy(dkPtr, sp + 0x1750, 3168)`
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0x64
  let rp1 := remPhys - poolAllocPhys 1568
  let rs1 := remSlots - poolAllocSlots6400 1568
  have hp2 : poolAllocPhys 3168 ≤ rp1 := by dsimp only [rp1]; unfold stage6Phys at hphys; omega
  have hs2 : poolAllocSlots6400 3168 ≤ rs1 := by dsimp only [rs1]; unfold stage6Slots at hslots; omega
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 3168 rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hdk_ne, _, _, hdk_bnd⟩
  obtain ⟨dkPtr, hdk_eq⟩ := hname1 hdk_ne
  rw [hdk_eq] at hdk_ne hdk_bnd ⊢
  sym_steps to 0x6c
  sym_branch hcbz2
  · exfalso; exact hdk_ne (beq_iff_eq.mp hcbz2)
  refine reaches_forget_u64 (spF + 0x1a0#64) spkSigCopy1 (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x84
  sym_call (hmc lrDk)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_ptsTo (spF + 0x1750#64) 3168 (by sep_frame; exact Entails.rfl) hdk_len ?_
  -- 5. Store `KemKeyPairOwn` header at `[sp + 0x300..0x320)`, `alloc(1569)`, write `0x08 :: lrEk`
  sym_steps to 0x9c
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c (rust_no_alloc_shim_in_runtime_ctx hpl.hrm.runtime hrt))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_steps to 0xa8
  let rp2 := rp1 - poolAllocPhys 3168
  let rs2 := rs1 - poolAllocSlots6400 3168
  have hp3 : poolAllocPhys 1569 ≤ rp2 := by dsimp only [rp2, rp1]; unfold stage6Phys at hphys; omega
  have hs3 : poolAllocSlots6400 1569 ≤ rs2 := by dsimp only [rs2, rs1]; unfold stage6Slots at hslots; omega
  sym_call (liftRunSymOk cliRunSub197cAtom 0x197c
    (deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 1569 rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  sym_open_inv as ⟨hmsg_ne, _, _, hmsg_bnd⟩
  obtain ⟨msgPtr, hmsg_eq⟩ := hname1 hmsg_ne
  rw [hmsg_eq] at hmsg_ne hmsg_bnd ⊢
  sym_branch hcbz3
  · exfalso; exact hmsg_ne (beq_iff_eq.mp hcbz3)
  have hmsg_sp : ptsToUninit msgPtr 1569 ⊢ (ptsToUninit msgPtr 1 ∗ ptsToUninit (msgPtr + 1#64) 1568) := by
    rw [ptsToUninit_add (addr := msgPtr) (m := 1) (n := 1568) (by decide)]; exact Entails.rfl
  sep_rw [hmsg_sp]
  have hmsg1_bnd : (msgPtr + 1#64).toNat + 1568 ≤ 2 ^ 64 := by bv_omega
  sym_steps to 0xc4
  sym_call (hmc lrEk)
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  have hmsg_join : (ptsTo msgPtr .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64))] ∗
      ptsTo (msgPtr + 1#64) .full lrEk) ⊢ ptsTo msgPtr .full (8#8 :: lrEk) := by
    have hb8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := by decide
    rw [hb8]
    have h := (ptsTo_append (addr := msgPtr) (dq := .full) (bs1 := [8#8]) (bs2 := lrEk) (by simp [hek_len])).symm
    exact Entails.of_eq h
  sep_rw [hmsg_join]
  -- Pack `KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk`
  have hpack_kem : (ptsToU64 (spF + 0x300#64) .full ekPtr ∗
      ptsToU64 (spF + 0x308#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64)) ∗
      ptsTo ekPtr .full lrEk ∗ MallocngBlock γ ekPtr 1568 ∗
      ptsToU64 (spF + 0x310#64) .full dkPtr ∗
      ptsToU64 (spF + 0x318#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64)) ∗
      ptsTo dkPtr .full lrDk ∗ MallocngBlock γ dkPtr 3168) ⊢
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk := by
    have h1568 : BitVec.zeroExtend 64 (BitVec.truncate 32 1568#64) = 1568#64 := by decide
    have h3168 : BitVec.zeroExtend 64 (BitVec.truncate 32 3168#64) = 3168#64 := by decide
    rw [h1568, h3168]
    have hbox_ek := pack_rustBoxSlice_full (γ := γ) (spF + 0x300#64) ekPtr lrEk
      (by omega) (by omega) (by bv_omega) hek_ne (by omega)
    have hbox_dk := pack_rustBoxSlice_full (γ := γ) (spF + 0x310#64) dkPtr lrDk
      (by omega) (by omega) (by bv_omega) hdk_ne (by omega)
    unfold KemKeyPairOwn
    refine pure_sepConj_intro_left ⟨by bv_omega, hek_len, hdk_len⟩ ?_
    rw [show (spF + 0x300#64) + 16#64 = spF + 0x310#64 by bv_omega]
    rw [hek_len] at hbox_ek; rw [hdk_len] at hbox_dk
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbox_ek hbox_dk
    sep_rw [hbox_ek, hbox_dk]; sep_cancel
  sep_rw [hpack_kem]
  -- 6. `xeddsa_sign_ok(sp + 0x4d0, sp + 0x240, msgPtr, 1569, fp - 0x11)`
  have h4d0_sp : ptsToUninit (spF + 0x4d0#64) 4736 ⊢
      (ptsToUninit (spF + 0x4d0#64) 24 ∗ ptsToUninit (spF + 0x4e8#64) 4712) := by
    rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 4712) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h4d0_sp]
  have hunf_idkp : IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ⊢
      ⌜(spF + 0x220#64).toNat + 64 ≤ 2 ^ 64⌝ ∗
      IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
      PrivateKeyAt (spF + 0x240#64) .full idKp.privateKey := by
    unfold IdentityKeyPairAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hunf_idkp]
  sym_open_inv as ⟨hid64_bnd⟩
  sym_steps to 0xe0
  let rp3 := rp2 - poolAllocPhys 1569
  let rs3 := rs2 - poolAllocSlots6400 1569
  have hp4 : poolAllocPhys 64 ≤ rp3 := by dsimp only [rp3, rp2, rp1]; unfold stage6Phys at hphys; omega
  have hs4 : poolAllocSlots6400 64 ≤ rs3 := by dsimp only [rs3, rs2, rs1]; unfold stage6Slots at hslots; omega
  have hpubSer_len : ((8#8 : BitVec 8) :: lrEk).length = 1569 := by simp [hek_len]
  have hpubSer_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 1569#64) = BitVec.ofNat 64 ((8#8 : BitVec 8) :: lrEk).length := by
    rw [hpubSer_len]; decide
  sym_call (liftRunAtomOk cliRunSub197cAtom 0x197c
    (hxeddsa_atom (spF + 0x4d0#64) (spF + 0x240#64) msgPtr (fp - 0x11#64)
      (nextPtr + BitVec.ofNat 64 (Nat.min 388 tape.length)) .full .full dqTape
      idKp.privateKey (8#8 :: lrEk) (tape.drop 388) gid0 ma0 m0 paFloor saFloor rp3 rs3))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  rw [tapeSliceVec_drop]
  refine reaches_coins_merge pl nextPtr dqTape tape 388 64 (keygenCoinsOff 0)
    (by decide) (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hpack_idkp : (IdentityKeyAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ ∗
      PrivateKeyAt (spF + 0x240#64) .full idKp.privateKey) ⊢
      IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey := by
    unfold IdentityKeyPairAt; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left hid64_bnd Entails.rfl
  sep_rw [hpack_idkp]
  -- 7. `ldr x8, [sp, #0x4d0]` (= 0); `cmp x8, #1`; `b.ne +0x1bdc` (`+0x260` from `0x197c`)
  sym_steps to 0x260
  refine reaches_forget_u64 (spF + 0x4d0#64) 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo msgPtr 1569 (by sep_frame; exact Entails.rfl) hpubSer_len ?_
  refine reaches_exit_cliRunSub_bv cliRunSub197cAtom 0x197c 0x260#64 0x1bdc#64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine Entails.trans ?_ (sepExists_intro _ msgPtr)
  have hsig_eq : (realXeddsaSignVec idKp.privateKey.bytes (8#8 :: lrEk) (tapeSliceVec tape 388 64)).toList =
      (keygenKyberRecord idKp.privateKey tape 1#32 132 388).signature := by
    dsimp only [keygenKyberRecord]; rw [hkp_eq]
  have hrp_eq : rp3 - poolAllocPhys 64 = remPhys - stage6Phys := by
    dsimp only [rp3, rp2, rp1]; unfold stage6Phys; omega
  have hrs_eq : rs3 - poolAllocSlots6400 64 = remSlots - stage6Slots := by
    dsimp only [rs3, rs2, rs1]; unfold stage6Slots; omega
  rw [hsig_eq, hrp_eq, hrs_eq]
  refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmsg_ne, hsimd⟩ ?_
  sep_cancel

/-! ## Prelude Stage 7 (`cliRunAtom + 0x1bdc..+0x1c70` / `+0x233c`) -/

private def cliRunSub1bdcAtom : CodeAtom := {
  id := { unit := "__cli_run_sub", idx := 0x1bdc }, align := 4,
  bytes := [
    0xe9#8, 0x6f#8, 0x42#8, 0xf9#8, 0xe8#8, 0x73#8, 0x42#8, 0xf9#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0xc4#8, 0x80#8, 0x52#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe9#8, 0x23#8, 0x19#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0x13#8, 0x59#8, 0xa9#8,
    0xe0#8, 0x83#8, 0x0c#8, 0x91#8, 0xe2#8, 0x03#8, 0x0c#8, 0x91#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x61#8, 0xe2#8, 0x01#8, 0x91#8, 0xe2#8, 0x83#8, 0x0c#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xab#8, 0x4b#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8, 0x81#8, 0x3e#8, 0x00#8, 0x54#8,
    0xe0#8, 0x07#8, 0x40#8, 0x91#8, 0x02#8, 0x00#8, 0x00#8, 0x90#8, 0x42#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x40#8, 0x1d#8, 0x91#8,
    0x61#8, 0x62#8, 0x04#8, 0x91#8, 0xe4#8, 0x83#8, 0x0c#8, 0x91#8, 0x43#8, 0x03#8, 0x80#8, 0x52#8, 0xf4#8, 0x17#8, 0x00#8, 0xf9#8,
    0xf5#8, 0xd7#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0xab#8, 0x4b#8, 0xf9#8, 0x1f#8, 0x09#8, 0x00#8, 0xb1#8,
    0x21#8, 0x40#8, 0x00#8, 0x54#8, 0xe8#8, 0xcb#8, 0x41#8, 0xb9#8, 0xc8#8, 0x36#8, 0x00#8, 0x34#8, 0x36#8, 0x00#8, 0x80#8, 0x52#8,
    0xf3#8, 0x1b#8, 0x00#8, 0xf9#8
  ],
  relocs := [
    { offset := 0x18, kind := .call26, target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
    { offset := 0x2c, kind := .call26, target := .atom LibsignalBinary.Generated.Cli.rNvYNtNtNtCsaH01afIOROt_18libsignal_protocol5state12kyber_prekey17KyberPreKeyRecordNtNtB6_13signed_prekey19GenericSignedPreKey3newCs1I412x8Eqqt_13libsignal_cliAtomId 0, addend := 0 },
    { offset := 0x40, kind := .call26, target := .atom LibsignalBinary.Generated.Cli.rNvMs3_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFiles16save_last_resortAtomId 0, addend := 0 },
    { offset := 0x54, kind := .adrpHi21, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49AtomId 0, addend := 0 },
    { offset := 0x58, kind := .addLo12, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49AtomId 0, addend := 0 },
    { offset := 0x74, kind := .call26, target := .atom LibsignalBinary.Generated.Cli.rNvMNtCs1I412x8Eqqt_13libsignal_cli6publicNtB2_11PublicFiles13kyber_pre_keyAtomId 0, addend := 0 }
  ] }

set_option maxRecDepth 100000 in
private theorem cliRunSub1bdcAtom_ok :
    checkSubCodeAtom cliRunAtom cliRunSub1bdcAtom 0x1bdc = true := by decide

private def stage7Phys (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolPhys 1568 3168 64 + kpkSaveLrPoolPhys lrRec 0 + pubKyberPoolPhys 26 3

private def stage7Slots (lrRec : SignedPreKeyRecordStructure) : Nat :=
  kyberPreKeyNewPoolSlots6400 1568 3168 64 + kpkSaveLrPoolSlots6400 lrRec 0 + pubKyberPoolSlots6400 26 3

private theorem run_prelude_1bdc_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr msgPtr ptr23 x28Val : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n cap23 : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hn_le : n ≤ 100) (hcap23_63 : cap23 < 2 ^ 63) (hmsg_ne : msgPtr ≠ 0#64)
    (hphys_out : remPhysOut + stage7Phys (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remPhys)
    (hslots_out : remSlotsOut + stage7Slots (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remSlots)
    (hphys_loop : n * ITER_POOL_PHYS ≤ remPhysOut)
    (hslots_loop : n * ITER_POOL_SLOTS6400 ≤ remSlotsOut)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64) (hstack : 16384 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx22 : rb.x22 = msgPtr) (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    let stPre : StoresState :=
      { identityOwn :=
          [(keygenAddressFileBytes, addressTextBytes meName meDev),
           (idKeyPairFileBytes,
             IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
           (regIdFileBytes, le32 regId)]
        identityPeers := []
        signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
        kyberOneTime := []
        kyberLastResort := []
        oneTime := []
        sessions := []
        pubDir :=
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (pl.atomAddr cliRunAtom.id +
        if n = 0 then CLI_RUN_KEYGEN_LOOP_EXIT_OFF else CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x28 ∗
        ptsToUninit (spF + 0x28#64) 8 ∗
        ptsToUninit (spF + 0x30#64) 8 ∗
        ptsToUninit (spF + 0x38#64) 0x158 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗
        ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (spF + 0x1cc#64) 0x54 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        ptsToUninit (spF + 0x320#64) 88 ∗
        ptsToUninit (spF + 0x378#64) 8 ∗
        ptsToUninit (spF + 0x380#64) 56 ∗
        ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
        ptsToUninit (spF + 0x4d0#64) 8 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x4e8#64) 4712 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit (spF + 0x29d0#64) 0x20 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stPre ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
          (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x28 = x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        (if hn0 : n = 0 then
          KeygenEpilogueFrame γ spF sretPtr storesPtr 0 tape (BitVec.ofNat 64 cap23) x28Val ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev 0 tape) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
            (tape.drop (keygenCoinsOff 0)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut
        else
          let inv : KeygenLoopInv pl γ :=
            { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le,
              spF := spF, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
              x23Val := BitVec.ofNat 64 cap23, x28Val := x28Val,
              meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
              gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
              remPhys0 := remPhysOut, remSlots0 := remSlotsOut,
              hphys_rem := hphys_loop, hslots_rem := hslots_loop }
          ⌜inv.regsOk rb1⌝ ∗ inv.sepProp)) := by
  dsimp only; unfold ReachesAt
  have hnv := shiftAtomPl_no_veneers (parentId := cliRunAtom.id)
    (subId := cliRunSub1bdcAtom.id) (startOff := 0x1bdc) hpl.hrm.no_veneers
  have v18 := hnv cliRunSub1bdcAtom.id 0x18; have v2c := hnv cliRunSub1bdcAtom.id 0x2c
  have v40 := hnv cliRunSub1bdcAtom.id 0x40; have v74 := hnv cliRunSub1bdcAtom.id 0x74
  have hro49_ne : (shiftAtomPl pl cliRunAtom.id cliRunSub1bdcAtom.id 0x1bdc).atomAddr
      LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49AtomId =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub1bdcAtom.id
      lanon_003f00a79e91920624d59726495b7b90_49Atom.id 0x1bdc (by decide)
  let idKp := keygenCurveKeyPair tape 0
  let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_eq
  rw [← hkp_eq] at hkp_lens
  have hek_len : lrEk.length = 1568 := hkp_lens.1
  have hdk_len : lrDk.length = 3168 := hkp_lens.2
  have hlrRec_eq : lrRec = ({ id := 1#32, publicKey := 8#8 :: lrEk, privateKey := 8#8 :: lrDk, signature := lrRec.signature, timestamp := 0#64 } : SignedPreKeyRecordStructure) := by
    dsimp only [lrRec, keygenKyberRecord]; rw [hkp]
  have hlrSig_len : lrRec.signature.length = 64 := by
    dsimp only [lrRec, keygenKyberRecord]; exact List.Vector.toList_length _
  have hlrEnc_len : (SignedPreKeyRecordStructure.encode lrRec).length = 4812 :=
    lrRec_encode_len lrRec (by rw [hlrRec_eq]) (by rw [hlrRec_eq]; simp [hek_len])
      (by rw [hlrRec_eq]; simp [hdk_len]) hlrSig_len (by rw [hlrRec_eq])
  have hlrPub_ex : ∃ ekRaw, lrRec.publicKey = 8#8 :: ekRaw ∧ ekRaw.length = 1568 :=
    ⟨lrEk, by rw [hlrRec_eq], hek_len⟩
  dsimp only
  -- Unpack `RustBoxSliceOwn` at `spF + 0x4d8`
  have hunf_lrsig : RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ⊢
      ∃ₛ lrSigPtr : BitVec 64,
        ⌜(spF + 0x4d8#64).toNat + 16 ≤ 2 ^ 64 ∧ 64 < 2 ^ 63 ∧
         lrSigPtr ≠ 0#64 ∧ lrSigPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (spF + 0x4d8#64) .full lrSigPtr ∗ ptsToU64 (spF + 0x4e0#64) .full 64#64 ∗
        ptsTo lrSigPtr .full lrRec.signature ∗ MallocngBlock γ lrSigPtr 64 := by
    unfold RustBoxSliceOwn; rw [hlrSig_len]
    simp only [show (64 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.rfl
  sep_rw [hunf_lrsig]
  sym_open_inv as ⟨lrSigPtr, _, _, hlrSig_ne, hlrSig_bnd⟩
  have hrb : rb = { rb with sp := spF, x29 := fp, x19 := storesPtr, x20 := sretPtr, x21 := 0xffffffffffffffff#64, x22 := msgPtr, x23 := BitVec.ofNat 64 cap23, x28 := x28Val } := by
    cases rb; dsimp only at hsp hfp hx19 hx20 hx21 hx22 hx23 hx28
    rw [hsp, hfp, hx19, hx20, hx21, hx22, hx23, hx28]
  rw [hrb]
  refine reaches_enter_cliRunSub cliRunSub1bdcAtom 0x1bdc 0x00 cliRunSub1bdcAtom_ok rfl
    (by sep_frame; exact Entails.rfl) ?_
  -- 1. Move `lrSig` to `[sp + 0x190..0x1a0)`, `dealloc(msgPtr, 1569, 1)`
  sym_steps to 0x18
  sym_call (liftRunSymOk cliRunSub1bdcAtom 0x1bdc
    (deps.pool.rust_dealloc_ok msgPtr 1569 gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_forget_u64 (spF + 0x4d8#64) lrSigPtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x4e0#64) 64#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 16 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 4712 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 2. `ldp x3, x4, [sp, #0x190]`, `<KyberPreKeyRecord as GenericSignedPreKey>::new(sp + 0x320, 1, sp + 0x300, lrSigPtr, 64)`
  sym_steps to 0x2c
  have hsig_bv : (64#64 : BitVec 64) = BitVec.ofNat 64 lrRec.signature.length := by rw [hlrSig_len]
  have hp1 : kyberPreKeyNewPoolPhys lrEk.length lrDk.length lrRec.signature.length ≤ remPhys := by
    rw [hek_len, hdk_len, hlrSig_len]; unfold stage7Phys at hphys_out; omega
  have hs1 : kyberPreKeyNewPoolSlots6400 lrEk.length lrDk.length lrRec.signature.length ≤ remSlots := by
    rw [hek_len, hdk_len, hlrSig_len]; unfold stage7Slots at hslots_out; omega
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.kyber_pre_key_new_ok (spF + 0x320#64) (spF + 0x300#64) lrSigPtr .full .full
      1#32 lrEk lrDk lrRec.signature gid0 ma0 m0 paFloor saFloor remPhys remSlots))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  rw [← hlrRec_eq]
  have hpack_lrsig : (ptsTo (spF + 0x190#64) .full (Arm64.leBytes64 lrSigPtr ++ Arm64.leBytes64 64#64) ∗
      ptsTo lrSigPtr .full lrRec.signature ∗ MallocngBlock γ lrSigPtr 64) ⊢
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature := by
    rw [← ptsToU64_pair_eq (spF + 0x190#64) lrSigPtr 64#64, sepConj_assoc]
    have h := pack_rustBoxSlice_full (γ := γ) (spF + 0x190#64) lrSigPtr lrRec.signature
      (by omega) (by omega) (by bv_omega) hlrSig_ne (by omega)
    rw [hlrSig_len] at h; exact h
  sep_rw [hpack_lrsig]
  -- 3. `KyberPreKeyFiles::save_last_resort(sp + 0x1750, storesPtr + 0x78, sp + 0x320)`
  have h1750_sp : ptsToUninit (spF + 0x1750#64) 3168 ⊢
      (ptsToUninit (spF + 0x1750#64) 48 ∗ ptsToUninit (spF + 0x1780#64) 3120) := by
    rw [ptsToUninit_add (addr := spF + 0x1750#64) (m := 48) (n := 3120) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [h1750_sp]
  dsimp only [StoresOwn]
  sym_open_inv as ⟨_⟩
  have h78_80 : (storesPtr + 0x78#64).toNat + 80 ≤ 2 ^ 64 := by bv_omega
  sym_steps to 0x40
  let rp1 := remPhys - kyberPreKeyNewPoolPhys lrEk.length lrDk.length lrRec.signature.length
  let rs1 := remSlots - kyberPreKeyNewPoolSlots6400 lrEk.length lrDk.length lrRec.signature.length
  have hp2 : kpkSaveLrPoolPhys lrRec 0 ≤ rp1 := by
    dsimp only [rp1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len]; unfold stage7Phys at hphys_out; omega
  have hs2 : kpkSaveLrPoolSlots6400 lrRec 0 ≤ rs1 := by
    dsimp only [rs1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len]; unfold stage7Slots at hslots_out; omega
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.kpk_save_last_resort_ok (spF + 0x1750#64) (storesPtr + 0x78#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) (spF + 0x320#64)
      26 .full [] lrRec gid0 ma0 m0 paFloor saFloor rp1 rs1))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x1750#64)
    (by sep_frame; exact Entails.rfl) fun pad1 hpad1 => ?_
  sym_steps to 0x50
  refine reaches_forget_resUnit (spF + 0x1750#64) hpad1
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  -- 4. Save `sretPtr` (`[sp+0x28]`), `-1#64` (`[sp+0x1a8]`), `PublicFiles::kyber_pre_key("last-resort-kyber-pre-keys")`
  refine reaches_extract_ro (hrm_ro_49 hctx) rfl (by decide)
    (by sep_frame; exact Entails.rfl) fun hro49_bnd => ?_
  rw [ro49_bytes_eq] at hro49_bnd ⊢
  sym_steps to 0x74
  rw [hro49_ne]
  let rp2 := rp1 - kpkSaveLrPoolPhys lrRec 0
  let rs2 := rs1 - kpkSaveLrPoolSlots6400 lrRec 0
  have hp3 : pubKyberPoolPhys lastResortKyberDirBytes.length 3 ≤ rp2 := by
    dsimp only [rp2, rp1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len, show lastResortKyberDirBytes.length = 26 from rfl]
    unfold stage7Phys at hphys_out; omega
  have hs3 : pubKyberPoolSlots6400 lastResortKyberDirBytes.length 3 ≤ rs2 := by
    dsimp only [rs2, rs1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len, show lastResortKyberDirBytes.length = 26 from rfl]
    unfold stage7Slots at hslots_out; omega
  have hro49_bv : BitVec.zeroExtend 64 (BitVec.truncate 32 0x1a#64) =
      BitVec.ofNat 64 lastResortKyberDirBytes.length := by decide
  sym_call (liftRunAtomOk cliRunSub1bdcAtom 0x1bdc
    (deps.cli.pub_kyber_pre_key_ok (spF + 0x1750#64) (storesPtr + 280#64)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) (spF + 0x320#64)
      6 .discarded .full
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
       (regIdFileBytes, le32 (keygenRegId tape)),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
         le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++
           (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList)]
      lastResortKyberDirBytes lrRec gid0 ma0 m0 paFloor saFloor rp2 rs2))
  have hsimd := runSimdSaved_step ‹CalleeSavedPreserved _ _› hsimd
  refine reaches_open_resUnit (MallocngBlock γ) (spF + 0x1750#64)
    (by sep_frame; exact Entails.rfl) fun pad2 hpad2 => ?_
  sym_steps to 0x84
  refine reaches_forget_resUnit (spF + 0x1750#64) hpad2
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 48 3120 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) .discarded lastResortKyberDirBytes)
    (by sep_frame; exact Entails.rfl) ?_
  -- Relax `DeserHeap0` to `(remPhysOut, remSlotsOut)`
  let rp3 := rp2 - pubKyberPoolPhys lastResortKyberDirBytes.length 3
  let rs3 := rs2 - pubKyberPoolSlots6400 lastResortKyberDirBytes.length 3
  refine reaches_deserHeap0_mono γ pl (rp := rp3) (rp' := remPhysOut) (rs := rs3) (rs' := remSlotsOut)
    (by dsimp only [rp3, rp2, rp1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len, show lastResortKyberDirBytes.length = 26 from rfl]; unfold stage7Phys at hphys_out; omega)
    (by dsimp only [rs3, rs2, rs1, lrRec, idKp] at *; rw [hek_len, hdk_len, hlrSig_len, show lastResortKyberDirBytes.length = 26 from rfl]; unfold stage7Slots at hslots_out; omega)
    (by sep_frame; exact Entails.rfl) ?_
  -- Repack `StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresAfterPrelude meName meDev tape)`
  have hup_lr : dirUpsert [] (decimalBytes 1) (SignedPreKeyRecordStructure.encode lrRec) =
      [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] := rfl
  have hup_pub : dirUpsert
      [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
       (regIdFileBytes, le32 (keygenRegId tape)),
       (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1),
         le32 1#32 ++ (keygenCurveKeyPair tape 36).publicKey.serialize ++
           (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList)]
      (pathBytes lastResortKyberDirBytes (decimalBytes lrRec.id.toNat))
      (le32 lrRec.id ++ lrRec.publicKey ++ lrRec.signature) =
      (keygenStoresAfterPrelude meName meDev tape).pubDir := by
    have hid1 : lrRec.id = 1#32 := by rw [hlrRec_eq]
    rw [hid1]
    simp [dirUpsert, keygenStoresAfterPrelude, keygenPubIdentityKeyFileBytes, regIdFileBytes,
      pathBytes, keygenSignedPreKeysSubdirBytes, lastResortKyberDirBytes, decimalBytes, lrRec, idKp]
  rw [hup_lr, hup_pub]
  -- Pack `KeygenPreludeLiveFrame`
  have hpack_live : (ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗
      ptsToUninit (spF + 0x38#64) 0x158 ∗
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature ∗
      ptsToUninit (spF + 0x1a0#64) 8 ∗
      ptsToU64 (spF + 0x1a8#64) .full 0xffffffffffffffff#64 ∗
      ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
      (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
      RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full
        (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList ∗
      ptsToUninit (spF + 0x1cc#64) 0x54 ∗
      ptsToUninit (spF + 0x260#64) 0x40 ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full
        { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
          privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
          signature := (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
          timestamp := 0#64 } ∗
      ptsToUninit (spF + 0x2f8#64) 8 ∗
      KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x320#64) .full lrRec ∗
      ptsToUninit (spF + 0x378#64) 8 ∗
      ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
      ptsToUninit (spF + 0x29d0#64) 0x20) ⊢
      KeygenPreludeLiveFrame γ spF sretPtr tape (BitVec.ofNat 64 cap23) x28Val := by
    unfold KeygenPreludeLiveFrame; rw [hkp]; dsimp only [idKp, lrRec]
    have hw28 : ptsToU64 (spF + 0x1a8#64) .full 0xffffffffffffffff#64 ⊢
        ∃ₛ w28 : BitVec 64, ptsToU64 (spF + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp
           else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat) := by
      refine Entails.trans ?_ (sepExists_intro _ 0xffffffffffffffff#64)
      simp only [show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte, Carbon.sepConj_emp]
      exact Entails.rfl
    have hcap : (ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ⊢
        ∃ₛ (c : Nat) (p : BitVec 64),
          ⌜BitVec.ofNat 64 cap23 = BitVec.ofNat 64 c ∧ c < 2 ^ 63⌝ ∗
          ptsToU64 (spF + 0x1b0#64) .full p ∗
          (if c = 0 then emp else ⌜p ≠ 0#64⌝ ∗ ptsToUninit p c ∗ MallocngBlock γ p c) := by
      refine Entails.trans ?_ (sepExists_intro _ cap23)
      refine Entails.trans ?_ (sepExists_intro _ ptr23)
      exact pure_sepConj_intro_left ⟨rfl, hcap23_63⟩ Entails.rfl
    sep_rw [hw28, hcap]; sep_cancel
  sep_rw [hpack_live]
  have hpack_st : (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full
        [(keygenAddressFileBytes, addressTextBytes meName meDev),
         (idKeyPairFileBytes, IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
         (regIdFileBytes, le32 (keygenRegId tape))] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full
        [(decimalBytes 1, SignedPreKeyRecordStructure.encode
          { id := 1#32, publicKey := (keygenCurveKeyPair tape 36).publicKey.serialize,
            privateKey := (keygenCurveKeyPair tape 36).privateKey.bytes.toList,
            signature := (realXeddsaSignVec idKp.privateKey.bytes (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList,
            timestamp := 0#64 })] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full
        [(decimalBytes 1, SignedPreKeyRecordStructure.encode lrRec)] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full
        (keygenStoresAfterPrelude meName meDev tape).pubDir) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresAfterPrelude meName meDev tape) := by
    unfold StoresOwn; refine pure_sepConj_intro_left hstores ?_
    dsimp only [keygenStoresAfterPrelude, idKp, lrRec]; sep_cancel
  sep_rw [hpack_st]
  -- 5. `ldr w8, [sp, #0x1c8]; cbz w8, +0x233c` (`+0x760`) else `mov w22, #1; str x19, [sp, #0x30]` (`+0x94`)
  sym_steps to 0x88
  sym_branch hcbz_n
  · have hn0 : n = 0 := by
      have h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = 0#64 := beq_iff_eq.mp hcbz_n
      have := congrArg BitVec.toNat h0
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
    subst hn0; simp only [↓reduceIte, ↓reduceDIte]
    refine reaches_exit_cliRunSub_bv cliRunSub1bdcAtom 0x1bdc 0x760#64 CLI_RUN_KEYGEN_LOOP_EXIT_OFF (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
    unfold KeygenEpilogueFrame; simp only [↓reduceIte]
    dsimp only [keygenStoresFinal, keygenStoresPrefix, idKp]
    have hunf_st0 : StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresAfterPrelude meName meDev tape) ⊢
        DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full (keygenStoresAfterPrelude meName meDev tape).identityOwn ∗
        DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full (keygenStoresAfterPrelude meName meDev tape).identityPeers ∗
        DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full (keygenStoresAfterPrelude meName meDev tape).signed ∗
        DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full (keygenStoresAfterPrelude meName meDev tape).kyberOneTime ∗
        DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full (keygenStoresAfterPrelude meName meDev tape).kyberLastResort ∗
        DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full (keygenStoresAfterPrelude meName meDev tape).oneTime ∗
        DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full (keygenStoresAfterPrelude meName meDev tape).sessions ∗
        DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full (keygenStoresAfterPrelude meName meDev tape).pubDir := by
      unfold StoresOwn; exact pure_sepConj_elim_left (fun _ => Entails.rfl)
    sep_rw [hunf_st0]
    refine Entails.trans (pure_sepConj_intro_left hstores Entails.rfl) ?_
    sep_cancel
  · have hn_ne : n ≠ 0 := by
      intro h0; subst h0; simp at hcbz_n
    simp only [hn_ne, ↓reduceIte, ↓reduceDIte]
    sym_steps to 0x94
    refine reaches_exit_cliRunSub cliRunSub1bdcAtom 0x1bdc 0x94 CLI_RUN_KEYGEN_LOOP_HDR_OFF rfl
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_ (Carbon.Reaches.refl_post onExit _ _)
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans ?_ (sepExists_intro _ rb1)
    have hx8_eq : rb1.x8.truncate 32 = BitVec.ofNat 32 n := by
      dsimp only [rb1]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hx22_eq : rb1.x22.truncate 32 = 1#32 := by dsimp only [rb1]; decide
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hsimd⟩ ?_
    unfold KeygenLoopInv.regsOk KeygenLoopInv.sepProp KeygenEpilogueFrame
    simp only [hn_ne, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
    dsimp only [keygenStoresPrefix, idKp]
    have hregOk : rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
        rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x28 = x28Val ∧
        rb1.x8.truncate 32 = BitVec.ofNat 32 n ∧ rb1.x22.truncate 32 = 1#32 :=
      ⟨rfl, rfl, rfl, rfl, rfl, hx8_eq, hx22_eq⟩
    refine Entails.trans (pure_sepConj_intro_left hregOk Entails.rfl) ?_
    sep_cancel

/-! ## Prelude Frame Partition, Budget Bounds, & Stage 5–7 Assembly (`+0x14c8..+0x1c70` / `+0x233c`) -/

private theorem poolAllocPhys_le (req : Nat) : poolAllocPhys req ≤ 2 * req + 24576 := by
  unfold poolAllocPhys
  by_cases h0 : req = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : req ≤ 126 <;> simp [h1]

private theorem poolAllocSlots6400_le (req : Nat) : poolAllocSlots6400 req ≤ 25600 := by
  unfold poolAllocSlots6400
  repeat (first | split | omega)

private theorem stage1aPhys_le {len : Nat} (hlen : len ≤ 8180) :
    stage1aPhys len ≤ 200000 := by
  unfold stage1aPhys addressTextPoolPhys
  have h1 := poolAllocPhys_le len
  have h2 := poolAllocPhys_le (Nat.max 8 (2 * len))
  have hmax : Nat.max 8 (2 * len) ≤ 16360 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hdec : LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_PHYS = 1024 := rfl
  have hd0 : dirPutStrPoolPhys 7 0 = 25344 := by decide
  have hd1 : dirPutStrPoolPhys 17 1 = 25344 := by decide
  have hd2 : dirPutStrPoolPhys 15 2 = 25344 := by decide
  have hid : ID_KP_SER_POOL_PHYS = 2048 := rfl
  have hp4 : poolAllocPhys 4 = 384 := by decide
  rw [hdec, hd0, hd1, hd2, hid, hp4]; omega

private theorem stage1aSlots_le (len : Nat) : stage1aSlots len ≤ 200000 := by
  unfold stage1aSlots addressTextPoolSlots6400
  have h1 := poolAllocSlots6400_le len
  have h2 := poolAllocSlots6400_le (Nat.max 8 (2 * len))
  have hdec : LibsignalBinary.Proofs.Cli.KeygenPoolDefs.DECIMAL_POOL_SLOTS6400 = 1024 := rfl
  have hd0 : dirPutStrPoolSlots6400 7 0 = 25975 := by decide
  have hd1 : dirPutStrPoolSlots6400 17 1 = 25975 := by decide
  have hd2 : dirPutStrPoolSlots6400 15 2 = 25975 := by decide
  have hid : ID_KP_SER_POOL_SLOTS6400 = 2048 := rfl
  have hs4 : poolAllocSlots6400 4 = 375 := by decide
  rw [hdec, hd0, hd1, hd2, hid, hs4]; omega

private theorem stage6Phys_le : stage6Phys ≤ 200000 := by decide

private theorem stage6Slots_le : stage6Slots ≤ 200000 := by decide

private theorem stage7Phys_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Phys (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  let lrRec := keygenKyberRecord idSk tape 1#32 132 388
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  have hlrRec_eq : lrRec = ({ id := 1#32, publicKey := 8#8 :: lrEk, privateKey := 8#8 :: lrDk, signature := lrRec.signature, timestamp := 0#64 } : SignedPreKeyRecordStructure) := by
    dsimp only [lrRec, keygenKyberRecord]; rw [hkp]
  have hlrSig_len : lrRec.signature.length = 64 := by
    dsimp only [lrRec, keygenKyberRecord]; exact List.Vector.toList_length _
  have henc : (SignedPreKeyRecordStructure.encode lrRec).length = 4812 :=
    lrRec_encode_len lrRec (by rw [hlrRec_eq]) (by rw [hlrRec_eq]; simp [hkp_lens.1])
      (by rw [hlrRec_eq]; simp [hkp_lens.2]) hlrSig_len (by rw [hlrRec_eq])
  change stage7Phys lrRec ≤ 500000
  unfold stage7Phys kpkSaveLrPoolPhys
    LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolPhys
  rw [henc]; dsimp only
  have h1 : kyberPreKeyNewPoolPhys 1568 3168 64 ≤ 200000 := by decide
  have h2 : (poolAllocPhys 4812 + 1024) + dirPutStrPoolPhys 1 0 + 1024 ≤ 100000 := by decide
  have h3 : pubKyberPoolPhys 26 3 ≤ 200000 := by decide
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

private theorem stage7Slots_le (idSk : PrivateKey) (tape : List (BitVec 8)) :
    stage7Slots (keygenKyberRecord idSk tape 1#32 132 388) ≤ 500000 := by
  let lrRec := keygenKyberRecord idSk tape 1#32 132 388
  have hkp_eq := keygenKyberPair_eq tape 132
  have hkp_lens := kyber1024KeyPair_lengths (stride4Bytes64 tape 132).toList
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  rw [hkp] at hkp_eq; rw [← hkp_eq] at hkp_lens
  have hlrRec_eq : lrRec = ({ id := 1#32, publicKey := 8#8 :: lrEk, privateKey := 8#8 :: lrDk, signature := lrRec.signature, timestamp := 0#64 } : SignedPreKeyRecordStructure) := by
    dsimp only [lrRec, keygenKyberRecord]; rw [hkp]
  have hlrSig_len : lrRec.signature.length = 64 := by
    dsimp only [lrRec, keygenKyberRecord]; exact List.Vector.toList_length _
  have henc : (SignedPreKeyRecordStructure.encode lrRec).length = 4812 :=
    lrRec_encode_len lrRec (by rw [hlrRec_eq]) (by rw [hlrRec_eq]; simp [hkp_lens.1])
      (by rw [hlrRec_eq]; simp [hkp_lens.2]) hlrSig_len (by rw [hlrRec_eq])
  change stage7Slots lrRec ≤ 500000
  unfold stage7Slots kpkSaveLrPoolSlots6400
    LibsignalBinary.Proofs.Cli.MainRunKeygenBase.spkEncodeToVecPoolSlots6400
  rw [henc]; dsimp only
  have h1 : kyberPreKeyNewPoolSlots6400 1568 3168 64 ≤ 200000 := by decide
  have h2 : (poolAllocSlots6400 4812 + 1024) + dirPutStrPoolSlots6400 1 0 + 1024 ≤ 100000 := by decide
  have h3 : pubKyberPoolSlots6400 26 3 ≤ 200000 := by decide
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

private theorem prelude_frame_split (spF : BitVec 64) :
    ptsToUninit spF 10736 ⊢
      (ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
       ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
       ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 8 ∗
       ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1b0#64) 8 ∗
       ptsToUninit (spF + 0x1b8#64) 16 ∗ ptsToUninit (spF + 0x1c8#64) 4 ∗
       ptsToUninit (spF + 0x1cc#64) 0x54 ∗ ptsToUninit (spF + 0x220#64) 64 ∗
       ptsToUninit (spF + 0x260#64) 0x40 ∗ ptsToUninit (spF + 0x2a0#64) 88 ∗
       ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 32 ∗
       ptsToUninit (spF + 0x320#64) 88 ∗ ptsToUninit (spF + 0x378#64) 8 ∗
       ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
       ptsToUninit (spF + 0x3d8#64) 0xf8 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
       ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
       ptsToUninit (spF + 0x29d0#64) 0x20) := by
  rw [keygen_frame_uninit_eq spF]; exact Entails.rfl

/-- Composed Stages 5–6 (`cliRunAtom + 0x14c8..+0x1bdc`): `MainRunKeygenPreludeSeed`
(`64 × Coins::next_u32` stride-4 scatter) → Stage 6 (`Kyber-1024` keygen + box + `lrSig`),
framed cleanly over only the `14` stack/heap resources touched before Stage 7. -/
private theorem run_prelude_14c8_to_1bdc
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr spkSigCopy1 : BitVec 64)
    (dqTape : Dfrac) (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hphys : stage6Phys ≤ remPhys) (hslots : stage6Slots ≤ remSlots)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let (lrEk, lrDk) := keygenKyberPair tape 132
    let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (pl.atomAddr cliRunAtom.id + 0x1bdc#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x38#64) 0x158 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x300#64) 32 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ (rb1 : MachineRegs) (msgPtr : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x20 = sretPtr ∧ rb1.x21 = 0xffffffffffffffff#64 ∧
          rb1.x22 = msgPtr ∧ rb1.x23 = rb.x23 ∧ rb1.x28 = rb.x28 ∧
          msgPtr ≠ 0#64 ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit (spF + 0x38#64) 0x158 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        ptsToUninit (spF + 0x4d0#64) 8 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x4d8#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x4e8#64) 4712 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit msgPtr 1569 ∗ MallocngBlock γ msgPtr 1569 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
          (tape.drop (keygenCoinsOff 0)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - stage6Phys) (remSlots - stage6Slots)) := by
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  dsimp only; unfold ReachesAt
  have hsp_seed : (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
      ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToUninit (spF + 0x1750#64) 3168) ⊢
      (ptsToUninit (spF + 0x38#64) 0x24 ∗ ptsToUninit (spF + 0x5c#64) 0x134 ∗
       ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x19c#64) 4 ∗
       ptsToUninit (spF + 0x1a8#64) 4 ∗ ptsToUninit (spF + 0x1ac#64) 4 ∗
       ptsToUninit (spF + 0x1750#64) 64 ∗ ptsToUninit (spF + 0x1790#64) 3104) := by
    rw [ptsToUninit_add (addr := spF + 0x38#64) (m := 0x24) (n := 0x134) (by decide),
        ptsToUninit_add (addr := spF + 0x190#64) (m := 0xc) (n := 4) (by decide),
        ptsToUninit_add (addr := spF + 0x1a8#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64) (m := 64) (n := 3104) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hsp_seed]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_keygen_prelude_seed_at hpl hctx rb0 rb spF nextPtr dqTape tape remCap
      hsp_al hsp_bnd (by omega) hsp hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb5
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h5_sp, h5_fp, h5_x19, h5_x20, h5_x21, h5_x23, _, h5_x28, h5_x0, h5_x8, h5_simd⟩
  rw [hfp] at h5_fp; rw [hx19] at h5_x19; rw [hx20] at h5_x20; rw [hx21] at h5_x21
  have hmg_seed : (ptsToUninit (spF + 0x38#64) 0x24 ∗ ptsToUninit (spF + 0x5c#64) 0x134 ∗
      ptsToUninit (spF + 0x190#64) 0xc ∗ ptsToUninit (spF + 0x19c#64) 4 ∗
      ptsToUninit (spF + 0x1a8#64) 4 ∗ ptsToUninit (spF + 0x1ac#64) 4) ⊢
      (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
       ptsToUninit (spF + 0x1a8#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x38#64) (m := 0x24) (n := 0x134) (by decide),
        ptsToUninit_add (addr := spF + 0x190#64) (m := 0xc) (n := 4) (by decide),
        ptsToUninit_add (addr := spF + 0x1a8#64) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hmg_seed]
  have hst6 := run_prelude_197c_at deps rb0 rb5 spF fp sretPtr storesPtr nextPtr spkSigCopy1
    dqTape tape gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap
    hpl hctx hrt hntt hphys hslots hsp_al hsp_bnd hstack
    h5_sp h5_fp h5_x19 h5_x20 h5_x21 h5_x0 h5_x8 h5_simd
  dsimp only at hst6; rw [hkp] at hst6; dsimp only at hst6; unfold ReachesAt at hst6
  have hfr6 := Reaches.frame (R :=
    ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x190#64) 16 ∗
      ptsToUninit (spF + 0x1a8#64) 8) hst6
  refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hfr6)
  intro pc_end
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  rw [Carbon.sepExists_sepConj_left]; refine sepExists_mono fun rb6 => ?_
  rw [Carbon.sepExists_sepConj_left]; refine sepExists_mono fun msgPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h6 => ?_
  refine pure_sepConj_intro_left
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1,
     h6.2.2.2.2.2.2.1.trans h5_x23, h6.2.2.2.2.2.2.2.1.trans h5_x28,
     h6.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2⟩ ?_
  sep_cancel

/-- Composed Stages 5–7 (`cliRunAtom + 0x14c8..+0x1c70` / `+0x233c`): `run_prelude_14c8_to_1bdc`
→ Stage 7 (`KyberPreKeyRecord::new` + `save_last_resort` + `PublicFiles::kyber_pre_key` + `n = 0` skip). -/
private theorem run_prelude_14c8_to_end_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr spkSigCopy1 ptr23 x28Val : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n cap23 : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots remPhysOut remSlotsOut remCap : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hn_le : n ≤ 100) (hcap23_63 : cap23 < 2 ^ 63)
    (hphys_out : remPhysOut + stage6Phys +
      stage7Phys (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remPhys)
    (hslots_out : remSlotsOut + stage6Slots +
      stage7Slots (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388) ≤ remSlots)
    (hphys_loop : n * ITER_POOL_PHYS ≤ remPhysOut)
    (hslots_loop : n * ITER_POOL_SLOTS6400 ≤ remSlotsOut)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64) (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 cap23) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    let idKp := keygenCurveKeyPair tape 0
    let regId := keygenRegId tape
    let spkKp := keygenCurveKeyPair tape 36
    let spkPub := spkKp.publicKey.serialize
    let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
    let spkRec : SignedPreKeyRecordStructure :=
      { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
        signature := spkSig, timestamp := 0#64 }
    let stPre : StoresState :=
      { identityOwn :=
          [(keygenAddressFileBytes, addressTextBytes meName meDev),
           (idKeyPairFileBytes,
             IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
           (regIdFileBytes, le32 regId)]
        identityPeers := []
        signed := [(decimalBytes 1, SignedPreKeyRecordStructure.encode spkRec)]
        kyberOneTime := []
        kyberLastResort := []
        oneTime := []
        sessions := []
        pubDir :=
          [(keygenPubIdentityKeyFileBytes, idKp.publicKey.serialize),
           (regIdFileBytes, le32 regId),
           (pathBytes keygenSignedPreKeysSubdirBytes (decimalBytes 1), le32 1#32 ++ spkPub ++ spkSig)] }
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x14c8#64)
      (pl.atomAddr cliRunAtom.id +
        if n = 0 then CLI_RUN_KEYGEN_LOOP_EXIT_OFF else CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 0x28 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        ptsToUninit (spF + 0x190#64) 16 ∗ ptsToU64 (spF + 0x1a0#64) .full spkSigCopy1 ∗
        ptsToUninit (spF + 0x1a8#64) 8 ∗ ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
        (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23) ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (spF + 0x1cc#64) 0x54 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗ ptsToUninit (spF + 0x300#64) 32 ∗
        ptsToUninit (spF + 0x320#64) 88 ∗ ptsToUninit (spF + 0x378#64) 8 ∗
        ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x3d8#64) 0xf8 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
        ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568 ∗
        ptsToUninit (spF + 0x29d0#64) 0x20 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full stPre ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min 132 tape.length)) ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (Nat.min 132 tape.length)) (tape.drop 132) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x23 = BitVec.ofNat 64 cap23 ∧ rb1.x28 = x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        (if hn0 : n = 0 then
          KeygenEpilogueFrame γ spF sretPtr storesPtr 0 tape (BitVec.ofNat 64 cap23) x28Val ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev 0 tape) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
            (tape.drop (keygenCoinsOff 0)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhysOut remSlotsOut
        else
          let inv : KeygenLoopInv pl γ :=
            { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le,
              spF := spF, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
              x23Val := BitVec.ofNat 64 cap23, x28Val := x28Val,
              meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
              gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
              remPhys0 := remPhysOut, remSlots0 := remSlotsOut,
              hphys_rem := hphys_loop, hslots_rem := hslots_loop }
          ⌜inv.regsOk rb1⌝ ∗ inv.sepProp)) := by
  dsimp only; unfold ReachesAt
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have h56 := run_prelude_14c8_to_1bdc deps rb0 rb spF fp sretPtr storesPtr nextPtr spkSigCopy1
    dqTape tape gid0 ma0 m0 paFloor saFloor remPhys remSlots remCap
    hpl hctx hrt hntt (by omega) (by omega) hsp_al hsp_bnd hstack
    hsp hfp hx19 hx20 hx21 hsimd
  dsimp only at h56; rw [hkp] at h56; dsimp only at h56
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) h56 ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb6
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro msgPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h6_sp, h6_fp, h6_x19, h6_x20, h6_x21, h6_x22, h6_x23, h6_x28, hmsg_ne, h6_simd⟩
  rw [hx23] at h6_x23; rw [hx28] at h6_x28
  have hst7 := run_prelude_1bdc_at deps rb0 rb6 spF fp sretPtr storesPtr nextPtr msgPtr ptr23 x28Val
    dqTape meName meDev n cap23 tape gid0 ma0 m0 paFloor saFloor
    (remPhys - stage6Phys) (remSlots - stage6Slots) remPhysOut remSlotsOut remCap
    hpl hctx hn_le hcap23_63 hmsg_ne (by omega) (by omega) hphys_loop hslots_loop
    hsp_al hsp_bnd hstores (by omega) h6_sp h6_fp h6_x19 h6_x20 h6_x21 h6_x22 h6_x23 h6_x28 h6_simd
  dsimp only at hst7; rw [hkp] at hst7; dsimp only at hst7; unfold ReachesAt at hst7
  refine Reaches.mono_pre ?_ hst7
  generalize (keygenKyberRecord (keygenCurveKeyPair tape 0).privateKey tape 1#32 132 388).signature = lrSigBytes
  generalize (realXeddsaSignVec (keygenCurveKeyPair tape 0).privateKey.bytes
    (keygenCurveKeyPair tape 36).publicKey.serialize (tapeSliceVec tape 68 64)).toList = spkSigBytes
  sep_cancel

/-- `Call::Keygen` prelude (`cliRunAtom + 0x0220`) reaching either the loop header (`+0x1c70`,
when `n > 0`) or directly the post-loop exit (`+0x233c`, when `n = 0`) under `DeserHeap0` and
`SampleNttExcuseCtxKeygen` (`C12`). -/
theorem run_keygen_prelude_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr callPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hname : meName.length ≤ 8180)
    (hn_le : n ≤ 100)
    (hphys : PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys)
    (hslots : PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_ENTRY_OFF)
      (pl.atomAddr cliRunAtom.id +
        if n = 0 then CLI_RUN_KEYGEN_LOOP_EXIT_OFF else CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
        CoinsState pl dqTape nextPtr tape ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ (rb1 : MachineRegs) (x23Val x28Val : BitVec 64),
        ⌜rb1.sp = spF ∧ rb1.x29 = fp ∧ rb1.x19 = storesPtr ∧
          rb1.x23 = x23Val ∧ rb1.x28 = x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56 ∗
        (if hn0 : n = 0 then
          KeygenEpilogueFrame γ spF sretPtr storesPtr 0 tape x23Val x28Val ∗
          StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev 0 tape) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff 0) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff 0) tape.length))
            (tape.drop (keygenCoinsOff 0)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400)
        else
          let inv : KeygenLoopInv pl γ :=
            { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le,
              spF := spF, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
              x23Val := x23Val, x28Val := x28Val,
              meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
              gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
              remPhys0 := remPhys - PRELUDE_POOL_PHYS,
              remSlots0 := remSlots6400 - PRELUDE_POOL_SLOTS6400,
              hphys_rem := by omega, hslots_rem := by omega }
          ⌜inv.regsOk rb1⌝ ∗ inv.sepProp)) := by
  have _ : True := by let _ := hplK; let _ := hctxK; let _ := hsret; trivial
  have h1a_p := stage1aPhys_le hname
  have h1a_s := stage1aSlots_le meName.length
  have hspk_p := spkStagePhys_le
  have hspk_s := spkStageSlots_le
  have h6_p := stage6Phys_le
  have h6_s := stage6Slots_le
  have h7_p := stage7Phys_le (keygenCurveKeyPair tape 0).privateKey tape
  have h7_s := stage7Slots_le (keygenCurveKeyPair tape 0).privateKey tape
  have hpre_p : PRELUDE_POOL_PHYS = 4194304 := rfl
  have hpre_s : PRELUDE_POOL_SLOTS6400 = 4000000 := rfl
  unfold ReachesAt; dsimp only [CLI_RUN_KEYGEN_ENTRY_OFF]
  sep_rw [prelude_frame_split spF]
  have hsp_pre : (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
      ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
      ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568) ⊢
      (ptsToUninit (spF + 0x38#64) 0x18 ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 0x138 ∗
       ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x330#64) 72 ∗
       ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 48 ∗
       ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x510#64) 4672 ∗
       ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x1770#64) 3136 ∗
       ptsToUninit (spF + 0x23b0#64) 24 ∗ ptsToUninit (spF + 0x23c8#64) 1544) := by
    rw [show (0x158 : Nat) = 0x18 + (8 + 0x138) from rfl,
        ptsToUninit_add (addr := spF + 0x38#64) (m := 0x18) (n := 8 + 0x138) (by decide),
        ptsToUninit_add (addr := spF + 0x38#64 + 0x18#64) (m := 8) (n := 0x138) (by decide),
        ptsToUninit_add (addr := spF + 0x320#64) (m := 16) (n := 72) (by decide),
        ptsToUninit_add (addr := spF + 0x380#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64) (m := 64) (n := 4672) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 3136) (by decide),
        ptsToUninit_add (addr := spF + 0x23b0#64) (m := 24) (n := 1544) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hsp_pre]
  have hst0_un : StoresOwn pl (MallocngBlock γ) storesPtr .full {} ⊢
      (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
       DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) := by
    unfold StoresOwn; exact pure_sepConj_elim_left fun _ => Entails.rfl
  sep_rw [hst0_un]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_0220_at deps rb0 rb spF fp sretPtr callPtr storesPtr nextPtr
      dqTape meName meDev n tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap
      hpl hctx hrt hname (by omega) (by omega) hsp_al hsp_bnd (by omega)
      hsp hfp hx19 hx20 hx21 hx25 hx27 hsimd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb1
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap23
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro ptr23
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h1_sp, h1_fp, h1_x19, h1_x20, h1_x21, h1_x23, h1_x24, h1_x26, h1_x27, h1_x28, hcap23_63, h1_simd⟩
  let idKp := keygenCurveKeyPair tape 0
  let regId := keygenRegId tape
  let st1 : StoresState :=
    { identityOwn :=
        [(keygenAddressFileBytes, addressTextBytes meName meDev),
         (idKeyPairFileBytes,
           IdentityKeyPairStructure.encode ⟨idKp.publicKey.serialize, idKp.privateKey.bytes.toList⟩),
         (regIdFileBytes, le32 regId)] }
  have hst1_pk : (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full
        [(keygenAddressFileBytes, addressTextBytes meName meDev),
         (idKeyPairFileBytes,
           IdentityKeyPairStructure.encode ⟨(keygenCurveKeyPair tape 0).publicKey.serialize,
             (keygenCurveKeyPair tape 0).privateKey.bytes.toList⟩),
         (regIdFileBytes, le32 (keygenRegId tape))] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr cst8Atom.id) 8 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full st1 := by
    unfold StoresOwn; exact pure_sepConj_intro_left hstores Entails.rfl
  sep_rw [hst1_pk]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (run_prelude_spk_stores_0354_at deps rb0 rb1 spF fp sretPtr storesPtr nextPtr dqTape tape
      st1 rfl rfl cap23 ptr23 rb.x28 gid0 ma0 m0 paFloor saFloor
      (remPhys - stage1aPhys meName.length) (remSlots6400 - stage1aSlots meName.length) remCap
      hpl hctx hrt (by omega) (by omega) hsp_al hsp_bnd (by omega)
      h1_sp h1_fp h1_x19 h1_x20 h1_x21 h1_x23 h1_x24 h1_x26 h1_x27 h1_x28 h1_simd) ?_
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro rb2
  rw [Carbon.sepExists_sepConj_left]; apply Reaches.exists_left; intro spkSigCopy1
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨h2_sp, h2_fp, h2_x19, h2_x20, h2_x21, h2_x23, _, h2_x28, h2_simd⟩
  have hsp_mg : (ptsToUninit (spF + 0x38#64) 0x18 ∗ ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x58#64) 0x138 ∗
      ptsToUninit (spF + 0x320#64) 16 ∗ ptsToUninit (spF + 0x330#64) 72 ∗
      ptsToUninit (spF + 0x380#64) 8 ∗ ptsToUninit (spF + 0x388#64) 48 ∗
      ptsToUninit (spF + 0x4d0#64) 64 ∗ ptsToUninit (spF + 0x510#64) 4672 ∗
      ptsToUninit (spF + 0x1750#64) 32 ∗ ptsToUninit (spF + 0x1770#64) 3136 ∗
      ptsToUninit (spF + 0x23b0#64) 24 ∗ ptsToUninit (spF + 0x23c8#64) 1544) ⊢
      (ptsToUninit (spF + 0x38#64) 0x158 ∗ ptsToUninit (spF + 0x320#64) 88 ∗
       ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x4d0#64) 4736 ∗
       ptsToUninit (spF + 0x1750#64) 3168 ∗ ptsToUninit (spF + 0x23b0#64) 1568) := by
    rw [show (0x158 : Nat) = 0x18 + (8 + 0x138) from rfl,
        ptsToUninit_add (addr := spF + 0x38#64) (m := 0x18) (n := 8 + 0x138) (by decide),
        ptsToUninit_add (addr := spF + 0x38#64 + 0x18#64) (m := 8) (n := 0x138) (by decide),
        ptsToUninit_add (addr := spF + 0x320#64) (m := 16) (n := 72) (by decide),
        ptsToUninit_add (addr := spF + 0x380#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := spF + 0x4d0#64) (m := 64) (n := 4672) (by decide),
        ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 3136) (by decide),
        ptsToUninit_add (addr := spF + 0x23b0#64) (m := 24) (n := 1544) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel
  sep_rw [hsp_mg]
  have htail := run_prelude_14c8_to_end_at deps rb0 rb2 spF fp sretPtr storesPtr nextPtr
    spkSigCopy1 ptr23 rb.x28 dqTape meName meDev n cap23 tape
    gid0 ma0 m0 paFloor saFloor
    (remPhys - stage1aPhys meName.length - spkStagePhys)
    (remSlots6400 - stage1aSlots meName.length - spkStageSlots)
    (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400) remCap
    hpl hctx hrt hntt hn_le hcap23_63 (by omega) (by omega) (by omega) (by omega)
    hsp_al hsp_bnd hstores hstack h2_sp h2_fp h2_x19 h2_x20 h2_x21 h2_x23 h2_x28 h2_simd
  unfold ReachesAt at htail
  have hfr := Reaches.frame (R := ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56) htail
  refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hfr)
  intro pc_end; dsimp only
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  rw [Carbon.sepExists_sepConj_left]
  refine sepExists_mono fun rb3 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap23))
  refine Entails.trans ?_ (sepExists_intro _ rb.x28)
  sep_cancel

/-- Post-loop `Call::Keygen` epilogue (`cliRunAtom + 0x233c..+0x2c84`): drops the concrete
`KeygenEpilogueFrame`, packs `CliRunResultOwn pl (MallocngBlock γ) sretPtr (some (keygenStoresFinal ..., []))`,
and reclaims the full `10,736`-byte local frame (`C12`). -/
theorem run_keygen_epilogue_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr storesPtr nextPtr x23Val x28Val : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 4096 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx23 : rb.x23 = x23Val) (hx28 : rb.x28 = x28Val)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        KeygenEpilogueFrame γ spF sretPtr storesPtr n tape x23Val x28Val ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev n tape) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr
          (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ : True := by let _ := hplK; let _ := hctxK; let _ := hrt; let _ := hfp; trivial
  let idKp := keygenCurveKeyPair tape 0
  let spkKp := keygenCurveKeyPair tape 36
  let spkPub := spkKp.publicKey.serialize
  let spkSig := (realXeddsaSignVec idKp.privateKey.bytes spkPub (tapeSliceVec tape 68 64)).toList
  let spkRec : SignedPreKeyRecordStructure :=
    { id := 1#32, publicKey := spkPub, privateKey := spkKp.privateKey.bytes.toList,
      signature := spkSig, timestamp := 0#64 }
  let lrRec := keygenKyberRecord idKp.privateKey tape 1#32 132 388
  have hspkSig_len : spkSig.length = 64 := (realXeddsaSignVec _ _ _).2
  have hlrSig_len : lrRec.signature.length = 64 := by
    dsimp only [lrRec, keygenKyberRecord]; exact (realXeddsaSignVec _ _ _).2
  rcases hkp : keygenKyberPair tape 132 with ⟨lrEk, lrDk⟩
  have hcore := run_keygen_epilogue_233c_core deps rb0 rb spF sretPtr storesPtr x23Val x28Val
    n ⟨idKp.publicKey⟩ idKp.privateKey spkRec lrRec
    lrEk lrDk spkSig lrRec.signature
    (keygenStoresFinal meName meDev n tape)
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap
    hpl hctx hlrSig_len hspkSig_len hsp_al hsp_bnd hsret hstores hstack hsp hx19 hx23 hx28 hsimd
  unfold ReachesAt at hcore ⊢
  have hfr := Reaches.frame (R :=
    ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
      CoinsState pl dqTape
        (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
        (tape.drop (keygenCoinsOff n))) hcore
  have hpost : Reaches onExit (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        ptsToUninit spF 0x28 ∗ ptsToU64 (spF + 0x28#64) .full sretPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ ptsToUninit (spF + 0x38#64) 0x158 ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x190#64) .full lrRec.signature ∗
        ptsToUninit (spF + 0x1a0#64) 8 ∗
        (∃ₛ w28 : BitVec 64,
          ptsToU64 (spF + 0x1a8#64) .full w28 ∗
          (if BitVec.slt w28 1#64 then emp
           else ⌜x28Val ≠ 0#64⌝ ∗ ptsToUninit x28Val w28.toNat ∗ MallocngBlock γ x28Val w28.toNat)) ∗
        (∃ₛ (cap23 : Nat) (ptr23 : BitVec 64),
          ⌜x23Val = BitVec.ofNat 64 cap23 ∧ cap23 < 2 ^ 63⌝ ∗
          ptsToU64 (spF + 0x1b0#64) .full ptr23 ∗
          (if cap23 = 0 then emp else ⌜ptr23 ≠ 0#64⌝ ∗ ptsToUninit ptr23 cap23 ∗ MallocngBlock γ ptr23 cap23)) ∗
        RustBoxSliceOwn (MallocngBlock γ) (spF + 0x1b8#64) .full spkSig ∗
        ptsToU32 (spF + 0x1c8#64) .full (BitVec.ofNat 32 n) ∗
        ptsToUninit (spF + 0x1cc#64) 0x54 ∗
        IdentityKeyPairAt (spF + 0x220#64) .full ⟨idKp.publicKey⟩ idKp.privateKey ∗
        ptsToUninit (spF + 0x260#64) 0x40 ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x2a0#64) .full spkRec ∗
        ptsToUninit (spF + 0x2f8#64) 8 ∗
        KemKeyPairOwn (MallocngBlock γ) (spF + 0x300#64) .full lrEk lrDk ∗
        SignedPreKeyRecordStructureOwn (MallocngBlock γ) (spF + 0x320#64) .full lrRec ∗
        ptsToUninit (spF + 0x378#64) 8 ∗
        ptsToUninit (spF + 0x380#64) 56 ∗ ptsToUninit (spF + 0x3b8#64) 32 ∗
        ptsToUninit (spF + 0x3d8#64) 0xf8 ∗
        ptsToUninit (spF + 0x4d0#64) 4736 ∗ ptsToUninit (spF + 0x1750#64) 3168 ∗
        ptsToUninit (spF + 0x23b0#64) 1568 ∗ ptsToUninit (spF + 0x29d0#64) 0x20 ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full (keygenStoresFinal meName meDev n tape) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)))
      (fun pc' => ⌜pc' = pl.atomAddr cliRunAtom.id + 0x2c84#64⌝ ∗
        ∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
          ptsToUninit spF 10736 ∗ ptsToUninit storesPtr 320 ∗
          CliRunResultOwn pl (MallocngBlock γ) sretPtr
            (some (keygenStoresFinal meName meDev n tape, [])) ∗
          ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
          CoinsState pl dqTape
            (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
            (tape.drop (keygenCoinsOff n)) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
    refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hfr)
    intro pc
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (by sep_perm)) ?_
    refine pure_sepConj_elim_left (fun hpc => pure_sepConj_intro_left hpc ?_)
    rw [Carbon.sepExists_sepConj_left]
    refine sepExists_mono (fun rb1 => ?_)
    refine Entails.trans (by sep_perm) ?_
    exact pure_sepConj_elim_left (fun hp => pure_sepConj_intro_left hp (by sep_cancel))
  unfold KeygenEpilogueFrame KeygenPreludeLiveFrame
  dsimp only [idKp, spkKp, spkPub, spkSig, spkRec, lrRec] at hpost ⊢
  rw [hkp]; dsimp only
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte]
    exact Reaches.mono_pre (by sep_cancel) hpost
  · simp only [hn0, ↓reduceIte]
    refine reaches_forget_u64 (spF + 0x30#64) storesPtr (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_cancel) hpost

end LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude
